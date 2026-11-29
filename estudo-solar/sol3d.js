// Simulação do sol no próprio modelo 3D (aba Estudo solar): sol real de Petrolina, sombras projetadas
// e um passeio de câmera pelo dia 21/12 (a época de mais sombra no grupo A).
//
// Como funciona: o visualizador do Sweet Home 3D (HTMLCanvas3D) não faz sombras. Aqui o programa de shader dele
// é trocado por uma cópia com mapa de sombra: antes de cada quadro, a cena inteira (as mesmas geometrias que o
// visualizador desenha) é renderizada do ponto de vista do sol num mapa de profundidade; depois, a luz do sol
// (a primeira luz direcional) é apagada onde esse mapa diz que há algo entre o ponto e o sol.
// As porcentagens de sombra de cada grupo vêm do mesmo cálculo da página do estudo (volumes de geometria.json).
(function () {
  'use strict';
  var q = new URLSearchParams(location.search);
  var DIA = [2026, 12, 21], TITULO_DIA = '21/12 · época de mais sombra no grupo A';
  var INICIO = 330, FIM = 1050;                  // 5h30 às 17h30 (minutos do dia, hora de Petrolina, UTC−3)
  // velocidade: minutos simulados por segundo, por trecho do dia (manhã rápida; tarde, quando vem a sombra, devagar)
  var RITMO = [[INICIO, 32], [750, 11], [1000, 12], [FIM, 12]];
  // passeio de câmera: [minuto, olho (x, y, z em cm), alvo (x, y, z), campo de visão]
  var CAM = [
    [INICIO, [-1700, 3300, 2400], [500, 250, 300], 1.0],
    [600, [3000, 2500, 2200], [500, 150, 300], 1.0],
    [745, [2700, -800, 1800], [560, 80, 450], 1.0],
    [810, [1600, 1050, 1250], [620, 110, 560], 1.0],
    [960, [-250, 1050, 1350], [620, 110, 560], 1.0],
    [1000, [-250, 1050, 1350], [620, 110, 560], 1.0],
    [FIM, [-1500, 3000, 2300], [500, 300, 300], 1.0]
  ];

  var btn = document.getElementById('btnSol'), hud = document.getElementById('hudSol');
  var preview, c3d, gl, D, G, GRUPOS, rodando = false, minuto = INICIO, ultimoT = 0, pedido = 0, mistura = 0, alvoMistura = 0;
  var sombraOk = false, prog, progProf, fbo, texSombra, S = 2048, solAtual = null, solMapa = null, luzVP = mat4.create(), faixaProf = 1;
  var luzesSim = null, luzesOrig = null, desenharOrig = null, geomOrig = null, ultimoBg = null;

  // ---------- sol (mesmo algoritmo da simulação do estudo) ----------
  var LAT = -9.347, LON = -40.465, AZY = 60.2 * Math.PI / 180;
  var EY = [Math.sin(AZY), Math.cos(AZY)], EX = [Math.sin(AZY - Math.PI / 2), Math.cos(AZY - Math.PI / 2)];
  function sol(utc) {
    var n = (utc - Date.UTC(2000, 0, 1, 12)) / 86400000, r = Math.PI / 180;
    var Lm = ((280.46 + 0.9856474 * n) % 360) * r, g = ((357.528 + 0.9856003 * n) % 360) * r;
    var lam = Lm + 1.915 * r * Math.sin(g) + 0.02 * r * Math.sin(2 * g), eps = (23.439 - 4e-7 * n) * r;
    var ra = Math.atan2(Math.cos(eps) * Math.sin(lam), Math.cos(lam)), dec = Math.asin(Math.sin(eps) * Math.sin(lam));
    var gmst = ((18.697374558 + 24.06570982441908 * n) % 24 + 24) % 24, ha = (gmst * 15 + LON) * r - ra, la = LAT * r;
    var el = Math.asin(Math.sin(la) * Math.sin(dec) + Math.cos(la) * Math.cos(dec) * Math.cos(ha));
    var az = Math.atan2(-Math.sin(ha), Math.tan(dec) * Math.cos(la) - Math.sin(la) * Math.cos(ha));
    return { az: ((az / r) % 360 + 360) % 360, el: el / r };
  }
  function dirModelo(az, el) { // direção do sol no referencial do modelo (x, y da planta; z para cima)
    var a = az * Math.PI / 180, e = el * Math.PI / 180, en = [Math.sin(a) * Math.cos(e), Math.cos(a) * Math.cos(e)];
    return [en[0] * EX[0] + en[1] * EX[1], en[0] * EY[0] + en[1] * EY[1], Math.sin(e)];
  }
  function solNoMinuto(m) {
    var utc = Date.UTC(DIA[0], DIA[1] - 1, DIA[2], 0, m) + 3 * 3600000;
    var s = sol(utc); s.d = dirModelo(s.az, s.el); return s;
  }

  // ---------- % de cada grupo na sombra (volumes do estudo) ----------
  function caixa(o) { return [[o.x[0] / 100, o.y[0] / 100, o.z[0]], [o.x[1] / 100, o.y[1] / 100, o.z[1]]]; }
  function bloqueado(p, d, cx) {
    for (var i = 0; i < cx.length; i++) {
      var lo = cx[i][0], hi = cx[i][1], tmin = -Infinity, tmax = Infinity;
      for (var k = 0; k < 3; k++) {
        var inv = 1 / (Math.abs(d[k]) < 1e-12 ? 1e-12 : d[k]);
        var t1 = (lo[k] - p[k]) * inv, t2 = (hi[k] - p[k]) * inv;
        tmin = Math.max(tmin, Math.min(t1, t2)); tmax = Math.min(tmax, Math.max(t1, t2));
      }
      if (tmax >= Math.max(tmin, 1e-3)) return true;
    }
    return false;
  }
  function prepararGrupos() {
    var DET = G.placas.detalhe, ESP = DET.espessura_placa, CX = G.obstaculos_casa_propria.concat(G.obstaculos_casa_de_tras).map(caixa);
    GRUPOS = G.placas.grupos.map(function (g) {
      var P = [];
      DET.paineis.filter(function (p) { return p.g === g.id; }).forEach(function (p) {
        for (var i = 0; i < 3; i++) for (var j = 0; j < 2; j++) {
          var f = (i + 0.5) / 3;
          P.push([(p.x[0] + f * (p.x[1] - p.x[0])) / 100, (p.y[0] + (j + 0.5) / 2 * (p.y[1] - p.y[0])) / 100, p.zb[0] + f * (p.zb[1] - p.zb[0]) + ESP + 0.01]);
        }
      });
      return { id: g.id, P: P, CX: CX };
    });
  }
  function fracoes(s) {
    return GRUPOS.map(function (gr) {
      if (s.el <= 0) return null;
      var n = 0; gr.P.forEach(function (p) { if (bloqueado(p, s.d, gr.CX)) n++; });
      return n / gr.P.length;
    });
  }

  // ---------- sombras no visualizador ----------
  var FUNCS = 'float unpackProf(vec4 c) { return dot(c, vec4(1.0, 1.0 / 255.0, 1.0 / 65025.0, 1.0 / 16581375.0)); }\n' +
    'float fatorSombra() {\n' +
    '  vec3 p = varLightPos.xyz / varLightPos.w * 0.5 + 0.5;\n' +
    '  if (p.x <= 0.0 || p.x >= 1.0 || p.y <= 0.0 || p.y >= 1.0 || p.z >= 1.0) return 1.0;\n' +
    '  float nl = clamp(dot(normalize(varTransformedNormal), lightDirections[0]), 0.05, 1.0);\n' +
    '  float b = shadowBias * (1.0 + 2.5 * sqrt(1.0 - nl * nl) / nl);\n' +
    '  float s = 0.0;\n' +
    '  for (int i = -1; i <= 1; i++) { for (int j = -1; j <= 1; j++) {\n' +
    '    float d = unpackProf(texture2D(shadowMap, p.xy + vec2(float(i), float(j)) * shadowTexel));\n' +
    '    s += (p.z - b > d) ? 0.0 : 1.0; } }\n' +
    '  return s / 9.0;\n' +
    '}\n';
  var PRECISAO = '\n#ifdef GL_FRAGMENT_PRECISION_HIGH\nprecision highp float;\n#else\nprecision mediump float;\n#endif\n';

  function compilar(tipo, src) {
    var s = gl.createShader(tipo); gl.shaderSource(s, src); gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error('shader: ' + gl.getShaderInfoLog(s));
    return s;
  }
  function trocar(src, de, para) { if (src.indexOf(de) < 0) throw new Error('trecho do shader não encontrado: ' + de); return src.replace(de, para); }
  function invalidarCache() { // o visualizador guarda os valores já enviados ao shader; depois de trocar o estado, reenvia tudo
    Object.keys(c3d).forEach(function (k) {
      if (k.indexOf('shader') !== 0 || k === 'shaderProgram') return;
      var v = c3d[k];
      if (v && v.length !== undefined && v.fill) v.fill(NaN); else c3d[k] = '?';
    });
  }

  function instalarSombras() {
    var orig = c3d.shaderProgram, vs, fs;
    gl.getAttachedShaders(orig).forEach(function (s) {
      if (gl.getShaderParameter(s, gl.SHADER_TYPE) === gl.VERTEX_SHADER) vs = gl.getShaderSource(s); else fs = gl.getShaderSource(s);
    });
    vs = trocar(vs, 'uniform bool useTextures;', 'uniform bool useTextures;uniform mat4 eyeToLight;varying vec4 varLightPos;');
    vs = trocar(vs, 'gl_Position = projectionTransform * varVertexPosition;', 'gl_Position = projectionTransform * varVertexPosition;  varLightPos = eyeToLight * varVertexPosition;');
    fs = trocar(fs, 'precision mediump float;', PRECISAO);
    fs = trocar(fs, 'varying vec3  varTransformedNormal;', 'varying vec3  varTransformedNormal;\nvarying vec4 varLightPos;uniform sampler2D shadowMap;uniform bool shadowsOn;uniform float shadowTexel;uniform float shadowBias;\n' + FUNCS);
    fs = trocar(fs, 'void main(void) {', 'void main(void) {  float sombraSol = 1.0;  if (shadowsOn) { sombraSol = fatorSombra(); }');
    fs = trocar(fs, 'float directionalLightWeight = max(dot(varTransformedNormal, lightDirections[i]), 0.);',
      'float directionalLightWeight = max(dot(varTransformedNormal, lightDirections[i]), 0.) * (i == 0 ? sombraSol : 1.0);');
    var p = gl.createProgram();
    gl.attachShader(p, compilar(gl.VERTEX_SHADER, vs)); gl.attachShader(p, compilar(gl.FRAGMENT_SHADER, fs));
    ['vertexPosition', 'vertexNormal', 'vertexTextureCoord'].forEach(function (n) { var l = gl.getAttribLocation(orig, n); if (l >= 0) gl.bindAttribLocation(p, l, n); });
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw new Error('link: ' + gl.getProgramInfoLog(p));
    // os mesmos nomes que o construtor do HTMLCanvas3D usa (lidos do próprio código, para não depender da versão)
    var re = /shaderProgram\.(\w+)\s*=\s*this\.gl\.get(Uniform|Attrib)Location\(this\.shaderProgram,\s*"(\w+)"\)/g, m, src = HTMLCanvas3D.toString(), n = 0;
    while ((m = re.exec(src))) { p[m[1]] = m[2] === 'Uniform' ? gl.getUniformLocation(p, m[3]) : gl.getAttribLocation(p, m[3]); n++; }
    if (n < 10) throw new Error('nomes do shader não encontrados');
    ['eyeToLight', 'shadowMap', 'shadowsOn', 'shadowTexel', 'shadowBias'].forEach(function (k) { p[k] = gl.getUniformLocation(p, k); });

    // programa do mapa de profundidade (visto do sol), com a profundidade guardada em RGBA
    var pp = gl.createProgram();
    gl.attachShader(pp, compilar(gl.VERTEX_SHADER, 'attribute vec3 pos;uniform mat4 mvp;varying float vz;void main(void){vec4 q=mvp*vec4(pos,1.0);gl_Position=q;vz=q.z*0.5+0.5;}'));
    gl.attachShader(pp, compilar(gl.FRAGMENT_SHADER, PRECISAO + 'varying float vz;void main(void){vec4 e=fract(vec4(1.0,255.0,65025.0,16581375.0)*clamp(vz,0.0,0.99999));e-=e.yzww*vec4(1.0/255.0,1.0/255.0,1.0/255.0,0.0);gl_FragColor=e;}'));
    gl.linkProgram(pp);
    if (!gl.getProgramParameter(pp, gl.LINK_STATUS)) throw new Error('link prof: ' + gl.getProgramInfoLog(pp));
    pp.pos = gl.getAttribLocation(pp, 'pos'); pp.mvp = gl.getUniformLocation(pp, 'mvp');

    var celular = Math.min(innerWidth, innerHeight) < 700;
    S = Math.min(celular ? 2048 : 4096, gl.getParameter(gl.MAX_TEXTURE_SIZE), gl.getParameter(gl.MAX_RENDERBUFFER_SIZE));
    texSombra = gl.createTexture();
    gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, texSombra);
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, S, S, 0, gl.RGBA, gl.UNSIGNED_BYTE, null);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
    gl.activeTexture(gl.TEXTURE0);
    var rb = gl.createRenderbuffer(); gl.bindRenderbuffer(gl.RENDERBUFFER, rb); gl.renderbufferStorage(gl.RENDERBUFFER, gl.DEPTH_COMPONENT16, S, S);
    fbo = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, fbo);
    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, texSombra, 0);
    gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.RENDERBUFFER, rb);
    var ok = gl.checkFramebufferStatus(gl.FRAMEBUFFER) === gl.FRAMEBUFFER_COMPLETE;
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    if (!ok) throw new Error('framebuffer incompleto');

    c3d.shaderProgram = p; prog = p; progProf = pp;
    gl.useProgram(p); gl.uniform1i(p.shadowMap, 1); gl.uniform1i(p.shadowsOn, 0); gl.uniform1f(p.shadowTexel, 1 / S);
    invalidarCache();
    sombraOk = true;
  }

  // ortográfica do sol enquadrando a casa e o sobrado (no 3D do visualizador: x = x da planta, y = altura, z = y da planta)
  var ROI = [[-300, -20, -2000], [1300, 1100, 2150]];
  function montarLuz(s3) {
    var c = [500, 300, 75], olho = [c[0] + s3[0] * 6000, c[1] + s3[1] * 6000, c[2] + s3[2] * 6000];
    var up = Math.abs(s3[1]) > 0.98 ? [0, 0, 1] : [0, 1, 0], V = mat4.lookAt(mat4.create(), olho, c, up);
    var mn = [Infinity, Infinity, Infinity], mx = [-Infinity, -Infinity, -Infinity], v = vec3.create();
    for (var i = 0; i < 8; i++) {
      vec3.transformMat4(v, [ROI[i & 1][0], ROI[(i >> 1) & 1][1], ROI[(i >> 2) & 1][2]], V);
      for (var k = 0; k < 3; k++) { mn[k] = Math.min(mn[k], v[k]); mx[k] = Math.max(mx[k], v[k]); }
    }
    var P = mat4.ortho(mat4.create(), mn[0], mx[0], mn[1], mx[1], -mx[2] - 50, -mn[2] + 50);
    faixaProf = (mx[2] - mn[2]) + 100;
    mat4.mul(luzVP, P, V);
  }
  function foraDaArea(g) {
    var vs = g.nodeGeometry && g.nodeGeometry.vertices; if (!vs || !vs.length) return false;
    var t = vec3.create(), mn = [Infinity, Infinity, Infinity], mx = [-Infinity, -Infinity, -Infinity];
    for (var i = 0; i < vs.length; i++) { vec3.transformMat4(t, vs[i], g.transform); for (var k = 0; k < 3; k++) { if (t[k] < mn[k]) mn[k] = t[k]; if (t[k] > mx[k]) mx[k] = t[k]; } }
    return mx[0] < ROI[0][0] || mn[0] > ROI[1][0] || mx[2] < ROI[0][2] || mn[2] > ROI[1][2];
  }
  function desenharMapa() {
    var pp = progProf;
    gl.bindFramebuffer(gl.FRAMEBUFFER, fbo); gl.viewport(0, 0, S, S);
    gl.clearColor(1, 1, 1, 1); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.useProgram(pp); gl.enable(gl.DEPTH_TEST); gl.disable(gl.CULL_FACE); gl.disable(gl.BLEND);
    var na = gl.getParameter(gl.MAX_VERTEX_ATTRIBS);
    for (var a = 0; a < na; a++) gl.disableVertexAttribArray(a);
    gl.enableVertexAttribArray(pp.pos);
    var mvp = mat4.create(), lista = c3d.sceneGeometries;
    for (var i = 0; i < lista.length; i++) {
      var g = lista[i];
      if (!g.visible || g.mode !== gl.TRIANGLES || !g.vertexBuffer) continue;
      if (g.transparency !== undefined && g.transparency < 0.99) continue;                 // vidros deixam o sol passar
      if (g.texture && g.texture.image && g.texture.image.transparent) continue;          // folhas recortadas (palmeiras)
      if (g.__fora === undefined) g.__fora = foraDaArea(g);                               // árvores da praça, ruas: não sombreiam a casa
      if (g.__fora) continue;
      mat4.mul(mvp, luzVP, g.transform); gl.uniformMatrix4fv(pp.mvp, false, mvp);
      gl.bindBuffer(gl.ARRAY_BUFFER, g.vertexBuffer); gl.vertexAttribPointer(pp.pos, 3, gl.FLOAT, false, 0, 0);
      gl.drawArrays(gl.TRIANGLES, 0, g.vertexCount);
    }
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    gl.useProgram(prog); gl.enable(gl.BLEND); gl.enable(gl.CULL_FACE);
    invalidarCache();
  }

  // luzes da simulação: o sol (com sombra) + o céu (luzes de preenchimento fracas) + as luzes normais, misturadas
  function luzesDoQuadro() {
    var s = solAtual, m = mistura, L = [], k = s && s.el > 0 ? Math.min(1, Math.sin(s.el * Math.PI / 180) * 5) : 0;
    var I = mat4.create();
    if (s) {
      var s3 = [s.d[0], s.d[2], s.d[1]];
      L.push({ direction: vec3.fromValues(-s3[0], -s3[1], -s3[2]), color: vec3.fromValues(1.15 * k * m, 1.1 * k * m, 0.98 * k * m), transform: I });
    }
    luzesOrig.forEach(function (l) {
      if (l.direction !== undefined) {
        var f = (1 - m) + m * (0.26 + 0.1 * k);
        L.push({ direction: l.direction, transform: l.transform, color: vec3.scale(vec3.create(), l.color, f) });
      } else L.push({ color: vec3.scale(vec3.create(), l.color, (1 - m) + m * 1.2) });
    });
    return L;
  }
  function desenharComSol() {
    if (!(mistura > 0.001) || !solAtual) { return desenharOrig.apply(c3d, arguments); }
    if (sombraOk) {
      var s3 = [solAtual.d[0], solAtual.d[2], solAtual.d[1]];
      if (!solMapa || Math.abs(solMapa.az - solAtual.az) + Math.abs(solMapa.el - solAtual.el) > 0.3) {
        montarLuz(s3); desenharMapa(); solMapa = { az: solAtual.az, el: solAtual.el };
      }
      gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, texSombra); gl.activeTexture(gl.TEXTURE0);
      var e2l = mat4.mul(mat4.create(), luzVP, c3d.viewPlatformTransform);
      gl.useProgram(prog); gl.uniformMatrix4fv(prog.eyeToLight, false, e2l);
      gl.uniform1f(prog.shadowBias, 5 / faixaProf); gl.uniform1i(prog.shadowsOn, solAtual.el > 0 ? 1 : 0);
      ultimoBg = null;
    }
    luzesOrig = c3d.lights; c3d.lights = luzesDoQuadro();
    try { desenharOrig.apply(c3d, arguments); } finally { c3d.lights = luzesOrig; }
  }
  function geometriaComSol(h) { // o céu (fundo) não recebe sombra
    if (sombraOk && mistura > 0.001) {
      var bg = !!h.__fundo;
      if (bg !== ultimoBg) { ultimoBg = bg; gl.uniform1i(prog.shadowsOn, !bg && solAtual && solAtual.el > 0 ? 1 : 0); }
    }
    return geomOrig.apply(c3d, arguments);
  }

  // ---------- câmera ----------
  function suave(t) { return t * t * (3 - 2 * t); }
  function camNoMinuto(m) {
    var i = 0; while (i < CAM.length - 2 && m > CAM[i + 1][0]) i++;
    var a = CAM[i], b = CAM[i + 1], t = suave(Math.max(0, Math.min(1, (m - a[0]) / (b[0] - a[0]))));
    var mix = function (u, v) { return [u[0] + (v[0] - u[0]) * t, u[1] + (v[1] - u[1]) * t, u[2] + (v[2] - u[2]) * t]; };
    var o = mix(a[1], b[1]), al = mix(a[2], b[2]), dx = al[0] - o[0], dy = al[1] - o[1];
    return { x: o[0], y: o[1], z: o[2], yaw: Math.atan2(-dx, dy), pitch: Math.atan2(o[2] - al[2], Math.hypot(dx, dy)), fov: a[3] + (b[3] - a[3]) * t };
  }
  function aplicarCam(m) {
    var c = camNoMinuto(m), o = preview.getHome().getObserverCamera();
    var vv = document.getElementById('virtualVisit'); if (!vv.checked) vv.click();
    o.setX(c.x); o.setY(c.y); o.setZ(c.z); o.setYaw(c.yaw); o.setPitch(c.pitch); o.setFieldOfView(c.fov);
  }

  // ---------- painel (HUD) ----------
  var MESES = ['jan', 'fev', 'mar', 'abr', 'mai', 'jun', 'jul', 'ago', 'set', 'out', 'nov', 'dez'];
  var fmt = function (v, c) { return v.toLocaleString('pt-BR', { minimumFractionDigits: c || 0, maximumFractionDigits: c || 0 }); };
  function montarHud() {
    hud.innerHTML = '<div class="sol-dia">' + TITULO_DIA + '</div><div class="sol-hora" id="solHora">--:--</div><div class="sol-pos" id="solPos"></div>' +
      [['A', 'A: caixa-d\'água (6 placas)'], ['B', 'B: meio (12 placas)'], ['C', 'C: sala (8 placas)']].map(function (g) {
        return '<div class="sol-barra"><span>' + g[1] + '</span><i><b id="solB' + g[0] + '"></b></i><em id="solP' + g[0] + '">—</em></div>';
      }).join('') + '<div class="sol-leg">Barra: parte de cada grupo na sombra agora.</div><div class="sol-fim" id="solFim" hidden></div>';
    hud.insertAdjacentHTML('afterbegin', '<button class="sol-x" id="solX" type="button" aria-label="Fechar a simulação" hidden>×</button>');
    document.getElementById('solX').onclick = function () { fechar(); };
  }
  function atualizarHud(s) {
    var hh = Math.floor(minuto / 60), mm = Math.floor(minuto % 60);
    document.getElementById('solHora').textContent = (hh < 10 ? '0' : '') + hh + ':' + (mm < 10 ? '0' : '') + mm;
    document.getElementById('solPos').textContent = s.el > 0 ? 'Sol a ' + fmt(s.az) + '° de azimute e ' + fmt(s.el) + '° de altura' : 'Sol abaixo do horizonte';
    if (!GRUPOS) { if (G) prepararGrupos(); else return; }
    var f = fracoes(s);
    GRUPOS.forEach(function (g, i) {
      document.getElementById('solB' + g.id).style.width = (f[i] == null ? 0 : 100 * f[i]) + '%';
      document.getElementById('solP' + g.id).textContent = f[i] == null ? '—' : fmt(100 * f[i]) + '%';
    });
  }

  // ---------- laço ----------
  function ritmo(m) { var r = RITMO[0][1]; for (var i = 0; i < RITMO.length; i++) if (m >= RITMO[i][0]) r = RITMO[i][1]; return r; }
  function quadro(t) {
    pedido = 0;
    var dt = ultimoT ? Math.min(0.1, (t - ultimoT) / 1000) : 0; ultimoT = t;
    mistura += Math.sign(alvoMistura - mistura) * Math.min(Math.abs(alvoMistura - mistura), dt / 1.2);
    if (rodando) {
      minuto = Math.min(FIM, minuto + ritmo(minuto) * dt);
      solAtual = solNoMinuto(minuto); aplicarCam(minuto); atualizarHud(solAtual);
      if (minuto >= FIM) terminar();
    }
    c3d.repaint();
    if (rodando || Math.abs(alvoMistura - mistura) > 0.001) pedido = requestAnimationFrame(quadro);
  }
  function iniciar() {
    if (!c3d) return;
    if (!GRUPOS && G) prepararGrupos();
    rodando = true; minuto = INICIO; ultimoT = 0; alvoMistura = 1; solMapa = null; clearTimeout(volta); window.__solFim = false;
    document.getElementById('solX').hidden = true;
    document.body.classList.add('sol-rodando');
    hud.hidden = false; document.getElementById('solFim').hidden = true;
    btn.textContent = '■ Parar a simulação';
    solAtual = solNoMinuto(minuto); aplicarCam(minuto); atualizarHud(solAtual);
    if (!pedido) pedido = requestAnimationFrame(quadro);
  }
  var volta = 0;
  function terminar() {
    rodando = false;
    btn.textContent = '☀ Simular efeito do sol nas placas solares';
    document.getElementById('solX').hidden = false;
    clearTimeout(volta); volta = setTimeout(function () { alvoMistura = 0; if (!pedido) pedido = requestAnimationFrame(quadro); }, 2500); // volta à luz normal
    var A = D && D.grupos && D.grupos.A, fim = document.getElementById('solFim');
    if (A) {
      fim.innerHTML = 'No ano, a sombra do sobrado tira <b>' + fmt(A.perda_pct, 1) + '%</b> do grupo A (≈ ' + fmt(A.perda_kwh_ano) + ' kWh) e ' +
        fmt(D.sistema.perda_pct, 1) + '% da usina inteira. <a href="estudo-solar.html" target="_top">Ver o estudo completo</a>';
      fim.hidden = false;
    }
    window.__solFim = true;
  }
  function fechar() {
    rodando = false; clearTimeout(volta); alvoMistura = 0; hud.hidden = true;
    btn.textContent = '☀ Simular efeito do sol nas placas solares';
    document.body.classList.remove('sol-rodando');
    if (!pedido) pedido = requestAnimationFrame(quadro);
  }
  var parar = fechar;
  btn.onclick = function () { if (rodando) fechar(); else iniciar(); };

  // para testes e para gravar o vídeo: fixa um minuto sem animar
  window.solSim = {
    iniciar: iniciar, parar: parar,
    minuto: function (m) { if (!GRUPOS && G) prepararGrupos(); minuto = m; document.body.classList.add('sol-rodando'); mistura = alvoMistura = 1; solMapa = null; hud.hidden = false; solAtual = solNoMinuto(m); aplicarCam(m); atualizarHud(solAtual); c3d.repaint(); },
    estado: function () { return { sombras: sombraOk, S: S, rodando: rodando, minuto: minuto }; }
  };

  // ---------- espera o modelo carregar ----------
  montarHud();
  btn.disabled = true;
  fetch('estudo-solar/dados.json').then(function (r) { return r.json(); }).then(function (d) { D = d; G = d.geometria; }).catch(function (e) { console.log('dados do estudo:', e); });
  var espera = setInterval(function () {
    preview = window.casa3d;
    if (!preview || !preview.getComponent3D || getComputedStyle(document.getElementById('progress')).display !== 'none') return;
    var comp = preview.getComponent3D(); if (!comp || !comp.canvas3D) return;
    clearInterval(espera);
    c3d = comp.canvas3D; gl = c3d.gl;
    try { instalarSombras(); } catch (e) { console.log('Sombras desligadas: ' + e.message); sombraOk = false; }
    c3d.backgroundGeometries.forEach(function (g) { g.__fundo = true; });
    desenharOrig = c3d.drawScene; c3d.drawScene = desenharComSol;
    geomOrig = c3d.drawGeometry; c3d.drawGeometry = geometriaComSol;
    btn.disabled = false;
    window.__solPronto = true;
    if (q.get('simular') != null) setTimeout(iniciar, 600);
  }, 300);
})();
