/* ===================================================================
   THE LAST RUNNERS - LÓGICA DO JOGO
   Jogo de labirinto 2D com até 3 jogadores, baús, chaves, aranhas,
   tigres e 5 fases. Tudo em HTML5 Canvas + JS puro (sem libs).
   =================================================================== */

/* ---------------------------------------------------------------
   1. CONFIGURAÇÃO GERAL E ESTADO GLOBAL
   --------------------------------------------------------------- */

// Tamanho de cada célula do labirinto (em pixels)
const TILE = 36;

// Tipos de célula do labirinto
const CELL = {
  WALL: 1,
  FLOOR: 0,
  DOOR: 2,      // porta trancada (precisa de chave dourada)
  CHEST_WALL: 3 // parede "secreta" que pode ser pulada se tiver chave de baú
};

// Definição dos personagens jogáveis
const CHARACTERS = {
  miguel: { name: 'Miguel', color: '#e8bc5e', accent: '#b5483a' },
  levi:   { name: 'Levi',   color: '#4cb38d', accent: '#2f8f6f' },
  livia:  { name: 'Lívia',  color: '#d4604f', accent: '#8a3a8f' }
};

// Esquemas de controle por slot de jogador
const CONTROL_SCHEMES = [
  { up: ['ArrowUp', 'w', 'W'], down: ['ArrowDown', 's', 'S'], left: ['ArrowLeft', 'a', 'A'], right: ['ArrowRight', 'd', 'D'] },
  { up: ['ArrowUp'], down: ['ArrowDown'], left: ['ArrowLeft'], right: ['ArrowRight'] },
  { up: ['i', 'I'], down: ['k', 'K'], left: ['j', 'J'], right: ['l', 'L'] }
];

// Estado global do jogo (recriado a cada partida)
const Game = {
  mode: 'single',          // 'single' ou 'multi'
  activeSlots: [0],        // quais slots (0,1,2) estão jogando
  stage: 1,                // fase atual (1 a 5)
  totalStages: 5,
  score: 0,
  lives: 3,                // vidas compartilhadas pelo grupo
  timeLeft: 0,             // segundos restantes na fase
  timerId: null,
  loopId: null,
  paused: false,
  running: false,
  maze: [],
  mazeCols: 0,
  mazeRows: 0,
  players: [],             // instâncias de Player ativos
  enemies: [],             // instâncias de Tiger
  chests: [],              // baús
  coins: [],               // moedas
  goldenKeyPos: null,
  doorPos: null,
  golderKeyCollected: false,
  canvas: null,
  ctx: null,
  keysDown: {},
  lastFrameTime: 0
};

/* ---------------------------------------------------------------
   2. UTILITÁRIOS
   --------------------------------------------------------------- */

function clamp(value, min, max) {
  return Math.max(min, Math.min(max, value));
}

function randInt(min, max) {
  return Math.floor(Math.random() * (max - min + 1)) + min;
}

function formatTime(totalSeconds) {
  const s = Math.max(0, Math.ceil(totalSeconds));
  const mm = String(Math.floor(s / 60)).padStart(2, '0');
  const ss = String(s % 60).padStart(2, '0');
  return `${mm}:${ss}`;
}

function rectsOverlap(ax, ay, aw, ah, bx, by, bw, bh) {
  return ax < bx + bw && ax + aw > bx && ay < by + bh && ay + ah > by;
}

/* ---------------------------------------------------------------
   3. GERAÇÃO DO LABIRINTO
   Algoritmo: "recursive backtracker" sobre uma grade de células,
   garantindo que sempre exista um caminho da entrada até a saída.
   --------------------------------------------------------------- */

function generateMaze(cols, rows) {
  // Garante dimensões ímpares para que as paredes fiquem bem definidas
  if (cols % 2 === 0) cols++;
  if (rows % 2 === 0) rows++;

  const maze = [];
  for (let y = 0; y < rows; y++) {
    maze.push(new Array(cols).fill(CELL.WALL));
  }

  // Posições de célula em termos de "grade lógica" (cada célula real ocupa 2 unidades: parede+espaço)
  function carve(cx, cy) {
    maze[cy][cx] = CELL.FLOOR;
    const directions = shuffle([[0, -2], [0, 2], [-2, 0], [2, 0]]);
    for (const [dx, dy] of directions) {
      const nx = cx + dx;
      const ny = cy + dy;
      if (ny > 0 && ny < rows - 1 && nx > 0 && nx < cols - 1 && maze[ny][nx] === CELL.WALL) {
        maze[cy + dy / 2][cx + dx / 2] = CELL.FLOOR; // abre a parede intermediária
        carve(nx, ny);
      }
    }
  }

  carve(1, 1);
  return { maze, cols, rows };
}

function shuffle(arr) {
  for (let i = arr.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [arr[i], arr[j]] = [arr[j], arr[i]];
  }
  return arr;
}

// Abre algumas paredes extras para criar loops (deixa o labirinto menos linear)
function addLoops(maze, cols, rows, amount) {
  let opened = 0;
  let attempts = 0;
  while (opened < amount && attempts < amount * 20) {
    attempts++;
    const x = randInt(1, cols - 2);
    const y = randInt(1, rows - 2);
    if (maze[y][x] === CELL.WALL) {
      // Só abre se conectar dois espaços de chão (evita abrir buracos no meio do nada)
      const horizontalFloor = maze[y][x - 1] === CELL.FLOOR && maze[y][x + 1] === CELL.FLOOR;
      const verticalFloor = maze[y - 1] && maze[y + 1] && maze[y - 1][x] === CELL.FLOOR && maze[y + 1][x] === CELL.FLOOR;
      if (horizontalFloor || verticalFloor) {
        maze[y][x] = CELL.FLOOR;
        opened++;
      }
    }
  }
}

// Transforma algumas paredes comuns em "paredes secretas" (atalhos do labirinto).
// Uma parede só se torna secreta se ela separar dois espaços de chão (ou seja,
// atravessá-la realmente economiza caminho) — assim a chave de baú vira um atalho útil.
function markSecretWalls(maze, cols, rows, amount) {
  let marked = 0;
  let attempts = 0;
  while (marked < amount && attempts < amount * 30) {
    attempts++;
    const x = randInt(2, cols - 3);
    const y = randInt(2, rows - 3);
    if (maze[y][x] !== CELL.WALL) continue;

    const horizontalFloor = maze[y][x - 1] === CELL.FLOOR && maze[y][x + 1] === CELL.FLOOR;
    const verticalFloor = maze[y - 1][x] === CELL.FLOOR && maze[y + 1][x] === CELL.FLOOR;

    if (horizontalFloor || verticalFloor) {
      maze[y][x] = CELL.CHEST_WALL;
      marked++;
    }
  }
}

/* ---------------------------------------------------------------
   4. ENTIDADES: Player, Tiger, Chest, Coin
   --------------------------------------------------------------- */

class Player {
  constructor(slot, characterKey, startCol, startRow) {
    this.slot = slot;
    this.characterKey = characterKey;
    this.info = CHARACTERS[characterKey];
    this.controls = CONTROL_SCHEMES[slot];
    this.x = startCol * TILE + 4;
    this.y = startRow * TILE + 4;
    this.size = TILE - 8;
    this.speed = 130; // pixels por segundo
    this.alive = true;
    this.lastDir = 'down';
    this.invincibleTimer = 0; // pequeno período sem dano após ser atingido
    this.chestKeys = 0;       // chaves de baú coletadas (para pular paredes secretas)
  }

  get bounds() {
    return { x: this.x, y: this.y, w: this.size, h: this.size };
  }

  update(dt) {
    if (!this.alive) return;
    if (this.invincibleTimer > 0) this.invincibleTimer -= dt;

    let dx = 0, dy = 0;
    if (isControlDown(this.controls.up)) { dy -= 1; this.lastDir = 'up'; }
    if (isControlDown(this.controls.down)) { dy += 1; this.lastDir = 'down'; }
    if (isControlDown(this.controls.left)) { dx -= 1; this.lastDir = 'left'; }
    if (isControlDown(this.controls.right)) { dx += 1; this.lastDir = 'right'; }

    // Suporte a controles de toque (mobile) — apenas para o jogador 0
    if (this.slot === 0 && TouchInput.active) {
      dx += TouchInput.dx;
      dy += TouchInput.dy;
    }

    if (dx !== 0 && dy !== 0) {
      // normaliza diagonal para não mover mais rápido na diagonal
      dx *= 0.7071;
      dy *= 0.7071;
    }

    const moveX = dx * this.speed * dt;
    const moveY = dy * this.speed * dt;

    this.moveAxis(moveX, 0);
    this.moveAxis(0, moveY);
  }

  // Move em um eixo por vez, testando colisão com paredes do labirinto
  moveAxis(mx, my) {
    const nextX = this.x + mx;
    const nextY = this.y + my;

    if (!this.collidesWithWalls(nextX, this.y)) {
      this.x = nextX;
    }
    if (!this.collidesWithWalls(this.x, nextY)) {
      this.y = nextY;
    }

    // limites do mapa
    this.x = clamp(this.x, 0, Game.mazeCols * TILE - this.size);
    this.y = clamp(this.y, 0, Game.mazeRows * TILE - this.size);
  }

  collidesWithWalls(x, y) {
    const corners = [
      [x, y],
      [x + this.size - 1, y],
      [x, y + this.size - 1],
      [x + this.size - 1, y + this.size - 1]
    ];
    for (const [cx, cy] of corners) {
      const col = Math.floor(cx / TILE);
      const row = Math.floor(cy / TILE);
      if (row < 0 || row >= Game.mazeRows || col < 0 || col >= Game.mazeCols) return true;
      const cell = Game.maze[row][col];
      if (cell === CELL.WALL) return true;
      if (cell === CELL.DOOR && !Game.golderKeyCollected) return true;
      if (cell === CELL.CHEST_WALL) {
        if (this.chestKeys > 0) {
          // Usa a chave de baú para abrir um atalho permanente nesta parede
          this.chestKeys--;
          Game.maze[row][col] = CELL.FLOOR;
          flashStageBanner('Você usou uma chave de baú para abrir um atalho na parede!');
          updateHud();
          // não bloqueia: a parede já foi convertida em chão
        } else {
          return true;
        }
      }
    }
    return false;
  }

  takeHit() {
    if (this.invincibleTimer > 0 || !this.alive) return;
    this.invincibleTimer = 1.2;
    Game.lives--;
    updateHud();
    flashStageBanner('Um animal atacou! Vidas restantes: ' + Game.lives);
    if (Game.lives <= 0) {
      triggerDefeat('Vocês perderam todas as vidas.');
    }
  }

  draw(ctx) {
    if (!this.alive) return;
    const blinking = this.invincibleTimer > 0 && Math.floor(this.invincibleTimer * 10) % 2 === 0;
    if (blinking) return;

    ctx.save();
    ctx.translate(this.x, this.y);

    // corpo
    ctx.fillStyle = this.info.color;
    ctx.fillRect(0, this.size * 0.25, this.size, this.size * 0.75);

    // cabeça
    ctx.fillStyle = '#f0d9b5';
    ctx.beginPath();
    ctx.arc(this.size / 2, this.size * 0.25, this.size * 0.25, 0, Math.PI * 2);
    ctx.fill();

    // detalhe de acento (lenço/cinto)
    ctx.fillStyle = this.info.accent;
    ctx.fillRect(0, this.size * 0.55, this.size, this.size * 0.12);

    // indicador de direção (olhos simples)
    ctx.fillStyle = '#1f1813';
    let eyeOffsetX = 0, eyeOffsetY = 0;
    if (this.lastDir === 'left') eyeOffsetX = -2;
    if (this.lastDir === 'right') eyeOffsetX = 2;
    if (this.lastDir === 'up') eyeOffsetY = -2;
    if (this.lastDir === 'down') eyeOffsetY = 2;
    ctx.fillRect(this.size / 2 - 4 + eyeOffsetX, this.size * 0.22 + eyeOffsetY, 2.5, 2.5);
    ctx.fillRect(this.size / 2 + 2 + eyeOffsetX, this.size * 0.22 + eyeOffsetY, 2.5, 2.5);

    ctx.restore();
  }
}

class Tiger {
  constructor(col, row) {
    this.x = col * TILE + 3;
    this.y = row * TILE + 3;
    this.size = TILE - 6;
    this.speed = 60;
    this.dir = shuffle(['up', 'down', 'left', 'right'])[0];
    this.changeDirCooldown = randInt(1, 3);
  }

  update(dt) {
    this.changeDirCooldown -= dt;
    if (this.changeDirCooldown <= 0) {
      this.dir = shuffle(['up', 'down', 'left', 'right'])[0];
      this.changeDirCooldown = randInt(1, 3);
    }

    const vectors = { up: [0, -1], down: [0, 1], left: [-1, 0], right: [1, 0] };
    const [vx, vy] = vectors[this.dir];
    const nextX = this.x + vx * this.speed * dt;
    const nextY = this.y + vy * this.speed * dt;

    if (!this.collidesWithWalls(nextX, this.y)) {
      this.x = nextX;
    } else {
      this.dir = shuffle(['up', 'down', 'left', 'right'])[0];
    }
    if (!this.collidesWithWalls(this.x, nextY)) {
      this.y = nextY;
    } else {
      this.dir = shuffle(['up', 'down', 'left', 'right'])[0];
    }
  }

  collidesWithWalls(x, y) {
    const corners = [
      [x, y], [x + this.size - 1, y], [x, y + this.size - 1], [x + this.size - 1, y + this.size - 1]
    ];
    for (const [cx, cy] of corners) {
      const col = Math.floor(cx / TILE);
      const row = Math.floor(cy / TILE);
      if (row < 0 || row >= Game.mazeRows || col < 0 || col >= Game.mazeCols) return true;
      const cell = Game.maze[row][col];
      if (cell === CELL.WALL || cell === CELL.DOOR || cell === CELL.CHEST_WALL) return true;
    }
    return false;
  }

  draw(ctx) {
    ctx.save();
    ctx.translate(this.x, this.y);

    // corpo do tigre
    ctx.fillStyle = '#e08a3c';
    ctx.fillRect(0, this.size * 0.2, this.size, this.size * 0.65);

    // listras
    ctx.fillStyle = '#2b2119';
    for (let i = 0; i < 3; i++) {
      ctx.fillRect(this.size * (0.15 + i * 0.28), this.size * 0.2, this.size * 0.1, this.size * 0.65);
    }

    // cabeça
    ctx.fillStyle = '#e08a3c';
    ctx.beginPath();
    ctx.arc(this.size / 2, this.size * 0.18, this.size * 0.22, 0, Math.PI * 2);
    ctx.fill();

    // olhos
    ctx.fillStyle = '#fff7e6';
    ctx.fillRect(this.size * 0.35, this.size * 0.12, 3, 3);
    ctx.fillRect(this.size * 0.58, this.size * 0.12, 3, 3);

    ctx.restore();
  }
}

class Chest {
  constructor(col, row, hasSpider) {
    this.col = col;
    this.row = row;
    this.x = col * TILE;
    this.y = row * TILE;
    this.opened = false;
    this.hasSpider = hasSpider;
    this.spiderEscaped = false;
  }

  draw(ctx) {
    ctx.save();
    ctx.translate(this.x + 3, this.y + 3);
    const w = TILE - 6, h = TILE - 6;

    ctx.fillStyle = this.opened ? '#5c4326' : '#8a5e2c';
    ctx.fillRect(0, h * 0.35, w, h * 0.55);

    ctx.fillStyle = '#d8a13a';
    ctx.fillRect(0, h * 0.32, w, h * 0.1);

    if (!this.opened) {
      ctx.fillStyle = '#3a2d22';
      ctx.fillRect(w / 2 - 2, h * 0.4, 4, h * 0.3);
    }

    ctx.restore();
  }
}

class Coin {
  constructor(col, row) {
    this.col = col;
    this.row = row;
    this.x = col * TILE + TILE / 2;
    this.y = row * TILE + TILE / 2;
    this.collected = false;
    this.pulse = Math.random() * Math.PI * 2;
  }

  draw(ctx, time) {
    if (this.collected) return;
    const r = TILE * 0.18 + Math.sin(time * 4 + this.pulse) * 1.2;
    ctx.save();
    ctx.translate(this.x, this.y);
    ctx.fillStyle = '#f3d488';
    ctx.beginPath();
    ctx.arc(0, 0, r, 0, Math.PI * 2);
    ctx.fill();
    ctx.strokeStyle = '#d8a13a';
    ctx.lineWidth = 1.5;
    ctx.stroke();
    ctx.restore();
  }
}

/* ---------------------------------------------------------------
   5. ENTRADA (TECLADO E TOQUE)
   --------------------------------------------------------------- */

function isControlDown(keyList) {
  return keyList.some(k => Game.keysDown[k]);
}

const TouchInput = { active: false, dx: 0, dy: 0 };

function setupTouchControls() {
  const dpad = document.getElementById('touch-controls');
  dpad.querySelectorAll('.touch-btn').forEach(btn => {
    const dir = btn.dataset.dir;
    const setDir = (active) => {
      TouchInput.active = active || TouchInput.dx !== 0 || TouchInput.dy !== 0;
      if (dir === 'up') TouchInput.dy = active ? -1 : (TouchInput.dy === -1 ? 0 : TouchInput.dy);
      if (dir === 'down') TouchInput.dy = active ? 1 : (TouchInput.dy === 1 ? 0 : TouchInput.dy);
      if (dir === 'left') TouchInput.dx = active ? -1 : (TouchInput.dx === -1 ? 0 : TouchInput.dx);
      if (dir === 'right') TouchInput.dx = active ? 1 : (TouchInput.dx === 1 ? 0 : TouchInput.dx);
      TouchInput.active = true;
    };
    btn.addEventListener('touchstart', (e) => { e.preventDefault(); setDir(true); }, { passive: false });
    btn.addEventListener('touchend', (e) => { e.preventDefault(); setDir(false); }, { passive: false });
    btn.addEventListener('mousedown', () => setDir(true));
    btn.addEventListener('mouseup', () => setDir(false));
    btn.addEventListener('mouseleave', () => setDir(false));
  });
}

window.addEventListener('keydown', (e) => {
  Game.keysDown[e.key] = true;
  // evita rolar a página com as setas/espaço durante o jogo
  if (Game.running && ['ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight', ' '].includes(e.key)) {
    e.preventDefault();
  }
});

window.addEventListener('keyup', (e) => {
  Game.keysDown[e.key] = false;
});

/* ---------------------------------------------------------------
   6. CONFIGURAÇÃO DA TELA INICIAL (MENU)
   --------------------------------------------------------------- */

function setupStartScreen() {
  const modeButtons = document.querySelectorAll('.mode-btn');
  const playerSlots = document.querySelectorAll('.player-slot');
  const playersHint = document.getElementById('players-hint');

  modeButtons.forEach(btn => {
    btn.addEventListener('click', () => {
      modeButtons.forEach(b => b.classList.remove('mode-btn-active'));
      btn.classList.add('mode-btn-active');
      Game.mode = btn.dataset.mode;

      if (Game.mode === 'single') {
        // no modo solo, apenas o slot 0 fica ativo e os demais são bloqueados visualmente
        playerSlots.forEach((slot, i) => {
          slot.classList.toggle('slot-active', i === 0);
        });
        playersHint.textContent = 'Modo solo: você joga como Miguel.';
      } else {
        playersHint.textContent = 'Toque nos exploradores que vão participar (mínimo 1, máximo 3).';
      }
      syncActiveSlots();
    });
  });

  playerSlots.forEach((slot, i) => {
    slot.addEventListener('click', () => {
      if (Game.mode === 'single') return; // no solo não dá pra alterar
      if (i === 0) return; // jogador 1 é sempre obrigatório
      slot.classList.toggle('slot-active');
      const isActive = slot.classList.contains('slot-active');
      slot.querySelector('.slot-status').textContent = isActive ? 'Pronto' : 'Toque para entrar';
      syncActiveSlots();
    });
  });

  syncActiveSlots();

  document.getElementById('btn-start-game').addEventListener('click', startNewGame);
}

function syncActiveSlots() {
  const playerSlots = document.querySelectorAll('.player-slot');
  Game.activeSlots = [];
  playerSlots.forEach((slot, i) => {
    if (slot.classList.contains('slot-active')) Game.activeSlots.push(i);
  });
  if (Game.activeSlots.length === 0) Game.activeSlots = [0];
}

/* ---------------------------------------------------------------
   7. TROCA DE TELAS
   --------------------------------------------------------------- */

function showScreen(id) {
  document.querySelectorAll('.screen').forEach(s => s.classList.remove('screen-active'));
  document.getElementById(id).classList.add('screen-active');
}

/* ---------------------------------------------------------------
   8. CONSTRUÇÃO DE UMA NOVA FASE
   --------------------------------------------------------------- */

const SLOT_CHARACTERS = ['miguel', 'levi', 'livia'];

function buildStage(stageNumber) {
  // Aumenta a dificuldade gradualmente: labirinto maior, mais tigres, menos tempo
  const baseCols = 13 + stageNumber * 2;
  const baseRows = 11 + stageNumber * 2;
  const { maze, cols, rows } = generateMaze(baseCols, baseRows);
  addLoops(maze, cols, rows, Math.floor((cols * rows) * 0.04));
  markSecretWalls(maze, cols, rows, 2 + Math.floor(stageNumber / 2));

  Game.maze = maze;
  Game.mazeCols = cols;
  Game.mazeRows = rows;

  // Lista de células de chão livres (sem contar a entrada, que é 1,1)
  const floorCells = [];
  for (let y = 1; y < rows; y++) {
    for (let x = 1; x < cols; x++) {
      if (maze[y][x] === CELL.FLOOR && !(x === 1 && y === 1)) {
        floorCells.push([x, y]);
      }
    }
  }
  shuffle(floorCells);

  // Porta final: a célula de chão mais distante da entrada (aprox. pelo canto oposto)
  let doorCell = floorCells.reduce((best, cell) => {
    const dist = Math.abs(cell[0] - 1) + Math.abs(cell[1] - 1);
    const bestDist = Math.abs(best[0] - 1) + Math.abs(best[1] - 1);
    return dist > bestDist ? cell : best;
  }, floorCells[0]);

  Game.maze[doorCell[1]][doorCell[0]] = CELL.DOOR;
  Game.doorPos = { col: doorCell[0], row: doorCell[1] };

  // Remove a célula da porta da lista de candidatos
  const remaining = floorCells.filter(c => c !== doorCell);

  // Chave dourada: em algum lugar mediano do mapa (não muito perto da entrada)
  const goldenKeyCell = remaining.find(c => (Math.abs(c[0] - 1) + Math.abs(c[1] - 1)) > (cols + rows) / 3) || remaining[0];
  Game.goldenKeyPos = { col: goldenKeyCell[0], row: goldenKeyCell[1] };
  const afterKey = remaining.filter(c => c !== goldenKeyCell);

  // Baús: quantidade cresce com a fase
  const chestCount = 3 + stageNumber;
  Game.chests = [];
  for (let i = 0; i < chestCount && i < afterKey.length; i++) {
    const [cx, cy] = afterKey[i];
    const hasSpider = Math.random() < 0.20; // 20% de chance de aranha
    Game.chests.push(new Chest(cx, cy, hasSpider));
  }

  // Moedas: distribuídas pelo resto do labirinto
  const coinCells = afterKey.slice(chestCount, chestCount + 12 + stageNumber * 2);
  Game.coins = coinCells.map(([cx, cy]) => new Coin(cx, cy));

  // Tigres: aumentam com a fase
  const tigerCount = 1 + stageNumber;
  const tigerCells = shuffle(afterKey.slice()).filter(c => (Math.abs(c[0] - 1) + Math.abs(c[1] - 1)) > 4);
  Game.enemies = [];
  for (let i = 0; i < tigerCount && i < tigerCells.length; i++) {
    const [tx, ty] = tigerCells[i];
    Game.enemies.push(new Tiger(tx, ty));
  }

  // Jogadores: todos começam perto da entrada (1,1), levemente espalhados
  Game.players = Game.activeSlots.map((slot, idx) => {
    const characterKey = SLOT_CHARACTERS[slot];
    const offsetCol = 1 + (idx % 2);
    const offsetRow = 1 + Math.floor(idx / 2);
    return new Player(slot, characterKey, offsetCol, offsetRow);
  });

  Game.golderKeyCollected = false;

  // Tempo da fase: diminui um pouco a cada fase, mas nunca fica impossível
  Game.timeLeft = Math.max(70, 140 - stageNumber * 10);

  // Ajusta o tamanho do canvas para caber o labirinto
  resizeCanvasForMaze();
}

function resizeCanvasForMaze() {
  const canvas = Game.canvas;
  canvas.width = Game.mazeCols * TILE;
  canvas.height = Game.mazeRows * TILE;

  // Limita visualmente ao espaço disponível via CSS (max-width/max-height já tratam isso)
}

/* ---------------------------------------------------------------
   9. INÍCIO E REINÍCIO DE PARTIDA
   --------------------------------------------------------------- */

function startNewGame() {
  Game.stage = 1;
  Game.score = 0;
  Game.lives = 3;
  Game.canvas = document.getElementById('game-canvas');
  Game.ctx = Game.canvas.getContext('2d');

  buildHudPlayers();
  showScreen('screen-game');
  startStage(Game.stage);
}

function startStage(stageNumber) {
  buildStage(stageNumber);
  updateHud();
  flashStageBanner(`Fase ${stageNumber} de ${Game.totalStages} — encontrem a chave dourada!`);
  Game.paused = false;
  document.getElementById('pause-overlay').classList.add('hidden');
  Game.running = true;
  Game.lastFrameTime = performance.now();

  clearInterval(Game.timerId);
  Game.timerId = setInterval(stageTimerTick, 1000);

  cancelAnimationFrame(Game.loopId);
  requestAnimationFrame(gameLoop);
}

function stageTimerTick() {
  if (Game.paused || !Game.running) return;
  Game.timeLeft--;
  updateHud();
  if (Game.timeLeft <= 0) {
    triggerDefeat('O tempo da fase acabou.');
  }
}

/* ---------------------------------------------------------------
   10. LOOP PRINCIPAL DO JOGO
   --------------------------------------------------------------- */

function gameLoop(now) {
  if (!Game.running) return;
  const dt = Math.min(0.05, (now - Game.lastFrameTime) / 1000); // limita dt para evitar saltos
  Game.lastFrameTime = now;

  if (!Game.paused) {
    updateEntities(dt);
    checkCollisions();
  }

  render(now / 1000);

  Game.loopId = requestAnimationFrame(gameLoop);
}

function updateEntities(dt) {
  Game.players.forEach(p => p.update(dt));
  Game.enemies.forEach(t => t.update(dt));
}

/* ---------------------------------------------------------------
   11. COLISÕES E REGRAS DE JOGO
   --------------------------------------------------------------- */

function checkCollisions() {
  Game.players.forEach(player => {
    if (!player.alive) return;

    // Colisão com tigres
    Game.enemies.forEach(tiger => {
      if (rectsOverlap(player.x, player.y, player.size, player.size, tiger.x, tiger.y, tiger.size, tiger.size)) {
        player.takeHit();
      }
    });

    // Colisão com baús
    Game.chests.forEach(chest => {
      if (chest.opened) return;
      const chestHit = rectsOverlap(player.x, player.y, player.size, player.size, chest.x + 3, chest.y + 3, TILE - 6, TILE - 6);
      if (chestHit) {
        openChest(chest, player);
      }
    });

    // Colisão com moedas
    Game.coins.forEach(coin => {
      if (coin.collected) return;
      const dx = (player.x + player.size / 2) - coin.x;
      const dy = (player.y + player.size / 2) - coin.y;
      if (Math.sqrt(dx * dx + dy * dy) < TILE * 0.5) {
        coin.collected = true;
        Game.score += 10;
        updateHud();
      }
    });

    // Colisão com a chave dourada
    if (!Game.golderKeyCollected && Game.goldenKeyPos) {
      const keyX = Game.goldenKeyPos.col * TILE + TILE / 2;
      const keyY = Game.goldenKeyPos.row * TILE + TILE / 2;
      const dx = (player.x + player.size / 2) - keyX;
      const dy = (player.y + player.size / 2) - keyY;
      if (Math.sqrt(dx * dx + dy * dy) < TILE * 0.6) {
        Game.golderKeyCollected = true;
        Game.score += 50;
        flashStageBanner('Chave dourada encontrada! Corram até a porta final.');
        updateHud();
      }
    }

    // Colisão com a porta final
    if (Game.golderKeyCollected && Game.doorPos) {
      const doorCol = Game.doorPos.col, doorRow = Game.doorPos.row;
      const playerCol = Math.floor((player.x + player.size / 2) / TILE);
      const playerRow = Math.floor((player.y + player.size / 2) / TILE);
      if (playerCol === doorCol && playerRow === doorRow) {
        advanceStage();
      }
    }
  });
}

function openChest(chest, player) {
  chest.opened = true;
  if (chest.hasSpider) {
    chest.spiderEscaped = true;
    flashStageBanner('Uma aranha saiu do baú!');
    player.takeHit();
  } else {
    player.chestKeys++;
    Game.score += 15;
    flashStageBanner('Chave de baú coletada! Use-a para atravessar uma parede secreta.');
  }
  updateHud();
}

function advanceStage() {
  Game.running = false;
  clearInterval(Game.timerId);

  if (Game.stage >= Game.totalStages) {
    triggerVictory();
    return;
  }

  Game.stage++;
  setTimeout(() => startStage(Game.stage), 600);
}

/* ---------------------------------------------------------------
   12. RENDERIZAÇÃO
   --------------------------------------------------------------- */

function render(time) {
  const ctx = Game.ctx;
  const canvas = Game.canvas;
  ctx.clearRect(0, 0, canvas.width, canvas.height);

  drawMaze(ctx);
  Game.chests.forEach(c => c.draw(ctx));
  Game.coins.forEach(c => c.draw(ctx, time));
  drawGoldenKey(ctx, time);
  Game.enemies.forEach(t => t.draw(ctx));
  Game.players.forEach(p => p.draw(ctx));
}

function drawMaze(ctx) {
  for (let row = 0; row < Game.mazeRows; row++) {
    for (let col = 0; col < Game.mazeCols; col++) {
      const cell = Game.maze[row][col];
      const x = col * TILE, y = row * TILE;

      if (cell === CELL.WALL) {
        ctx.fillStyle = '#3a2d22';
        ctx.fillRect(x, y, TILE, TILE);
        ctx.strokeStyle = 'rgba(0,0,0,0.25)';
        ctx.strokeRect(x + 0.5, y + 0.5, TILE - 1, TILE - 1);
      } else if (cell === CELL.CHEST_WALL) {
        // Parede secreta: visualmente parecida com pedra normal, mas com fissuras
        // douradas sutis para dar uma dica de que pode ser aberta com chave de baú
        ctx.fillStyle = '#3a2d22';
        ctx.fillRect(x, y, TILE, TILE);
        ctx.strokeStyle = 'rgba(216, 161, 58, 0.35)';
        ctx.lineWidth = 1;
        ctx.beginPath();
        ctx.moveTo(x + TILE * 0.2, y + TILE * 0.15);
        ctx.lineTo(x + TILE * 0.6, y + TILE * 0.55);
        ctx.lineTo(x + TILE * 0.35, y + TILE * 0.85);
        ctx.stroke();
      } else if (cell === CELL.DOOR) {
        ctx.fillStyle = Game.golderKeyCollected ? '#4cb38d' : '#7a5230';
        ctx.fillRect(x, y, TILE, TILE);
        ctx.fillStyle = '#15100c';
        ctx.fillRect(x + TILE * 0.3, y + TILE * 0.15, TILE * 0.4, TILE * 0.7);
      } else {
        ctx.fillStyle = '#241b14';
        ctx.fillRect(x, y, TILE, TILE);
      }
    }
  }

  // Marca a entrada visualmente
  ctx.fillStyle = 'rgba(124, 212, 179, 0.18)';
  ctx.fillRect(TILE, TILE, TILE, TILE);
}

function drawGoldenKey(ctx, time) {
  if (Game.golderKeyCollected || !Game.goldenKeyPos) return;
  const x = Game.goldenKeyPos.col * TILE + TILE / 2;
  const y = Game.goldenKeyPos.row * TILE + TILE / 2 + Math.sin(time * 3) * 2;

  ctx.save();
  ctx.translate(x, y);
  ctx.fillStyle = '#f3d488';
  ctx.beginPath();
  ctx.arc(-TILE * 0.12, 0, TILE * 0.14, 0, Math.PI * 2);
  ctx.fill();
  ctx.fillRect(-TILE * 0.05, -TILE * 0.05, TILE * 0.32, TILE * 0.1);
  ctx.fillRect(TILE * 0.18, -TILE * 0.02, TILE * 0.06, TILE * 0.1);
  ctx.restore();
}

/* ---------------------------------------------------------------
   13. HUD (vidas, pontuação, tempo, fase)
   --------------------------------------------------------------- */

function buildHudPlayers() {
  const container = document.getElementById('hud-players');
  container.innerHTML = '';
  Game.activeSlots.forEach(slot => {
    const characterKey = SLOT_CHARACTERS[slot];
    const card = document.createElement('div');
    card.className = 'hud-player-card';
    card.id = `hud-player-${slot}`;
    card.innerHTML = `<span class="hud-player-dot" style="color:${CHARACTERS[characterKey].color}">●</span>
                       <span>${CHARACTERS[characterKey].name}</span>`;
    container.appendChild(card);
  });
}

function updateHud() {
  document.getElementById('hud-stage').textContent = `${Game.stage} / ${Game.totalStages}`;
  document.getElementById('hud-score').textContent = Game.score;

  const timeEl = document.getElementById('hud-time');
  timeEl.textContent = formatTime(Game.timeLeft);
  const timeGroup = document.querySelector('.hud-time');
  timeGroup.classList.toggle('hud-warning', Game.timeLeft <= 20);

  // Vidas representadas como corações no primeiro card (vidas são compartilhadas pelo grupo)
  const hearts = '♥'.repeat(Math.max(0, Game.lives)) + '♡'.repeat(Math.max(0, 3 - Game.lives));
  Game.activeSlots.forEach((slot, idx) => {
    const card = document.getElementById(`hud-player-${slot}`);
    if (!card) return;
    let livesSpan = card.querySelector('.hud-player-lives');
    if (!livesSpan) {
      livesSpan = document.createElement('span');
      livesSpan.className = 'hud-player-lives';
      card.appendChild(livesSpan);
    }
    if (idx === 0) {
      livesSpan.textContent = ' ' + hearts;
    }
  });
}

let bannerTimeout = null;
function flashStageBanner(message) {
  const banner = document.getElementById('stage-banner');
  banner.textContent = message;
  banner.classList.add('show');
  clearTimeout(bannerTimeout);
  bannerTimeout = setTimeout(() => banner.classList.remove('show'), 2600);
}

/* ---------------------------------------------------------------
   14. VITÓRIA E DERROTA
   --------------------------------------------------------------- */

function triggerVictory() {
  Game.running = false;
  clearInterval(Game.timerId);
  cancelAnimationFrame(Game.loopId);

  document.getElementById('victory-score').textContent = Game.score;
  document.getElementById('victory-time').textContent = formatTime(Game.timeLeft);
  showScreen('screen-victory');
}

function triggerDefeat(reason) {
  Game.running = false;
  clearInterval(Game.timerId);
  cancelAnimationFrame(Game.loopId);

  document.getElementById('defeat-reason').textContent = reason;
  document.getElementById('defeat-stage').textContent = `${Game.stage} / ${Game.totalStages}`;
  document.getElementById('defeat-score').textContent = Game.score;
  showScreen('screen-defeat');
}

/* ---------------------------------------------------------------
   15. PAUSA E BOTÕES DE NAVEGAÇÃO
   --------------------------------------------------------------- */

function setupGameControls() {
  document.getElementById('btn-pause').addEventListener('click', togglePause);

  document.getElementById('btn-resume').addEventListener('click', togglePause);

  document.getElementById('btn-quit').addEventListener('click', () => {
    Game.running = false;
    clearInterval(Game.timerId);
    cancelAnimationFrame(Game.loopId);
    document.getElementById('pause-overlay').classList.add('hidden');
    showScreen('screen-start');
  });

  document.getElementById('btn-restart-victory').addEventListener('click', startNewGame);
  document.getElementById('btn-menu-victory').addEventListener('click', () => showScreen('screen-start'));

  document.getElementById('btn-restart-defeat').addEventListener('click', startNewGame);
  document.getElementById('btn-menu-defeat').addEventListener('click', () => showScreen('screen-start'));
}

function togglePause() {
  if (!Game.running && Game.stage === 0) return;
  Game.paused = !Game.paused;
  document.getElementById('pause-overlay').classList.toggle('hidden', !Game.paused);
  if (!Game.paused) {
    Game.lastFrameTime = performance.now();
  }
}

/* ---------------------------------------------------------------
   16. INICIALIZAÇÃO
   --------------------------------------------------------------- */

document.addEventListener('DOMContentLoaded', () => {
  setupStartScreen();
  setupGameControls();
  setupTouchControls();
});
