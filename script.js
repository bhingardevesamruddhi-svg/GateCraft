/* ==========================================================================
   GateCraft (Lite) — Interactive Digital Logic Circuit Simulator
   Pure Vanilla JavaScript (ES6+) | Native SVG & DOM | Zero Dependencies
   ========================================================================== */

(() => {
  'use strict';

  /* ------------------------------------------------------------------------
     Constants & Component Specifications
     ------------------------------------------------------------------------ */
  const SVG_NS = 'http://www.w3.org/2000/svg';
  const STORAGE_KEY = 'gatecraft_workspace_v1';
  const WORKSPACE_WIDTH = 2400;
  const WORKSPACE_HEIGHT = 1600;
  const GRID_SIZE = 20;
  const MAX_UNDO_HISTORY = 50;
  const MAX_TIMING_SAMPLES = 48;
  const MIN_ZOOM = 0.4;
  const MAX_ZOOM = 2.0;

  const COMPONENT_SPECS = {
    INPUT: {
      type: 'INPUT',
      title: 'Toggle',
      sub: '0 / 1 Switch',
      category: 'inputs',
      width: 80,
      height: 40,
      inputs: [],
      outputs: [{ x: 80, y: 20, label: 'OUT' }],
      defaultLabel: 'IN'
    },
    CLOCK: {
      type: 'CLOCK',
      title: 'Clock',
      sub: 'Pulse Gen',
      category: 'inputs',
      width: 80,
      height: 40,
      inputs: [],
      outputs: [{ x: 80, y: 20, label: 'CLK' }],
      defaultLabel: 'CLK'
    },
    AND: {
      type: 'AND',
      title: 'AND',
      sub: 'A · B',
      category: 'gates',
      width: 100,
      height: 80,
      inputs: [
        { x: 0, y: 20, label: 'A' },
        { x: 0, y: 60, label: 'B' }
      ],
      outputs: [{ x: 100, y: 40, label: 'Q' }],
      defaultLabel: 'AND'
    },
    OR: {
      type: 'OR',
      title: 'OR',
      sub: 'A + B',
      category: 'gates',
      width: 100,
      height: 80,
      inputs: [
        { x: 0, y: 20, label: 'A' },
        { x: 0, y: 60, label: 'B' }
      ],
      outputs: [{ x: 100, y: 40, label: 'Q' }],
      defaultLabel: 'OR'
    },
    NOT: {
      type: 'NOT',
      title: 'NOT',
      sub: '¬A',
      category: 'gates',
      width: 100,
      height: 40,
      inputs: [{ x: 0, y: 20, label: 'A' }],
      outputs: [{ x: 100, y: 20, label: 'Q' }],
      defaultLabel: 'NOT'
    },
    XOR: {
      type: 'XOR',
      title: 'XOR',
      sub: 'A ⊕ B',
      category: 'gates',
      width: 100,
      height: 80,
      inputs: [
        { x: 0, y: 20, label: 'A' },
        { x: 0, y: 60, label: 'B' }
      ],
      outputs: [{ x: 100, y: 40, label: 'Q' }],
      defaultLabel: 'XOR'
    },
    NAND: {
      type: 'NAND',
      title: 'NAND',
      sub: '¬(A · B)',
      category: 'gates',
      width: 100,
      height: 80,
      inputs: [
        { x: 0, y: 20, label: 'A' },
        { x: 0, y: 60, label: 'B' }
      ],
      outputs: [{ x: 100, y: 40, label: 'Q' }],
      defaultLabel: 'NAND'
    },
    NOR: {
      type: 'NOR',
      title: 'NOR',
      sub: '¬(A + B)',
      category: 'gates',
      width: 100,
      height: 80,
      inputs: [
        { x: 0, y: 20, label: 'A' },
        { x: 0, y: 60, label: 'B' }
      ],
      outputs: [{ x: 100, y: 40, label: 'Q' }],
      defaultLabel: 'NOR'
    },
    XNOR: {
      type: 'XNOR',
      title: 'XNOR',
      sub: '¬(A ⊕ B)',
      category: 'gates',
      width: 100,
      height: 80,
      inputs: [
        { x: 0, y: 20, label: 'A' },
        { x: 0, y: 60, label: 'B' }
      ],
      outputs: [{ x: 100, y: 40, label: 'Q' }],
      defaultLabel: 'XNOR'
    },
    LED: {
      type: 'LED',
      title: 'LED',
      sub: 'Output Lamp',
      category: 'outputs',
      width: 80,
      height: 40,
      inputs: [{ x: 0, y: 20, label: 'IN' }],
      outputs: [],
      defaultLabel: 'LED'
    }
  };

  const VALID_TYPES = new Set(Object.keys(COMPONENT_SPECS));

  /* ------------------------------------------------------------------------
     Application State
     ------------------------------------------------------------------------ */
  let components = [];
  let wires = [];
  let signalBuffer = {}; // Double-buffered committed outputs: { [compId]: 0 | 1 }

  let tickCount = 0;
  let tickRate = 4; // 1..30 ticks/sec
  let isRunning = false;
  let simTimer = null;

  let activePreset = null; // 'half-adder' | 'full-adder' | 'sr-latch' | 'ring-oscillator' | null
  let selectedCompId = null;
  let selectedWireId = null;

  // Placement & wiring modes
  let placingType = null;
  let wiringFrom = null; // { compId, pinIndex }
  let previewCursor = { x: 0, y: 0 };

  // Viewport transform
  let view = { x: 0, y: 0, zoom: 1 };

  // Interaction drag state
  let dragState = null; // { mode: 'comp' | 'pan', ... }
  let isSpaceHeld = false;

  // Undo / Redo stacks (bounded, structural edits only — never ticks)
  let undoStack = [];
  let redoStack = [];

  // Timing diagram capture
  let timingHistory = []; // Array<{ tick: number, signals: Record<string, 0 | 1> }>

  // Collision-free monotonic ID counters
  let nextCompSeq = 1;
  let nextWireSeq = 1;

  // SR Latch invalid state tracking
  let invalidSrGateIds = new Set();
  let invalidSrMessage = '';

  /* ------------------------------------------------------------------------
     DOM References
     ------------------------------------------------------------------------ */
  const el = {
    svg: document.getElementById('workspace-svg'),
    viewport: document.getElementById('viewport'),
    wiresLayer: document.getElementById('wires-layer'),
    previewLayer: document.getElementById('preview-wire-layer'),
    componentsLayer: document.getElementById('components-layer'),

    paletteInputs: document.getElementById('palette-inputs'),
    paletteGates: document.getElementById('palette-gates'),
    paletteOutputs: document.getElementById('palette-outputs'),

    projectLabel: document.getElementById('project-preset-label'),
    btnPlay: document.getElementById('btn-play'),
    btnPause: document.getElementById('btn-pause'),
    btnStep: document.getElementById('btn-step'),
    btnReset: document.getElementById('btn-reset'),
    speedSlider: document.getElementById('speed-slider'),
    speedValue: document.getElementById('speed-value'),
    tickCounter: document.getElementById('tick-counter'),

    btnUndo: document.getElementById('btn-undo'),
    btnRedo: document.getElementById('btn-redo'),
    btnImport: document.getElementById('btn-import'),
    importFileInput: document.getElementById('import-file-input'),
    btnExport: document.getElementById('btn-export'),
    btnClear: document.getElementById('btn-clear'),

    btnZoomIn: document.getElementById('btn-zoom-in'),
    btnZoomOut: document.getElementById('btn-zoom-out'),
    btnZoomReset: document.getElementById('btn-zoom-reset'),
    zoomReadout: document.getElementById('zoom-readout'),
    coordReadout: document.getElementById('coord-readout'),

    modeBanner: document.getElementById('mode-banner'),
    modeBannerText: document.getElementById('mode-banner-text'),
    modeBannerCancel: document.getElementById('mode-banner-cancel'),
    srWarningBanner: document.getElementById('sr-warning-banner'),
    srWarningText: document.getElementById('sr-warning-text'),

    leftSidebar: document.getElementById('left-sidebar'),
    rightSidebar: document.getElementById('right-sidebar'),
    btnToggleLeft: document.getElementById('btn-toggle-left'),
    btnToggleRight: document.getElementById('btn-toggle-right'),

    simBadge: document.getElementById('sim-badge'),
    inspectorContent: document.getElementById('inspector-content'),
    referencePanel: document.getElementById('reference-panel'),

    statComponents: document.getElementById('stat-components'),
    statWires: document.getElementById('stat-wires'),
    statHigh: document.getElementById('stat-high'),
    statLoops: document.getElementById('stat-loops'),
    statTicks: document.getElementById('stat-ticks'),
    statHistory: document.getElementById('stat-history'),

    timingPanel: document.getElementById('timing-panel'),
    btnToggleTiming: document.getElementById('btn-toggle-timing'),
    bottomSimStatus: document.getElementById('bottom-sim-status'),
    timingWindowLabel: document.getElementById('timing-window-label'),
    timingEmpty: document.getElementById('timing-empty'),
    timingScroll: document.getElementById('timing-scroll'),
    timingLabels: document.getElementById('timing-labels'),
    timingWaves: document.getElementById('timing-waves'),
    timingSvg: document.getElementById('timing-svg'),

    clearModal: document.getElementById('clear-modal'),
    btnClearCancel: document.getElementById('btn-clear-cancel'),
    btnClearConfirm: document.getElementById('btn-clear-confirm'),

    toastContainer: document.getElementById('toast-container')
  };

  /* ------------------------------------------------------------------------
     Utility Helpers
     ------------------------------------------------------------------------ */
  function svgEl(tag, attrs = {}) {
    const node = document.createElementNS(SVG_NS, tag);
    for (const [key, val] of Object.entries(attrs)) {
      node.setAttribute(key, String(val));
    }
    return node;
  }

  function snap(value) {
    return Math.round(value / GRID_SIZE) * GRID_SIZE;
  }

  function clampPosition(type, x, y) {
    const spec = COMPONENT_SPECS[type];
    const maxX = WORKSPACE_WIDTH - spec.width;
    const maxY = WORKSPACE_HEIGHT - spec.height;
    return {
      x: Math.max(0, Math.min(maxX, snap(x))),
      y: Math.max(0, Math.min(maxY, snap(y)))
    };
  }

  function getComponent(id) {
    return components.find((c) => c.id === id) || null;
  }

  function getPinPosition(comp, side, pinIndex) {
    const spec = COMPONENT_SPECS[comp.type];
    const list = side === 'input' ? spec.inputs : spec.outputs;
    const pin = list[pinIndex];
    if (!pin) return null;
    return { x: comp.x + pin.x, y: comp.y + pin.y };
  }

  function escapeHtml(str) {
    return String(str)
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;')
      .replace(/'/g, '&#39;');
  }

  function cloneState() {
    return {
      components: components.map((c) => ({ ...c })),
      wires: wires.map((w) => ({
        id: w.id,
        from: { compId: w.from.compId, pinIndex: w.from.pinIndex },
        to: { compId: w.to.compId, pinIndex: w.to.pinIndex },
        value: w.value ? 1 : 0
      })),
      signalBuffer: { ...signalBuffer },
      activePreset
    };
  }

  function showToast(message, kind = 'info') {
    const toast = document.createElement('div');
    toast.className = `toast toast-${kind}`;
    toast.textContent = message;
    while (el.toastContainer.childElementCount >= 2) el.toastContainer.firstElementChild.remove();
    el.toastContainer.appendChild(toast);
    setTimeout(() => {
      toast.style.opacity = '0';
      toast.style.transform = 'translateY(-4px)';
      toast.style.transition = 'opacity 180ms ease, transform 180ms ease';
      setTimeout(() => toast.remove(), 200);
    }, 2800);
  }

  /* ------------------------------------------------------------------------
     Collision-Free ID Generation
     ------------------------------------------------------------------------ */
  function collectAllIds() {
    const ids = new Set();
    for (const c of components) ids.add(c.id);
    for (const w of wires) ids.add(w.id);
    return ids;
  }

  function syncIdCounters() {
    let maxComp = 0;
    let maxWire = 0;
    const compPattern = /(\d+)$/;
    for (const c of components) {
      const m = compPattern.exec(c.id);
      if (m && Number(m[1]) < 1e12) maxComp = Math.max(maxComp, parseInt(m[1], 10));
    }
    for (const w of wires) {
      const m = compPattern.exec(w.id);
      if (m && Number(m[1]) < 1e12) maxWire = Math.max(maxWire, parseInt(m[1], 10));
    }
    nextCompSeq = Math.max(nextCompSeq, maxComp + 1);
    nextWireSeq = Math.max(nextWireSeq, maxWire + 1);
  }

  function generateNextId(prefix) {
    const existing = collectAllIds();
    if (prefix === 'wire') {
      while (existing.has(`wire_${nextWireSeq}`)) {
        nextWireSeq += 1;
      }
      const id = `wire_${nextWireSeq}`;
      nextWireSeq += 1;
      return id;
    }
    while (existing.has(`comp_${nextCompSeq}`)) {
      nextCompSeq += 1;
    }
    const id = `comp_${nextCompSeq}`;
    nextCompSeq += 1;
    return id;
  }

  /* ------------------------------------------------------------------------
     Undo / Redo History (Structural Edits Only — No Tick Entries)
     ------------------------------------------------------------------------ */
  function pushUndoSnapshot() {
    undoStack.push(cloneState());
    if (undoStack.length > MAX_UNDO_HISTORY) {
      undoStack.shift();
    }
    redoStack = [];
    updateHistoryButtons();
  }

  function applySnapshot(snapshot) {
    components = snapshot.components.map((c) => ({ ...c }));
    wires = snapshot.wires.map((w) => ({
      id: w.id,
      from: { compId: w.from.compId, pinIndex: w.from.pinIndex },
      to: { compId: w.to.compId, pinIndex: w.to.pinIndex },
      value: w.value ? 1 : 0
    }));
    signalBuffer = {};
    for (const c of components) {
      signalBuffer[c.id] = snapshot.signalBuffer[c.id] ? 1 : 0;
      c.state = signalBuffer[c.id];
    }
    activePreset = snapshot.activePreset || null;
    if (selectedCompId && !getComponent(selectedCompId)) selectedCompId = null;
    if (selectedWireId && !wires.some((w) => w.id === selectedWireId)) selectedWireId = null;
    wiringFrom = null;
    syncIdCounters();
    updateWireStates();
    detectInvalidSrStates();
    recordTimingSample(true);
    renderCircuit();
    updateProjectLabel();
    updateHistoryButtons();
    saveToLocalStorage();
  }

  function undo() {
    if (undoStack.length === 0) return;
    redoStack.push(cloneState());
    const previous = undoStack.pop();
    applySnapshot(previous);
    showToast('Undid last edit');
  }

  function redo() {
    if (redoStack.length === 0) return;
    undoStack.push(cloneState());
    const next = redoStack.pop();
    applySnapshot(next);
    showToast('Redid edit');
  }

  function updateHistoryButtons() {
    el.btnUndo.disabled = undoStack.length === 0;
    el.btnRedo.disabled = redoStack.length === 0;
    el.statHistory.textContent = `${undoStack.length} / ${redoStack.length}`;
  }

  /* ------------------------------------------------------------------------
     Custom IEEE / ANSI SVG Gate Symbol Builders
     ------------------------------------------------------------------------ */
  function buildGateIconSvg(type, forPalette = false) {
    const svg = svgEl('svg', {
      viewBox: forPalette ? '0 0 80 44' : '0 0 100 80',
      width: forPalette ? 54 : 100,
      height: forPalette ? 28 : 80,
      'aria-hidden': 'true'
    });

    const stroke = forPalette ? '#7e97bd' : undefined;
    const fill = forPalette ? '#101c2d' : undefined;

    const add = (tag, attrs) => {
      if (forPalette && tag !== 'line' && tag !== 'text' && !attrs.class?.includes('nobg')) {
        if (!attrs.fill) attrs.fill = fill;
        if (!attrs.stroke) attrs.stroke = stroke;
      }
      svg.appendChild(svgEl(tag, attrs));
    };

    const gShift = forPalette ? svgEl('g', { transform: 'translate(8, 2) scale(0.64)' }) : svg;
    if (forPalette) svg.appendChild(gShift);

    const put = (tag, attrs) => {
      if (forPalette) {
        if (attrs.class === 'gate-stub') {
          attrs.stroke = '#52627a';
          attrs['stroke-width'] = 2.6;
        } else if (attrs.class === 'gate-symbol') {
          attrs.fill = '#101c2d';
          attrs.stroke = '#7e97bd';
          attrs['stroke-width'] = 2.6;
        }
      }
      gShift.appendChild(svgEl(tag, attrs));
    };

    switch (type) {
      case 'AND':
        put('path', { d: 'M0 20 H20 M0 60 H20 M80 40 H100', class: 'gate-stub' });
        put('path', { d: 'M20 12 H48 A28 28 0 0 1 48 68 H20 Z', class: 'gate-symbol' });
        break;
      case 'NAND':
        put('path', { d: 'M0 20 H20 M0 60 H20 M86 40 H100', class: 'gate-stub' });
        put('path', { d: 'M20 12 H45 A28 28 0 0 1 45 68 H20 Z', class: 'gate-symbol' });
        put('circle', { cx: 79, cy: 40, r: 6, class: 'gate-symbol' });
        break;
      case 'OR':
        put('path', { d: 'M0 20 H25 M0 60 H25 M80 40 H100', class: 'gate-stub' });
        put('path', { d: 'M18 12 Q32 40 18 68 H42 Q68 68 80 40 Q68 12 42 12 Z', class: 'gate-symbol' });
        break;
      case 'NOR':
        put('path', { d: 'M0 20 H25 M0 60 H25 M87 40 H100', class: 'gate-stub' });
        put('path', { d: 'M18 12 Q32 40 18 68 H38 Q63 68 75 40 Q63 12 38 12 Z', class: 'gate-symbol' });
        put('circle', { cx: 81, cy: 40, r: 6, class: 'gate-symbol' });
        break;
      case 'XOR':
        put('path', { d: 'M0 20 H24 M0 60 H24 M82 40 H100', class: 'gate-stub' });
        put('path', { d: 'M13 13 Q26 40 13 67', fill: 'none', class: 'gate-symbol' });
        put('path', { d: 'M21 12 Q35 40 21 68 H44 Q70 68 82 40 Q70 12 44 12 Z', class: 'gate-symbol' });
        break;
      case 'XNOR':
        put('path', { d: 'M0 20 H23 M0 60 H23 M87 40 H100', class: 'gate-stub' });
        put('path', { d: 'M12 13 Q25 40 12 67', fill: 'none', class: 'gate-symbol' });
        put('path', { d: 'M20 12 Q34 40 20 68 H39 Q64 68 76 40 Q64 12 39 12 Z', class: 'gate-symbol' });
        put('circle', { cx: 82, cy: 40, r: 5.5, class: 'gate-symbol' });
        break;
      case 'NOT':
        if (forPalette) {
          gShift.setAttribute('transform', 'translate(8, 9) scale(0.64)');
        } else {
          svg.setAttribute('viewBox', '0 0 100 40');
          svg.setAttribute('height', '40');
        }
        put('path', { d: 'M0 20 H22 M76 20 H100', class: 'gate-stub' });
        put('path', { d: 'M22 4 L64 20 L22 36 Z', class: 'gate-symbol' });
        put('circle', { cx: 70, cy: 20, r: 5.5, class: 'gate-symbol' });
        break;
      case 'INPUT':
        if (forPalette) {
          add('rect', { x: 8, y: 11, width: 52, height: 22, rx: 11, fill: '#162336', stroke: '#5c759a', 'stroke-width': 2 });
          add('circle', { cx: 20, cy: 22, r: 7, fill: '#7d93b3' });
          add('line', { x1: 60, y1: 22, x2: 76, y2: 22, stroke: '#52627a', 'stroke-width': 2.2 });
        }
        break;
      case 'CLOCK':
        if (forPalette) {
          add('rect', { x: 8, y: 8, width: 52, height: 28, rx: 5, fill: '#101c2d', stroke: '#5c759a', 'stroke-width': 2 });
          add('path', { d: 'M16 28 V16 H26 V28 H36 V16 H46 V28 H52', fill: 'none', stroke: '#00e5ff', 'stroke-width': 2 });
          add('line', { x1: 60, y1: 22, x2: 76, y2: 22, stroke: '#52627a', 'stroke-width': 2.2 });
        }
        break;
      case 'LED':
        if (forPalette) {
          add('line', { x1: 4, y1: 22, x2: 24, y2: 22, stroke: '#52627a', 'stroke-width': 2.2 });
          add('circle', { cx: 40, cy: 22, r: 14, fill: '#101c2d', stroke: '#5c759a', 'stroke-width': 2 });
          add('circle', { cx: 40, cy: 22, r: 8, fill: '#00e5ff', opacity: '0.85' });
        }
        break;
    }

    return svg;
  }

  function populatePalette() {
    const groups = {
      inputs: el.paletteInputs,
      gates: el.paletteGates,
      outputs: el.paletteOutputs
    };

    Object.values(COMPONENT_SPECS).forEach((spec) => {
      const container = groups[spec.category];
      const item = document.createElement('button');
      item.type = 'button';
      item.className = 'palette-item';
      item.draggable = true;
      item.dataset.type = spec.type;
      item.title = `Click or drag to place ${spec.title} (${spec.sub})`;
      item.setAttribute('aria-label', `Place ${spec.title}`);

      const iconWrap = document.createElement('div');
      iconWrap.className = 'palette-icon';
      iconWrap.appendChild(buildGateIconSvg(spec.type, true));

      const label = document.createElement('span');
      label.className = 'palette-label';
      label.textContent = spec.title;

      const sub = document.createElement('span');
      sub.className = 'palette-sub';
      sub.textContent = spec.sub;

      item.appendChild(iconWrap);
      item.appendChild(label);
      item.appendChild(sub);

      item.addEventListener('click', () => {
        if (placingType === spec.type) {
          cancelActiveModes();
        } else {
          wiringFrom = null;
          placingType = spec.type;
          updateModeUI();
        }
      });

      item.addEventListener('dragstart', (ev) => {
        cancelActiveModes();
        ev.dataTransfer.setData('text/plain', spec.type);
        ev.dataTransfer.effectAllowed = 'copy';
      });

      container.appendChild(item);
    });
  }

  /* ------------------------------------------------------------------------
     Double-Buffered Simulation Engine
     Strictly NO recursive getOutput() evaluation!
     ------------------------------------------------------------------------ */
  function buildIncomingWireMap() {
    const map = new Map();
    for (const wire of wires) {
      map.set(`${wire.to.compId}:${wire.to.pinIndex}`, wire);
    }
    return map;
  }

  /**
   * Pure single-gate evaluator. Reads strictly from provided inputValues
   * (captured from prevStates) and returns 0 or 1.
   */
  function evaluateGate(component, inputValues, prevOwnValue = 0, nextTick = 0) {
    const a = inputValues[0] ? 1 : 0;
    const b = inputValues[1] ? 1 : 0;

    switch (component.type) {
      case 'INPUT':
        return component.state ? 1 : 0;
      case 'CLOCK': {
        const halfPeriod = Math.max(1, parseInt(component.period, 10) || 2);
        return nextTick % halfPeriod === 0 ? (prevOwnValue ? 0 : 1) : (prevOwnValue ? 1 : 0);
      }
      case 'AND':
        return a & b;
      case 'OR':
        return a | b;
      case 'NOT':
        return a ? 0 : 1;
      case 'XOR':
        return a ^ b;
      case 'NAND':
        return (a & b) ? 0 : 1;
      case 'NOR':
        return (a | b) ? 0 : 1;
      case 'XNOR':
        return (a ^ b) ? 0 : 1;
      case 'LED':
        return a;
      default:
        return 0;
    }
  }

  /**
   * Advances simulation by exactly ONE deterministic double-buffered tick.
   */
  function stepSimulation() {
    // 1. Snapshot previous signal states (read-only during evaluation)
    const prevStates = {};
    for (const comp of components) {
      prevStates[comp.id] = comp.type === 'INPUT'
        ? (comp.state ? 1 : 0)
        : (signalBuffer[comp.id] ? 1 : 0);
    }

    const incomingMap = buildIncomingWireMap();
    const nextTick = tickCount + 1;

    // 2 & 3. Read inputs strictly from prevStates, compute into separate nextBuffer
    const nextBuffer = {};
    for (const comp of components) {
      const spec = COMPONENT_SPECS[comp.type];
      const inputValues = spec.inputs.map((_, pinIdx) => {
        const wire = incomingMap.get(`${comp.id}:${pinIdx}`);
        if (!wire) return 0;
        return prevStates[wire.from.compId] ? 1 : 0;
      });
      nextBuffer[comp.id] = evaluateGate(comp, inputValues, prevStates[comp.id], nextTick);
    }

    // 4. Commit ALL calculated outputs simultaneously
    signalBuffer = nextBuffer;
    for (const comp of components) {
      if (comp.type !== 'INPUT') {
        comp.state = nextBuffer[comp.id];
      }
    }

    // 6. Increment tick counter
    tickCount = nextTick;

    // 5. Update wires, SR latch checks, timing diagram, and DOM
    updateWireStates();
    detectInvalidSrStates();
    recordTimingSample(false);
    if (!isRunning || tickCount % 30 === 0) saveToLocalStorage();
    renderCircuit();
  }

  function startSimulation() {
    if (isRunning || simTimer !== null) return;
    isRunning = true;
    const intervalMs = Math.max(16, Math.round(1000 / tickRate));
    simTimer = window.setInterval(stepSimulation, intervalMs);
    updateSimStatusUI();
  }

  function pauseSimulation() {
    if (simTimer !== null) {
      window.clearInterval(simTimer);
      simTimer = null;
    }
    isRunning = false;
    saveToLocalStorage();
    updateSimStatusUI();
  }

  function restartTimerIfRunning() {
    if (!isRunning) return;
    if (simTimer !== null) {
      window.clearInterval(simTimer);
      simTimer = null;
    }
    const intervalMs = Math.max(16, Math.round(1000 / tickRate));
    simTimer = window.setInterval(stepSimulation, intervalMs);
  }

  function resetSimulation() {
    pauseSimulation();
    tickCount = 0;

    // Reset gates/LEDs/clocks to their initialState (preserves valid SR latch & ring oscillator)
    const nextBuffer = {};
    for (const comp of components) {
      if (comp.type === 'INPUT') {
        nextBuffer[comp.id] = comp.state ? 1 : 0;
      } else {
        const initVal = comp.initialState ? 1 : 0;
        comp.state = initVal;
        nextBuffer[comp.id] = initVal;
      }
    }
    signalBuffer = nextBuffer;

    timingHistory = [];
    updateWireStates();
    detectInvalidSrStates();
    recordTimingSample(true);
    renderCircuit();
    saveToLocalStorage();
    showToast('Simulation reset to tick 0');
  }

  function updateWireStates() {
    for (const wire of wires) {
      wire.value = signalBuffer[wire.from.compId] ? 1 : 0;
    }
  }

  function setTickRate(rate) {
    const parsed = Number(rate);
    const clamped = Number.isFinite(parsed) ? Math.max(1, Math.min(30, Math.round(parsed))) : 4;
    tickRate = clamped;
    el.speedSlider.value = String(clamped);
    el.speedValue.textContent = `${clamped}/s`;
    restartTimerIfRunning();
  }

  /* ------------------------------------------------------------------------
     Feedback Loop & SR Latch Invalid State Detection
     ------------------------------------------------------------------------ */
  function countFeedbackLoops() {
    // Iterative DFS edge classification (counts back-edges safely, never recursive)
    const adj = new Map();
    for (const c of components) adj.set(c.id, []);
    for (const w of wires) {
      if (adj.has(w.from.compId)) adj.get(w.from.compId).push(w.to.compId);
    }

    const color = new Map(); // 0=unvisited, 1=visiting, 2=done
    let backEdges = 0;

    for (const comp of components) {
      if (color.get(comp.id)) continue;
      const stack = [{ id: comp.id, idx: 0 }];
      color.set(comp.id, 1);

      while (stack.length > 0) {
        const top = stack[stack.length - 1];
        const neighbors = adj.get(top.id) || [];
        if (top.idx < neighbors.length) {
          const next = neighbors[top.idx];
          top.idx += 1;
          const cState = color.get(next) || 0;
          if (cState === 1) {
            backEdges += 1;
          } else if (cState === 0) {
            color.set(next, 1);
            stack.push({ id: next, idx: 0 });
          }
        } else {
          color.set(top.id, 2);
          stack.pop();
        }
      }
    }

    return backEdges;
  }

  function detectInvalidSrStates() {
    invalidSrGateIds = new Set();
    invalidSrMessage = '';

    const incomingMap = buildIncomingWireMap();
    const norGates = components.filter((c) => c.type === 'NOR');

    // Find cross-coupled NOR pairs: A feeds B AND B feeds A
    const checkedPairs = new Set();
    for (const gA of norGates) {
      const inputsA = [incomingMap.get(`${gA.id}:0`), incomingMap.get(`${gA.id}:1`)];
      for (const wIntoA of inputsA) {
        if (!wIntoA) continue;
        const gB = getComponent(wIntoA.from.compId);
        if (!gB || gB.type !== 'NOR' || gB.id === gA.id) continue;

        const pairKey = [gA.id, gB.id].sort().join('|');
        if (checkedPairs.has(pairKey)) continue;

        const inputsB = [incomingMap.get(`${gB.id}:0`), incomingMap.get(`${gB.id}:1`)];
        const bReceivesA = inputsB.some((w) => w && w.from.compId === gA.id);
        if (!bReceivesA) continue;
        checkedPairs.add(pairKey);

        // Identify external Set / Reset wires driving this NOR pair
        const extA = inputsA.find((w) => w && w.from.compId !== gB.id);
        const extB = inputsB.find((w) => w && w.from.compId !== gA.id);
        const valA = extA ? (signalBuffer[extA.from.compId] ? 1 : 0) : 0;
        const valB = extB ? (signalBuffer[extB.from.compId] ? 1 : 0) : 0;

        if (valA === 1 && valB === 1) {
          invalidSrGateIds.add(gA.id);
          invalidSrGateIds.add(gB.id);
          invalidSrMessage = 'Invalid SR Latch Condition (S = 1, R = 1): Both NOR gates are forced LOW (Q = 0, Q̄ = 0), violating complementary state. Dropping both to 0 simultaneously causes metastable oscillation.';
        } else if (valA === 0 && valB === 0 && (signalBuffer[gA.id] === signalBuffer[gB.id])) {
          invalidSrGateIds.add(gA.id);
          invalidSrGateIds.add(gB.id);
          invalidSrMessage = 'SR Latch Metastability Detected (S = 0, R = 0 with Q = Q̄): Cross-coupled NOR outputs are identical instead of complementary and will oscillate synchronously. Assert S = 1 or R = 1 to stabilize.';
        }
      }
    }

    if (invalidSrMessage) {
      el.srWarningText.textContent = invalidSrMessage;
      el.srWarningBanner.classList.remove('hidden');
    } else {
      el.srWarningBanner.classList.add('hidden');
    }
  }

  /* ------------------------------------------------------------------------
     Orthogonal SVG Wire Router
     ------------------------------------------------------------------------ */
  function buildOrthogonalPath(fromX, fromY, toX, toY, meta = {}) {
    const stub = 20;

    // Straight horizontal wire
    if (toY === fromY && toX >= fromX + stub) {
      return `M ${fromX} ${fromY} H ${toX}`;
    }

    // Standard forward Z-route
    if (toX >= fromX + stub) {
      let midX = snap((fromX + toX) / 2);
      if (meta.laneOffset) {
        midX = Math.max(fromX + stub, Math.min(toX - stub, midX + meta.laneOffset));
      }
      if (midX <= fromX) midX = fromX + stub;
      if (midX >= toX) midX = toX - stub;
      return `M ${fromX} ${fromY} H ${midX} V ${toY} H ${toX}`;
    }

    // Feedback / backward routing (toX < fromX + stub)
    const exitX = Math.min(WORKSPACE_WIDTH - 20, fromX + stub);
    const enterX = Math.max(20, toX - stub);

    // If vertical separation is sufficient (like cross-coupled SR Latch), route cleanly through corridor
    if (Math.abs(toY - fromY) >= 80 && !meta.forceBelow) {
      const corridorY = snap((fromY + toY) / 2) + (meta.feedbackOffset || 0);
      return `M ${fromX} ${fromY} H ${exitX} V ${corridorY} H ${enterX} V ${toY} H ${toX}`;
    }

    // Same-row feedback loop (e.g., Ring Oscillator): loop cleanly below gates
    const clearanceY = Math.min(
      WORKSPACE_HEIGHT - 20,
      Math.max(fromY, toY) + 80 + (meta.feedbackOffset || 0)
    );
    return `M ${fromX} ${fromY} H ${exitX} V ${clearanceY} H ${enterX} V ${toY} H ${toX}`;
  }

  /* ------------------------------------------------------------------------
     Circuit Editing Operations (CRUD + Validation)
     ------------------------------------------------------------------------ */
  function createComponent(type, x, y, options = {}) {
    if (!VALID_TYPES.has(type)) return null;
    const spec = COMPONENT_SPECS[type];
    const pos = clampPosition(type, x - spec.width / 2, y - spec.height / 2);
    const id = options.id || generateNextId('comp');

    if (!options.silent) {
      pushUndoSnapshot();
    }

    const comp = {
      id,
      type,
      label: options.label || `${spec.defaultLabel}${type === 'INPUT' || type === 'LED' ? '' : ''}`,
      x: options.exactPos ? clampPosition(type, x, y).x : pos.x,
      y: options.exactPos ? clampPosition(type, x, y).y : pos.y,
      state: options.state ? 1 : 0,
      initialState: options.initialState ? 1 : 0,
      period: type === 'CLOCK' ? Math.max(1, parseInt(options.period, 10) || 2) : 2
    };

    // Give fresh manually placed components concise indexed labels
    if (!options.label) {
      const sameCount = components.filter((c) => c.type === type).length + 1;
      if (type === 'INPUT') comp.label = `IN${sameCount}`;
      else if (type === 'LED') comp.label = `LED${sameCount}`;
      else if (type === 'CLOCK') comp.label = `CLK${sameCount}`;
      else comp.label = `${spec.defaultLabel}${sameCount}`;
    }

    components.push(comp);
    signalBuffer[comp.id] = comp.state ? 1 : 0;

    if (!options.silent) {
      selectedCompId = comp.id;
      selectedWireId = null;
      syncIdCounters();
      detectInvalidSrStates();
      renderCircuit();
      saveToLocalStorage();
    }

    return comp;
  }

  function deleteComponent(compId) {
    const comp = getComponent(compId);
    if (!comp) return false;

    pushUndoSnapshot();

    // Remove EVERY wire connected to this component (incoming & outgoing)
    const beforeWires = wires.length;
    wires = wires.filter((w) => w.from.compId !== compId && w.to.compId !== compId);
    const removedWires = beforeWires - wires.length;

    // Remove component and its buffered signal entry
    components = components.filter((c) => c.id !== compId);
    delete signalBuffer[compId];

    if (selectedCompId === compId) selectedCompId = null;
    if (wiringFrom && wiringFrom.compId === compId) wiringFrom = null;
    if (selectedWireId && !wires.some((w) => w.id === selectedWireId)) selectedWireId = null;

    updateWireStates();
    detectInvalidSrStates();
    recordTimingSample(true);
    renderCircuit();
    saveToLocalStorage();

    showToast(
      removedWires > 0
        ? `Deleted ${comp.label} and ${removedWires} attached wire${removedWires === 1 ? '' : 's'}`
        : `Deleted ${comp.label}`
    );
    return true;
  }

  function createWire(fromCompId, fromPinIndex, toCompId, toPinIndex, options = {}) {
    const fromComp = getComponent(fromCompId);
    const toComp = getComponent(toCompId);
    if (!fromComp || !toComp) {
      if (!options.silent) showToast('Invalid pin connection: missing component.', 'error');
      return null;
    }

    const fromSpec = COMPONENT_SPECS[fromComp.type];
    const toSpec = COMPONENT_SPECS[toComp.type];
    if (fromPinIndex < 0 || fromPinIndex >= fromSpec.outputs.length) {
      if (!options.silent) showToast('Wires must start from an output pin.', 'error');
      return null;
    }
    if (toPinIndex < 0 || toPinIndex >= toSpec.inputs.length) {
      if (!options.silent) showToast('Wires must end at an input pin.', 'error');
      return null;
    }

    // Enforce single incoming wire per input pin
    const occupied = wires.find((w) => w.to.compId === toCompId && w.to.pinIndex === toPinIndex);
    if (occupied) {
      if (!options.silent) showToast('That input pin already has an incoming wire. Click the existing wire to delete it first.', 'warning');
      return null;
    }

    // Avoid exact duplicate wire
    const dup = wires.find(
      (w) => w.from.compId === fromCompId && w.from.pinIndex === fromPinIndex &&
             w.to.compId === toCompId && w.to.pinIndex === toPinIndex
    );
    if (dup) return null;

    if (!options.silent) {
      pushUndoSnapshot();
    }

    const wire = {
      id: options.id || generateNextId('wire'),
      from: { compId: fromCompId, pinIndex: fromPinIndex },
      to: { compId: toCompId, pinIndex: toPinIndex },
      value: signalBuffer[fromCompId] ? 1 : 0
    };
    wires.push(wire);

    if (!options.silent) {
      syncIdCounters();
      updateWireStates();
      detectInvalidSrStates();
      renderCircuit();
      saveToLocalStorage();
    }

    return wire;
  }

  function deleteWire(wireId, options = {}) {
    const idx = wires.findIndex((w) => w.id === wireId);
    if (idx === -1) return false;

    if (!options.silent) {
      pushUndoSnapshot();
    }
    wires.splice(idx, 1);
    if (selectedWireId === wireId) selectedWireId = null;

    if (!options.silent) {
      updateWireStates();
      detectInvalidSrStates();
      renderCircuit();
      saveToLocalStorage();
      showToast('Wire deleted — Ctrl+Z to undo');
    }
    return true;
  }

  function toggleInputComponent(compId) {
    const comp = getComponent(compId);
    if (!comp || comp.type !== 'INPUT') return;

    pushUndoSnapshot();
    comp.state = comp.state ? 0 : 1;
    signalBuffer[comp.id] = comp.state;
    updateWireStates();
    detectInvalidSrStates();
    recordTimingSample(true);
    renderCircuit();
    saveToLocalStorage();
  }

  function clearBoard() {
    if (components.length === 0 && wires.length === 0) return;
    pauseSimulation();
    pushUndoSnapshot();
    components = [];
    wires = [];
    signalBuffer = {};
    tickCount = 0;
    activePreset = null;
    selectedCompId = null;
    selectedWireId = null;
    wiringFrom = null;
    timingHistory = [];
    invalidSrGateIds = new Set();
    invalidSrMessage = '';
    el.srWarningBanner.classList.add('hidden');
    updateProjectLabel();
    renderCircuit();
    saveToLocalStorage();
    showToast('Workspace cleared — Ctrl+Z to undo');
  }

  /* ------------------------------------------------------------------------
     SVG Rendering (Full Structure Sync + Fast In-Place Signal Updates)
     ------------------------------------------------------------------------ */
  function renderCircuit() {
    renderWires();
    renderComponents();
    renderInspector();
    renderReferencePanel();
    renderStats();
    renderTimingDiagram();
    updateSimStatusUI();
  }

  function renderWires() {
    el.wiresLayer.innerHTML = '';
    const outgoingCount = new Map();
    const outPinIndex = new Map();

    // Pre-assign subtle lane offset for multi-fanout wires so parallel segments remain legible
    for (const w of wires) {
      const k = `${w.from.compId}:${w.from.pinIndex}`;
      outgoingCount.set(k, (outgoingCount.get(k) || 0) + 1);
    }

    const usedOut = new Map();
    for (const wire of wires) {
      const fromComp = getComponent(wire.from.compId);
      const toComp = getComponent(wire.to.compId);
      if (!fromComp || !toComp) continue;

      const p1 = getPinPosition(fromComp, 'output', wire.from.pinIndex);
      const p2 = getPinPosition(toComp, 'input', wire.to.pinIndex);
      if (!p1 || !p2) continue;

      const k = `${wire.from.compId}:${wire.from.pinIndex}`;
      const seen = usedOut.get(k) || 0;
      usedOut.set(k, seen + 1);

      const fanout = outgoingCount.get(k) || 1;
      const laneOffset = fanout > 1 && p2.x >= p1.x + 20 ? (seen - (fanout - 1) / 2) * 20 : 0;
      const d = buildOrthogonalPath(p1.x, p1.y, p2.x, p2.y, { laneOffset });

      const group = svgEl('g', {
        class: `wire-group${wire.value ? ' is-high' : ''}${selectedWireId === wire.id ? ' is-selected' : ''}`,
        'data-wire-id': wire.id
      });

      const hit = svgEl('path', { d, class: 'wire-hit' });
      const path = svgEl('path', { d, class: 'wire-path' });

      const title = svgEl('title');
      title.textContent = `Wire (${fromComp.label} → ${toComp.label}): ${wire.value ? 'HIGH (1)' : 'LOW (0)'} — Click to delete`;

      group.appendChild(title);
      group.appendChild(hit);
      group.appendChild(path);

      if (fanout > 1) {
        group.appendChild(svgEl('circle', { cx: p1.x, cy: p1.y, r: 3.2, class: 'wire-junction' }));
      }

      group.addEventListener('click', (ev) => {
        ev.stopPropagation();
        if (wiringFrom) {
          cancelActiveModes();
          return;
        }
        deleteWire(wire.id);
      });

      el.wiresLayer.appendChild(group);
    }

    // Also update live wiring preview if active
    renderPreviewWire();
  }

  function renderPreviewWire() {
    el.previewLayer.innerHTML = '';
    if (!wiringFrom) return;
    const fromComp = getComponent(wiringFrom.compId);
    if (!fromComp) return;
    const p1 = getPinPosition(fromComp, 'output', wiringFrom.pinIndex);
    if (!p1) return;

    const d = buildOrthogonalPath(p1.x, p1.y, previewCursor.x, previewCursor.y);
    el.previewLayer.appendChild(svgEl('path', { d, class: 'preview-wire' }));
  }

  function renderComponents() {
    el.componentsLayer.innerHTML = '';
    const incomingMap = buildIncomingWireMap();

    for (const comp of components) {
      const spec = COMPONENT_SPECS[comp.type];
      const isHigh = Boolean(signalBuffer[comp.id]);
      const isSelected = selectedCompId === comp.id;
      const isInvalid = invalidSrGateIds.has(comp.id);

      const g = svgEl('g', {
        class: `comp-node${isHigh ? ' is-high' : ''}${isSelected ? ' is-selected' : ''}${isInvalid ? ' is-invalid' : ''}`,
        transform: `translate(${comp.x}, ${comp.y})`,
        'data-id': comp.id
      });

      // Selection bounding ring
      g.appendChild(svgEl('rect', {
        x: -6,
        y: -6,
        width: spec.width + 12,
        height: spec.height + 12,
        class: 'comp-selection-ring'
      }));

      // Component visual body
      if (comp.type === 'INPUT') {
        g.appendChild(svgEl('rect', {
          x: 0, y: 0, width: spec.width, height: spec.height, rx: 6, class: 'comp-body'
        }));
        g.appendChild(svgEl('line', {
          x1: 68, y1: 20, x2: 80, y2: 20, class: 'gate-stub'
        }));

        const toggleGroup = svgEl('g', { class: 'toggle-hit' });
        const toggleTitle = svgEl('title');
        toggleTitle.textContent = `Click to toggle ${comp.label} (${isHigh ? 'HIGH' : 'LOW'})`;
        toggleGroup.appendChild(toggleTitle);
        toggleGroup.appendChild(svgEl('rect', {
          x: 10, y: 10, width: 38, height: 20, rx: 10, class: 'toggle-track'
        }));
        toggleGroup.appendChild(svgEl('circle', {
          cx: 20, cy: 20, r: 6.5, class: 'toggle-thumb'
        }));
        const valText = svgEl('text', {
          x: 58, y: 24, class: 'toggle-val-text', 'text-anchor': 'middle'
        });
        valText.textContent = isHigh ? '1' : '0';
        toggleGroup.appendChild(valText);

        toggleGroup.addEventListener('pointerdown', (ev) => {
          // Track click vs drag inside pointer handler
          ev.stopPropagation();
          startComponentDrag(ev, comp, true);
        });
        g.appendChild(toggleGroup);
      } else if (comp.type === 'CLOCK') {
        g.appendChild(svgEl('rect', {
          x: 0, y: 0, width: spec.width, height: spec.height, rx: 6, class: 'comp-body'
        }));
        g.appendChild(svgEl('path', {
          d: 'M14 27 V13 H26 V27 H38 V13 H50 V27 H60',
          class: 'clock-wave'
        }));
        g.appendChild(svgEl('line', {
          x1: 68, y1: 20, x2: 80, y2: 20, class: 'gate-stub'
        }));
      } else if (comp.type === 'LED') {
        g.appendChild(svgEl('rect', {
          x: 12, y: 0, width: 68, height: 40, rx: 6, class: 'comp-body'
        }));
        g.appendChild(svgEl('line', {
          x1: 0, y1: 20, x2: 12, y2: 20, class: 'gate-stub'
        }));
        g.appendChild(svgEl('circle', { cx: 46, cy: 20, r: 14, class: 'led-bezel' }));
        g.appendChild(svgEl('circle', { cx: 46, cy: 20, r: 9.5, class: 'led-bulb' }));
        g.appendChild(svgEl('circle', { cx: 43, cy: 17, r: 3.2, class: 'led-core' }));
      } else {
        // Logic Gate card background + custom IEEE SVG symbol
        g.appendChild(svgEl('rect', {
          x: 10, y: 4, width: spec.width - 20, height: spec.height - 8, rx: 6,
          fill: 'transparent', stroke: 'transparent'
        }));
        const symbol = buildGateIconSvg(comp.type, false);
        symbol.setAttribute('x', '0');
        symbol.setAttribute('y', '0');
        g.appendChild(symbol);

        const typeText = svgEl('text', {
          x: comp.type === 'NOT' ? 37 : 48,
          y: comp.type === 'NOT' ? 23 : 43,
          class: 'comp-type-text'
        });
        typeText.textContent = comp.type;
        g.appendChild(typeText);
      }

      // Component label underneath
      const labelEl = svgEl('text', {
        x: spec.width / 2,
        y: spec.height + 16,
        class: 'comp-label-text'
      });
      labelEl.textContent = comp.label;
      g.appendChild(labelEl);

      // Drag listener on whole component
      g.addEventListener('pointerdown', (ev) => {
        if (ev.target.closest('.pin-group')) return;
        ev.stopPropagation();
        startComponentDrag(ev, comp, false);
      });

      // Render Input Pins
      spec.inputs.forEach((pin, pinIdx) => {
        const wire = incomingMap.get(`${comp.id}:${pinIdx}`);
        const pinVal = wire ? (signalBuffer[wire.from.compId] ? 1 : 0) : 0;
        const pinGroup = svgEl('g', {
          class: `pin-group${pinVal ? ' is-high' : ''}${wiringFrom ? (wire ? ' is-invalid-target' : ' is-valid-target') : ''}`,
          transform: `translate(${pin.x}, ${pin.y})`,
          'data-comp-id': comp.id,
          'data-pin-side': 'input',
          'data-pin-index': pinIdx
        });
        const pinTitle = svgEl('title');
        pinTitle.textContent = `${comp.label} Input ${pin.label}: ${pinVal ? 'HIGH (1)' : 'LOW (0)'}${wire ? ' (occupied)' : ''}`;
        pinGroup.appendChild(pinTitle);
        pinGroup.appendChild(svgEl('circle', { class: 'pin-hit' }));
        pinGroup.appendChild(svgEl('circle', { class: 'pin-dot' }));

        pinGroup.addEventListener('pointerdown', (ev) => ev.stopPropagation());
        pinGroup.addEventListener('click', (ev) => {
          ev.stopPropagation();
          handlePinClick(comp.id, 'input', pinIdx);
        });
        g.appendChild(pinGroup);
      });

      // Render Output Pins
      spec.outputs.forEach((pin, pinIdx) => {
        const isSource = wiringFrom && wiringFrom.compId === comp.id && wiringFrom.pinIndex === pinIdx;
        const pinGroup = svgEl('g', {
          class: `pin-group${isHigh ? ' is-high' : ''}${isSource ? ' is-wiring-source' : ''}${wiringFrom && !isSource ? ' is-invalid-target' : ''}`,
          transform: `translate(${pin.x}, ${pin.y})`,
          'data-comp-id': comp.id,
          'data-pin-side': 'output',
          'data-pin-index': pinIdx
        });
        const pinTitle = svgEl('title');
        pinTitle.textContent = `${comp.label} Output ${pin.label}: ${isHigh ? 'HIGH (1)' : 'LOW (0)'} — Click to start wire`;
        pinGroup.appendChild(pinTitle);
        pinGroup.appendChild(svgEl('circle', { class: 'pin-hit' }));
        pinGroup.appendChild(svgEl('circle', { class: 'pin-dot' }));

        pinGroup.addEventListener('pointerdown', (ev) => ev.stopPropagation());
        pinGroup.addEventListener('click', (ev) => {
          ev.stopPropagation();
          handlePinClick(comp.id, 'output', pinIdx);
        });
        g.appendChild(pinGroup);
      });

      el.componentsLayer.appendChild(g);
    }
  }

  /* ------------------------------------------------------------------------
     Inspector, Truth Tables & Statistics Rendering
     ------------------------------------------------------------------------ */
  function renderInspector() {
    const comp = selectedCompId ? getComponent(selectedCompId) : null;
    if (!comp) {
      el.inspectorContent.innerHTML = `
        <div class="empty-inspector">
          <p>Select a component on the grid to edit its name, inspect live pin states, or remove it.</p>
        </div>
      `;
      return;
    }

    const spec = COMPONENT_SPECS[comp.type];
    const incomingMap = buildIncomingWireMap();
    const outVal = signalBuffer[comp.id] ? 1 : 0;

    let pinRows = '';
    spec.inputs.forEach((pin, idx) => {
      const w = incomingMap.get(`${comp.id}:${idx}`);
      const val = w ? (signalBuffer[w.from.compId] ? 1 : 0) : 0;
      const srcName = w ? (getComponent(w.from.compId)?.label || w.from.compId) : 'Unconnected';
      pinRows += `
        <tr>
          <td>IN ${escapeHtml(pin.label)} <span style="color:#647794">(${escapeHtml(srcName)})</span></td>
          <td><span class="sig-badge ${val ? 'sig-high' : 'sig-low'}">${val ? 'HIGH 1' : 'LOW 0'}</span></td>
        </tr>`;
    });

    spec.outputs.forEach((pin) => {
      pinRows += `
        <tr>
          <td>OUT ${escapeHtml(pin.label)}</td>
          <td><span class="sig-badge ${outVal ? 'sig-high' : 'sig-low'}">${outVal ? 'HIGH 1' : 'LOW 0'}</span></td>
        </tr>`;
    });

    const connectedCount = wires.filter((w) => w.from.compId === comp.id || w.to.compId === comp.id).length;

    let extraControls = '';
    if (comp.type === 'INPUT') {
      extraControls = `
        <div class="inspector-actions" style="margin-bottom:8px;">
          <button id="insp-toggle-btn" class="btn ${outVal ? 'btn-play' : ''}" type="button">
            Toggle Switch (${outVal ? 'HIGH → LOW' : 'LOW → HIGH'})
          </button>
        </div>`;
    } else if (comp.type === 'CLOCK') {
      extraControls = `
        <div class="inspector-field">
          <label for="insp-clock-period">Half-Period (ticks per toggle)</label>
          <input id="insp-clock-period" class="inspector-input" type="number" min="1" max="50" value="${comp.period || 2}" />
        </div>`;
    }

    el.inspectorContent.innerHTML = `
      <h2 class="section-heading">Selected Component</h2>
      <div class="inspector-field">
        <label for="insp-label-input">Component Label</label>
        <input id="insp-label-input" class="inspector-input" type="text" maxlength="20" value="${escapeHtml(comp.label)}" />
      </div>
      <div class="inspector-kv">
        <span class="inspector-kv-key">Type</span>
        <span class="inspector-kv-val">${escapeHtml(comp.type)}</span>
      </div>
      <div class="inspector-kv">
        <span class="inspector-kv-key">ID</span>
        <span class="inspector-kv-val">${escapeHtml(comp.id)}</span>
      </div>
      <div class="inspector-kv">
        <span class="inspector-kv-key">Position</span>
        <span class="inspector-kv-val">${comp.x}, ${comp.y}</span>
      </div>
      <div class="inspector-kv">
        <span class="inspector-kv-key">Connected Wires</span>
        <span class="inspector-kv-val">${connectedCount}</span>
      </div>
      ${extraControls}
      <table class="pin-table" aria-label="Pin signals">
        <thead>
          <tr><th>Pin</th><th>Signal</th></tr>
        </thead>
        <tbody>${pinRows}</tbody>
      </table>
      <div class="inspector-actions">
        <button id="insp-delete-btn" class="btn btn-danger-outline" type="button">Delete Component</button>
      </div>
    `;

    const labelInput = document.getElementById('insp-label-input');
    labelInput.addEventListener('change', () => {
      const nextLabel = labelInput.value.trim();
      if (!nextLabel || nextLabel === comp.label) {
        labelInput.value = comp.label;
        return;
      }
      pushUndoSnapshot();
      comp.label = nextLabel;
      renderCircuit();
      saveToLocalStorage();
    });

    const toggleBtn = document.getElementById('insp-toggle-btn');
    if (toggleBtn) {
      toggleBtn.addEventListener('click', () => toggleInputComponent(comp.id));
    }

    const periodInput = document.getElementById('insp-clock-period');
    if (periodInput) {
      periodInput.addEventListener('change', () => {
        const val = Math.max(1, Math.min(50, parseInt(periodInput.value, 10) || 2));
        if (val === comp.period) return;
        pushUndoSnapshot();
        comp.period = val;
        periodInput.value = String(val);
        saveToLocalStorage();
        showToast(`${comp.label} half-period set to ${val} tick${val === 1 ? '' : 's'}`);
      });
    }

    document.getElementById('insp-delete-btn').addEventListener('click', () => {
      deleteComponent(comp.id);
    });
  }

  function renderReferencePanel() {
    if (activePreset === 'half-adder') {
      const a = components.find((c) => c.type === 'INPUT' && c.label === 'A')?.state ? 1 : 0;
      const b = components.find((c) => c.type === 'INPUT' && c.label === 'B')?.state ? 1 : 0;
      const rows = [
        [0, 0, 0, 0],
        [0, 1, 1, 0],
        [1, 0, 1, 0],
        [1, 1, 0, 1]
      ];
      el.referencePanel.classList.remove('hidden');
      el.referencePanel.innerHTML = `
        <h2 class="section-heading">Half Adder Truth Table</h2>
        <table class="truth-table">
          <thead><tr><th>A</th><th>B</th><th>Sum</th><th>Carry</th></tr></thead>
          <tbody>
            ${rows.map(([ra, rb, rs, rc]) => `
              <tr class="${ra === a && rb === b ? 'is-active-row' : ''}">
                <td>${ra}</td><td>${rb}</td><td>${rs}</td><td>${rc}</td>
              </tr>`).join('')}
          </tbody>
        </table>
        <p class="ref-note"><strong>Sum = A ⊕ B</strong> (XOR) · <strong>Carry = A · B</strong> (AND). Click A or B on the grid and step/play to see propagation.</p>
      `;
    } else if (activePreset === 'full-adder') {
      const a = components.find((c) => c.type === 'INPUT' && c.label === 'A')?.state ? 1 : 0;
      const b = components.find((c) => c.type === 'INPUT' && c.label === 'B')?.state ? 1 : 0;
      const cin = components.find((c) => c.type === 'INPUT' && c.label === 'Cin')?.state ? 1 : 0;
      const rows = [
        [0, 0, 0, 0, 0],
        [0, 0, 1, 1, 0],
        [0, 1, 0, 1, 0],
        [0, 1, 1, 0, 1],
        [1, 0, 0, 1, 0],
        [1, 0, 1, 0, 1],
        [1, 1, 0, 0, 1],
        [1, 1, 1, 1, 1]
      ];
      el.referencePanel.classList.remove('hidden');
      el.referencePanel.innerHTML = `
        <h2 class="section-heading">Full Adder Truth Table</h2>
        <table class="truth-table">
          <thead><tr><th>A</th><th>B</th><th>Cin</th><th>Sum</th><th>Cout</th></tr></thead>
          <tbody>
            ${rows.map(([ra, rb, rc, sum, cout]) => `
              <tr class="${ra === a && rb === b && rc === cin ? 'is-active-row' : ''}">
                <td>${ra}</td><td>${rb}</td><td>${rc}</td><td>${sum}</td><td>${cout}</td>
              </tr>`).join('')}
          </tbody>
        </table>
        <p class="ref-note">Two Half Adders + OR gate. Propagates end-to-end in 3 simulation ticks.</p>
      `;
    } else if (activePreset === 'sr-latch') {
      const s = components.find((c) => c.type === 'INPUT' && c.label === 'S')?.state ? 1 : 0;
      const r = components.find((c) => c.type === 'INPUT' && c.label === 'R')?.state ? 1 : 0;
      el.referencePanel.classList.remove('hidden');
      el.referencePanel.innerHTML = `
        <h2 class="section-heading">NOR SR Latch Reference</h2>
        <table class="truth-table">
          <thead><tr><th>S</th><th>R</th><th>Action</th><th>Q / Q&#772;</th></tr></thead>
          <tbody>
            <tr class="${s === 0 && r === 0 ? 'is-active-row' : ''}"><td>0</td><td>0</td><td>Hold</td><td>prev</td></tr>
            <tr class="${s === 0 && r === 1 ? 'is-active-row' : ''}"><td>0</td><td>1</td><td>Reset</td><td>0 / 1</td></tr>
            <tr class="${s === 1 && r === 0 ? 'is-active-row' : ''}"><td>1</td><td>0</td><td>Set</td><td>1 / 0</td></tr>
            <tr class="${s === 1 && r === 1 ? 'is-invalid-row' : ''}"><td>1</td><td>1</td><td>Invalid</td><td>0 / 0!</td></tr>
          </tbody>
        </table>
        <p class="ref-note">When <strong>S = R = 1</strong>, both NOR gates force LOW, breaking <strong>Q = ¬Q&#772;</strong>. Releasing both to 0 together triggers synchronous oscillation.</p>
      `;
    } else if (activePreset === 'ring-oscillator') {
      el.referencePanel.classList.remove('hidden');
      el.referencePanel.innerHTML = `
        <h2 class="section-heading">Ring Oscillator</h2>
        <p class="ref-note">Three NOT gates chained in a closed feedback loop. Initialized at <strong>(1, 0, 0)</strong> so a clean pulse wave travels around the ring and toggles the LED every 3 ticks (period = 6 ticks) with zero recursion or stack overflow.</p>
      `;
    } else {
      el.referencePanel.classList.add('hidden');
      el.referencePanel.innerHTML = '';
    }
  }

  function renderStats() {
    const highCount = wires.filter((w) => w.value === 1).length;
    el.statComponents.textContent = String(components.length);
    el.statWires.textContent = String(wires.length);
    el.statHigh.textContent = String(highCount);
    el.statLoops.textContent = String(countFeedbackLoops());
    el.statTicks.textContent = String(tickCount);
    el.tickCounter.textContent = String(tickCount);
    el.statHistory.textContent = `${undoStack.length} / ${redoStack.length}`;
  }

  function updateSimStatusUI() {
    el.btnPlay.disabled = isRunning;
    el.btnPause.disabled = !isRunning;
    el.btnPause.classList.toggle('is-running', isRunning);

    if (invalidSrMessage) {
      el.simBadge.className = 'status-pill status-error';
      el.simBadge.textContent = 'INVALID SR';
      el.bottomSimStatus.className = 'bottom-status status-text-error';
      el.bottomSimStatus.textContent = '● INVALID S=R=1';
    } else if (isRunning) {
      el.simBadge.className = 'status-pill status-running';
      el.simBadge.textContent = 'RUNNING';
      el.bottomSimStatus.className = 'bottom-status status-text-running';
      el.bottomSimStatus.textContent = `● RUNNING (${tickRate} Hz)`;
    } else {
      el.simBadge.className = 'status-pill status-paused';
      el.simBadge.textContent = 'PAUSED';
      el.bottomSimStatus.className = 'bottom-status status-text-paused';
      el.bottomSimStatus.textContent = '● PAUSED';
    }
  }

  function updateProjectLabel() {
    const names = {
      'half-adder': 'Half Adder',
      'full-adder': 'Full Adder',
      'sr-latch': 'SR Latch',
      'ring-oscillator': 'Ring Oscillator'
    };
    el.projectLabel.textContent = activePreset ? names[activePreset] : 'Custom Circuit';
    document.querySelectorAll('.preset-btn').forEach((btn) => {
      btn.classList.toggle('is-active', btn.dataset.preset === activePreset);
    });
  }

  /* ------------------------------------------------------------------------
     Native SVG Live Square-Wave Timing Diagram
     ------------------------------------------------------------------------ */
  function recordTimingSample(replaceIfSameTick = false) {
    const signals = {};
    for (const c of components) {
      signals[c.id] = signalBuffer[c.id] ? 1 : 0;
    }

    if (replaceIfSameTick && timingHistory.length > 0 && timingHistory[timingHistory.length - 1].tick === tickCount) {
      timingHistory[timingHistory.length - 1] = { tick: tickCount, signals };
    } else {
      timingHistory.push({ tick: tickCount, signals });
      if (timingHistory.length > MAX_TIMING_SAMPLES) {
        timingHistory.shift();
      }
    }
  }

  function getTrackedSignals() {
    // Show Inputs, Clocks, LEDs first, then gates (capped at 10 for crisp readability)
    if (components.length <= 10) return components;
    const priority = { INPUT: 0, CLOCK: 1, LED: 2 };
    return [...components]
      .sort((a, b) => (priority[a.type] ?? 3) - (priority[b.type] ?? 3))
      .slice(0, 10);
  }

  function renderTimingDiagram() {
    const tracked = getTrackedSignals();
    el.timingWindowLabel.textContent = `${timingHistory.length} sample${timingHistory.length === 1 ? '' : 's'}`;

    if (tracked.length === 0 || timingHistory.length === 0) {
      el.timingEmpty.classList.remove('hidden');
      el.timingScroll.classList.add('hidden');
      return;
    }

    el.timingEmpty.classList.add('hidden');
    el.timingScroll.classList.remove('hidden');

    const rowHeight = 24;
    const sampleWidth = 22;
    const totalWidth = Math.max(el.timingWaves.clientWidth || 400, timingHistory.length * sampleWidth + 24);
    const totalHeight = tracked.length * rowHeight;

    // Labels column
    el.timingLabels.innerHTML = tracked.map((comp) => {
      const val = signalBuffer[comp.id] ? 1 : 0;
      return `
        <div class="timing-label-row" title="${escapeHtml(comp.label)} (${comp.type})">
          <span class="timing-label-name">${escapeHtml(comp.label)}</span>
          <span class="timing-label-val ${val ? 'is-high' : ''}">${val}</span>
        </div>`;
    }).join('');

    // Native SVG Waveforms
    el.timingSvg.setAttribute('width', String(totalWidth));
    el.timingSvg.setAttribute('height', String(totalHeight));
    el.timingSvg.setAttribute('viewBox', `0 0 ${totalWidth} ${totalHeight}`);
    el.timingSvg.innerHTML = '';

    // Vertical tick grid lines
    for (let i = 0; i <= timingHistory.length; i += 1) {
      const x = i * sampleWidth;
      el.timingSvg.appendChild(svgEl('line', {
        x1: x, y1: 0, x2: x, y2: totalHeight,
        stroke: i % 5 === 0 ? '#1e2c44' : '#141f31',
        'stroke-width': 1
      }));
    }

    // Horizontal row dividers & crisp square-wave paths
    tracked.forEach((comp, rowIdx) => {
      const yTop = rowIdx * rowHeight + 5;
      const yBot = (rowIdx + 1) * rowHeight - 5;
      const yDiv = (rowIdx + 1) * rowHeight;

      el.timingSvg.appendChild(svgEl('line', {
        x1: 0, y1: yDiv, x2: totalWidth, y2: yDiv,
        stroke: '#162235', 'stroke-width': 1
      }));

      let dHigh = '';
      let dLow = '';
      let dEdges = '';

      for (let i = 0; i < timingHistory.length; i += 1) {
        const val = timingHistory[i].signals[comp.id] ? 1 : 0;
        const x1 = i * sampleWidth;
        const x2 = x1 + sampleWidth;
        const y = val ? yTop : yBot;

        if (val) {
          dHigh += `M ${x1} ${y} H ${x2} `;
        } else {
          dLow += `M ${x1} ${y} H ${x2} `;
        }

        if (i > 0) {
          const prev = timingHistory[i - 1].signals[comp.id] ? 1 : 0;
          if (prev !== val) {
            dEdges += `M ${x1} ${yTop} V ${yBot} `;
          }
        }
      }

      if (dLow) {
        el.timingSvg.appendChild(svgEl('path', {
          d: dLow, fill: 'none', stroke: '#52627a', 'stroke-width': 1.8
        }));
      }
      if (dEdges) {
        el.timingSvg.appendChild(svgEl('path', {
          d: dEdges, fill: 'none', stroke: '#00a8c6', 'stroke-width': 1.5
        }));
      }
      if (dHigh) {
        el.timingSvg.appendChild(svgEl('path', {
          d: dHigh, fill: 'none', stroke: '#00e5ff', 'stroke-width': 2.1
        }));
      }
    });

    // Keep latest samples scrolled into view
    el.timingWaves.scrollLeft = el.timingWaves.scrollWidth;
  }

  /* ------------------------------------------------------------------------
     Viewport Pan & Zoom
     ------------------------------------------------------------------------ */
  function applyViewTransform() {
    el.svg.style.transform = `translate(${view.x}px, ${view.y}px) scale(${view.zoom})`;
    el.zoomReadout.textContent = `${Math.round(view.zoom * 100)}%`;
  }

  function screenToWorld(clientX, clientY) {
    const rect = el.viewport.getBoundingClientRect();
    return {
      x: (clientX - rect.left - view.x) / view.zoom,
      y: (clientY - rect.top - view.y) / view.zoom
    };
  }

  function zoomAt(factor, centerClientX = null, centerClientY = null) {
    const rect = el.viewport.getBoundingClientRect();
    const cx = centerClientX !== null ? centerClientX : rect.left + rect.width / 2;
    const cy = centerClientY !== null ? centerClientY : rect.top + rect.height / 2;

    const before = screenToWorld(cx, cy);
    const nextZoom = Math.max(MIN_ZOOM, Math.min(MAX_ZOOM, Number((view.zoom * factor).toFixed(2))));
    view.zoom = nextZoom;
    view.x = cx - rect.left - before.x * view.zoom;
    view.y = cy - rect.top - before.y * view.zoom;
    applyViewTransform();
  }

  function fitCircuitToView() {
    const rect = el.viewport.getBoundingClientRect();
    if (!rect.width || !rect.height) return;

    if (components.length === 0) {
      view = { x: 0, y: 0, zoom: 1 };
      applyViewTransform();
      return;
    }

    let minX = Infinity;
    let minY = Infinity;
    let maxX = -Infinity;
    let maxY = -Infinity;

    for (const c of components) {
      const spec = COMPONENT_SPECS[c.type];
      minX = Math.min(minX, c.x);
      minY = Math.min(minY, c.y);
      maxX = Math.max(maxX, c.x + spec.width);
      maxY = Math.max(maxY, c.y + spec.height + 24);
    }

    const pad = 70;
    const contentW = maxX - minX + pad * 2;
    const contentH = maxY - minY + pad * 2;
    const zoom = Math.max(MIN_ZOOM, Math.min(1.15, Math.min(rect.width / contentW, rect.height / contentH)));
    view.zoom = Number(zoom.toFixed(2));
    view.x = Math.round((rect.width - (maxX - minX) * view.zoom) / 2 - minX * view.zoom);
    view.y = Math.round((rect.height - (maxY - minY) * view.zoom) / 2 - minY * view.zoom);
    applyViewTransform();
  }

  /* ------------------------------------------------------------------------
     Interaction Handlers (Place, Drag, Wire, Pan)
     ------------------------------------------------------------------------ */
  function updateModeUI() {
    document.querySelectorAll('.palette-item').forEach((btn) => {
      btn.classList.toggle('is-active', btn.dataset.type === placingType);
    });

    el.viewport.classList.toggle('is-placing', Boolean(placingType));
    el.viewport.classList.toggle('is-wiring', Boolean(wiringFrom));

    if (placingType) {
      el.modeBannerText.textContent = `Placing ${COMPONENT_SPECS[placingType].title} — click on the grid to place`;
      el.modeBanner.classList.remove('hidden');
    } else if (wiringFrom) {
      const src = getComponent(wiringFrom.compId);
      el.modeBannerText.textContent = `Wiring from ${src ? src.label : 'output'} — click an available input pin`;
      el.modeBanner.classList.remove('hidden');
    } else {
      el.modeBanner.classList.add('hidden');
    }
  }

  function cancelActiveModes() {
    placingType = null;
    wiringFrom = null;
    el.previewLayer.innerHTML = '';
    updateModeUI();
    renderCircuit();
  }

  function handlePinClick(compId, side, pinIndex) {
    if (placingType) {
      placingType = null;
      updateModeUI();
    }

    if (!wiringFrom) {
      if (side === 'input') {
        showToast('Start a wire by clicking an output pin (right side) first.', 'info');
        return;
      }
      wiringFrom = { compId, pinIndex };
      const p1 = getPinPosition(getComponent(compId), 'output', pinIndex);
      if (p1) previewCursor = { ...p1 };
      updateModeUI();
      renderComponents();
      return;
    }

    // Clicking the same output pin again cancels wiring
    if (side === 'output') {
      if (wiringFrom.compId === compId && wiringFrom.pinIndex === pinIndex) {
        cancelActiveModes();
      } else {
        showToast('Output-to-output connections are invalid. Select an input pin.', 'warning');
      }
      return;
    }

    // Complete connection (output -> input; feedback loops are valid!)
    const created = createWire(wiringFrom.compId, wiringFrom.pinIndex, compId, pinIndex);
    if (created) {
      wiringFrom = null;
      el.previewLayer.innerHTML = '';
      updateModeUI();
    }
  }

  function startComponentDrag(ev, comp, toggleOnClick) {
    if (ev.button !== 0) return;
    if (placingType || wiringFrom) return;

    const startWorld = screenToWorld(ev.clientX, ev.clientY);
    selectedCompId = comp.id;
    selectedWireId = null;

    dragState = {
      mode: 'comp',
      compId: comp.id,
      originX: comp.x,
      originY: comp.y,
      offsetX: startWorld.x - comp.x,
      offsetY: startWorld.y - comp.y,
      startClientX: ev.clientX,
      startClientY: ev.clientY,
      moved: false,
      toggleOnClick,
      undoCaptured: false
    };

    renderComponents();
    renderInspector();
  }

  function handlePointerMove(ev) {
    const world = screenToWorld(ev.clientX, ev.clientY);
    el.coordReadout.textContent = `X: ${Math.max(0, Math.min(WORKSPACE_WIDTH, snap(world.x)))}  Y: ${Math.max(0, Math.min(WORKSPACE_HEIGHT, snap(world.y)))}`;

    if (wiringFrom) {
      previewCursor = { x: snap(world.x), y: snap(world.y) };
      renderPreviewWire();
    }

    if (!dragState) return;

    if (dragState.mode === 'pan') {
      view.x = dragState.startViewX + (ev.clientX - dragState.startClientX);
      view.y = dragState.startViewY + (ev.clientY - dragState.startClientY);
      applyViewTransform();
      return;
    }

    if (dragState.mode === 'comp') {
      const dist = Math.hypot(ev.clientX - dragState.startClientX, ev.clientY - dragState.startClientY);
      if (!dragState.moved && dist < 5) return;

      const comp = getComponent(dragState.compId);
      if (!comp) return;

      if (!dragState.undoCaptured) {
        pushUndoSnapshot();
        dragState.undoCaptured = true;
      }

      const clamped = clampPosition(comp.type, world.x - dragState.offsetX, world.y - dragState.offsetY);
      if (clamped.x !== comp.x || clamped.y !== comp.y) {
        comp.x = clamped.x;
        comp.y = clamped.y;
        dragState.moved = true;
        // Update component transform & attached wires continuously while dragging
        const node = el.componentsLayer.querySelector(`.comp-node[data-id="${comp.id}"]`);
        if (node) node.setAttribute('transform', `translate(${comp.x}, ${comp.y})`);
        renderWires();
      }
    }
  }

  function handlePointerUp() {
    if (!dragState) return;

    if (dragState.mode === 'pan') {
      el.viewport.classList.remove('is-panning');
    } else if (dragState.mode === 'comp') {
      if (!dragState.moved && dragState.toggleOnClick) {
        toggleInputComponent(dragState.compId);
      } else if (dragState.moved) {
        renderInspector();
        saveToLocalStorage();
      }
    }
    dragState = null;
  }

  /* ------------------------------------------------------------------------
     Presets (Genuine Editable Circuits Using the Same Engine)
     ------------------------------------------------------------------------ */
  function buildPresetData(name) {
    switch (name) {
      case 'half-adder':
        return {
          components: [
            { id: 'comp_1', type: 'INPUT', label: 'A', x: 200, y: 180, state: 0, initialState: 0 },
            { id: 'comp_2', type: 'INPUT', label: 'B', x: 200, y: 320, state: 0, initialState: 0 },
            { id: 'comp_3', type: 'XOR', label: 'XOR (Sum)', x: 420, y: 160, state: 0, initialState: 0 },
            { id: 'comp_4', type: 'AND', label: 'AND (Carry)', x: 420, y: 300, state: 0, initialState: 0 },
            { id: 'comp_5', type: 'LED', label: 'Sum', x: 640, y: 180, state: 0, initialState: 0 },
            { id: 'comp_6', type: 'LED', label: 'Carry', x: 640, y: 320, state: 0, initialState: 0 }
          ],
          wires: [
            { id: 'wire_1', from: { compId: 'comp_1', pinIndex: 0 }, to: { compId: 'comp_3', pinIndex: 0 } },
            { id: 'wire_2', from: { compId: 'comp_2', pinIndex: 0 }, to: { compId: 'comp_3', pinIndex: 1 } },
            { id: 'wire_3', from: { compId: 'comp_1', pinIndex: 0 }, to: { compId: 'comp_4', pinIndex: 0 } },
            { id: 'wire_4', from: { compId: 'comp_2', pinIndex: 0 }, to: { compId: 'comp_4', pinIndex: 1 } },
            { id: 'wire_5', from: { compId: 'comp_3', pinIndex: 0 }, to: { compId: 'comp_5', pinIndex: 0 } },
            { id: 'wire_6', from: { compId: 'comp_4', pinIndex: 0 }, to: { compId: 'comp_6', pinIndex: 0 } }
          ]
        };

      case 'full-adder':
        return {
          components: [
            { id: 'comp_1', type: 'INPUT', label: 'A', x: 120, y: 120, state: 0, initialState: 0 },
            { id: 'comp_2', type: 'INPUT', label: 'B', x: 120, y: 200, state: 0, initialState: 0 },
            { id: 'comp_3', type: 'INPUT', label: 'Cin', x: 120, y: 360, state: 0, initialState: 0 },
            { id: 'comp_4', type: 'XOR', label: 'XOR 1', x: 300, y: 120, state: 0, initialState: 0 },
            { id: 'comp_5', type: 'AND', label: 'AND 1', x: 300, y: 320, state: 0, initialState: 0 },
            { id: 'comp_6', type: 'XOR', label: 'XOR 2', x: 500, y: 140, state: 0, initialState: 0 },
            { id: 'comp_7', type: 'AND', label: 'AND 2', x: 500, y: 260, state: 0, initialState: 0 },
            { id: 'comp_8', type: 'OR', label: 'OR Cout', x: 700, y: 300, state: 0, initialState: 0 },
            { id: 'comp_9', type: 'LED', label: 'Sum', x: 880, y: 160, state: 0, initialState: 0 },
            { id: 'comp_10', type: 'LED', label: 'Cout', x: 880, y: 320, state: 0, initialState: 0 }
          ],
          wires: [
            { id: 'wire_1', from: { compId: 'comp_1', pinIndex: 0 }, to: { compId: 'comp_4', pinIndex: 0 } },
            { id: 'wire_2', from: { compId: 'comp_2', pinIndex: 0 }, to: { compId: 'comp_4', pinIndex: 1 } },
            { id: 'wire_3', from: { compId: 'comp_1', pinIndex: 0 }, to: { compId: 'comp_5', pinIndex: 0 } },
            { id: 'wire_4', from: { compId: 'comp_2', pinIndex: 0 }, to: { compId: 'comp_5', pinIndex: 1 } },
            { id: 'wire_5', from: { compId: 'comp_4', pinIndex: 0 }, to: { compId: 'comp_6', pinIndex: 0 } },
            { id: 'wire_6', from: { compId: 'comp_3', pinIndex: 0 }, to: { compId: 'comp_6', pinIndex: 1 } },
            { id: 'wire_7', from: { compId: 'comp_4', pinIndex: 0 }, to: { compId: 'comp_7', pinIndex: 0 } },
            { id: 'wire_8', from: { compId: 'comp_3', pinIndex: 0 }, to: { compId: 'comp_7', pinIndex: 1 } },
            { id: 'wire_9', from: { compId: 'comp_7', pinIndex: 0 }, to: { compId: 'comp_8', pinIndex: 0 } },
            { id: 'wire_10', from: { compId: 'comp_5', pinIndex: 0 }, to: { compId: 'comp_8', pinIndex: 1 } },
            { id: 'wire_11', from: { compId: 'comp_6', pinIndex: 0 }, to: { compId: 'comp_9', pinIndex: 0 } },
            { id: 'wire_12', from: { compId: 'comp_8', pinIndex: 0 }, to: { compId: 'comp_10', pinIndex: 0 } }
          ]
        };

      case 'sr-latch':
        return {
          components: [
            { id: 'comp_1', type: 'INPUT', label: 'R', x: 160, y: 140, state: 0, initialState: 0 },
            { id: 'comp_2', type: 'INPUT', label: 'S', x: 160, y: 360, state: 0, initialState: 0 },
            { id: 'comp_3', type: 'NOR', label: 'NOR (Q)', x: 400, y: 140, state: 1, initialState: 1 },
            { id: 'comp_4', type: 'NOR', label: 'NOR (Q̄)', x: 400, y: 320, state: 0, initialState: 0 },
            { id: 'comp_5', type: 'LED', label: 'Q', x: 660, y: 160, state: 1, initialState: 1 },
            { id: 'comp_6', type: 'LED', label: 'Q̄', x: 660, y: 340, state: 0, initialState: 0 }
          ],
          wires: [
            { id: 'wire_1', from: { compId: 'comp_1', pinIndex: 0 }, to: { compId: 'comp_3', pinIndex: 0 } },
            { id: 'wire_2', from: { compId: 'comp_4', pinIndex: 0 }, to: { compId: 'comp_3', pinIndex: 1 } },
            { id: 'wire_3', from: { compId: 'comp_3', pinIndex: 0 }, to: { compId: 'comp_4', pinIndex: 0 } },
            { id: 'wire_4', from: { compId: 'comp_2', pinIndex: 0 }, to: { compId: 'comp_4', pinIndex: 1 } },
            { id: 'wire_5', from: { compId: 'comp_3', pinIndex: 0 }, to: { compId: 'comp_5', pinIndex: 0 } },
            { id: 'wire_6', from: { compId: 'comp_4', pinIndex: 0 }, to: { compId: 'comp_6', pinIndex: 0 } }
          ]
        };

      case 'ring-oscillator':
        return {
          components: [
            { id: 'comp_1', type: 'NOT', label: 'NOT 1', x: 200, y: 200, state: 1, initialState: 1 },
            { id: 'comp_2', type: 'NOT', label: 'NOT 2', x: 400, y: 200, state: 0, initialState: 0 },
            { id: 'comp_3', type: 'NOT', label: 'NOT 3', x: 600, y: 200, state: 0, initialState: 0 },
            { id: 'comp_4', type: 'LED', label: 'OSC', x: 800, y: 200, state: 0, initialState: 0 }
          ],
          wires: [
            { id: 'wire_1', from: { compId: 'comp_1', pinIndex: 0 }, to: { compId: 'comp_2', pinIndex: 0 } },
            { id: 'wire_2', from: { compId: 'comp_2', pinIndex: 0 }, to: { compId: 'comp_3', pinIndex: 0 } },
            { id: 'wire_3', from: { compId: 'comp_3', pinIndex: 0 }, to: { compId: 'comp_1', pinIndex: 0 } },
            { id: 'wire_4', from: { compId: 'comp_3', pinIndex: 0 }, to: { compId: 'comp_4', pinIndex: 0 } }
          ]
        };

      default:
        return null;
    }
  }

  function loadPreset(name, options = {}) {
    const data = buildPresetData(name);
    if (!data) return;

    pauseSimulation();
    if (!options.silent) {
      pushUndoSnapshot();
    }

    components = data.components.map((c) => ({ ...c, period: c.period || 2 }));
    wires = data.wires.map((w) => ({
      id: w.id,
      from: { compId: w.from.compId, pinIndex: w.from.pinIndex },
      to: { compId: w.to.compId, pinIndex: w.to.pinIndex },
      value: 0
    }));
    signalBuffer = {};
    for (const c of components) {
      signalBuffer[c.id] = c.state ? 1 : 0;
    }

    tickCount = 0;
    activePreset = name;
    selectedCompId = null;
    selectedWireId = null;
    wiringFrom = null;
    placingType = null;
    timingHistory = [];

    syncIdCounters();
    updateWireStates();
    detectInvalidSrStates();
    recordTimingSample(true);
    updateModeUI();
    updateProjectLabel();
    renderCircuit();
    fitCircuitToView();
    saveToLocalStorage();

    if (!options.silent) {
      showToast(`Loaded ${el.projectLabel.textContent} preset`, 'success');
    }
  }

  /* ------------------------------------------------------------------------
     JSON Serialization, Validation & Import/Export
     ------------------------------------------------------------------------ */
  function serializeCircuit() {
    return {
      version: '1.0',
      app: 'GateCraft',
      savedAt: new Date().toISOString(),
      preset: activePreset,
      simulation: {
        tickCount,
        tickRate
      },
      components: components.map((c) => ({
        id: c.id,
        type: c.type,
        label: c.label,
        x: c.x,
        y: c.y,
        state: signalBuffer[c.id] ? 1 : (c.state ? 1 : 0),
        initialState: c.initialState ? 1 : 0,
        period: c.type === 'CLOCK' ? (c.period || 2) : undefined
      })),
      wires: wires.map((w) => ({
        id: w.id,
        from: { compId: w.from.compId, pinIndex: w.from.pinIndex },
        to: { compId: w.to.compId, pinIndex: w.to.pinIndex },
        value: w.value ? 1 : 0
      }))
    };
  }

  function validateCircuitJson(data) {
    if (!data || typeof data !== 'object' || Array.isArray(data)) {
      return { valid: false, error: 'Root JSON value must be an object.' };
    }
    if (!Array.isArray(data.components)) {
      return { valid: false, error: 'Missing or invalid "components" array.' };
    }
    if (!Array.isArray(data.wires)) {
      return { valid: false, error: 'Missing or invalid "wires" array.' };
    }

    const compIds = new Set();
    const compMap = new Map();

    for (let i = 0; i < data.components.length; i += 1) {
      const c = data.components[i];
      if (!c || typeof c !== 'object') {
        return { valid: false, error: `Component at index ${i} is not an object.` };
      }
      if (typeof c.id !== 'string' || !c.id.trim()) {
        return { valid: false, error: `Component at index ${i} has a missing or invalid ID.` };
      }
      if (compIds.has(c.id)) {
        return { valid: false, error: `Duplicate component ID detected: "${c.id}".` };
      }
      if (!VALID_TYPES.has(c.type)) {
        return { valid: false, error: `Unsupported component type "${c.type}" on "${c.id}".` };
      }
      if (typeof c.x !== 'number' || !Number.isFinite(c.x) || typeof c.y !== 'number' || !Number.isFinite(c.y)) {
        return { valid: false, error: `Invalid coordinates on component "${c.id}".` };
      }
      compIds.add(c.id);
      compMap.set(c.id, c);
    }

    const wireIds = new Set();
    const occupiedInputs = new Set();

    for (let i = 0; i < data.wires.length; i += 1) {
      const w = data.wires[i];
      if (!w || typeof w !== 'object') {
        return { valid: false, error: `Wire at index ${i} is not an object.` };
      }
      if (typeof w.id !== 'string' || !w.id.trim()) {
        return { valid: false, error: `Wire at index ${i} has a missing or invalid ID.` };
      }
      if (wireIds.has(w.id)) {
        return { valid: false, error: `Duplicate wire ID detected: "${w.id}".` };
      }
      if (!w.from || typeof w.from !== 'object' || !w.to || typeof w.to !== 'object') {
        return { valid: false, error: `Wire "${w.id}" is missing from/to endpoint objects.` };
      }
      const fromComp = compMap.get(w.from.compId);
      const toComp = compMap.get(w.to.compId);
      if (!fromComp || !toComp) {
        return { valid: false, error: `Wire "${w.id}" references a missing component ID.` };
      }
      const fromSpec = COMPONENT_SPECS[fromComp.type];
      const toSpec = COMPONENT_SPECS[toComp.type];
      if (!Number.isInteger(w.from.pinIndex) || w.from.pinIndex < 0 || w.from.pinIndex >= fromSpec.outputs.length) {
        return { valid: false, error: `Wire "${w.id}" has an invalid source output pin index.` };
      }
      if (!Number.isInteger(w.to.pinIndex) || w.to.pinIndex < 0 || w.to.pinIndex >= toSpec.inputs.length) {
        return { valid: false, error: `Wire "${w.id}" has an invalid target input pin index.` };
      }
      const inputKey = `${w.to.compId}:${w.to.pinIndex}`;
      if (occupiedInputs.has(inputKey)) {
        return { valid: false, error: `Multiple incoming wires target input pin ${inputKey}.` };
      }
      occupiedInputs.add(inputKey);
      wireIds.add(w.id);
    }

    return { valid: true };
  }

  function applyImportedCircuit(data, options = {}) {
    const check = validateCircuitJson(data);
    if (!check.valid) {
      return { ok: false, error: check.error };
    }

    pauseSimulation();
    if (!options.silent) {
      pushUndoSnapshot();
    }

    components = data.components.map((c) => {
      const clamped = clampPosition(c.type, c.x, c.y);
      return {
        id: c.id,
        type: c.type,
        label: typeof c.label === 'string' && c.label.trim() ? c.label.trim() : COMPONENT_SPECS[c.type].defaultLabel,
        x: clamped.x,
        y: clamped.y,
        state: c.state ? 1 : 0,
        initialState: c.initialState ? 1 : 0,
        period: c.type === 'CLOCK' ? Math.max(1, parseInt(c.period, 10) || 2) : 2
      };
    });

    signalBuffer = {};
    for (const c of components) {
      signalBuffer[c.id] = c.state ? 1 : 0;
    }

    wires = data.wires.map((w) => ({
      id: w.id,
      from: { compId: w.from.compId, pinIndex: w.from.pinIndex },
      to: { compId: w.to.compId, pinIndex: w.to.pinIndex },
      value: signalBuffer[w.from.compId] ? 1 : 0
    }));

    tickCount = data.simulation && Number.isInteger(data.simulation.tickCount) && data.simulation.tickCount >= 0
      ? data.simulation.tickCount
      : 0;
    if (data.simulation && Number.isFinite(data.simulation.tickRate)) {
      setTickRate(data.simulation.tickRate);
    }

    activePreset = typeof data.preset === 'string' ? data.preset : null;
    selectedCompId = null;
    selectedWireId = null;
    wiringFrom = null;
    placingType = null;
    timingHistory = [];

    // Advance ID counters strictly past all imported IDs to guarantee zero collisions
    syncIdCounters();
    updateWireStates();
    detectInvalidSrStates();
    recordTimingSample(true);
    updateModeUI();
    updateProjectLabel();
    renderCircuit();
    fitCircuitToView();
    saveToLocalStorage();

    return { ok: true };
  }

  function exportCircuitJson() {
    const payload = JSON.stringify(serializeCircuit(), null, 2);
    const blob = new Blob([payload], { type: 'application/json' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    const slug = (activePreset || 'custom-circuit').replace(/[^a-z0-9-_]+/gi, '-').toLowerCase();
    a.href = url;
    a.download = `gatecraft-${slug}.json`;
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    showToast(`Exported gatecraft-${slug}.json`, 'success');
  }

  /* ------------------------------------------------------------------------
     localStorage Persistence (Graceful Recovery on Corrupted Data)
     ------------------------------------------------------------------------ */
  function saveToLocalStorage() {
    try {
      window.localStorage.setItem(STORAGE_KEY, JSON.stringify(serializeCircuit()));
    } catch (err) {
      // Storage quota or privacy mode restriction; keep app functional
    }
  }

  function loadInitialWorkspace() {
    let raw = null;
    try {
      raw = window.localStorage.getItem(STORAGE_KEY);
    } catch (err) {
      loadPreset('half-adder', { silent: true });
      return;
    }

    // First visit only -> show Half Adder preset
    if (raw === null) {
      loadPreset('half-adder', { silent: true });
      return;
    }

    try {
      const parsed = JSON.parse(raw);
      const res = applyImportedCircuit(parsed, { silent: true });
      if (!res.ok) {
        throw new Error(res.error);
      }
      showToast('Restored saved workspace');
    } catch (err) {
      showToast('Saved workspace data was corrupted — loaded safe Half Adder preset.', 'warning');
      try {
        window.localStorage.removeItem(STORAGE_KEY);
      } catch (_) {}
      loadPreset('half-adder', { silent: true });
    }
  }

  /* ------------------------------------------------------------------------
     Event Listeners Wiring
     ------------------------------------------------------------------------ */
  function bindEvents() {
    // Simulation controls
    el.btnPlay.addEventListener('click', startSimulation);
    el.btnPause.addEventListener('click', pauseSimulation);
    el.btnStep.addEventListener('click', () => {
      pauseSimulation();
      stepSimulation();
    });
    el.btnReset.addEventListener('click', resetSimulation);

    el.speedSlider.addEventListener('input', (ev) => {
      setTickRate(ev.target.value);
      saveToLocalStorage();
    });

    // History controls
    el.btnUndo.addEventListener('click', undo);
    el.btnRedo.addEventListener('click', redo);

    // Import / Export / Clear
    el.btnExport.addEventListener('click', exportCircuitJson);
    el.btnImport.addEventListener('click', () => {
      el.importFileInput.value = '';
      el.importFileInput.click();
    });
    el.importFileInput.addEventListener('change', (ev) => {
      const file = ev.target.files && ev.target.files[0];
      if (!file) return;
      const reader = new FileReader();
      reader.onload = () => {
        try {
          const parsed = JSON.parse(String(reader.result));
          const result = applyImportedCircuit(parsed);
          if (!result.ok) {
            showToast(`Import rejected: ${result.error}`, 'error');
          } else {
            showToast(`Imported ${components.length} components and ${wires.length} wires`, 'success');
          }
        } catch (err) {
          showToast('Import rejected: file is not valid JSON.', 'error');
        }
      };
      reader.onerror = () => showToast('Failed to read selected file.', 'error');
      reader.readAsText(file);
    });

    el.btnClear.addEventListener('click', () => {
      el.clearModal.classList.remove('hidden');
    });
    el.btnClearCancel.addEventListener('click', () => {
      el.clearModal.classList.add('hidden');
    });
    el.btnClearConfirm.addEventListener('click', () => {
      el.clearModal.classList.add('hidden');
      clearBoard();
    });
    el.clearModal.addEventListener('click', (ev) => {
      if (ev.target === el.clearModal) el.clearModal.classList.add('hidden');
    });

    // Presets
    document.querySelectorAll('.preset-btn').forEach((btn) => {
      btn.addEventListener('click', () => {
        loadPreset(btn.dataset.preset);
        el.leftSidebar.classList.remove('is-open');
      });
    });

    // Responsive sidebar toggles
    el.btnToggleLeft.addEventListener('click', () => {
      el.leftSidebar.classList.toggle('is-open');
      el.rightSidebar.classList.remove('is-open');
    });
    el.btnToggleRight.addEventListener('click', () => {
      el.rightSidebar.classList.toggle('is-open');
      el.leftSidebar.classList.remove('is-open');
    });

    // Timing panel collapse toggle
    el.btnToggleTiming.addEventListener('click', () => {
      const collapsed = el.timingPanel.classList.toggle('is-collapsed');
      el.btnToggleTiming.setAttribute('aria-expanded', String(!collapsed));
    });

    // Mode banner cancel
    el.modeBannerCancel.addEventListener('click', cancelActiveModes);

    // Zoom controls
    el.btnZoomIn.addEventListener('click', () => zoomAt(1.18));
    el.btnZoomOut.addEventListener('click', () => zoomAt(1 / 1.18));
    el.btnZoomReset.addEventListener('click', fitCircuitToView);

    el.viewport.addEventListener('wheel', (ev) => {
      if (!ev.ctrlKey && !ev.metaKey) return;
      ev.preventDefault();
      zoomAt(ev.deltaY < 0 ? 1.1 : 1 / 1.1, ev.clientX, ev.clientY);
    }, { passive: false });

    // Drag-and-drop placement from palette onto viewport
    el.viewport.addEventListener('dragover', (ev) => {
      ev.preventDefault();
      ev.dataTransfer.dropEffect = 'copy';
    });
    el.viewport.addEventListener('drop', (ev) => {
      ev.preventDefault();
      const type = ev.dataTransfer.getData('text/plain');
      if (!VALID_TYPES.has(type)) return;
      const world = screenToWorld(ev.clientX, ev.clientY);
      createComponent(type, world.x, world.y);
      showToast(`Placed ${COMPONENT_SPECS[type].title}`);
    });

    // Click empty grid to place component, deselect, or pan
    el.viewport.addEventListener('pointerdown', (ev) => {
      if (ev.target.closest('.comp-node') || ev.target.closest('.wire-group')) return;

      if (placingType && ev.button === 0) {
        const world = screenToWorld(ev.clientX, ev.clientY);
        createComponent(placingType, world.x, world.y);
        placingType = null;
        updateModeUI();
        return;
      }

      if (wiringFrom && ev.button === 0) {
        cancelActiveModes();
        return;
      }

      // Deselect & begin panning
      if (ev.button === 0 || ev.button === 1) {
        if (selectedCompId || selectedWireId) {
          selectedCompId = null;
          selectedWireId = null;
          renderComponents();
          renderWires();
          renderInspector();
        }
        dragState = {
          mode: 'pan',
          startClientX: ev.clientX,
          startClientY: ev.clientY,
          startViewX: view.x,
          startViewY: view.y
        };
        el.viewport.classList.add('is-panning');
      }
    });

    window.addEventListener('pointermove', handlePointerMove);
    window.addEventListener('pointerup', handlePointerUp);
    window.addEventListener("pagehide", saveToLocalStorage);
    window.addEventListener('resize', () => {
      renderTimingDiagram();
    });

    // Keyboard shortcuts
    window.addEventListener('keydown', (ev) => {
      const tag = ev.target && ev.target.tagName ? ev.target.tagName.toLowerCase() : '';
      const isTyping = tag === 'input' || tag === 'textarea' || tag === 'select';

      if (ev.key === 'Escape') {
        if (!el.clearModal.classList.contains('hidden')) {
          el.clearModal.classList.add('hidden');
          return;
        }
        if (placingType || wiringFrom) {
          cancelActiveModes();
          return;
        }
        if (selectedCompId || selectedWireId) {
          selectedCompId = null;
          selectedWireId = null;
          renderCircuit();
        }
        return;
      }

      if (isTyping) return;

      // Undo / Redo
      if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === 'z') {
        ev.preventDefault();
        if (ev.shiftKey) redo();
        else undo();
        return;
      }
      if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === 'y') {
        ev.preventDefault();
        redo();
        return;
      }

      if (ev.key === 'Delete' || ev.key === 'Backspace') {
        if (selectedCompId) {
          ev.preventDefault();
          deleteComponent(selectedCompId);
        } else if (selectedWireId) {
          ev.preventDefault();
          deleteWire(selectedWireId);
        }
        return;
      }

      if (ev.key === ' ') {
        ev.preventDefault();
        if (isRunning) pauseSimulation();
        else startSimulation();
        return;
      }

      if (ev.key.toLowerCase() === 's' && !ev.ctrlKey && !ev.metaKey) {
        ev.preventDefault();
        pauseSimulation();
        stepSimulation();
        return;
      }

      if (ev.key.toLowerCase() === 'r' && !ev.ctrlKey && !ev.metaKey) {
        ev.preventDefault();
        resetSimulation();
        return;
      }

      if (ev.key === '+' || ev.key === '=') {
        ev.preventDefault();
        zoomAt(1.18);
      } else if (ev.key === '-') {
        ev.preventDefault();
        zoomAt(1 / 1.18);
      } else if (ev.key === '0') {
        ev.preventDefault();
        fitCircuitToView();
      }
    });
  }

  /* ------------------------------------------------------------------------
     Bootstrap & Public Testing/Inspection API
     ------------------------------------------------------------------------ */
  function init() {
    populatePalette();
    bindEvents();
    setTickRate(4);
    loadInitialWorkspace();
    updateHistoryButtons();
    applyViewTransform();
    window.requestAnimationFrame(() => fitCircuitToView());
  }

  window.GateCraft = {
    // Core simulation functions
    evaluateGate,
    stepSimulation,
    startSimulation,
    pauseSimulation,
    resetSimulation,
    updateWireStates,
    renderCircuit,
    setTickRate,

    // Editing & presets
    createComponent,
    deleteComponent,
    createWire,
    deleteWire,
    toggleInputComponent,
    clearBoard,
    loadPreset,
    undo,
    redo,

    // Serialization & validation
    serializeCircuit,
    validateCircuitJson,
    applyImportedCircuit,
    generateNextId,
    syncIdCounters,
    fitCircuitToView,

    // State accessors for verification
    getState: () => ({
      components: components.map((c) => ({ ...c })),
      wires: wires.map((w) => ({ ...w, from: { ...w.from }, to: { ...w.to } })),
      signalBuffer: { ...signalBuffer },
      tickCount,
      tickRate,
      isRunning,
      activePreset,
      undoCount: undoStack.length,
      redoCount: redoStack.length,
      timingCount: timingHistory.length,
      invalidSrMessage,
      feedbackLoops: countFeedbackLoops()
    })
  };

  init();
})();
