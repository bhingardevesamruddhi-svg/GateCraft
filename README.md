# GateCraft Lite

Build a logic circuit, advance it one tick at a time and watch signals propagate through the timing diagram. The workbench uses HTML, CSS, SVG and vanilla JavaScript. No dependencies or build step are required.

![Half Adder with B high, Sum high and Carry low](screenshots/half-adder.png)

## Run and explore

Run `python -m http.server 8001 --bind 127.0.0.1` in this directory and open http://localhost:8001. For static hosting, publish this directory with index.html at its root.

1. Choose Half Adder. Toggle A or B, then press Step twice. First the gates update, then the LEDs. Sum is A XOR B and Carry is A AND B. The Full Adder also takes Cin.
2. Drag a component onto the grid. Click an output pin followed by an input pin. One output can feed multiple inputs. Press Escape to cancel a connection.
3. Click a wire to remove it or select a component and press Delete. Undo and Redo track edits. Use Fit to recenter, or Ctrl/Cmd + wheel to zoom.
4. Use Play, Pause and the speed slider to explore feedback. Reset returns the simulation to tick zero while keeping switch positions. Export a JSON backup before replacing the board.

## Question 1 — What happens over two SR latch ticks?

![SR latch after a reset, hold and set sequence](screenshots/sr-latch.png)

In the SR preset, comp_1 is R and comp_2 is S. The two NOR gates are comp_3 (Q) and comp_4 (Q̄). Start with Q=1 and Q̄=0. Switch R to 1 and leave S at 0 for both ticks.

| Tick | prevStates (Q, Q̄) | comp_3 = NOR(R, Q̄) | comp_4 = NOR(Q, S) | nextBuffer (Q, Q̄) |
|---|---|---|---|---|
| 1 | 1, 0 | NOR(1, 0) = 0 | NOR(1, 0) = 0 | 0, 0 |
| 2 | 0, 0 | NOR(1, 0) = 0 | NOR(0, 0) = 1 | 0, 1 |

In script.js, `stepSimulation()` snapshots switch positions and buffered outputs in `prevStates`. For each pin, `incomingMap` identifies its source. An unconnected pin reads zero. `evaluateGate()` writes its result into `nextBuffer` via the evaluation loop. Only after all components finish does `signalBuffer = nextBuffer` commit the tick. Then `updateWireStates()` refreshes the wires. LEDs sample the preceding gate outputs, so step once more to see both LEDs settle.

If comp_4 read a freshly overwritten Q on tick 1, it would compute 1 immediately. Reversing the evaluation order would change the trace. Reading a snapshot preserves each stage's delay and avoids recursive feedback evaluation.

Release R to hold. Pulse S for at least two ticks and release it to set Q. Driving both inputs high forces both NOR outputs low. Releasing both together can produce alternating states in this ideal synchronous model. Assert one input alone to restore a valid state.

![Ring oscillator and its digital traces](screenshots/ring-oscillator.png)

## Question 2 — Deletion and ID reuse

Delete the Half Adder XOR gate. Its two input wires and the wire to Sum disappear, leaving three wires on the Carry branch. Five components remain, including the disconnected Sum LED.

`deleteComponent(compId)` calls `pushUndoSnapshot()`, filters both endpoints in `wires`, removes the component and deletes its entry in `signalBuffer`. It clears affected selection and wiring references, refreshes wire values and latch warnings, and updates the current timing sample. `renderCircuit()` rebuilds the SVG wires and nodes and refreshes the inspector, reference panel, statistics, timing diagram and simulation status. The edit is saved locally. A disconnected LED reads zero on the next tick.

`applyImportedCircuit()` calls `validateCircuitJson()` before replacing the board. `syncIdCounters()` advances component and wire counters past ordinary numeric suffixes. `generateNextId()` checks the combined set from `collectAllIds()` and skips occupied names. For example, after importing comp_42, a fresh counter starts at comp_43 or higher.

## JSON and persistence

`serializeCircuit()` exports version 1.0. Positions are board coordinates, pin indices start at zero, and signals use 0 or 1. CLOCK components also store period in ticks per half-cycle. Here is a minimal input wired to an LED.

```json
{
  "version": "1.0", "app": "GateCraft", "preset": null,
  "savedAt": "2026-12-20T12:00:00Z",
  "simulation": {"tickCount": 0, "tickRate": 4},
  "components": [
    {"id":"comp_1","type":"INPUT","label":"A","x":120,"y":200,"state":0,"initialState":0},
    {"id":"comp_2","type":"LED","label":"Out","x":400,"y":200,"state":0,"initialState":0}
  ],
  "wires": [
    {"id":"wire_1","from":{"compId":"comp_1","pinIndex":0},"to":{"compId":"comp_2","pinIndex":0},"value":0}
  ]
}
```

Import checks endpoint references, pin ranges and single-driver inputs. Wire levels are rebuilt from sources. Local storage is browser- and origin-specific. The board saves on edits, manual steps, pause, reset, page exit and every 30 running ticks. Import resumes paused with fresh timing history. Export does not include undo history or the viewport.

## Verification

Chromium checks exercised all four Half Adder and eight Full Adder combinations, latch reset/hold/set/hold, 1,000 ring oscillator ticks, XOR deletion, undo/redo, serialized circuit reimport, adding a gate after import and reload persistence. These checks used the app's JavaScript API. File-picker and touch interactions still need manual verification.
