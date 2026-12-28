# Proofs

A Lean 4 model of how the latest revision is raised, from Sungma's note [The latest revision waits for writes under way](https://github.com/dzong-labs/Sungma/blob/main/docs/notes/the-latest-revision-waits-for-writes-under-way.md), and proofs of the parts of P4, P5 and P6 of [the assume-guarantee note](../docs/write-assume-guarantee.md) that it gives. Nothing here is about the code.

| File | Holds |
|------|-------|
| `SungmaWrite/Protocol.lean` | The state, one step for each atomic action of the note, the invariant, and the guarantees. |
| `SungmaWrite/ProtocolCases.lean` | The note's three writers as a run, a write that is stored, acknowledged and passed, and, for each rule of `Rules`, a run of the protocol without it that goes wrong. |

## What is modelled

- The start is no writers, no writes, and a latest revision behind actual time.
- Any number of processes and writes, with any interleaving of the steps. No step is ever forced, so a process may stop anywhere.
- Actual time only goes forward. A clock reading gives an `earliest` at or before it, and a stamp's revision is at or after it, and both are otherwise arbitrary (WA1).
- A process is apart from the ids it joins under. A write keeps the id it was stamped under.
- No two requests to join carry the same id, unless one is a copy of the other. A process that restarts is a new process with a new id.
- Requests to join, tries and requests to raise stay in the state once sent, so the store may act on them late, out of order, many times or never. A closed number stays too, and a raiser may take any one of them.
- Stamping a write and putting it on the list under way are one step. Working out a closed number, and raising, read the clock and then the list in separate steps.
- A try is stored only if, in the same step, its id is on the list of writers (WA2) and the write isn't barred. A write is barred for good by a step that may happen at any time, which stands for a namespace version that moved on, an aborted write id and a write too large to store.
- A write leaves the list under way once it is stored, or once a try of it was refused for a reason that never changes back. A refusal for a reason that can pass may happen to any try, and settles nothing.
- The store compares and writes the latest revision in one step.
- Anyone removes any writer at any time, so safety doesn't rest on the limit, which isn't modelled.
- Setup is an ordinary writer.

## Guarantees

| Theorem | Says |
|---------|------|
| `no_store_at_or_before_latest` | P6: no step stores a write at or before the latest revision that wasn't stored already. |
| `view_at_latest_never_changes` | P6: what is stored at or before a revision that has been the latest never changes. |
| `latest_closed` | P6: the latest revision is before actual time, and every write stamped at or before it is stored, barred, or has its id off the list. |
| `latest_never_goes_down` | P6: the latest revision never goes down. |
| `acked_is_readable` | P5: an acknowledged write is stored, and the latest revision has reached its revision. |
| `later_write_takes_later_revision` | P4: a write stamped after another was acknowledged takes a later revision. |
| `settled_is_final` | A write that has left every list under way is stored, or never will be. |

An acknowledgement is a step that is taken only when the write is stored and the latest revision has reached it, as the note says. What `acked_is_readable` adds is that both stay true.

## Where the model allows more

The proofs hold for runs the note rules out, as well as those it allows.

- A closed number is any number below both the `earliest` read and everything on the list under way, not only the highest such, and needn't go up.
- A raise is any number below the raiser's `earliest` and at or below some number of each writer on the list it read.
- Any process may raise, not only writers.
- A process may join again while it has a place, and take up an id it had before.

## Not covered

- P7. Nothing is proved about progress: that a write is ever settled or acknowledged, that the latest revision ever rises, or that no writer can halt the others.
- The limit, and the database's copy of a writer's number apart from the numbers published.
- That a write is stored whole or not at all, and what a view holds (the rest of P4). A write is one item here.
- Namespace versions, beyond that a write can be barred.
- A writer's clock that faults (WA1 is assumed of every reading).
- Who may publish, and that nobody else writes (WA5).
- Current reads (WA3) are taken as given: the list of writers is read as it is at that step, and in one step.
- The code.

## Build

Install [elan](https://github.com/leanprover/elan), which installs the Lean version `lean-toolchain` names, then:

```sh
cd proofs
lake build --wfail
```

`--wfail` turns warnings into errors, so a `sorry` fails the build. `SungmaWrite.lean` imports every module.
