# M32: a C implementation, written and verified by Aristotle

Requested on 2026-10-30: "就在这个项目引入 c 版本的 这个项目的实现。包括 c 的底座。都让 Aristotle 来写。"

## Why Aristotle, and why C

- aristotlelib 3.1 rejects Lean-only projects. Probe project dcdf2ee8 returned: "Lean-only
  projects aren't supported right now as we focus on verified software and hardware".
- It verifies C, Verilog and, on some accounts, Rust.
  - C properties are either `c_function_no_ub` or natural-language statements.
  - Its proofs are Lean artifacts.
- The project therefore gets a C implementation of its executable objects, verified against the
  Lean definitions.

## Specification

- `c/README.md` gives the layout, the conventions (C11, no UB, checked `uint64_t` for ℕ, arenas,
  explicit limits) and the verification goals.
- `c/spec/CTSpec.lean` holds the reference definitions, copied verbatim from `Start/` into the
  namespace `CT`. It type-checks on its own with `import Mathlib` (Lean v4.33 here; Aristotle uses
  v4.34).

## Rounds

- Round 1 (M32-C-ROUND1): the base, the λ-calculus, Cobham terms, QBF.
- Later rounds: the machines (M32-C-MACHINES) and the register programs and oracle terms
  (M32-C-COBMT).
- M32-C-CI adds the C tests to CI.

## Round 1 result (Aristotle project 19976abc, run 6b89de8c, 2026-10-30)

The run took 08:02–11:00 UTC. It reports Parts A–D implemented and all 64 properties proved: the 48 we asked for
and 16 it added for its static helpers. None was refuted or left open.

**What the repository now holds**
- `c/include/ct/{base,lambda,cob,qbf}.h`, `c/src/{base,lambda,cob,qbf}.c`, `c/tests/test_{base,lambda,cob,qbf}.c`:
  Aristotle's files, byte for byte, except one test line (below).
- `c/PROOFS.md`: the statement and status of every property.
- `c/proofs/README.md`: Aristotle's note that the proof artifacts are kept internal.
- `c/ARISTOTLE_SUMMARY.md`: its report.
- The seven files of the specification commit (`Makefile`, `README.md`, `spec/CTSpec.lean`, …) came back
  unchanged; this was checked with `cmp`.

**Review done here**
- Every function was read against `c/spec/CTSpec.lean`:
  - `lift`; `subst` (it lifts `s` lazily, by `d` under `d` binders);
  - `size` (an index `i` counts `i + 1`); `church` (`f = var 1`, `x = var 0`);
  - the leftmost-outermost step (a redex at the root first, then the function, then the argument);
  - `Cob.eval`: `bRec` from the shortest suffix up, truncated to the length of the bound;
  - `QBF.eval`: quantifiers are a chain of bindings, which plays the role of `Function.update`.
- The code makes no system, file or network calls. It uses only `stdbool/stddef/stdint/stdio/stdlib/string`.
- `make -C c test`, with Apple clang 21 on arm64, `-std=c11 -Wall -Wextra -Werror -pedantic`:
  - all five test programs pass;
  - `test_lambda` reports that `PLUS 2 3` normalizes to `church 5` in 6 steps.
- The four test programs also pass under `-fsanitize=address,undefined`.
- The one change is in `tests/test_base.c`: `ct_arena_alloc(a, 16, 16, &q)` became
  `ct_arena_alloc(a, 16, _Alignof(max_align_t), &q)`.
  - `max_align_t` has alignment 16 on x86-64 Linux, the platform Aristotle assumed, but 8 on arm64 macOS.
  - With alignment 16 on arm64, the library correctly returns `CT_EINVAL`, and that test line failed 1000 times.

**Open (row M32-C-ROUND1-ARTIFACTS)**
- No proof artifact was returned, and every property's `artifact_paths` is empty. The verification is
  therefore Aristotle's report, not something we can re-check.
- The results are partial correctness: they say what holds if a function returns, not that it returns.
  Freedom from memory leaks is not claimed.

## Round 2 (submitted 2026-10-30)

**Scope: every executable definition of the development.** `c/README.md`, "Round 2", lists six parts
in order of priority, F to K: machines, programs and compilers, type checkers and normalizers, logic
and complexity, automata and star height, further programs. They cover 74 Lean modules, found by
searching `Start/` for definitions named like step functions, evaluators, interpreters, checkers,
compilers and decision procedures. The board rows are M32-C-MACHINES (F), M32-C-COBMT (G),
M32-C-TYPES (H), M32-C-COMPLEXITY (I), M32-C-AUTOMATA (J) and M32-C-FURTHER (K).

**Not in scope, because these are not programs.** This covers about 29,000 theorems, the 1,498
`noncomputable` definitions, the Rigidity modules (measure, randomness, ordinals, categories),
categories with attributes and realizability, and the functions the development proves
uncomputable.

**Reference sources.** The Lean sources were sent with the prompt instead of being restated by hand.
They are the 74 modules and their import closure in `Start/`: 443 modules, 8.8 MB, from `lean-v4.34`
at `ea40824`. Aristotle is asked to restate what it implements, verbatim, in `c/spec/<Part>.lean`.

**Submission**
- The first attempt failed at the transport level (`httpx.ReadError`). It uploaded 445 files in
  one request, and no task was created.
- The client also keeps only base names, so directories are lost on upload.
- The second attempt sent three files: `README.md`, `test_base.c`, and `ref-start-v434.tar.gz`
  (1.9 MB, which Aristotle is told to unpack into `ref/`). It created task `56a7f0de` of project
  `19976abc`.
- The prompt asks for parts F to K in order, each one implemented, tested and proved before the next.
  When the budget runs low, Aristotle is to stop and report which parts are done, partly done or not
  started. It is asked again to export the proofs, and in any case to give the Lean statement of
  every property under `proofs/statements/`.

## Round 2 result (task 56a7f0de, COMPLETE_WITH_ERRORS after 1 h 11 min)

The user sent two messages to the task from the Aristotle web page, and the task log shows both:
"credit 快用网了。尽量多写c代码，少证明吧。" and "把要求你写的c语言写完". Following them,
Aristotle put writing C ahead of proving, and stopped in part F.

**Delivered (merged here)**
- Seven modules, each with a header, a source and a test program: `krivine`, `cbv`, `lazy`,
  `leftmost`, `multitape`, `minsky`, `spacemachine`. Together they are about 1,700 lines of C.
- `PROOFS.md` covers rounds 1 and 2. It gives the status of each part, the round-2 properties
  F1–F32, and the definitions that are not implemented, each with its reason.
- `proofs/README.md` and `proofs/statements/README.md` state that neither the proofs nor the Lean
  statements can be exported.

**Not taken from the result**
- `spec/Machines.lean`, which was delivered empty. Aristotle says it restated the definitions and
  type-checked them, but kept the restatement internal.
- The uploaded archive and the top-level copy of `test_base.c`.
- `README.md` came back as the version we uploaded; the repository keeps its newer wording.

**Status**
- Part F is partly done:
  - written and tested: KrivineHeap, KrivineDecode, CbvMachine and CbvStepFn, LazyStepFn,
    DepthThreeModel, Minsky and SpaceMachine;
  - LeftmostRun is partial (`nstep` and `closure` only);
  - not started: MinskyCompile, KCMachine, the WL RAM model, BLC, Combinators and PCA.
- Parts G–K are not started.
- Of the 32 round-2 properties, F1–F2 (`ct_kclos_mk`, `ct_kenv_cons`) are proved and F3–F32 are open.
  None is refuted. The 64 round-1 properties are unchanged.

**Checked here**
- `make -C c test` with Apple clang on arm64 passes all eleven test programs under
  `-Wall -Wextra -Werror -pedantic`. The same eleven also pass under
  `-fsanitize=address,undefined -fno-sanitize-recover=all`.
- The code makes no system, file or network calls, and includes only standard headers.
- A spot check against Lean: `ct_leftmost_step_normal`, `nstep` and `closure` agree with
  `Lambda.step_normal` (Start/EvalSound.lean), `nstep` and `closure` (Start/LeftmostRun.lean).
- The other six modules were not read line by line against Lean. Their agreement with Lean rests on
  their tests until F3–F32 are proved or independently checked.

## Round 3 (task 3b6a35bc): stopped for lack of credit, no output

- The prompt asked for C first and proofs only after all C was written, in the order H, rest of
  F, G, I, J, K. It is in `../church-turing-scratch/ari-c/prompt-round3.txt`.
- After 1 h the task ended with status `OUT_OF_BUDGET`. The event log says: "This run stopped
  because your organization does not have enough Credits left."
- The downloaded project is the round-2 result unchanged. Every C, test and PROOFS.md file is
  byte-identical to `dd9db65`, so the work of the run was lost.
- Rows M32-C-TYPES, -COBMT, -COMPLEXITY, -AUTOMATA, -FURTHER and the open part of -MACHINES
  stay as they were after round 2. Continuing with Aristotle needs new credits.

## M32-C-CI: C tests in CI (2026-12-17)

`.github/workflows/lean_action_ci.yml` now has a `c-test` job (`ubuntu-latest`) that runs
`make -C c test` on every push and pull request; locally the same command passes all test
programs with `-std=c11 -Wall -Wextra -Werror -pedantic` (Apple clang, arm64 macOS).
