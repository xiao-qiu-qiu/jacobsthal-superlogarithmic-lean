# Independent Verification Summary

## `v2.0.0` (No-Siegel Effective Upgrade — 2026-12-15)

Exported dependency closure: `proof.jsonl` (`788,897,620` bytes, SHA-256 `59d7f0d6aa3a01b2884b9773a5ee2fa55996476eb45b57f467e6064fc4529eba`, 85,750 declarations, 10 exported roots, 0 forbidden Siegel/Page entries, axioms strictly `{Classical.choice, Quot.sound, propext}`).

| # | Verifier | Platform | Lean 4.36.0 Replay | Checks Performed |
|---|---|---|---|---|
| 0 | Author | Windows x64 | ✅ Pass (`exit 0`, ×2) | Clean rebuild of 373 local modules (2,754 local theorems) + 101 trimmed external modules; BFS closure audit (`h2`: 84,608 decls; `numeric_intervals`: 84,660 decls; 0 forbidden Siegel/Page entries); empty-env `leanchecker --from-export` replay |

*(Independent third-party verifications of `v2.0.0` are open and warmly welcomed! The 4 third-party verifications below audited `v1.0.0` and do not automatically apply to `v2.0.0`.)*

---

## `v1.0.0` (Initial Unconditional Release — 2026-12-14)

The `v1.0.0` exported dependency closure `h2-export.jsonl` (`790,824,445` bytes, SHA-256 `746f3912ae9a12fb509064a4b173df25ce8e02ebaab31a3008161006b27fb490`, 66,545 theorem entries) was replayed from an empty environment (`LEAN_PATH` unset, `LEAN_NUM_THREADS=1`) using official **Lean 4.36.0** (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) across **5 independent runs** (author + 4 independent verifiers):

| # | Verifier | Platform | Lean 4.36.0 Replay | Additional Independent Checks Performed |
|---|---|---|---|---|
| 0 | Author | Windows x64 | ✅ Pass (`exit 0`) | 353-module modular audit (`JacobsthalAudit.lean`, 2,592 decls), cache-free merged rebuild against freshly compiled external dependencies, empty-env kernel replay |
| 1 | [@maoyz-mingrilihuayimeng](https://github.com/maoyz-mingrilihuayimeng) | macOS · Apple Silicon | ✅ Pass (`exit 0`) | Recompiled top-level definitions independently (`Reference.lean`), exported `reference.jsonl`, and verified exact serialized-AST type match across all 4 targets and 2,078 related declarations |
| 2 | [@Lmiaowo](https://github.com/Lmiaowo) | Windows x64 | ✅ Pass (`exit 0`, 309.8s) | Parsed all 14,079,252 exported expressions directly; ran negative control test (`InvalidCheck` attempting `fun P : Prop => P` for `∀ P : Prop, P`) confirming `leanchecker` rejected it with `exit 1` |
| 3 | [@d4clvt](https://github.com/d4clvt) | Windows x64 (Python 3.14.6) | ✅ Pass (`exit 0`, ~143s) | Completed full 6-point top-level definition & quantifier review across `JacobsthalUnconditional.lean`, `JacobsthalBase.lean`, `JacobsthalIntervals.lean`, `JacobsthalScales.lean`, and paper scope check |
| 4 | [@HMS-Renown](https://github.com/HMS-Renown) | Windows 11 x64 (Python 3.13.14) | ✅ Pass (`exit 0`, 401.2s) | Verified all 353 local modules free of `sorry`/`admit`/`axiom`, verified export expression precedence of `log (log k)^2`, and performed literature check identifying R. Banthia's 2026-12-04 bound $O(k^2/(\log k)^{1/8})$ |
