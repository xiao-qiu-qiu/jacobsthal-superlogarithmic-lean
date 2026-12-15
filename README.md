# A Superlogarithmic Saving for Jacobsthal's Function (Lean 4 — v2.0.0 No-Siegel Effective Upgrade)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![No Siegel](https://img.shields.io/badge/Siegel%20Theorem-Removed%20(0%20entries)-brightgreen.svg)](#whats-new-in-v200)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [v2.0.0 Effective Paper PDF (11 pages)](paper/effective_h2_paper.pdf) · [v2.0.0 中文译本 PDF (4 pages)](paper/effective_h2_paper_zh.pdf) · [v1.0.0 Paper PDF (21 pages)](paper/jacobsthal_paper.pdf) · [Provenance & Audit](Provenance.md) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md) · [Independent Verifications](verifications/SUMMARY.md)

An unconditional **Lean 4.36.0** formalization and self-contained manuscript proving a superlogarithmic saving over the quadratic upper bound for **Jacobsthal's function** $h(k)$ over arbitrary sets of at most $k$ distinct primes — upgraded in **`v2.0.0`** to **completely eliminate Siegel's theorem** (and uniform Siegel–Walfisz) via a compactly supported elementary zero-gap kernel, with an explicit numerical exponent $c = 2^{-10^{140}}$ and full-range coverage for all $k \ge 1$.

---

## What's New in `v2.0.0`

| Feature | `v1.0.0` (2026-12-14) | `v2.0.0` (2026-12-15) |
|---|---|---|
| **Siegel / Siegel–Walfisz dependency** | Used `siegel_zero_bound` (non-effective) | **Completely removed** (0 forbidden entries across 84,660 BFS-audited declarations) |
| **Zero-gap lower bound** | Ineffective $1-\beta \gg_\varepsilon f^{-\varepsilon}$ | **Elementary compactly supported kernel**: $1-\beta \ge \frac{1}{256 f \log^2(3f)} \ge \frac{1}{4096 f^2}$ |
| **Superlogarithmic exponent $c$** | Existential | **Explicit numeral in Lean**: $c = 2^{-10^{140}}$ (`numeric_intervals`, `numeric_bound`) |
| **Range of $k$** | Eventually (`∀ᶠ k in atTop`) | **All $k \ge 1$** ($C_k = 1$ for $k \ge T$, $C_k = 4^T + 1$ for $k < T$) |
| **Exported roots** | 4 roots (`h2`, `superlog`, `interval_saving`, `jacobsthal_eq_sup`) | **10 roots** (all 4 original interfaces preserved + 6 all-$k$/explicit-rate theorems) |
| **Unified cutoff $T$** | Existential | Existential in Lean (computable recipe in paper; honest boundary below) |

---

## Main Result & Recommended Formal Statement

For a positive integer $n$, let $j(n)$ denote the least positive integer such that every $j(n)$ consecutive integers contain at least one integer coprime to $n$, and set $h(k) = \sup_{\omega(n) \le k} j(n)$.

In [`lean/src/EffectiveNumeral.lean`](lean/src/EffectiveNumeral.lean), the recommended top-level theorem `Jacobsthal.numeric_intervals` uses **only** standard Lean 4 and Mathlib primitives (`Nat.primeFactors.card`, `Int.gcd`, `Real.log`, `Real.exp`) — no custom definition of $h(k)$ needs to be trusted:

```lean
theorem numeric_intervals : ∃ base : ℕ, ∀ budget : ℕ, 1 ≤ budget →
    ∀ modulus : ℕ, modulus ≠ 0 → modulus.primeFactors.card ≤ budget →
    ∀ start : ℤ, ∃ point : ℕ,
      (point : ℝ) < (if base ≤ budget then 1 else 4 ^ base + 1 : ℝ) *
        ((budget : ℝ) ^ 2 * exp (-(1 / (2 : ℝ) ^ (10 ^ 140 : ℕ)) * log (log budget) ^ 2)) ∧
      Int.gcd (start + point) modulus = 1
```

All four original `v1.0.0` signatures (`Jacobsthal.h2`, `Jacobsthal.superlog`, `Jacobsthal.interval_saving`, `Jacobsthal.jacobsthal_eq_sup`) are preserved identically in [`lean/src/JacobsthalUnconditional.lean`](lean/src/JacobsthalUnconditional.lean) and re-proved without Siegel's theorem.

### Comparison with Prior Public Bounds

| Reference | Date | Uniform Upper Bound for $h(k)$ | Effective / No-Siegel | Formalization |
|---|---|---|---|---|
| H. Iwaniec | 1978 | $O\big(k^2 (\log k)^2\big)$ | Yes | Paper |
| OpenAI (Theorem 1.1) | 2026-09-25 | $O\big(k^2 / (\log\log(3k))^2\big)$ | Yes | Lean 4 |
| R. Banthia (`PALOMAR-2026-12-04-000091`) | 2026-12-04 | $O\big(k^2 / (\log k)^{1/8}\big)$ | — | Lean 4 |
| This repository (`v1.0.0`) | 2026-12-14 | $O\big(k^2 \exp(-c(\log\log k)^2)\big)$ | No (used Siegel) | Lean 4.36.0 (5 replays) |
| **This repository (`v2.0.0`)** | **2026-12-15** | **$C_k k^2 \exp(-2^{-10^{140}}(\log\log k)^2)$ ($\forall k \ge 1$)** | **No Siegel (explicit $c$, paper-effective)** | **Lean 4.36.0** |

---

## Offline Kernel Replay (`v2.0.0` — Zero Mathlib / Lake Needed)

Download the binary-free cross-platform kernel bundle `Jacobsthal-H2-effective-2026-12-15-kernel.zip` (121.5 MB) from **GitHub Release (`v2.0.0`)**, unzip it to an empty directory, and run with your own official **Lean 4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Python 3.10+:

```bash
python -B Replay.py --checker /path/to/lean-4.36.0/bin/leanchecker
```

*(Quick structural, checksum, axiom, and zero-Siegel check without Lean installed: `python -B Replay.py --inspect-only`.)*

Expected verified output (exit code `0`):
- `SHA256 59d7f0d6aa3a01b2884b9773a5ee2fa55996476eb45b57f467e6064fc4529eba` (`proof.jsonl`, 788,897,620 bytes, 85,750 declarations)
- All 10 exported roots present (`Jacobsthal.h2`, ..., `Jacobsthal.numeric_intervals`)
- `Axioms: Classical.choice, Quot.sound, propext`
- `Required dependencies: 45. Excluded declarations: 0.` (confirms 0 Siegel / Siegel–Walfisz / Page entries!)
- `Lean default kernel accepts the solution`

See [`verify/AGENT_VERIFY_GUIDE.md`](verify/AGENT_VERIFY_GUIDE.md) and [`Provenance.md`](Provenance.md) for full details.

---

## Verification Summary & Honest Boundaries

- **`v2.0.0` proof corpus**: 373 local modules (2,754 local theorem declarations including compiler-generated items) + 101 trimmed external modules (`SiegelTheorem` and uniform `Siegel–Walfisz` stripped). Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`; axioms strictly `{propext, Classical.choice, Quot.sound}`.
- **BFS dependency audit**: `Jacobsthal.h2` (84,608 decls, 42 required nodes) and `Jacobsthal.numeric_intervals` (84,660 decls, 46 required nodes) both contain **0 forbidden Siegel/Page declarations**.
- **Honest boundary on effectivity**: Both the elementary zero-gap lower bound and the superlogarithmic exponent $c = 2^{-10^{140}}$ are completely explicit numerals in Lean. However, the unified threshold $T = \max(4^{4^{64+6(i+1)}}, M_1, M_2, M_3)$ still relies on three upstream existential width thresholds $M_1, M_2, M_3$ proved unconditionally via `eventually_atTop` without a decimal numeral extractor (see [`Provenance.md`](Provenance.md)).
- **Independent verification scope**: The 4 third-party cross-platform verifications listed in [`verifications/SUMMARY.md`](verifications/SUMMARY.md) audited **`v1.0.0`** and do not automatically transfer to `v2.0.0`. Independent replays of `v2.0.0` are warmly welcomed!

---

## AI Contribution Statement & Acknowledgements

> This work was conducted through human–AI collaboration. The core mathematical proofs (both `v1.0.0` and the `v2.0.0` no-Siegel effective upgrade) and Lean 4 formalizations were developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex). **Gemini 4 Neon** (via Antigravity) assisted with independent auditing, binary-free cross-platform verification-kit packaging, manuscript editing, Chinese editions, and repository organization. The human author directed problem selection, workflow orchestration, coordination of independent verifications, and academic integrity review, and assumes responsibility for the published results.

**Upstream & Community Acknowledgements:**
- **Lean 4.36.0** and **Mathlib** (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **[Goldbach proof repository](https://github.com/CGandGameEngineLearner/goldbach-proofs)** (commit `db8f5430ed530c5e27ef5c3cd4e66cd443203cff`) and **`lixiang90`**'s [`AnalyticNumberTheory-Lean`](https://github.com/lixiang90/AnalyticNumberTheory-Lean), `MontgomeryVaughan1973ExplicitBrunTitchmarsh`, and `Conjectures.Erdos.EpsMrtMajorArc`.
- **`v1.0.0` Independent Verifiers**: [@maoyz-mingrilihuayimeng](https://github.com/maoyz-mingrilihuayimeng), [@Lmiaowo](https://github.com/Lmiaowo), [@d4clvt](https://github.com/d4clvt), and [@HMS-Renown](https://github.com/HMS-Renown).
