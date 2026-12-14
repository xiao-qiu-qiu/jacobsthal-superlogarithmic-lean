# A Superlogarithmic Saving for Jacobsthal's Function (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [Paper PDF (21 pages)](paper/jacobsthal_paper.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md) · [Independent Verifications](verifications/SUMMARY.md)

An unconditional **Lean 4.36.0** formalization and self-contained paper proving a superlogarithmic saving over the quadratic upper bound for **Jacobsthal's function** $h(k)$ over arbitrary sets of at most $k$ distinct primes.

---

## Main Result

For a positive integer $n$, let $j(n)$ denote the least positive integer such that every $j(n)$ consecutive integers contain at least one integer coprime to $n$. Let $\omega(n)$ be the number of distinct prime factors of $n$, and set

$$
h(k) = \sup_{\substack{n \ge 1 \\ \omega(n) \le k}} j(n).
$$

**Theorem.** There exist absolute constants $c, C > 0$ such that for all sufficiently large $k$ (and hence, after enlarging $C$, for all $k \ge 3$),

$$
h(k) \le C k^2 \exp\!\big(-c(\log\log k)^2\big).
$$

In particular, for **every** fixed real exponent $D > 0$,

$$
\lim_{k \to \infty} \frac{h(k)\,(\log k)^D}{k^2} = 0.
$$

### Comparison with Prior Public Bounds

All bounds below hold uniformly over arbitrary sets of at most $k$ distinct primes (natural logarithms throughout):

| Reference | Date | Uniform Upper Bound for $h(k)$ | Formalization |
|---|---|---|---|
| H. Iwaniec | 1978 | $O\big(k^2 (\log k)^2\big)$ | Paper |
| OpenAI (Theorem 1.1) | 2026-09-25 | $O\big(k^2 / (\log\log(3k))^2\big)$ | Lean 4 |
| R. Banthia (`PALOMAR-2026-12-04-000091`) | 2026-12-04 | $O\big(k^2 / (\log k)^{1/8}\big)$ | Lean 4 |
| **This repository** | **2026-12-14** | **$O\big(k^2 \exp(-c(\log\log k)^2)\big)$** | **Lean 4.36.0** |

---

## Formal Statement (No Custom Definitions Required)

In [`lean/JacobsthalUnconditional.lean`](lean/JacobsthalUnconditional.lean), the direct integer-interval theorem `Jacobsthal.interval_saving` is stated purely in terms of standard Lean 4 and Mathlib primitives (`Nat.primeFactors.card`, `Int.gcd`, `Real.log`, `Real.exp`, `Filter.atTop`):

```lean
theorem interval_saving : ∃ rate constant : ℝ, 0 < rate ∧ 0 < constant ∧
    ∀ᶠ budget : ℕ in atTop, ∀ modulus : ℕ, modulus ≠ 0 → modulus.primeFactors.card ≤ budget →
      ∀ start : ℤ, ∃ point : ℕ,
        (point : ℝ) < constant * ((budget : ℝ) ^ 2 * exp (-rate * log (log budget) ^ 2)) ∧
          Int.gcd (start + point) modulus = 1
```

Three companion unconditional theorems are exported alongside it:
- `Jacobsthal.h2 : Jacobsthal.Target` — $h(k) \le C k^2 \exp(-c(\log\log k)^2)$ eventually;
- `Jacobsthal.superlog (power : ℝ)` — $h(k)(\log k)^{\text{power}} / k^2 \to 0$ for every fixed real `power`;
- `Jacobsthal.jacobsthal_eq_sup (budget : ℕ)` — confirms that `jacobsthal k` equals $\sup_{\omega(n)\le k} j(n)$ (with nonemptiness witnessed unconditionally by `elementary_upper` in `lean/JacobsthalBase.lean`).

*(Note: in Lean 4, function application binds tighter than `^`, so `log (log budget) ^ 2` parses as $(\log\log k)^2$, independently confirmed by `Jacobsthal.superlog`.)*

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

You do **not** need Mathlib, Lake, or any multi-gigabyte cache to verify the entire proof independently. Download `Jacobsthal-H2-2026-12-14-proof.zip` (128 MB) from the **GitHub Release (`v1.0.0`)** assets, unzip `h2-export.jsonl` (790,824,445 bytes, 66,545 theorem records), and run with official **Lean 4.36.0** and Python 3:

```bash
python verify/Replay-H2.py path/to/h2-export.jsonl \
  --sha256 746f3912ae9a12fb509064a4b173df25ce8e02ebaab31a3008161006b27fb490 \
  --bin /path/to/lean-4.36.0/bin
```

Expected verified output (exit code `0`):
- `SHA256 746f3912ae9a12fb509064a4b173df25ce8e02ebaab31a3008161006b27fb490`
- `66545 theorem entries including Jacobsthal.h2, Jacobsthal.superlog, Jacobsthal.interval_saving, Jacobsthal.jacobsthal_eq_sup`
- `Axioms Classical.choice, Quot.sound, propext`
- `Lean default kernel accepts the solution`

See [`verify/AGENT_VERIFY_GUIDE.md`](verify/AGENT_VERIFY_GUIDE.md) for a complete verification checklist (including automated AI-agent verification instructions).

---

## Verification Summary

- **Local proof corpus**: 353 local proof modules (+ `JacobsthalAudit.lean`), 1,408 explicit `theorem`/`lemma` declarations (2,592 theorem declarations including compiler-generated auxiliaries), zero `sorry`, zero `admit`, zero custom axioms.
- **Cache-free rebuild**: All 353 local proof files passed single-process merged compilation against freshly rebuilt external dependencies with no prior `Jacobsthal*.olean` files loaded.
- **Cross-platform independent replays (5 total)**: Passed `leanchecker --from-export` in an empty environment on the author's machine plus **4 independent third-party verifications** (1× macOS Apple Silicon with independent 2,078-declaration AST comparison; 3× Windows x64 including negative control testing rejecting an invalid proof term and 6-point top-level definition review). Full details in [`verifications/SUMMARY.md`](verifications/SUMMARY.md).

---

## Repository Layout

```text
├── paper/
│   ├── jacobsthal_paper.pdf        # 21-page self-contained English manuscript
│   └── jacobsthal_paper.tex        # LaTeX source
├── lean/                           # All 354 Lean 4.36.0 source files + build/audit scripts
├── verify/
│   ├── Replay-H2.py                # Python stdlib SHA-256 + axiom + leanchecker replay script
│   ├── AGENT_VERIFY_GUIDE.md       # Step-by-step independent verification guide
│   └── SHA256SUMS.txt              # Checksums of release artifacts
├── verifications/
│   └── SUMMARY.md                  # Summary of 5 cross-platform independent verifications
├── LICENSE                         # Apache-2.0
├── README.md
└── README_zh.md
```

*(The 128 MB offline proof bundle `Jacobsthal-H2-2026-12-14-proof.zip` is distributed via GitHub Releases rather than tracked directly in Git.)*

---

## Scope and Honest Boundaries

1. **Non-effective constants in the Lean proof**: Because `lean/JacobsthalPageChoice.lean` invokes `siegel_zero_bound` (Siegel's theorem at exponent $1/2$) from the underlying library, the Lean-certified constants $c, C$ and threshold $k_0$ are **non-effective**. Appendices A–B of [`paper/jacobsthal_paper.pdf`](paper/jacobsthal_paper.pdf) outline an effective paper route avoiding ineffective Siegel bounds.
2. **No fixed power saving**: The saving $\exp(-c(\log\log k)^2)$ beats every fixed $(\log k)^D$, but does not yield $O(k^{2-\delta})$ for any fixed $\delta > 0$.
3. **Peer review**: Lean kernel checking guarantees formal logical validity from the three standard axioms; external mathematical peer review and priority checks remain open and welcome.

---

## AI Contribution Statement & Acknowledgements

> This work was conducted through human–AI collaboration. The core mathematical proof, including its exploration, derivation, refinement, and formalization in Lean 4, was developed **primarily by AI systems** (Dots and Codex, GPT-6.3-Astra). **Gemini 4 Neon** (via Antigravity) assisted with independent top-level statement/axiom checks, verification-kit packaging, literature/manuscript updates, the Chinese edition, and repository organization. The human author was responsible for problem selection, research direction, workflow orchestration, coordination of independent verification, academic integrity review, and manuscript preparation, and assumes responsibility for the published results.

**Upstream & Community Acknowledgements:**
- **Lean 4.36.0** and **Mathlib** (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- **[Goldbach proof repository](https://github.com/CGandGameEngineLearner/goldbach-proofs)** (commit `db8f5430ed530c5e27ef5c3cd4e66cd443203cff`), and in particular **`lixiang90`**'s formalizations ([`AnalyticNumberTheory-Lean`](https://github.com/lixiang90/AnalyticNumberTheory-Lean), `MontgomeryVaughan1973ExplicitBrunTitchmarsh`, and `Conjectures.Erdos.EpsMrtMajorArc.P008`), which provided the upstream sieve, Mertens, PNT, Page, explicit-formula, and Siegel modules.
- **Independent Verifiers**: Many thanks to the four independent verifiers who ran cross-platform offline replays, AST comparisons, negative control checks, and literature reviews:
  - [@maoyz-mingrilihuayimeng](https://github.com/maoyz-mingrilihuayimeng) (macOS Apple Silicon — offline replay & 2,078-declaration serialized-AST comparison)
  - [@Lmiaowo](https://github.com/Lmiaowo) (Windows x64 — offline replay & negative control check)
  - [@d4clvt](https://github.com/d4clvt) (Windows x64 — offline replay & 6-point top-level definition review)
  - [@HMS-Renown](https://github.com/HMS-Renown) (Windows 11 x64 — offline replay, source scan, & literature review flagging R. Banthia's December 4, 2026 bound)
