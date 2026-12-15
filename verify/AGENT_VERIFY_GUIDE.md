# Independent Verification Guide — Jacobsthal H2 `v2.0.0` (No-Siegel Effective Upgrade)

This guide explains how to independently verify **`v2.0.0`** of the Lean 4.36.0 proof of Jacobsthal's function $h(k) \le C_k k^2 \exp(-2^{-10^{140}}(\log\log k)^2)$ — including verifying **zero Siegel / Siegel–Walfisz / Page dependencies** — without trusting any author-supplied executables or Lake caches.

---

## Fast-Track Verification (Offline Kernel Replay — Recommended)

### Prerequisites
- **Python 3.10+** (standard library only)
- Official **Lean 4.36.0** release (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) — download from https://github.com/leanprover/lean4/releases/tag/v4.36.0 or install via `elan toolchain install leanprover/lean4:v4.36.0`.
- `Jacobsthal-H2-effective-2026-12-15-kernel.zip` (121.5 MB, binary-free cross-platform bundle, SHA-256 `2318fdcf715413e6e83b78d5bb26ad6f3ddb46bcfc72d201c7942b9177aa08e5`) from **GitHub Release (`v2.0.0`)** or the friend verification kit.

### Step 1: Unzip and Verify `SHA256SUMS.txt` + Inspect + Kernel Replay

Unzip `Jacobsthal-H2-effective-2026-12-15-kernel.zip` into a clean directory, then run:

```bash
python -B Replay.py --checker /path/to/lean-4.36.0/bin/leanchecker
```

*(Quick structural, SHA-256, zero-Siegel, and axiom inspection without Lean installed: `python -B Replay.py --inspect-only`.)*

### Step 2: Check Expected Output (Exit Code `0`)

1. `SHA256 59d7f0d6aa3a01b2884b9773a5ee2fa55996476eb45b57f467e6064fc4529eba` (`proof.jsonl`, 788,897,620 bytes)
2. `Declarations: 85750` (including 66,440 theorems, 3 axioms)
3. All 10 exported roots present: `Jacobsthal.h2`, `Jacobsthal.superlog`, `Jacobsthal.interval_saving`, `Jacobsthal.jacobsthal_eq_sup`, `Jacobsthal.fixed_rate_all`, `Jacobsthal.explicit_rate`, `Jacobsthal.all_k`, `Jacobsthal.all_intervals`, `Jacobsthal.numeric_bound`, `Jacobsthal.numeric_intervals`
4. `Axioms: Classical.choice, Quot.sound, propext`
5. `Required dependencies: 45. Excluded declarations: 0.` (explicitly verifying that zero Siegel, Siegel–Walfisz, or Page declarations appear anywhere in the exported closure!)
6. `Lean default kernel accepts the solution`

### Step 3: Independent Anti-Cheating Checks (For AI Agents & Skeptical Reviewers)

If you are an AI agent verifying `v2.0.0` for a user, please also check and report:
1. **Static scan** across `src/*.lean` (and full `Jacobsthal-H2-effective-source.zip` if downloaded) for `\bsorry\b`, `\badmit\b`, `^\s*axiom\b`, `native_decide`, `@[implemented_by`, `@[extern`, `unsafe`, `ofReduceBool`, `trustCompiler` — confirm **0 hits**.
2. **Independent Siegel scan** on `proof.jsonl` name table (or via `Replay.py --inspect-only`): confirm `siegel_zero_bound`, `siegel_theorem`, `SiegelWalfisz`, and `PageRegion.page_theorem` are completely absent from the closure, while `Jacobsthal.Effective.zero_gap` and `Jacobsthal.Effective.compact_lower` ARE present.
3. **Top-level statement review** of `src/EffectiveNumeral.lean` (`Jacobsthal.numeric_intervals`): confirm it uses purely standard primitives (`Nat.primeFactors.card`, `Int.gcd`, `Real.log`, `Real.exp`), applies to all `1 ≤ budget`, and gives explicit exponent `1 / (2 : ℝ) ^ (10 ^ 140 : ℕ)`.
4. **Honest boundary confirmation**: note that `base : ℕ` (`T`) is existential in Lean (see `Provenance.md`), while the paper proves computability of all constants.
