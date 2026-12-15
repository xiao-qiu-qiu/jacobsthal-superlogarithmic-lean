# Jacobsthal 函数的超对数节省（Lean 4.36.0 — v2.0.0 无 Siegel 有效化升级）

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![No Siegel](https://img.shields.io/badge/Siegel%20定理-彻底移除%20(0%20项)-brightgreen.svg)](#v200-核心升级)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#验证摘要与诚实边界)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [English README](README.md) · [v2.0.0 有效化英文论文 PDF (11 页)](paper/effective_h2_paper.pdf) · [v2.0.0 中文译本 PDF (4 页)](paper/effective_h2_paper_zh.pdf) · [v1.0.0 原论文 PDF (21 页)](paper/jacobsthal_paper.pdf) · [依赖与有效性溯源 (Provenance.md)](Provenance.md) · [独立复验指南](verify/AGENT_VERIFY_GUIDE.md) · [第三方复核记录](verifications/SUMMARY.md)

本仓库包含 Jacobsthal 函数 $h(k)$ 超对数节省的无条件 **Lean 4.36.0** 形式化证明与自包含中英文论文。**`v2.0.0` 重大升级**彻底移除了 `v1.0.0` 对非有效 Siegel 定理及一致 Siegel–Walfisz 定理的依赖，改用紧支撑二次核初等证明实零距下界，并在 Lean 中形式化给出了对**全部 $k \ge 1$** 成立的显式数值指数 $c = 2^{-10^{140}}$。

---

## `v2.0.0` 核心升级

| 维度 | `v1.0.0`（2026-12-14） | `v2.0.0`（2026-12-15） |
|---|---|---|
| **Siegel / Siegel–Walfisz 依赖** | 使用了非有效 `siegel_zero_bound` | **彻底移除**（84,660 条传递依赖 BFS 审计：0 条禁项） |
| **实零距下界** | 非有效 $1-\beta \gg_\varepsilon f^{-\varepsilon}$ | **初等紧支撑二次核**：$1-\beta \ge \frac{1}{256 f\log^2(3f)} \ge \frac{1}{4096 f^2}$ |
| **超对数指数 $c$** | 存在性常数 | **Lean 内显式数值**：$c = 2^{-10^{140}}$（`numeric_intervals`） |
| **适用范围** | 充分大 $k$（`∀ᶠ k in atTop`） | **全部 $k \ge 1$**（$k \ge T$ 系数为 $1$，$k < T$ 为 $4^T+1$） |
| **导出顶层根** | 4 个根 | **10 个根**（完整保留原 4 个接口 + 6 条全范围/显式指数定理） |
| **统一门槛 $T$** | 存在性 | Lean 中仍为存在性（纸笔论文给出可计算配方，见下方诚实边界） |

---

## 推荐复核的顶层定理（零自定义定义）

在 [`lean/src/EffectiveNumeral.lean`](lean/src/EffectiveNumeral.lean) 中，`Jacobsthal.numeric_intervals` 仅用标准 Lean 4 与 Mathlib 原语陈述，对所有 $k \ge 1$、$\omega(n) \le k$、任意起点 $a \in \mathbb{Z}$ 给出互素偏移 $j \ge 0$ 满足

$$
j < C_k\,k^2 \exp\!\left(-2^{-10^{140}}(\log\log k)^2\right), \qquad C_k = \begin{cases} 1, & k \ge T, \\ 4^T + 1, & k < T. \end{cases}
$$

原有 `v1.0.0` 的全部 4 条接口（`Jacobsthal.h2`、`superlog`、`interval_saving`、`jacobsthal_eq_sup`）原样保留并在无 Siegel 基础上重新证明。

---

## `v2.0.0` 离线一键内核复验（无需 Mathlib / Lake）

从 **GitHub Release (`v2.0.0`)** 下载无二进制跨平台内核包 `Jacobsthal-H2-effective-2026-12-15-kernel.zip`（121.5 MB），解压到空目录后，用您本机的官方 **Lean 4.36.0** 与 Python 3.10+ 运行：

```bash
python -B Replay.py --checker /path/to/lean-4.36.0/bin/leanchecker
```

（未装 Lean 时也可先运行 `python -B Replay.py --inspect-only` 独立检查 SHA-256、10 个根、45 个必达定理、0 条 Siegel 禁项与三项标准公理。）

成功标志：导出 SHA-256 为 `59d7f0d6aa3a01b2884b9773a5ee2fa55996476eb45b57f467e6064fc4529eba`，`Required dependencies: 45. Excluded declarations: 0.`，`Axioms: Classical.choice, Quot.sound, propext`，以及 `Lean default kernel accepts the solution`（退出码 `0`）。

---

## 验证摘要与诚实边界

- **证明规模**：373 个本地模块（2,754 条本地定理声明）+ 101 个裁剪后的外部模块（移除 `SiegelTheorem` 与一致 `Siegel–Walfisz`）；零 `sorry`、零 `admit`、零自定义公理；传递公理严格为 `{propext, Classical.choice, Quot.sound}`。
- **有效性诚实边界**：零距下界与超对数指数 $c = 2^{-10^{140}}$ 均已在 Lean 内显式数值化；但统一门槛 $T = \max(4^{4^{64+6(i+1)}}, M_1, M_2, M_3)$ 中的三个上游宽度门槛 $M_1, M_2, M_3$ 在 Lean 中仍通过存在性（`eventually_atTop`）证得，尚未提取为十进制数字（详见 [`Provenance.md`](Provenance.md)）。
- **第三方复核适用范围**：[`verifications/SUMMARY.md`](verifications/SUMMARY.md) 中记录的 4 份第三方跨平台复核均针对 `v1.0.0` 导出文件，不自动适用于 `v2.0.0`；欢迎对 `v2.0.0` 进行新的独立复验！

---

## AI 贡献声明与致谢

> 本研究通过人机协作完成。核心数学证明（包括 `v1.0.0` 与 `v2.0.0` 无 Siegel 有效化升级）及 Lean 4 形式化**主要由 AI 系统（GPT-6.3-Astra，经由 Dots 与 Codex）完成**。**Gemini 4 Neon**（Antigravity）协助完成了反作弊与无 Siegel 审计、跨平台复验包封装、中英文论文修订与仓库整理。人类作者负责选题、工作流编排、独立复验协调与学术诚信审核，并对公开发布的成果承担责任。

感谢 **Lean 4.36.0**、**Mathlib**（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）、[Goldbach 证明仓](https://github.com/CGandGameEngineLearner/goldbach-proofs)（`db8f5430ed530c5e27ef5c3cd4e66cd443203cff`）、`lixiang90`（[`AnalyticNumberTheory-Lean`](https://github.com/lixiang90/AnalyticNumberTheory-Lean)），以及参与 `v1.0.0` 跨平台独立复验的四位核验者：[@maoyz-mingrilihuayimeng](https://github.com/maoyz-mingrilihuayimeng)、[@Lmiaowo](https://github.com/Lmiaowo)、[@d4clvt](https://github.com/d4clvt)、[@HMS-Renown](https://github.com/HMS-Renown)。
