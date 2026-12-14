# Jacobsthal 函数的超对数节省（Lean 4 无条件形式化）

> [English README](README.md) · [中文论文 PDF](paper/jacobsthal_paper_zh.pdf) · [英文论文 PDF（21 页）](paper/jacobsthal_paper.pdf) · [独立复验指南](verify/AGENT_VERIFY_GUIDE.md) · [跨平台独立复验汇总](verifications/SUMMARY.md)

本仓库包含 **Jacobsthal 函数** $h(k)$ 超对数节省上界的**无条件 Lean 4.36.0 形式化证明**、**354 份 Lean 源码**、**21 页英文论文**以及**零依赖离线内核回放工具**。

---

## 核心定理

对正整数 $n$，记 $j(n)$ 为使每段 $j(n)$ 个连续整数中必含至少一个与 $n$ 互素的整数的最小正整数，记 $\omega(n)$ 为 $n$ 的不同素因子个数，令

$$
h(k) = \sup_{\substack{n \ge 1 \\ \omega(n) \le k}} j(n).
$$

**主定理.** 存在绝对常数 $c, C > 0$，使得对一切充分大的自然数 $k$（适当放大 $C$ 后对一切 $k \ge 3$），

$$
h(k) \le C k^2 \exp\!\big(-c(\log\log k)^2\big).
$$

特别地，对**任意**固定实数 $D > 0$，均有

$$
\lim_{k \to \infty} \frac{h(k)\,(\log k)^D}{k^2} = 0.
$$

### 与公开上界的对比

以下所有上界均对**任意**至多 $k$ 个不同素数一致成立（全文为自然对数）：

| 文献 / 项目 | 日期 | 一致上界 | 形式化 |
|---|---|---|---|
| H. Iwaniec | 1978 | $O\big(k^2 (\log k)^2\big)$ | 纸笔 |
| OpenAI (Theorem 1.1) | 2026-09-25 | $O\big(k^2 / (\log\log(3k))^2\big)$ | Lean 4 |
| R. Banthia (`PALOMAR-2026-12-04-000091`) | 2026-12-04 | $O\big(k^2 / (\log k)^{1/8}\big)$ | Lean 4 |
| **本仓库** | **2026-12-14** | **$O\big(k^2 \exp(-c(\log\log k)^2)\big)$** | **Lean 4.36.0** |

---

## 零自定义概念的顶层 Lean 声明

在 [`lean/JacobsthalUnconditional.lean`](lean/JacobsthalUnconditional.lean) 中，直接区间定理 `Jacobsthal.interval_saving` 完全仅使用 Lean 4 / Mathlib 标准库概念陈述，无需阅读中间模块即可肉眼核对：

```lean
theorem interval_saving : ∃ rate constant : ℝ, 0 < rate ∧ 0 < constant ∧
    ∀ᶠ budget : ℕ in atTop, ∀ modulus : ℕ, modulus ≠ 0 → modulus.primeFactors.card ≤ budget →
      ∀ start : ℤ, ∃ point : ℕ,
        (point : ℝ) < constant * ((budget : ℝ) ^ 2 * exp (-rate * log (log budget) ^ 2)) ∧
          Int.gcd (start + point) modulus = 1
```

---

## 三行命令离线内核复验（无需 Mathlib / Lake）

从本仓库 **GitHub Release (`v1.0.0`)** 下载 128 MB 离线证明包 `Jacobsthal-H2-2026-12-14-proof.zip`，解压出 `h2-export.jsonl`（790,824,445 字节，含全部 66,545 条导出定理及依赖），使用官方 **Lean 4.36.0** 和 Python 3 运行：

```bash
python verify/Replay-H2.py path/to/h2-export.jsonl \
  --sha256 746f3912ae9a12fb509064a4b173df25ce8e02ebaab31a3008161006b27fb490 \
  --bin /path/to/lean-4.36.0/bin
```

预期返回码为 `0`，公理清单严格为 `Classical.choice, Quot.sound, propext`，且 `leanchecker` 输出 `Lean default kernel accepts the solution`。

---

## 验证记录与边界说明

- **5 次跨平台独立核验全通过**：除作者本机外，另经 **4 位独立复验者**（1 台 macOS Apple Silicon + 3 台 Windows x64）完成空环境 `leanchecker` 回放、2,078 条声明的独立 AST 类型比对、假命题反例对照测试以及 6 项顶层定义审查，详见 [`verifications/SUMMARY.md`](verifications/SUMMARY.md)。
- **常数有效性说明**：Lean 4 形式化在第 6 节调用了上游库中的 Siegel 定理（指数 $1/2$），因此机检认证的常数是非显式/非有效的；论文附录 A–B 给出了避开非有效 Siegel 界的可有效化纸笔路线。
- **阶的边界**：该上界超越任意固定对数幂 $(\log k)^D$，但尚未给出固定幂次节省 $O(k^{2-\delta})$。欢迎外部数学同行进行进一步审阅与优先级确认。

---

## AI 贡献声明与致谢

> 本研究采用人机协作的研究模式。核心数学证明的探索、推导、修正及 Lean 4 形式化工作主要由 AI 系统（Dots 与 Codex，GPT-6.3-Astra）完成（*developed primarily by AI systems*）；**Gemini 4 Neon**（Antigravity）协助完成了顶层定义与公理独立核查、离线复验套件与指南整理、论文更新与中文版编校及开源仓库构建。人类作者负责研究问题的选择与方向引导、研究流程编排、独立复验的组织、学术规范审查及论文整理，并对最终发表的研究成果承担责任。

特别致谢 Lean 4、Mathlib、[Goldbach 证明仓](https://github.com/CGandGameEngineLearner/goldbach-proofs) 及 **`lixiang90`** 的解析数论与筛法形式化库（[`AnalyticNumberTheory-Lean`](https://github.com/lixiang90/AnalyticNumberTheory-Lean)），以及四位参与跨平台独立核验与审校的朋友：
- [@maoyz-mingrilihuayimeng](https://github.com/maoyz-mingrilihuayimeng)（macOS Apple Silicon — 空环境内核回放与 2,078 条声明的独立 AST 类型比对）
- [@Lmiaowo](https://github.com/Lmiaowo)（Windows x64 — 空环境内核回放与假命题反例对照测试）
- [@d4clvt](https://github.com/d4clvt)（Windows x64 — 空环境内核回放与 6 项顶层定义逐行审查）
- [@HMS-Renown](https://github.com/HMS-Renown)（Windows 11 x64 — 空环境内核回放、源码扫描与文献审查，特别指出 R. Banthia 2026-12-04 最新界）
