# Jacobsthal H2 独立复验指南（AI Agent / 人工通用）

> **给人类朋友的懒人用法**：把本文件夹解压后，直接让你的 AI Agent（Codex / Claude Code / Antigravity / Cursor 等）读取本目录，然后复制下面这段发给它：
>
> ```text
> 请严格按照本目录下的 AGENT_VERIFY_GUIDE.md，对这份 Jacobsthal 函数的 Lean 4 证明做一次彻底的独立复验：
> 1. 校验文件哈希并解压离线内核证明包；
> 2. 用 Lean 4.36.0 的 leanchecker 在清空 LEAN_PATH 的环境下独立回放全部 66,545 条导出定理；
> 3. 逐行审查顶层 .lean 定义与 Replay-H2.py 本身，确认没有偷换概念、没有 sorry、没有自定义公理，并抽查导出文件里的目标类型与源码一致；
> 4. （如果本机有 pdflatex）顺手帮我把 jacobsthal_paper.tex 编译成 PDF；
> 5. 最后按指南末尾的模板给我输出一份客观、挑剔的独立核验报告。
> ```

---

## 给 AI Agent 的执行规范

你的任务是扮演**极度挑剔的独立第三方审稿人**，独立验证这份宣称证明了

$$
h(k) \le C k^2 \exp\!\big(-c(\log\log k)^2\big)
$$

的 Lean 4.36.0 形式化证明。**不要轻信任何已有日志文件（如 `h2-replay.log` 或 `JacobsthalAudit.log`），必须亲手跑命令并亲眼审查顶层定义。**

整个独立核验分 **4 个阶段**，只需 **Python 3** 和 **Lean 4.36.0**（**不需要**下载 Mathlib、不需要 Lake 缓存、不需要几 GB 的 Goldbach 仓库）。

---

### 阶段 1：校验完整性并解压离线包

1. 从本仓库 **GitHub Release (`v1.0.0`)** 下载离线证明包 `Jacobsthal-H2-2026-12-14-proof.zip`（128 MB）放到仓库根目录，并核对 SHA-256（对照 `verify/SHA256SUMS.txt`）：
   - `Jacobsthal-H2-2026-12-14-proof.zip` 应为 `1af5cb5074b8902d23d53927786b83a5586fd4be55cd5c0d1155231a1a37a0cf`
2. 将离线包解压到新建的干净子目录 `proof_verify/`（注意解压出的 `h2-export.jsonl` 约 **790 MB**，请确认磁盘至少有 2 GB 剩余空间）：
   - **Windows PowerShell**：
     ```powershell
     Expand-Archive -Path .\Jacobsthal-H2-2026-12-14-proof.zip -DestinationPath .\proof_verify -Force
     ```
   - **macOS / Linux**：
     ```bash
     unzip -o Jacobsthal-H2-2026-12-14-proof.zip -d proof_verify
     ```

---

### 阶段 2：准备 Lean 4.36.0 工具链（仅需 `leanchecker`）

导出文件 `h2-export.jsonl` 使用 **Lean 4.36.0（export format 3.1.0）**，必须用同版本 Lean 4.36.0 的 `leanchecker` 回放。

按以下优先级准备 `leanchecker`：

1. **先检查是否已有 Lean 4.36.0**：
   ```bash
   lean --version
   leanchecker --help
   ```
   若已安装且版本为 `4.36.0`，直接跳到阶段 3。
2. **如果装了 `elan`（最简单，跨平台通用）**：
   ```bash
   elan toolchain install leanprover/lean4:v4.36.0
   ```
   然后找到该工具链的 `bin` 目录（通常在 `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin`），确认里面有 `leanchecker`（Windows 为 `leanchecker.exe`）。
3. **如果没有 `elan`，可直接从官方 Release 下载 Lean 4.36.0 压缩包解压**：
   - 官方发布页：`https://github.com/leanprover/lean4/releases/tag/v4.36.0`
   - 下载对应平台包（例如 `lean-4.36.0-windows.zip` / `lean-4.36.0-linux.tar.zst` / `lean-4.36.0-darwin_aarch64.tar.zst`），解压后记下其中的 `bin` 目录路径 `<LEAN_436_BIN>`。

---

### 阶段 3：审计 `Replay-H2.py` 并执行空环境内核回放

1. **先读一遍 `Replay-H2.py`**（只有 ~80 行纯 Python 标准库），确认脚本本身没有夹带私货，确实做了四件事：
   - 逐字节计算 `h2-export.jsonl` 的 SHA-256 并比对预期哈希；
   - 解析导出流里的全部 `axiom` 与 `thm` 记录，确认**除了 `propext`、`Classical.choice`、`Quot.sound` 之外没有任何其他公理**，且无 `isUnsafe` 公理；
   - 确认四个目标定理均有证明项（`"value" in entry`）且无额外宇宙参数；
   - 清空 `LEAN_PATH` 环境变量后，直接调用 `leanchecker --from-export h2-export.jsonl`。

2. **运行独立回放**（预计耗时数分钟，建议单线程，内存约 4–8 GiB）：
   - 如果 `leanchecker` 已在 `PATH` 中：
     ```bash
     python verify/Replay-H2.py proof_verify/h2-export.jsonl --sha256 746f3912ae9a12fb509064a4b173df25ce8e02ebaab31a3008161006b27fb490
     ```
   - 如果通过指定目录调用（推荐，避免版本混淆）：
     ```bash
     python verify/Replay-H2.py proof_verify/h2-export.jsonl --sha256 746f3912ae9a12fb509064a4b173df25ce8e02ebaab31a3008161006b27fb490 --bin <LEAN_436_BIN>
     ```

3. **必须亲自验证的通过标准**：
   - 退出码必须为 **`0`**；
   - SHA-256 精确匹配 `746f3912ae9a12fb509064a4b173df25ce8e02ebaab31a3008161006b27fb490`；
   - 输出 `66545 theorem entries including Jacobsthal.h2, Jacobsthal.superlog, Jacobsthal.interval_saving, Jacobsthal.jacobsthal_eq_sup`；
   - 输出 `Axioms Classical.choice, Quot.sound, propext`；
   - `leanchecker` 亲口输出 **`Lean default kernel accepts the solution`**。

---

### 阶段 4：最核心的“防偷换概念”审查（不可跳过！）

`leanchecker` 保证的是**推理过程 100% 没漏洞**；你必须亲自阅读顶层源码文件，核查**定理陈述本身是不是真正的 Jacobsthal 函数上界**！

请逐一阅读 `lean/` 目录下的四个顶层文件：
- `lean/JacobsthalUnconditional.lean`
- `lean/JacobsthalBase.lean`
- `lean/JacobsthalIntervals.lean`
- `lean/JacobsthalScales.lean`

按下面 **6 条清单逐项核死**：

1. **零自定义概念陈述（`Jacobsthal.interval_saving`）**：
   - 检查 `JacobsthalUnconditional.lean` 中的 `interval_saving`：
     ```lean
     theorem interval_saving : ∃ rate constant : ℝ, 0 < rate ∧ 0 < constant ∧
         ∀ᶠ budget : ℕ in atTop, ∀ modulus : ℕ, modulus ≠ 0 → modulus.primeFactors.card ≤ budget →
           ∀ start : ℤ, ∃ point : ℕ,
             (point : ℝ) < constant * ((budget : ℝ) ^ 2 * exp (-rate * log (log budget) ^ 2)) ∧
               Int.gcd (start + point) modulus = 1
     ```
   - 核实它是否完全只使用 Lean/Mathlib 标准定义（`Nat.primeFactors.card`, `Int.gcd`, `Real.log`, `Real.exp`, `Filter.atTop`），没有任何隐藏前提。
2. **是否为任意 $k$ 个素数（而非仅限前 $k$ 个素数）**：
   - 核实量词是 `∀ modulus : ℕ, modulus ≠ 0 → modulus.primeFactors.card ≤ budget`，涵盖了所有至多含 $k$ 个不同素因子的正整数。
3. **是否为任意整数起点（含负数起点）**：
   - 核实 `start : ℤ` 覆盖全体整数，且 `JacobsthalIntervals.lean` 的 `everyInterval_iff` 与 `jacobsthal_eq_sup` 确实证明了 `jacobsthal k = sSup {j(n) | n ≠ 0, ω(n) ≤ k}`。
4. **指数括号优先级核对**：
   - 确认 Lean 4 中 `log (log budget) ^ 2` 解析为 `(log (log budget)) ^ 2`（而非 `log ((log budget)^2)`），并核对 `Jacobsthal.superlog` 确实无条件给出对任意实数 `power : ℝ`，`h(k) * (log k)^power / k^2 → 0`。
5. **非空下确界见证**：
   - 确认 `JacobsthalBase.lean` 中 `jacobsthal budget := sInf {width | Uniform budget width}` 不会因为集合为空而退化成 `0`（查 `elementary_upper` 和 `jacobsthal_spec`）。
6. **交叉核对导出文件与源码一致性**：
   - 检查 `proof_verify/h2-export.jsonl` 中 `Jacobsthal.interval_saving` 的导出类型结构，确认它与 `JacobsthalUnconditional.lean` 中的签名一致（不是导出包里偷换了同名弱定理）。

---

### 阶段 5（可选）：编译英文论文 & 进阶源码核查

- **编译论文 PDF**（若本机装有 TeX Live / MiKTeX / Overleaf）：
  ```bash
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode jacobsthal_paper.tex
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode jacobsthal_paper.tex
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode jacobsthal_paper.tex
  ```
- **查阅完整源码与英文论文**：全部 354 个 `.lean` 源文件在 `lean/` 目录，21 页定稿论文在 `paper/jacobsthal_paper.pdf`（源码 `paper/jacobsthal_paper.tex`）。

---

## 建议 Agent 输出的核验报告模板

完成核验后，请按下面结构向用户汇报：

1. **验证结论**（通过 / 存疑 / 失败，一句话定性）
2. **运行环境**（操作系统、Lean 精确版本、Python 版本、回放耗时）
3. **离线内核回放实测结果**（实测 SHA-256、定理数、公理清单、`leanchecker` 原样输出与退出码）
4. **防作弊 6 项审查结果**（逐项打钩并引用对应文件与行号，明确指出有无发现定义瑕疵）
5. **论文与诚实边界核对**（确认论文表述与 Lean 实际证得范围一致，包括 Lean 版常数非显式及未给出固定幂次节省）
