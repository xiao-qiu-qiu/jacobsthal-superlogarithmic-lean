# Jacobsthal H2 离线复验

`h2-export.jsonl` 由 Lean 4.36.0 的 `leanexport` 生成，包含以下四个定理及其依赖。解压后使用同版 Lean 的 `leanchecker` 即可回放，不需要 Mathlib、Lake 项目或原机器的 `.olean` 文件。

| 定理 | 结论 |
| --- | --- |
| `Jacobsthal.h2` | 存在固定 $c,C>0$，对充分大的 $k$ 有 $h(k)\le C k^2\exp(-c(\log\log k)^2)$ |
| `Jacobsthal.interval_saving` | 对任何非零自然数模数和任意整数起点，只要模数至多有 $k$ 个不同素因子，存在小于上述实数界的非负整数偏移使对应的整数与模数互素 |
| `Jacobsthal.superlog` | 对每个固定实数 $D$，$h(k)(\log k)^D/k^2\to0$ |
| `Jacobsthal.jacobsthal_eq_sup` | $h(k)$ 等于相应模数的 Jacobsthal 函数值的上确界 |

确认 `leanchecker` 位于搜索路径后运行

```text
python Replay-H2.py h2-export.jsonl --sha256 746f3912ae9a12fb509064a4b173df25ce8e02ebaab31a3008161006b27fb490
```

脚本只用 Python 标准库。它核对原始文件散列、四个定理名和公理清单，再调用 `leanchecker --from-export h2-export.jsonl`。若 Lean 工具链不在搜索路径，可加 `--bin` 和存放 `leanchecker` 的目录路径。只看清单时加 `--inspect-only`。

这份导出有 790824445 字节和 66545 条定理记录。预期公理为 `Classical.choice`、`Quot.sound`、`propext`。本次空环境回放的输出为 `Lean default kernel accepts the solution`，退出码为 0。`JacobsthalAudit.log` 末尾列出了展开的区间结论和各入口的公理。要查每一步推导及锁定的外部依赖，请参阅配套源码包中的 `Jacobsthal-Review.md`。

这里检查的是所导出常量的形式化证明。常数非显式，结论限于 H2。
