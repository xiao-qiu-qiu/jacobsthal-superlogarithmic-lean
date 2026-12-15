import Mathlib

noncomputable section
namespace Jacobsthal.Effective

def sqKernel (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ioc 0 ⌊1 / t⌋₊, (1 - (j : ℝ) * t) ^ 2

def kernelError (t : ℝ) : ℝ := sqKernel t - 1 / (3 * t)

end Jacobsthal.Effective
