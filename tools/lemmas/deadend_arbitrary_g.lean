import Mathlib
import Mathlib.Tactic
open Filter
open scoped BigOperators

namespace DeadEndCounter

-- GPT round6 反例：把 g 换成"3|n 则为 1，否则 0"，检验叶子
-- R1.H1.R2.H2.R1.H1 的目标是否对任意 g 都成立。
def gc (n : ℕ) : ℕ := if 3 ∣ n then 1 else 0

-- m = 3 时：d = 2^(3-3) = 1，窗口 Ico(2^2+1)(2^3) = Ico 5 8，被 d=1 整除的全保留。
-- 左 = 4 * (g 5 + g 6 + g 7) = 4*(0+1+0) = 4；右 = sum k in range 3, g(2^k) = g1+g2+g4 = 0。
-- 故目标不等式 4 ≤ 0 失败。
example : ¬ (4 * (∑ n ∈ (Finset.Ico (2 ^ (3 - 1) + 1) (2 ^ 3)).filter (fun n => 2 ^ (3 - 3) ∣ n), gc n)
             ≤ ∑ k ∈ Finset.range 3, gc (2 ^ k)) := by
  native_decide

-- 用 norm_num 手动展开再验一遍（不依赖 native_decide）
example : (4 * (∑ n ∈ (Finset.Ico 5 8).filter (fun n => (1 : ℕ) ∣ n), gc n)) = 4 := by
  norm_num [gc]
  native_decide

example : (∑ k ∈ Finset.range 3, gc (2 ^ k)) = 0 := by
  norm_num [gc]
  intro x hx
  interval_cases x <;> norm_num


end DeadEndCounter
