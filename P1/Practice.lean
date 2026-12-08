import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-!
# P1 综合实战：离散 Grönwall 不等式
2026-12-08 | 个人练习，不属于正式 P1 API。

从 T1 开始，逐个替换 sorry；把光标放在 tactic 后观察 InfoView。
可以查 #check、Mathlib 文档和数学参考推导，无需背 API。
暂时保留未学部分的 sorry；警告是预期的，红色错误才需要排查。
不导入 P1.DiscreteGronwall，不直接调用正式证明。
-/

namespace P1Practice

open Finset

-- T1：查询 API，观察参数类型与结论。热身：用 simp 消除空和。
#check Finset.range
#check Finset.sum_range_succ
#check Finset.sum_range_succ'
#check pow_succ
#check pow_succ'
#check add_nonneg
#check mul_le_mul_of_nonneg_left
#check add_le_add_right
#check le_div_iff₀

example (q : ℝ) : (∑ k ∈ Finset.range 0, q ^ k) = 0 := by
  simp

-- T2：乘法保序与加法保序。尝试 have + exact，再尝试嵌套调用。
example (a b r c : ℝ) (hab : a ≤ b) (hr : 0 ≤ r) :
    r * a + c ≤ r * b + c := by
  have hmul : r * a ≤ r * b := by
    exact mul_le_mul_of_nonneg_left hab hr
  simpa using add_le_add_right hmul c

-- T3：几何和递推 S_(n+1) = q*S_n + 1。
-- 提示：取出首项；congr 1；对 n 归纳；使用有限和与幂次递推。
lemma geom_sum_succ (q : ℝ) : ∀ n : ℕ,
    ∑ k ∈ Finset.range (n + 1), q ^ k =
      q * ∑ k ∈ Finset.range n, q ^ k + 1 := by
  intro n
  rw [Finset.sum_range_succ']
  congr 1
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ]
    rw [mul_add]
    rw [ih]
    rw [pow_succ']


-- T4：核心定理。数学参考：设 q = 1+lambda，S_n 为有限几何和。
-- n=0：空和、零次幂；n+1：递推一步 → 乘法保序 → 加法保序 →
-- q*(q^n*u0+c*S_n)+c = q^(n+1)*u0+c*S_(n+1)。
-- 在归纳分支中观察 ih，尝试用 calc 组织三步。
theorem finite_sum_bound
    (u : ℕ → ℝ) (lambda c : ℝ)
    (hlambda : 0 ≤ lambda) (_hc : 0 ≤ c)
    (hstep : ∀ n : ℕ, u (n + 1) ≤ (1 + lambda) * u n + c) :
    ∀ n : ℕ,
      u n ≤ (1 + lambda) ^ n * u 0 +
        c * ∑ k ∈ Finset.range n, (1 + lambda) ^ k := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      have hfactor : 0 ≤ 1 + lambda := by
        exact add_nonneg zero_le_one hlambda
      calc
        u (n + 1) ≤ (1 + lambda) * u n + c := by
          exact hstep n
        _ ≤ (1 + lambda)*((1 + lambda) ^ n * u 0 +
        c * ∑ k ∈ Finset.range n, (1 + lambda) ^ k) + c := by
          have hmul := mul_le_mul_of_nonneg_left ih hfactor
          simpa using add_le_add_right hmul c
        _ = (1 + lambda)^(n + 1) * u 0 +
              c * ∑ k ∈ Finset.range (n+1), (1 + lambda) ^ k := by
          rw [geom_sum_succ]
          rw [pow_succ']
          simp only [mul_add, add_mul, mul_one]
          ac_rfl

#check finite_sum_bound

-- T5a：零参数。复用 T4，留意匿名函数、le_rfl、simpa 与 Nat.cast。
theorem finite_sum_bound_zero
    (u : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hstep : ∀ n : ℕ, u (n + 1) ≤ u n + c) :
    ∀ n : ℕ, u n ≤ u 0 + c * (n : ℝ) := by
    intro n
    have h := finite_sum_bound u 0 c le_rfl hc (fun m => by simpa using hstep m) n
    simpa using h


-- T5b：精确几何和恒等式。对 n 归纳，不需要 lambda 非零。
lemma lambda_mul_geom_sum (lambda : ℝ) : ∀ n : ℕ,
    lambda * ∑ k ∈ Finset.range n, (1 + lambda) ^ k =
      (1 + lambda) ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        rw [mul_add]
        rw [ih]
        rw [pow_succ]
        rw [mul_comm lambda ((1 + lambda) ^ n)]
        simp only [sub_eq_add_neg, mul_add, mul_one]
        ac_rfl
#check le_div_iff₀
#check sub_le_self
-- T5c：闭式上界。先用 T5b 和 le_div_iff₀ 得到 S_n ≤ q^n/lambda，
-- 再乘非负 c，最后整理。留意 div_eq_mul_inv。
theorem closed_form_of_finite_sum_bound
    (u : ℕ → ℝ) (lambda c : ℝ)
    (hlambda : 0 < lambda) (hc : 0 ≤ c)
    (hfinite : ∀ n : ℕ,
      u n ≤ (1 + lambda) ^ n * u 0 +
        c * ∑ k ∈ Finset.range n, (1 + lambda) ^ k) :
    ∀ n : ℕ,
      u n ≤ (1 + lambda) ^ n * (u 0 + c / lambda) := by
      intro n
      have hgeom := lambda_mul_geom_sum lambda n
      have hsum_le :
            (∑ k ∈ Finset.range n, (1 + lambda) ^ k) ≤
              (1 + lambda) ^ n / lambda := by
              apply (le_div_iff₀ hlambda).2
              rw [mul_comm]
              rw [hgeom]
              exact sub_le_self _ zero_le_one
      calc
        u n ≤ (1 + lambda) ^ n * u 0 +
              c * ∑ k ∈ Finset.range n, (1 + lambda) ^ k := hfinite n
        _ ≤ (1 + lambda) ^ n * u 0 +
              c * ((1 + lambda) ^ n / lambda) := by
              have hmul := mul_le_mul_of_nonneg_left hsum_le hc
              exact add_le_add_right hmul _
        _ = (1 + lambda) ^ n * (u 0 + c / lambda) := by
              simp only [mul_add, div_eq_mul_inv]
              congr 1
              ac_rfl
#check div_eq_mul_inv
#check finite_sum_bound
#check closed_form_of_finite_sum_bound
-- T5d：组合 T4 与 T5c，注意 hlambda.le。
theorem discrete_gronwall_closed_form
    (u : ℕ → ℝ) (lambda c : ℝ)
    (hlambda : 0 < lambda) (hc : 0 ≤ c)
    (hstep : ∀ n : ℕ, u (n + 1) ≤ (1 + lambda) * u n + c) :
    ∀ n : ℕ,
      u n ≤ (1 + lambda) ^ n * (u 0 + c / lambda) := by
      have hfinite := finite_sum_bound u lambda c hlambda.le hc hstep
      exact closed_form_of_finite_sum_bound u lambda c hlambda hc hfinite

-- T6：全部练习完成后取消下列四行的注释，核查公理依赖。
#print axioms finite_sum_bound
#print axioms finite_sum_bound_zero
#print axioms closed_form_of_finite_sum_bound
#print axioms discrete_gronwall_closed_form
-- 在共享工作区终端执行：lake env lean P1/Practice.lean
-- 最终验收：无 errors、无未完成证明、无 sorryAx 或自定义公理。
-- 注意：退出码 0 本身不代表练习完成；所有占位符都必须替换。



/-- General finite-sum recurrence estimate. -/
theorem finite_sum_bound_general
    (u : ℕ → ℝ) (q c : ℝ)
    (hq : 0 ≤ q)
    (hstep : ∀ n : ℕ, u (n + 1) ≤ q * u n + c) :
    ∀ n : ℕ,
      u n ≤ q ^ n * u 0 +
        c * ∑ k ∈ Finset.range n, q ^ k := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
        have hfactor := mul_le_mul_of_nonneg_left ih hq
        calc
          u (n + 1) ≤ q * u n + c := by
            exact hstep n
          _ ≤ q * (q ^ n * u 0 +
            c * ∑ k ∈ Finset.range n, q ^ k) + c := by
            simpa using add_le_add_right hfactor c
          _ = q ^ (n + 1) * u 0 +
            c * ∑ k ∈ Finset.range (n + 1), q ^ k := by
            rw [geom_sum_succ, pow_succ']
            simp only [mul_add, mul_one]
            ac_rfl

#check geom_sum_succ

end P1Practice
