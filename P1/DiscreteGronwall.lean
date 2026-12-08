module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval

public section

namespace P1

open Finset

/-- Geometric-sum rearrangement available under the existing P1 imports. -/
private lemma geom_sum_succ_local (x : ℝ) : ∀ n : ℕ,
    ∑ k ∈ Finset.range (n + 1), x ^ k =
      x * ∑ k ∈ Finset.range n, x ^ k + 1 := by
  intro n
  rw [Finset.sum_range_succ']
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, pow_succ']

/-- Finite-sum discrete Gronwall estimate. -/
theorem finite_sum_bound
    (u : ℕ → ℝ) (lambda c : ℝ)
    (hlambda : 0 ≤ lambda) (_hc : 0 ≤ c)
    (hstep : ∀ n : ℕ, u (n + 1) ≤ (1 + lambda) * u n + c) :
    ∀ n : ℕ,
      u n ≤ (1 + lambda) ^ n * u 0 +
        c * ∑ k ∈ Finset.range n, (1 + lambda) ^ k := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hfactor : 0 ≤ 1 + lambda := add_nonneg zero_le_one hlambda
      calc
        u (n + 1) ≤ (1 + lambda) * u n + c := hstep n
        _ ≤ (1 + lambda) *
              ((1 + lambda) ^ n * u 0 +
                c * ∑ k ∈ Finset.range n, (1 + lambda) ^ k) + c := by
          simpa only [add_comm] using
            add_le_add_right (mul_le_mul_of_nonneg_left ih hfactor) c
        _ = (1 + lambda) ^ (n + 1) * u 0 +
              c * ∑ k ∈ Finset.range (n + 1), (1 + lambda) ^ k := by
          rw [geom_sum_succ_local, pow_succ']
          simp only [mul_add, mul_one]
          ac_rfl

/-- At `lambda = 0`, the finite-sum estimate is the linear bound. -/
theorem finite_sum_bound_zero
    (u : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hstep : ∀ n : ℕ, u (n + 1) ≤ u n + c) :
    ∀ n : ℕ, u n ≤ u 0 + c * (n : ℝ) := by
  intro n
  have h := finite_sum_bound u 0 c le_rfl hc (fun m => by simpa using hstep m) n
  simpa using h

/-- Specialized geometric identity under the existing P1 imports. -/
private lemma lambda_mul_geom_sum (lambda : ℝ) : ∀ n : ℕ,
    lambda * ∑ k ∈ Finset.range n, (1 + lambda) ^ k =
      (1 + lambda) ^ n - 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      rw [mul_comm lambda ((1 + lambda) ^ n)]
      simp only [sub_eq_add_neg, mul_add, mul_one]
      ac_rfl

/-- Closed form derived from a finite-sum bound when `lambda > 0`. -/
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
    rw [mul_comm, hgeom]
    exact sub_le_self _ zero_le_one
  calc
    u n ≤ (1 + lambda) ^ n * u 0 +
        c * ∑ k ∈ Finset.range n, (1 + lambda) ^ k := hfinite n
    _ ≤ (1 + lambda) ^ n * u 0 + c * ((1 + lambda) ^ n / lambda) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hsum_le hc) _
    _ = (1 + lambda) ^ n * (u 0 + c / lambda) := by
      simp only [mul_add, div_eq_mul_inv]
      congr 1
      ac_rfl

/-- Closed-form discrete Gronwall estimate for positive `lambda`. -/
theorem discrete_gronwall_closed_form
    (u : ℕ → ℝ) (lambda c : ℝ)
    (hlambda : 0 < lambda) (hc : 0 ≤ c)
    (hstep : ∀ n : ℕ, u (n + 1) ≤ (1 + lambda) * u n + c) :
    ∀ n : ℕ,
      u n ≤ (1 + lambda) ^ n * (u 0 + c / lambda) := by
  exact closed_form_of_finite_sum_bound u lambda c hlambda hc
    (finite_sum_bound u lambda c hlambda.le hc hstep)

end P1
