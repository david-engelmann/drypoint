-- Drypoint/FastPathKL.lean
-- Fast-path softmax log-partition KL bounds and exact lossless rejection sampling identity.

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Drypoint.FastPathKL

/-- Quadratic KL bound from softmax log-partition Hessian (Lemma 2, arXiv:2604.06738). -/
def SoftmaxShiftBounded (maxLogitShift klBudget : ℝ) : Prop :=
  0 ≤ maxLogitShift ∧ (1 / 2 : ℝ) * (maxLogitShift ^ 2) ≤ klBudget

theorem softmax_shift_monotone {d1 d2 B : ℝ}
    (h0 : 0 ≤ d1) (h12 : d1 ≤ d2) (h2 : SoftmaxShiftBounded d2 B) :
    SoftmaxShiftBounded d1 B := by
  refine ⟨h0, ?_⟩
  have hsq : d1 ^ 2 ≤ d2 ^ 2 := by nlinarith
  linarith [h2.2]

/-- Exact lossless speculative rejection sampling identity over R. -/
def LosslessRejectionIdentity {V : Type*} [Fintype V]
    (p q h r : V → ℝ) : Prop :=
  (∀ x, h x = min 1 (p x / q x)) ∧
  (∀ x, q x * h x + (1 - Finset.univ.sum (fun v => q v * h v)) * r x = p x)

lemma mul_min_one_div (a b : ℝ) (ha : 0 < a) :
    a * min 1 (b / a) = min a b := by
  rcases le_total b a with hba | hab
  · have hdiv : b / a ≤ 1 := (div_le_one ha).mpr hba
    rw [min_eq_right hdiv, min_eq_right hba, mul_div_cancel₀ _ (ne_of_gt ha)]
  · have hdiv : 1 ≤ b / a := (one_le_div ha).mpr hab
    rw [min_eq_left hdiv, min_eq_left hab, mul_one]

lemma min_add_max_sub (a b : ℝ) :
    min a b + max 0 (b - a) = b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right (sub_nonneg.mpr hab)]
    linarith
  · rw [min_eq_right hba, max_eq_left (sub_nonpos.mpr hba)]
    linarith

/-- Speculative rejection sampling recovers target p identically when acceptance residual Z != 0. -/
theorem lossless_rejection_sampling_exact {V : Type*} [Fintype V]
    (p q : V → ℝ) (hq : ∀ x, 0 < q x) (hp_sum : Finset.univ.sum p = 1)
    (hZ : 1 - Finset.univ.sum (fun v => q v * min 1 (p v / q v)) ≠ 0) :
    let h := fun x => min 1 (p x / q x)
    let Z := 1 - Finset.univ.sum (fun v => q v * h v)
    let r := fun x => max 0 (p x - q x) / Z
    LosslessRejectionIdentity p q h r ∧ Finset.univ.sum r = 1 := by
  intro h Z r
  have hrhs : ∀ x, q x * h x + Z * r x = p x := by
    intro x
    dsimp [h, Z, r]
    rw [mul_min_one_div (q x) (p x) (hq x), mul_div_cancel₀ _ hZ]
    exact min_add_max_sub (q x) (p x)
  refine ⟨⟨fun _ => rfl, hrhs⟩, ?_⟩
  have hsum : Finset.univ.sum (fun v => max 0 (p v - q v)) = Z := by
    have hsplit :
        ∀ v, max 0 (p v - q v) = p v - q v * h v := by
      intro v
      dsimp [h]
      rw [mul_min_one_div (q v) (p v) (hq v)]
      linarith [min_add_max_sub (q v) (p v)]
    simp_rw [hsplit, Finset.sum_sub_distrib, hp_sum]
    rfl
  dsimp [r]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hsum, mul_inv_cancel₀ hZ]

end Drypoint.FastPathKL
