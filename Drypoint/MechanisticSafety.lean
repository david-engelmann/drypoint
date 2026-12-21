-- Drypoint/MechanisticSafety.lean
-- Zero-sorry formalization of reparameterization-invariant Fisher-Rao IGS, Delta_norm, and CPR monotonicity.

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Drypoint.MechanisticSafety

/-- Diagonal Fisher-Rao Information Geometric Sharpness (IGS): sum_i (d_i)^2 * f_i. -/
def igsQuadratic {n : ℕ} (d f : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (d i) ^ 2 * f i

/-- IGS is always non-negative when Fisher diagonal entries are non-negative. -/
theorem igs_nonneg {n : ℕ} (d f : Fin n → ℝ) (hf : ∀ i : Fin n, 0 ≤ f i) :
    0 ≤ igsQuadratic d f := by
  unfold igsQuadratic
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg (d i)) (hf i)

/-- Zero parameter delta produces zero IGS drift. -/
theorem igs_zero_delta {n : ℕ} (f : Fin n → ℝ) :
    igsQuadratic (fun _ => 0) f = 0 := by
  unfold igsQuadratic
  refine Finset.sum_eq_zero fun i _ => ?_
  ring

/-- Reparameterization invariance: scaling coordinates by nonzero c_i leaves Fisher-Rao IGS unchanged. -/
theorem igs_reparam_invariant {n : ℕ} (c d f : Fin n → ℝ) (hc : ∀ i : Fin n, c i ≠ 0) :
    igsQuadratic (fun i => c i * d i) (fun i => f i / (c i) ^ 2) = igsQuadratic d f := by
  unfold igsQuadratic
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsq : c i ^ 2 ≠ 0 := pow_ne_zero 2 (hc i)
  calc
    (c i * d i) ^ 2 * (f i / c i ^ 2)
        = (d i ^ 2 * f i) * (c i ^ 2 * (1 / c i ^ 2)) := by ring
    _ = (d i ^ 2 * f i) * 1 := by rw [mul_one_div_cancel hsq]
    _ = d i ^ 2 * f i := mul_one _

/-- Delta-Crosscoder relative shift ratio c / (c + b) always lies in [0, 1]. -/
theorem delta_norm_in_unit_interval (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hpos : 0 < c + b) :
    0 ≤ c / (c + b) ∧ c / (c + b) ≤ 1 := by
  have h1 : 0 ≤ c / (c + b) := div_nonneg hc (le_of_lt hpos)
  have h2 : c / (c + b) ≤ (c + b) / (c + b) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)
  rw [div_self (ne_of_gt hpos)] at h2
  exact ⟨h1, h2⟩

/-- Improving candidate EAP-IG circuit faithfulness monotonically improves CPR (cand / base). -/
theorem cpr_preservation_monotone (base cand1 cand2 : ℝ) (hbase : 0 < base)
    (h12 : cand1 ≤ cand2) :
    cand1 / base ≤ cand2 / base :=
  div_le_div_of_nonneg_right h12 (le_of_lt hbase)

end Drypoint.MechanisticSafety
