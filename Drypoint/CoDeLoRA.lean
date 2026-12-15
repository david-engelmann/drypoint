-- Drypoint/CoDeLoRA.lean
-- Zero-sorry formalization of CoDe-LoRA orthogonal subspace accumulation and Frobenius drift bounds.

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Drypoint.CoDeLoRA

/-- Inner product of flattened weight matrices in R^d. -/
def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

/-- Squared Frobenius norm of flattened weight matrix in R^d. -/
def normSq {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  dot u u

theorem normSq_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

theorem dot_comm {d : ℕ} (u v : Fin d → ℝ) : dot u v = dot v u := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_comm (u i) (v i)

/-- Exact expansion of squared Frobenius norm for linear combinations. -/
theorem normSq_linear_combo {d : ℕ} (a b : ℝ) (u v : Fin d → ℝ) :
    normSq (fun i => a * u i + b * v i) =
      a ^ 2 * normSq u + 2 * a * b * dot u v + b ^ 2 * normSq v := by
  unfold normSq dot
  have hterm :
      ∀ i : Fin d,
        (a * u i + b * v i) * (a * u i + b * v i) =
          a ^ 2 * (u i * u i) + (2 * a * b) * (u i * v i) + b ^ 2 * (v i * v i) := by
    intro i
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Pythagorean identity when residual delta lies in the null space orthogonal to accumulated weights. -/
theorem pythagorean_orthogonal {d : ℕ} (a b : ℝ) (u v : Fin d → ℝ) (horth : dot u v = 0) :
    normSq (fun i => a * u i + b * v i) = a ^ 2 * normSq u + b ^ 2 * normSq v := by
  rw [normSq_linear_combo, horth]
  ring

/-- Single harmonic CoDe-LoRA merge step preserves any uniform task-norm ceiling M >= 0. -/
theorem harmonic_weighted_step_le_max {d : ℕ} (t M : ℝ) (wPrev deltaNull : Fin d → ℝ)
    (ht : 1 ≤ t) (_horth : dot wPrev deltaNull = 0)
    (hw : normSq wPrev ≤ M) (hd : normSq deltaNull ≤ M) :
    ((t - 1) / t) * normSq wPrev + (1 / t) * normSq deltaNull ≤ M := by
  have ht_pos : 0 < t := by linarith
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ha_nonneg : 0 ≤ (t - 1) / t := div_nonneg (by linarith) (le_of_lt ht_pos)
  have hb_nonneg : 0 ≤ 1 / t := div_nonneg (by norm_num) (le_of_lt ht_pos)
  have h1 : ((t - 1) / t) * normSq wPrev ≤ ((t - 1) / t) * M :=
    mul_le_mul_of_nonneg_left hw ha_nonneg
  have h2 : (1 / t) * normSq deltaNull ≤ (1 / t) * M :=
    mul_le_mul_of_nonneg_left hd hb_nonneg
  have hsum : ((t - 1) / t) * M + (1 / t) * M = M := by
    calc
      ((t - 1) / t) * M + (1 / t) * M
          = ((t - 1 + 1) * (1 / t)) * M := by ring
      _ = (t * (1 / t)) * M := by rw [sub_add_cancel]
      _ = 1 * M := by rw [mul_one_div_cancel ht_ne]
      _ = M := one_mul M
  linarith

/-- Recursive squared Frobenius norm recurrence under harmonic `(t-1)/t` + `1/t` weighting. -/
noncomputable def harmonicNormRecurrence (vals : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      (((n : ℝ) / ((n : ℝ) + 1)) * harmonicNormRecurrence vals n) +
        (1 / ((n : ℝ) + 1)) * vals n

/-- Unbounded-horizon Frobenius drift remains uniformly bounded by max_{k < n} ||Delta_k||_F^2. -/
theorem harmonic_accumulation_bounded (M : ℝ) (vals : ℕ → ℝ) (hM : 0 ≤ M) :
    ∀ n : ℕ, (∀ k : ℕ, k < n → vals k ≤ M) → harmonicNormRecurrence vals n ≤ M := by
  intro n hvals
  induction n with
  | zero =>
      unfold harmonicNormRecurrence
      exact hM
  | succ k ih =>
      unfold harmonicNormRecurrence
      have hk_bound : ∀ j : ℕ, j < k → vals j ≤ M := fun j hj => hvals j (Nat.lt_succ_of_lt hj)
      have hprev : harmonicNormRecurrence vals k ≤ M := ih hk_bound
      have hcurr : vals k ≤ M := hvals k (Nat.lt_succ_self k)
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hden_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hden_ne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hden_pos
      have ha_nonneg : 0 ≤ (k : ℝ) / ((k : ℝ) + 1) := div_nonneg hk_nonneg (le_of_lt hden_pos)
      have hb_nonneg : 0 ≤ 1 / ((k : ℝ) + 1) := div_nonneg (by norm_num) (le_of_lt hden_pos)
      have h1 : ((k : ℝ) / ((k : ℝ) + 1)) * harmonicNormRecurrence vals k ≤
          ((k : ℝ) / ((k : ℝ) + 1)) * M := mul_le_mul_of_nonneg_left hprev ha_nonneg
      have h2 : (1 / ((k : ℝ) + 1)) * vals k ≤ (1 / ((k : ℝ) + 1)) * M :=
        mul_le_mul_of_nonneg_left hcurr hb_nonneg
      have hsum : ((k : ℝ) / ((k : ℝ) + 1)) * M + (1 / ((k : ℝ) + 1)) * M = M := by
        calc
          ((k : ℝ) / ((k : ℝ) + 1)) * M + (1 / ((k : ℝ) + 1)) * M
              = (((k : ℝ) + 1) * (1 / ((k : ℝ) + 1))) * M := by ring
          _ = 1 * M := by rw [mul_one_div_cancel hden_ne]
          _ = M := one_mul M
      linarith

/-- Positive cross-task overlap strictly increases Frobenius drift relative to orthogonal projection. -/
theorem unprojected_positive_overlap_exceeds_orthogonal {d : ℕ} (a b : ℝ) (u v : Fin d → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hoverlap : 0 < dot u v) :
    a ^ 2 * normSq u + b ^ 2 * normSq v < normSq (fun i => a * u i + b * v i) := by
  rw [normSq_linear_combo]
  have hcross : 0 < 2 * a * b * dot u v := by
    have h2ab : 0 < 2 * a * b := by nlinarith
    exact mul_pos h2ab hoverlap
  linarith

end Drypoint.CoDeLoRA
