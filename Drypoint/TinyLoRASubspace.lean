-- Drypoint/TinyLoRASubspace.lean
-- Zero-sorry formalization of TinyLoRA (tau_1) subspace scaling and Cauchy-Schwarz entry bounds.

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Drypoint.TinyLoRASubspace

/-- Scalar TinyLoRA linear subspace perturbation sum_{i < u} v_i * P_i. -/
def tinyloraDelta {u : ℕ} (v P : Fin u → ℝ) : ℝ :=
  ∑ i : Fin u, v i * P i

/-- Squared L2 energy of a u-dimensional vector over Fin u. -/
def sumSq {u : ℕ} (v : Fin u → ℝ) : ℝ :=
  ∑ i : Fin u, v i ^ 2

theorem sumSq_nonneg {u : ℕ} (v : Fin u → ℝ) : 0 ≤ sumSq v := by
  unfold sumSq
  exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)

/-- Setting the TinyLoRA parameter vector v to zero yields an exact identity model (delta = 0). -/
theorem tinylora_zero_v {u : ℕ} (P : Fin u → ℝ) :
    tinyloraDelta (fun _ => 0) P = 0 := by
  unfold tinyloraDelta
  exact Finset.sum_eq_zero fun i _ => zero_mul (P i)

/-- TinyLoRA perturbations scale linearly in scalar step multipliers c. -/
theorem tinylora_scale {u : ℕ} (c : ℝ) (v P : Fin u → ℝ) :
    tinyloraDelta (fun i => c * v i) P = c * tinyloraDelta v P := by
  unfold tinyloraDelta
  have hassoc : ∀ i : Fin u, (c * v i) * P i = c * (v i * P i) := fun i => mul_assoc c (v i) (P i)
  simp_rw [hassoc, ← Finset.mul_sum]

/-- Cauchy-Schwarz spectral entry bound: (sum_i v_i P_i)^2 <= ||v||_2^2 * ||P||_2^2. -/
theorem tinylora_cauchy_schwarz {u : ℕ} (v P : Fin u → ℝ) :
    (tinyloraDelta v P) ^ 2 ≤ sumSq v * sumSq P := by
  unfold tinyloraDelta sumSq
  have hnonneg :
      0 ≤ ∑ i : Fin u, ∑ j : Fin u, (v i * P j - v j * P i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hterm :
      ∀ i j : Fin u,
        (v i * P j - v j * P i) ^ 2 =
          (v i ^ 2 * P j ^ 2 + v j ^ 2 * P i ^ 2) + (-(2 : ℝ) * (v i * P i) * (v j * P j)) := by
    intro i j
    ring
  simp_rw [hterm, Finset.sum_add_distrib] at hnonneg
  have h1 :
      (∑ i : Fin u, ∑ j : Fin u, v i ^ 2 * P j ^ 2) =
        (∑ i : Fin u, v i ^ 2) * (∑ j : Fin u, P j ^ 2) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 :
      (∑ i : Fin u, ∑ j : Fin u, v j ^ 2 * P i ^ 2) =
        (∑ i : Fin u, P i ^ 2) * (∑ j : Fin u, v j ^ 2) := by
    have hswap : ∀ i j : Fin u, v j ^ 2 * P i ^ 2 = P i ^ 2 * v j ^ 2 := fun i j => mul_comm _ _
    simp_rw [hswap, ← Finset.mul_sum, ← Finset.sum_mul]
  have h3 :
      (∑ i : Fin u, ∑ j : Fin u, -(2 : ℝ) * (v i * P i) * (v j * P j)) =
        -(2 : ℝ) * ((∑ i : Fin u, v i * P i) ^ 2) := by
    calc
      (∑ i : Fin u, ∑ j : Fin u, -(2 : ℝ) * (v i * P i) * (v j * P j))
          = ∑ i : Fin u, (-(2 : ℝ) * (v i * P i)) * (∑ j : Fin u, v j * P j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum]
      _ = (∑ i : Fin u, -(2 : ℝ) * (v i * P i)) * (∑ j : Fin u, v j * P j) := by
              rw [← Finset.sum_mul]
      _ = (-(2 : ℝ) * ∑ i : Fin u, v i * P i) * (∑ j : Fin u, v j * P j) := by
              rw [← Finset.mul_sum]
      _ = -(2 : ℝ) * ((∑ i : Fin u, v i * P i) ^ 2) := by
              ring
  rw [h1, h2, h3] at hnonneg
  linarith

end Drypoint.TinyLoRASubspace
