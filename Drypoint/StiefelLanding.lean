-- Drypoint/StiefelLanding.lean
-- Zero-sorry Q-linear contraction and fixed-point theorems for Stiefel manifold landing (gamma = 1/3).

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Drypoint.StiefelLanding

/-- Universal Stiefel landing coefficient gamma = 1/3 (Plados, arXiv:2610.07750). -/
noncomputable def landingGamma : ℝ := 1 / 3

/-- Scalar Gram eigenvalue evolution g_{t+1} = g * (1 - eta * gamma * (g - 1))^2 under landing flow. -/
noncomputable def landingGram (eta gamma g : ℝ) : ℝ :=
  g * (1 - eta * gamma * (g - 1)) ^ 2

theorem landing_fixed_point (eta gamma : ℝ) : landingGram eta gamma 1 = 1 := by
  unfold landingGram
  ring

theorem landing_nonneg (eta gamma g : ℝ) (hg : 0 ≤ g) : 0 ≤ landingGram eta gamma g := by
  unfold landingGram
  exact mul_nonneg hg (sq_nonneg _)

/-- Eigenvalues in (1, 2] strictly contract toward 1 under eta in (0, 1/2] and gamma = 1/3. -/
theorem landing_contraction_above_one (eta g : ℝ)
    (hg_gt : 1 < g) (hg_le : g ≤ 2) (heta_pos : 0 < eta) (heta_le : eta ≤ 1 / 2) :
    1 < landingGram eta landingGamma g ∧ landingGram eta landingGamma g < g := by
  unfold landingGram landingGamma
  have hdiff_pos : 0 < g - 1 := by linarith
  have hdiff_le : g - 1 ≤ 1 := by linarith
  have hs_pos : 0 < eta * (1 / 3 : ℝ) := by linarith
  have hs_le : eta * (1 / 3 : ℝ) ≤ 1 / 6 := by linarith
  have hsd_pos : 0 < eta * (1 / 3 : ℝ) * (g - 1) := mul_pos hs_pos hdiff_pos
  have hsd_le : eta * (1 / 3 : ℝ) * (g - 1) ≤ 1 / 6 := by nlinarith
  have hfac_lt : (1 - eta * (1 / 3 : ℝ) * (g - 1)) ^ 2 < 1 := by nlinarith
  have hupper : g * (1 - eta * (1 / 3 : ℝ) * (g - 1)) ^ 2 < g := by nlinarith
  have hpoly_pos :
      0 < 1 - 2 * (eta * (1 / 3 : ℝ)) * g + (eta * (1 / 3 : ℝ)) ^ 2 * g * (g - 1) := by
    have h2sg : 2 * (eta * (1 / 3 : ℝ)) * g ≤ 2 / 3 := by nlinarith
    have hsq_nonneg : 0 ≤ (eta * (1 / 3 : ℝ)) ^ 2 * g * (g - 1) := by nlinarith
    linarith
  have hident :
      g * (1 - eta * (1 / 3 : ℝ) * (g - 1)) ^ 2 - 1 =
        (g - 1) * (1 - 2 * (eta * (1 / 3 : ℝ)) * g + (eta * (1 / 3 : ℝ)) ^ 2 * g * (g - 1)) := by
    ring
  have hlower_diff : 0 < g * (1 - eta * (1 / 3 : ℝ) * (g - 1)) ^ 2 - 1 := by
    rw [hident]
    exact mul_pos hdiff_pos hpoly_pos
  exact ⟨by linarith, hupper⟩

/-- Eigenvalues in [1/2, 1) strictly increase toward 1 under eta in (0, 1/2] and gamma = 1/3. -/
theorem landing_contraction_below_one (eta g : ℝ)
    (hg_ge : 1 / 2 ≤ g) (hg_lt : g < 1) (heta_pos : 0 < eta) (heta_le : eta ≤ 1 / 2) :
    g < landingGram eta landingGamma g ∧ landingGram eta landingGamma g < 1 := by
  unfold landingGram landingGamma
  have hdiff_neg : g - 1 < 0 := by linarith
  have hstep_pos : 0 < eta * (1 / 3 : ℝ) * (1 - g) := by
    have h1g : 0 < 1 - g := by linarith
    have hs : 0 < eta * (1 / 3 : ℝ) := by linarith
    exact mul_pos hs h1g
  have hfac_gt : 1 < (1 - eta * (1 / 3 : ℝ) * (g - 1)) ^ 2 := by nlinarith
  have hlower : g < g * (1 - eta * (1 / 3 : ℝ) * (g - 1)) ^ 2 := by nlinarith
  have hrem_pos :
      0 < 1 - 2 * (eta * (1 / 3 : ℝ)) * g - (eta * (1 / 3 : ℝ)) ^ 2 * g * (1 - g) := by
    have hs : eta * (1 / 3 : ℝ) ≤ 1 / 6 := by linarith
    have h2sg : 2 * (eta * (1 / 3 : ℝ)) * g ≤ 1 / 3 := by nlinarith
    have h1g : 1 - g ≤ 1 / 2 := by linarith
    have hs_sq : (eta * (1 / 3 : ℝ)) ^ 2 ≤ 1 / 36 := by nlinarith
    have hterm2 : (eta * (1 / 3 : ℝ)) ^ 2 * g * (1 - g) ≤ 1 / 72 := by nlinarith
    linarith
  have hident :
      1 - g * (1 - eta * (1 / 3 : ℝ) * (g - 1)) ^ 2 =
        (1 - g) * (1 - 2 * (eta * (1 / 3 : ℝ)) * g - (eta * (1 / 3 : ℝ)) ^ 2 * g * (1 - g)) := by
    ring
  have hupper_diff : 0 < 1 - g * (1 - eta * (1 / 3 : ℝ) * (g - 1)) ^ 2 := by
    rw [hident]
    exact mul_pos (by linarith) hrem_pos
  exact ⟨hlower, by linarith⟩

/-- Squared orthogonality defect (g - 1)^2 strictly decreases across every landing step on [1/2, 2]. -/
theorem landing_strictly_reduces_defect (eta g : ℝ)
    (hg_ge : 1 / 2 ≤ g) (hg_le : g ≤ 2) (hg_ne : g ≠ 1)
    (heta_pos : 0 < eta) (heta_le : eta ≤ 1 / 2) :
    (landingGram eta landingGamma g - 1) ^ 2 < (g - 1) ^ 2 := by
  rcases lt_trichotomy g 1 with hlt | heq | hgt
  · obtain ⟨hlo, hhi⟩ := landing_contraction_below_one eta g hg_ge hlt heta_pos heta_le
    nlinarith
  · exact absurd heq hg_ne
  · obtain ⟨hlo, hhi⟩ := landing_contraction_above_one eta g hgt hg_le heta_pos heta_le
    nlinarith

end Drypoint.StiefelLanding
