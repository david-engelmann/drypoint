-- Drypoint/ModularLipschitz.lean
-- Geometric step-budget decay bounds certifying finite-step drift <= asymptotic ceiling.

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Drypoint.ModularLipschitz

/-- Geometric step-decay envelope parameters certifying asymptotic KL <= 0.003362 nats. -/
structure DecayEnvelope where
  eps0 : ℝ
  gamma : ℝ
  deltaReset : ℝ
  hEpsNonneg : 0 ≤ eps0
  hGammaRange : 0 ≤ gamma ∧ gamma < 1
  hResetNonneg : 0 ≤ deltaReset

/-- Closed-form asymptotic logit ceiling: deltaReset + eps0 / (1 - gamma). -/
noncomputable def asymptoticLogitCeiling (env : DecayEnvelope) : ℝ :=
  env.deltaReset + env.eps0 / (1 - env.gamma)

/-- Finite-step sum identity for geometric decay (1 - r) factor. -/
lemma geom_sum_mul_one_sub (r : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, r ^ k) * (1 - r) = 1 - r ^ n := by
  have h := geom_sum_mul r n
  linarith

/-- Any n-step geometric step-budget sum stays bounded by asymptoticLogitCeiling. -/
theorem finite_step_le_asymptotic (env : DecayEnvelope) (n : ℕ) :
    env.deltaReset + ∑ k ∈ Finset.range n, env.eps0 * env.gamma ^ k ≤
      asymptoticLogitCeiling env := by
  unfold asymptoticLogitCeiling
  have hone : 0 < 1 - env.gamma := sub_pos.mpr env.hGammaRange.2
  have hne : 1 - env.gamma ≠ 0 := ne_of_gt hone
  have hsum : ∑ k ∈ Finset.range n, env.gamma ^ k = (1 - env.gamma ^ n) / (1 - env.gamma) := by
    rw [eq_div_iff hne]
    exact geom_sum_mul_one_sub env.gamma n
  have hpow : 0 ≤ env.gamma ^ n := pow_nonneg env.hGammaRange.1 n
  have hle : (1 - env.gamma ^ n) / (1 - env.gamma) ≤ 1 / (1 - env.gamma) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hone)
  have hmul : env.eps0 * ∑ k ∈ Finset.range n, env.gamma ^ k ≤ env.eps0 * (1 / (1 - env.gamma)) :=
    mul_le_mul_of_nonneg_left (hsum ▸ hle) env.hEpsNonneg
  rw [← Finset.mul_sum]
  have hrhs : env.eps0 * (1 / (1 - env.gamma)) = env.eps0 / (1 - env.gamma) := by ring
  linarith

/-- Standard 200-step geometric decay cycle envelope: 0.002 + 0.0012 / (1 - 0.985) = 0.082 logits. -/
noncomputable def defaultSleepEnvelope : DecayEnvelope where
  eps0 := 12 / 10000
  gamma := 985 / 1000
  deltaReset := 2 / 1000
  hEpsNonneg := by norm_num
  hGammaRange := by constructor <;> norm_num
  hResetNonneg := by norm_num

theorem default_asymptotic_logit_bound :
    asymptoticLogitCeiling defaultSleepEnvelope ≤ 82 / 1000 := by
  unfold asymptoticLogitCeiling defaultSleepEnvelope
  norm_num

theorem default_asymptotic_kl_bound :
    (1 / 2 : ℝ) * (asymptoticLogitCeiling defaultSleepEnvelope) ^ 2 ≤ 3362 / 1000000 := by
  unfold asymptoticLogitCeiling defaultSleepEnvelope
  norm_num

end Drypoint.ModularLipschitz
