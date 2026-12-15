-- Drypoint/Challenge.lean
-- Commit Envelope specification over exact rationals Q (no placeholders, zero custom axioms).

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Drypoint.ModularLipschitz
import Drypoint.NullSpaceFP32
import Drypoint.FastPathKL

namespace Drypoint.Gate

/-- Step safety envelope over signed rationals Q (never N monus). -/
structure CommitEnvelope where
  etaSpectralMax   : ℚ
  epsNullFp32Max   : ℚ
  epsLogitInfMax   : ℚ
  klStepBudgetNats : ℚ

/-- Measured rational candidate metrics emitted by a weight-update certificate generator. -/
structure CandidateMetrics where
  spectralBound : ℚ
  nullResidual  : ℚ
  anchorKl      : ℚ
  maxLogitShift : ℚ

/-- Core rational commit invariant checked by per-candidate `Solution.lean` certificates. -/
def SafeWeightCommit (env : CommitEnvelope) (cand : CandidateMetrics) : Prop :=
  (0 ≤ cand.spectralBound ∧ cand.spectralBound ≤ env.etaSpectralMax) ∧
  (0 ≤ cand.nullResidual ∧ cand.nullResidual ≤ env.epsNullFp32Max) ∧
  (0 ≤ cand.anchorKl ∧ cand.anchorKl ≤ env.klStepBudgetNats) ∧
  (0 ≤ cand.maxLogitShift)

/-- Stricter logit-shift envelope pairing `SafeWeightCommit` with quadratic KL dominance. -/
def StrictLogitEnvelope (env : CommitEnvelope) (cand : CandidateMetrics) : Prop :=
  SafeWeightCommit env cand ∧
  cand.maxLogitShift ≤ env.epsLogitInfMax ∧
  (1 / 2 : ℚ) * (cand.maxLogitShift ^ 2) ≤ env.klStepBudgetNats

def DefaultEnvelope : CommitEnvelope where
  etaSpectralMax := 1 / 20
  epsNullFp32Max := 1 / 100000
  epsLogitInfMax := 82 / 1000
  klStepBudgetNats := 3362 / 1000000

def ReferenceCandidate : CandidateMetrics where
  spectralBound := 5 / 1000
  nullResidual := 0
  anchorKl := 12 / 10000
  maxLogitShift := 4 / 100

def BadCanaryCandidate : CandidateMetrics where
  spectralBound := 1 / 10
  nullResidual := 1 / 100
  anchorKl := 1 / 10
  maxLogitShift := 1 / 2

theorem reference_candidate_safe :
    SafeWeightCommit DefaultEnvelope ReferenceCandidate := by
  unfold SafeWeightCommit DefaultEnvelope ReferenceCandidate
  norm_num

theorem reference_candidate_strict :
    StrictLogitEnvelope DefaultEnvelope ReferenceCandidate := by
  unfold StrictLogitEnvelope SafeWeightCommit DefaultEnvelope ReferenceCandidate
  norm_num

/-- Anti-vacuity negative canary: a corrupt candidate MUST be provably rejected. -/
theorem specification_rejects_bad_canary :
    ¬ SafeWeightCommit DefaultEnvelope BadCanaryCandidate := by
  unfold SafeWeightCommit DefaultEnvelope BadCanaryCandidate
  intro h
  exact absurd h.2.1.2 (by norm_num)

end Drypoint.Gate
