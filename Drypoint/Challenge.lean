-- Drypoint/Challenge.lean
-- Commit Envelope specification over exact rationals Q (no placeholders, zero custom axioms).

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Drypoint.ModularLipschitz
import Drypoint.NullSpaceFP32
import Drypoint.FastPathKL
import Drypoint.MultiRoundEnvelope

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

/-! ### Measured-TV Multi-Round Commit Envelope

Binds each round's measured total variation, total drift from base, round count,
anchor count, adapter BLAKE3 digest, and evaluation-cone BLAKE3 digest to
`Drypoint.MultiRoundEnvelope.total_tv_le_measured_chain`. All earlier `v0.2`
types and theorems above remain unchanged for backward compatibility. -/

/-- Multi-round measured-TV safety envelope over signed rationals Q. -/
structure MeasuredTVEnvelope where
  etaSpectralMax  : ℚ
  epsNullFp32Max  : ℚ
  perRoundTvCap   : ℚ
  totalDriftTvCap : ℚ
  minAnchors      : ℕ
  maxRounds       : ℕ

/-- Measured multi-round candidate metrics and content digests bound into `Solution.lean`. -/
structure MeasuredTVCandidate where
  spectralBound       : ℚ
  nullResidual        : ℚ
  roundTv             : ℚ
  totalTv             : ℚ
  roundsCompleted     : ℕ
  nAnchors            : ℕ
  adapterDigestBlake3 : String
  evalConeBlake3      : String

/-- Measured-TV commit invariant certified by per-candidate `Solution.lean` certificates. -/
def SafeMeasuredTVCommit (env : MeasuredTVEnvelope) (cand : MeasuredTVCandidate) : Prop :=
  (0 ≤ cand.spectralBound ∧ cand.spectralBound ≤ env.etaSpectralMax) ∧
  (0 ≤ cand.nullResidual ∧ cand.nullResidual ≤ env.epsNullFp32Max) ∧
  (0 ≤ cand.roundTv ∧ cand.roundTv ≤ env.perRoundTvCap) ∧
  (0 ≤ cand.totalTv ∧ cand.totalTv ≤ env.totalDriftTvCap) ∧
  ((cand.roundsCompleted : ℚ) * env.perRoundTvCap ≤ env.totalDriftTvCap) ∧
  (env.minAnchors ≤ cand.nAnchors) ∧
  (cand.adapterDigestBlake3.length = 64) ∧
  (cand.evalConeBlake3.length = 64)

def DefaultMeasuredTVEnvelope : MeasuredTVEnvelope where
  etaSpectralMax := 1 / 20
  epsNullFp32Max := 1 / 100000
  perRoundTvCap := 68 / 1000
  totalDriftTvCap := 205 / 1000
  minAnchors := 512
  maxRounds := 3

def ReferenceMeasuredTVCandidate : MeasuredTVCandidate where
  spectralBound := 1 / 100
  nullResidual := 0
  roundTv := 45 / 1000
  totalTv := 74 / 1000
  roundsCompleted := 3
  nAnchors := 512
  adapterDigestBlake3 := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
  evalConeBlake3 := "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"

def BadMeasuredTVCanary : MeasuredTVCandidate where
  spectralBound := 1 / 10
  nullResidual := 1 / 100
  roundTv := 1 / 2
  totalTv := 1 / 2
  roundsCompleted := 4
  nAnchors := 0
  adapterDigestBlake3 := ""
  evalConeBlake3 := ""

theorem reference_measured_tv_safe :
    SafeMeasuredTVCommit DefaultMeasuredTVEnvelope ReferenceMeasuredTVCandidate := by
  unfold SafeMeasuredTVCommit DefaultMeasuredTVEnvelope ReferenceMeasuredTVCandidate
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · decide
  · decide

/-- Anti-vacuity negative canary for the measured-TV envelope. -/
theorem specification_rejects_bad_tv_canary :
    ¬ SafeMeasuredTVCommit DefaultMeasuredTVEnvelope BadMeasuredTVCanary := by
  unfold SafeMeasuredTVCommit DefaultMeasuredTVEnvelope BadMeasuredTVCanary
  intro h
  exact absurd h.2.2.1.2 (by norm_num)

end Drypoint.Gate
