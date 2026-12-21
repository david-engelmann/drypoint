-- Drypoint/OffPolicyMasking.lean
-- Zero-sorry formalization of batch-32 speculation shutoff and DAPO/KL off-policy masking.

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Drypoint.OffPolicyMasking

/-- Dynamic speculative draft token depth cap by active batch concurrency. -/
def specDraftDepth (batch : ℕ) : ℕ :=
  if 32 < batch then 0 else if batch ≤ 8 then 3 else 2

/-- Speculative decoding shuts off (depth = 0) strictly above batch concurrency 32. -/
theorem batch_concurrency_shutoff (batch : ℕ) (h : 32 < batch) :
    specDraftDepth batch = 0 := by
  unfold specDraftDepth
  simp [h]

/-- Draft depth never exceeds the k = 3 target verification ceiling. -/
theorem spec_draft_depth_le_three (batch : ℕ) :
    specDraftDepth batch ≤ 3 := by
  unfold specDraftDepth
  split_ifs <;> norm_num

/-- Two-sided importance-sampling ratio clipping operator. -/
def clipRatio (lo hi r : ℝ) : ℝ :=
  min hi (max lo r)

/-- Clipped IS ratios always stay inside [lo, hi] whenever lo <= hi. -/
theorem clipped_is_ratio_bounded (lo hi r : ℝ) (hle : lo ≤ hi) :
    lo ≤ clipRatio lo hi r ∧ clipRatio lo hi r ≤ hi := by
  unfold clipRatio
  exact ⟨le_min hle (le_max_left lo r), min_le_left hi (max lo r)⟩

/-- Off-policy sequence gating zeroes weights when sequence k3 KL exceeds threshold tau. -/
noncomputable def offPolicyWeight (tau kl w : ℝ) : ℝ :=
  if kl ≤ tau then w else 0

theorem off_policy_mask_zeros_stale (tau kl w : ℝ) (hstale : tau < kl) :
    offPolicyWeight tau kl w = 0 := by
  unfold offPolicyWeight
  have hnot : ¬ (kl ≤ tau) := not_le.mpr hstale
  simp [hnot]

/-- DAPO Clip-Higher bounds [0.8, 1.28] guarantee strictly positive IS weights on kept tokens. -/
theorem clipped_dapo_positive (r : ℝ) :
    0 < clipRatio (4 / 5) (128 / 100) r := by
  have hb := (clipped_is_ratio_bounded (4 / 5) (128 / 100) r (by norm_num)).1
  linarith

end Drypoint.OffPolicyMasking
