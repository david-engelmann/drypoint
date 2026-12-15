-- Drypoint/NullSpaceFP32.lean
-- Exact rational IEEE-754 Binary32 vs BF16 roundoff separation bounds.

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Drypoint.NullSpaceFP32

/-- Binary32 unit roundoff u_32 = 2^-24. -/
def unitRoundoff32 : ℚ := (1 : ℚ) / (2 ^ 24)

/-- BFloat16 unit roundoff u_bf16 = 2^-8. -/
def unitRoundoffBF16 : ℚ := (1 : ℚ) / (2 ^ 8)

/-- Higham inner-product rounding factor gamma_n = (n * u_32) / (1 - n * u_32). -/
def gammaFactor32 (n : ℕ) : ℚ :=
  ((n : ℚ) * unitRoundoff32) / (1 - (n : ℚ) * unitRoundoff32)

/-- Null-space non-interference residual predicate over exact rationals. -/
def NullSpaceResidualBounded (residual epsNullMax : ℚ) : Prop :=
  0 ≤ residual ∧ residual ≤ epsNullMax

theorem unitRoundoff32_pos : 0 < unitRoundoff32 := by
  unfold unitRoundoff32
  norm_num

/-- Binary32 unit roundoff stays well below the 1e-5 null-space residual cap. -/
theorem fp32_within_null_eps : unitRoundoff32 < (1 : ℚ) / 100000 := by
  unfold unitRoundoff32
  norm_num

/-- BFloat16 unit roundoff violates the 1e-5 null-space cap (quantization noise > 390x cap). -/
theorem bf16_violates_null_eps : (1 : ℚ) / 100000 < unitRoundoffBF16 := by
  unfold unitRoundoffBF16
  norm_num

/-- Positive Higham rounding factor whenever dimension n obeys n * u_32 < 1. -/
theorem gammaFactor32_pos {n : ℕ} (hn : 0 < n) (hbound : (n : ℚ) * unitRoundoff32 < 1) :
    0 < gammaFactor32 n := by
  unfold gammaFactor32
  have hnum : 0 < (n : ℚ) * unitRoundoff32 := mul_pos (Nat.cast_pos.mpr hn) unitRoundoff32_pos
  have hden : 0 < 1 - (n : ℚ) * unitRoundoff32 := sub_pos.mpr hbound
  exact div_pos hnum hden

end Drypoint.NullSpaceFP32
