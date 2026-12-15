-- extensions/floatlib/DrypointFloat.lean
-- IEEE-754 Binary32 kernel-verified rounding proofs powered by FloatLib.

import Drypoint.NullSpaceFP32
import FloatLib

namespace Drypoint.Extensions.Float

open FloatLib.Floats

/-- Binary32 executable addition matches IEEE-754 Binary32 reference semantics. -/
theorem binary32_add_matches_spec (x y : Binary32) :
    x + y = ExecFloat.Spec.add x y :=
  ExecFloat.Proof.add_eq_spec x y

/-- Binary32 reference addition closed inside the Lean kernel via `float_decide`. -/
theorem binary32_unit_sum_exact :
    ((1.5 : Binary32) + (2.25 : Binary32) == (3.75 : Binary32)) = true := by
  float_decide

/-- Concrete IEEE-754 Binary32 orthogonal dot-product cancellation verified inside the kernel. -/
theorem binary32_orthogonal_dot_zero :
    (((1.0 : Binary32) * (0.0 : Binary32)) + ((0.0 : Binary32) * (1.0 : Binary32)) ==
      (0.0 : Binary32)) = true := by
  float_decide

/-- Concrete Binary32 Higham roundoff absorption stays strictly inside `1e-5` null-space residual. -/
theorem binary32_small_residual_within_cap :
    (((1.0 : Binary32) + (0.000001 : Binary32)) - (1.0 : Binary32) ≤ (0.00001 : Binary32)) =
      true := by
  float_decide

end Drypoint.Extensions.Float
