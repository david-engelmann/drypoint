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

end Drypoint.Extensions.Float
