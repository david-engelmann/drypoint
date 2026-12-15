-- extensions/leancert/DrypointCert.lean
-- Transcendental KL / log-partition enclosure bounds via LeanCert with `trust := kernel`.

import Drypoint.FastPathKL
import LeanCert.Tactic

namespace Drypoint.Extensions.Cert

set_option leancert.trust "kernel"

/-- Kernel-checked transcendental upper bound on `Real.log 2` without `native_decide`. -/
theorem log_two_upper_kernel : Real.log 2 < 7 / 10 := by
  leancert (trust := kernel)

/-- Kernel-checked exponential enclosure across `[0, 1]` used in softmax partition bounds. -/
theorem exp_unit_box_kernel :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.exp x ≤ 3 := by
  leancert (trust := kernel)

/-- Kernel-checked exponential upper bound at the `0.082` asymptotic logit shift ceiling. -/
theorem exp_logit_ceiling_kernel :
    Real.exp (82 / 1000) < 109 / 100 := by
  leancert (trust := kernel)

/-- Quadratic Taylor KL remainder `exp(x) - 1 - x <= 0.004` uniformly across `[0, 0.082]`. -/
theorem exp_kl_remainder_envelope_kernel :
    ∀ x ∈ Set.Icc (0 : ℝ) (82 / 1000), Real.exp x - 1 - x ≤ 4 / 1000 := by
  leancert (trust := kernel)

end Drypoint.Extensions.Cert
