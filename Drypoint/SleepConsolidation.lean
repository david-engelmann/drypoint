-- Drypoint/SleepConsolidation.lean
-- Zero-sorry formalization of sleep reset bounds, IPO loss, deflation monotonicity, and memory-payload routing.

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Drypoint.SleepConsolidation

/-- Quadratic Identity Preference Optimization (IPO) pairwise loss: (margin - target)^2. -/
def ipoLoss (margin target : ℝ) : ℝ :=
  (margin - target) ^ 2

/-- IPO pairwise loss is always non-negative. -/
theorem ipo_loss_nonneg (margin target : ℝ) : 0 ≤ ipoLoss margin target := by
  unfold ipoLoss
  exact sq_nonneg (margin - target)

/-- IPO pairwise loss vanishes identically when the log-probability margin equals target. -/
theorem ipo_zero_at_optimal_margin (target : ℝ) : ipoLoss target target = 0 := by
  unfold ipoLoss
  ring

/-- Resetting empirical anchor shift below 0.002 during sleep consolidation preserves the 0.082 logit ceiling. -/
theorem sleep_reset_restores_cycle_budget (d_post : ℝ)
    (hd : d_post ≤ (2 : ℝ) / 1000) :
    d_post + ((12 : ℝ) / 10000) / (1 - (985 : ℝ) / 1000) ≤ (82 : ℝ) / 1000 := by
  have htail : ((12 : ℝ) / 10000) / (1 - (985 : ℝ) / 1000) = (80 : ℝ) / 1000 := by norm_num
  linarith

/-- Protected-rank deflation ratio r / d_ff is monotonically non-decreasing in protected rank r. -/
theorem deflation_ratio_monotone (r1 r2 d_ff : ℝ) (hd : 0 < d_ff) (hr : r1 ≤ r2) :
    r1 / d_ff ≤ r2 / d_ff :=
  div_le_div_of_nonneg_right hr (le_of_lt hd)

/-- Payload categories under parametric-vs-retrieval memory routing separation. -/
inductive MemoryPayloadKind
  | episodic
  | procedural
  | framing
  deriving DecidableEq

/-- Storage routes under parametric-vs-retrieval memory routing separation. -/
inductive MemoryRoute
  | casRetrieval
  | parametricBake
  | cartridgeKv
  deriving DecidableEq

/-- Pure routing function enforcing strict episodic/procedural/framing separation. -/
def routeMemory : MemoryPayloadKind → MemoryRoute
  | .episodic => .casRetrieval
  | .procedural => .parametricBake
  | .framing => .cartridgeKv

/-- Episodic facts never route to parametric weight baking or synthetic Cartridge KV prefixes. -/
theorem episodic_never_baked_parametrically :
    routeMemory .episodic ≠ .parametricBake ∧ routeMemory .episodic ≠ .cartridgeKv := by
  decide

end Drypoint.SleepConsolidation
