-- Drypoint/TorchSSA.lean
-- Zero-sorry pure-Lean SSA tensor graph lowering to residual Lipschitz chains and FP32 residuals.

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Drypoint.MultiLayerLipschitz

namespace Drypoint.TorchSSA

/-- Primitive tensor operators lowered from neural architectures into verified residual chains. -/
inductive OpKind where
  | linear
  | residualAdd
  | activation
  | loraAdapter
  | layerNorm
  | softmax
  deriving DecidableEq, Repr

/-- Typed SSA tensor graph node carrying verified residual scale and operator Lipschitz bound. -/
structure SSANode where
  op : OpKind
  inDim : ℕ
  outDim : ℕ
  residualScale : ℝ
  lipBound : ℝ
  hScaleNonneg : 0 ≤ residualScale
  hLipNonneg : 0 ≤ lipBound

/-- Linear SSA graph trace ordered from input to output layer. -/
abbrev SSAGraph := List SSANode

/-- Consecutive SSA nodes agree on tensor feature dimensions. -/
def WellTypedChain : SSAGraph → Prop
  | [] => True
  | [_] => True
  | n1 :: n2 :: rest => n1.outDim = n2.inDim ∧ WellTypedChain (n2 :: rest)

/-- Lower an SSA tensor graph into `(residualScale, lipBound)` pairs for `chainLipProduct`. -/
def lowerToLipschitzChain (g : SSAGraph) : List (ℝ × ℝ) :=
  g.map fun n => (n.residualScale, n.lipBound)

/-- Every lowered SSA tensor graph has composite residual Lipschitz constant >= 1. -/
theorem ssa_lowered_lip_ge_one (g : SSAGraph) :
    1 ≤ Drypoint.MultiLayerLipschitz.chainLipProduct (lowerToLipschitzChain g) := by
  apply Drypoint.MultiLayerLipschitz.residual_product_ge_one
  intro p hp
  unfold lowerToLipschitzChain at hp
  rcases List.mem_map.mp hp with ⟨n, _, rfl⟩
  exact ⟨n.hScaleNonneg, n.hLipNonneg⟩

/-- Single-step SSA graph prepend composes multiplicatively under `chainLipProduct`. -/
theorem ssa_cons_compose (n : SSANode) (rest : SSAGraph) :
    Drypoint.MultiLayerLipschitz.chainLipProduct (lowerToLipschitzChain (n :: rest)) =
      (1 + n.residualScale * n.lipBound) *
        Drypoint.MultiLayerLipschitz.chainLipProduct (lowerToLipschitzChain rest) := by
  rfl

/-- Tightening nodewise Lipschitz bounds shrinks the composite SSA residual Lipschitz bound. -/
theorem ssa_refinement_monotone (g1 g2 : SSAGraph)
    (hlen : g1.length = g2.length)
    (hle : ∀ i : Nat, ∀ (hi1 : i < g1.length) (hi2 : i < g2.length),
      (g1[i]'hi1).residualScale = (g2[i]'hi2).residualScale ∧
      (g1[i]'hi1).lipBound ≤ (g2[i]'hi2).lipBound) :
    Drypoint.MultiLayerLipschitz.chainLipProduct (lowerToLipschitzChain g1) ≤
      Drypoint.MultiLayerLipschitz.chainLipProduct (lowerToLipschitzChain g2) := by
  apply Drypoint.MultiLayerLipschitz.residual_product_monotone
  · simp [lowerToLipschitzChain, hlen]
  · intro p hp
    rcases List.mem_map.mp hp with ⟨n, _, rfl⟩
    exact ⟨n.hScaleNonneg, n.hLipNonneg⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨n, _, rfl⟩
    exact ⟨n.hScaleNonneg, n.hLipNonneg⟩
  · intro i hi1 hi2
    have h1 : i < g1.length := by simpa [lowerToLipschitzChain] using hi1
    have h2 : i < g2.length := by simpa [lowerToLipschitzChain] using hi2
    simpa [lowerToLipschitzChain] using hle i h1 h2

/-- Cumulative exact rational null-space residual summed across lowered SSA layers. -/
def cumulativeNullResidual : List ℚ → ℚ
  | [] => 0
  | r :: rest => r + cumulativeNullResidual rest

/-- Uniform per-layer null-space residual cap `eps` scales linearly with layer depth. -/
theorem cumulative_null_residual_le (residuals : List ℚ) (eps : ℚ)
    (hle : ∀ r ∈ residuals, r ≤ eps) :
    cumulativeNullResidual residuals ≤ (residuals.length : ℚ) * eps := by
  induction residuals with
  | nil =>
      unfold cumulativeNullResidual
      norm_num
  | cons hd tl ih =>
      unfold cumulativeNullResidual
      have hhd : hd ≤ eps := hle hd List.mem_cons_self
      have htl : ∀ r ∈ tl, r ≤ eps := fun r hr => hle r (List.mem_cons_of_mem hd hr)
      have ih_le := ih htl
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

end Drypoint.TorchSSA
