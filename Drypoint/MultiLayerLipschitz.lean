-- Drypoint/MultiLayerLipschitz.lean
-- Zero-sorry multi-layer residual Lipschitz composition and statistical/retention gate invariants.

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Drypoint.MultiLayerLipschitz

/-- Recursive residual Lipschitz product prod_l (1 + alpha_l * lip_l) over arbitrary layer chains. -/
def chainLipProduct : List (ℝ × ℝ) → ℝ
  | [] => 1
  | (alpha, lip) :: rest => (1 + alpha * lip) * chainLipProduct rest

/-- Any sequence of non-negative residual scales and layer Lipschitz bounds has composite Lip >= 1. -/
theorem residual_product_ge_one (layers : List (ℝ × ℝ))
    (hnonneg : ∀ p ∈ layers, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    1 ≤ chainLipProduct layers := by
  induction layers with
  | nil =>
      unfold chainLipProduct
      norm_num
  | cons hd tl ih =>
      unfold chainLipProduct
      have hhd := hnonneg hd List.mem_cons_self
      have htl : ∀ p ∈ tl, 0 ≤ p.1 ∧ 0 ≤ p.2 := fun p hp =>
        hnonneg p (List.mem_cons_of_mem hd hp)
      have ih_ge : 1 ≤ chainLipProduct tl := ih htl
      have hfac : 1 ≤ 1 + hd.1 * hd.2 := by
        linarith [mul_nonneg hhd.1 hhd.2]
      have htl_nonneg : 0 ≤ chainLipProduct tl := by linarith
      calc
        1 = 1 * 1 := by norm_num
        _ ≤ (1 + hd.1 * hd.2) * chainLipProduct tl :=
          mul_le_mul hfac ih_ge (by norm_num) (by linarith)

/-- Tighten layerwise Lipschitz bounds shrinks the composite residual Lipschitz constant. -/
theorem residual_product_monotone :
    ∀ (l1 l2 : List (ℝ × ℝ)),
      l1.length = l2.length →
      (∀ p ∈ l1, 0 ≤ p.1 ∧ 0 ≤ p.2) →
      (∀ p ∈ l2, 0 ≤ p.1 ∧ 0 ≤ p.2) →
      (∀ i : Nat, ∀ (hi1 : i < l1.length) (hi2 : i < l2.length),
        (l1[i]'hi1).1 = (l2[i]'hi2).1 ∧ (l1[i]'hi1).2 ≤ (l2[i]'hi2).2) →
      chainLipProduct l1 ≤ chainLipProduct l2 := by
  intro l1
  induction l1 with
  | nil =>
      intro l2 hlen _ _ _
      cases l2 with
      | nil => exact le_refl 1
      | cons _ _ => cases hlen
  | cons hd1 tl1 ih =>
      intro l2 hlen hnn1 hnn2 hle
      cases l2 with
      | nil => cases hlen
      | cons hd2 tl2 =>
          unfold chainLipProduct
          have hhd_cmp := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          have hhd1_nn := hnn1 hd1 List.mem_cons_self
          have hhd2_nn := hnn2 hd2 List.mem_cons_self
          have hlen_tl : tl1.length = tl2.length := Nat.succ.inj hlen
          have htl_nn1 : ∀ p ∈ tl1, 0 ≤ p.1 ∧ 0 ≤ p.2 := fun p hp =>
            hnn1 p (List.mem_cons_of_mem hd1 hp)
          have htl_nn2 : ∀ p ∈ tl2, 0 ≤ p.1 ∧ 0 ≤ p.2 := fun p hp =>
            hnn2 p (List.mem_cons_of_mem hd2 hp)
          have hle_tl :
              ∀ i : Nat, ∀ (hi1 : i < tl1.length) (hi2 : i < tl2.length),
                (tl1[i]'hi1).1 = (tl2[i]'hi2).1 ∧ (tl1[i]'hi1).2 ≤ (tl2[i]'hi2).2 :=
            fun i hi1 hi2 =>
              hle (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2)
          have ih_tl := ih tl2 hlen_tl htl_nn1 htl_nn2 hle_tl
          have hfac : 1 + hd1.1 * hd1.2 ≤ 1 + hd2.1 * hd2.2 := by
            have ha : hd1.1 = hd2.1 := hhd_cmp.1
            have hl : hd1.2 ≤ hd2.2 := hhd_cmp.2
            rw [ha]
            have hmul : hd2.1 * hd1.2 ≤ hd2.1 * hd2.2 := mul_le_mul_of_nonneg_left hl hhd2_nn.1
            linarith
          have htl1_nn : 0 ≤ chainLipProduct tl1 := by
            linarith [residual_product_ge_one tl1 htl_nn1]
          have hfac2_nn : 0 ≤ 1 + hd2.1 * hd2.2 := by linarith [mul_nonneg hhd2_nn.1 hhd2_nn.2]
          exact mul_le_mul hfac ih_tl htl1_nn hfac2_nn

/-- Exact rational promotion gate envelope (min_n guard, discordant wins > losses, KL <= budget). -/
structure PairedGateEnvelope where
  n : ℕ
  minN : ℕ
  discordantGain : ℕ
  discordantLoss : ℕ
  anchorKl : ℚ
  klBudget : ℚ

def PromoteGate (e : PairedGateEnvelope) : Prop :=
  e.minN ≤ e.n ∧
    e.discordantLoss < e.discordantGain ∧
    0 ≤ e.anchorKl ∧
    e.anchorKl ≤ e.klBudget

/-- Zero-difference / zero-variance balanced discordant models can never pass promotion. -/
theorem equal_models_never_promoted (e : PairedGateEnvelope)
    (heq : e.discordantGain = e.discordantLoss) : ¬ PromoteGate e := by
  rintro ⟨_, hlt, _⟩
  omega

/-- Cross-task retention gate bounding accuracy drop on held-out anchor tasks. -/
def RetentionGate (baseRet candRet maxDrop : ℚ) : Prop :=
  0 ≤ maxDrop ∧ baseRet - candRet ≤ maxDrop

/-- Excessive retention regression strictly blocks overall commit promotion even if target improves. -/
theorem retention_regression_blocks_promotion (e : PairedGateEnvelope)
    (baseRet candRet maxDrop : ℚ)
    (hregress : maxDrop < baseRet - candRet) :
    ¬ (PromoteGate e ∧ RetentionGate baseRet candRet maxDrop) := by
  rintro ⟨_, ⟨_, hle⟩⟩
  linarith

end Drypoint.MultiLayerLipschitz
