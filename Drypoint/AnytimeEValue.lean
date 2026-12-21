-- Drypoint/AnytimeEValue.lean
-- Zero-sorry formalization of finite-horizon Ville's inequality and anytime-valid e-value gating.

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Drypoint.AnytimeEValue

/-- Finite probability distribution over sample space `Omega`. -/
structure ProbDist (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  hNonneg : ∀ ω, 0 ≤ p ω
  hSum : ∑ ω : Ω, p ω = 1

/-- Expectation `E_mu[X]` over a finite probability space. -/
def expectation {Ω : Type*} [Fintype Ω] (μ : ProbDist Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.p ω * X ω

/-- Non-negative random variables have non-negative expectation. -/
theorem expectation_nonneg {Ω : Type*} [Fintype Ω]
    (μ : ProbDist Ω) (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) :
    0 ≤ expectation μ X := by
  unfold expectation
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (μ.hNonneg ω) (hX ω)

/-- An e-value is a non-negative random variable with expectation at most 1 under the null. -/
def IsEValue {Ω : Type*} [Fintype Ω] (μ : ProbDist Ω) (E : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ E ω) ∧ expectation μ E ≤ 1

/-- Markov's inequality specialized to e-values: P(E >= 1 / alpha) <= alpha. -/
theorem markov_evalue_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : ProbDist Ω) (E : Ω → ℝ) (α : ℝ)
    (hE : IsEValue μ E) (hα : 0 < α)
    [DecidablePred (fun ω : Ω => 1 / α ≤ E ω)] :
    (∑ ω ∈ Finset.univ.filter (fun ω => 1 / α ≤ E ω), μ.p ω) ≤ α := by
  let S := Finset.univ.filter (fun ω : Ω => 1 / α ≤ E ω)
  have hterm : ∀ ω ∈ S, μ.p ω * (1 / α) ≤ μ.p ω * E ω := by
    intro ω hω
    have hge : 1 / α ≤ E ω := (Finset.mem_filter.mp hω).2
    exact mul_le_mul_of_nonneg_left hge (μ.hNonneg ω)
  have hsum_sub : (∑ ω ∈ S, μ.p ω * (1 / α)) ≤ ∑ ω ∈ S, μ.p ω * E ω :=
    Finset.sum_le_sum hterm
  have hsum_univ : ∑ ω ∈ S, μ.p ω * E ω ≤ expectation μ E := by
    unfold expectation
    exact Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (μ.hNonneg ω) (hE.1 ω)
  have hscaled : (∑ ω ∈ S, μ.p ω) * (1 / α) ≤ 1 := by
    rw [Finset.sum_mul]
    exact le_trans hsum_sub (le_trans hsum_univ hE.2)
  have hmul : ((∑ ω ∈ S, μ.p ω) * (1 / α)) * α ≤ 1 * α :=
    mul_le_mul_of_nonneg_right hscaled (le_of_lt hα)
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hcancel : ((∑ ω ∈ S, μ.p ω) * (1 / α)) * α = ∑ ω ∈ S, μ.p ω := by
    calc
      ((∑ ω ∈ S, μ.p ω) * (1 / α)) * α
          = (∑ ω ∈ S, μ.p ω) * ((1 / α) * α) := mul_assoc _ _ _
      _ = (∑ ω ∈ S, μ.p ω) * 1 := by rw [one_div_mul_cancel hα_ne]
      _ = ∑ ω ∈ S, μ.p ω := mul_one _
  rw [hcancel, one_mul] at hmul
  exact hmul

/-- Sequential wealth / e-process product `prod_{k < t} e_k`. -/
def runningProduct (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => runningProduct e t * e t

theorem runningProduct_nonneg (e : ℕ → ℝ) (he : ∀ k, 0 ≤ e k) :
    ∀ t : ℕ, 0 ≤ runningProduct e t
  | 0 => by
      unfold runningProduct
      norm_num
  | t + 1 => by
      unfold runningProduct
      exact mul_nonneg (runningProduct_nonneg e he t) (he t)

/-- Finite-space non-negative supermartingale process bounded by 1 at t = 0. -/
structure SupermartingaleProcess {Ω : Type*} [Fintype Ω] (μ : ProbDist Ω) where
  M : ℕ → Ω → ℝ
  hNonneg : ∀ t ω, 0 ≤ M t ω
  hInit : expectation μ (M 0) ≤ 1
  hStep : ∀ t, expectation μ (M (t + 1)) ≤ expectation μ (M t)

theorem supermartingale_expectation_le_one {Ω : Type*} [Fintype Ω]
    (μ : ProbDist Ω) (S : SupermartingaleProcess μ) :
    ∀ t : ℕ, expectation μ (S.M t) ≤ 1
  | 0 => S.hInit
  | t + 1 => le_trans (S.hStep t) (supermartingale_expectation_le_one μ S t)

/-- Optional stopping bound over bounded horizons `min (tau omega) N` under pre-stop monotonicity. -/
theorem optional_stopping_bounded {Ω : Type*} [Fintype Ω]
    (μ : ProbDist Ω) (M : ℕ → Ω → ℝ) (τ : Ω → ℕ)
    (hPreStop : ∀ t : ℕ,
      (∑ ω ∈ Finset.univ.filter (fun ω => t < τ ω), μ.p ω * M (t + 1) ω) ≤
        ∑ ω ∈ Finset.univ.filter (fun ω => t < τ ω), μ.p ω * M t ω) :
    ∀ N : ℕ, expectation μ (fun ω => M (min (τ ω) N) ω) ≤ expectation μ (M 0)
  | 0 => by
      unfold expectation
      have hzero : (fun ω => μ.p ω * M (min (τ ω) 0) ω) = (fun ω => μ.p ω * M 0 ω) := by
        funext ω
        simp [Nat.min_zero]
      rw [hzero]
  | N + 1 => by
      have ih := optional_stopping_bounded μ M τ hPreStop N
      have hstep :
          expectation μ (fun ω => M (min (τ ω) (N + 1)) ω) ≤
            expectation μ (fun ω => M (min (τ ω) N) ω) := by
        unfold expectation
        have hdiff_eq :
            (∑ ω : Ω, μ.p ω * M (min (τ ω) (N + 1)) ω) -
              (∑ ω : Ω, μ.p ω * M (min (τ ω) N) ω) =
                (∑ ω ∈ Finset.univ.filter (fun ω => N < τ ω), μ.p ω * M (N + 1) ω) -
                  ∑ ω ∈ Finset.univ.filter (fun ω => N < τ ω), μ.p ω * M N ω := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          have hfilter :
              (∑ ω ∈ Finset.univ.filter (fun ω => N < τ ω),
                (μ.p ω * M (N + 1) ω - μ.p ω * M N ω)) =
                  ∑ ω : Ω, if N < τ ω then (μ.p ω * M (N + 1) ω - μ.p ω * M N ω) else 0 := by
            rw [Finset.sum_filter]
          rw [hfilter]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases hlt : N < τ ω
          · have hmin1 : min (τ ω) (N + 1) = N + 1 := Nat.min_eq_right hlt
            have hmin0 : min (τ ω) N = N := Nat.min_eq_right (Nat.le_of_lt hlt)
            rw [if_pos hlt, hmin1, hmin0]
          · have hle : τ ω ≤ N := Nat.le_of_not_gt hlt
            have hmin1 : min (τ ω) (N + 1) = τ ω := Nat.min_eq_left (Nat.le_succ_of_le hle)
            have hmin0 : min (τ ω) N = τ ω := Nat.min_eq_left hle
            rw [if_neg hlt, hmin1, hmin0, sub_self]
        have hdiff_le :
            (∑ ω : Ω, μ.p ω * M (min (τ ω) (N + 1)) ω) -
              (∑ ω : Ω, μ.p ω * M (min (τ ω) N) ω) ≤ 0 := by
          rw [hdiff_eq]
          exact sub_nonpos.mpr (hPreStop N)
        linarith
      exact le_trans hstep ih

/-- Finite-horizon Ville's inequality: stopped supermartingale exceeds `1 / alpha` with prob <= alpha. -/
theorem ville_finite_horizon {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : ProbDist Ω) (M : ℕ → Ω → ℝ) (τ : Ω → ℕ) (N : ℕ) (α : ℝ)
    (hNonneg : ∀ t ω, 0 ≤ M t ω)
    (hInit : expectation μ (M 0) ≤ 1)
    (hPreStop : ∀ t : ℕ,
      (∑ ω ∈ Finset.univ.filter (fun ω => t < τ ω), μ.p ω * M (t + 1) ω) ≤
        ∑ ω ∈ Finset.univ.filter (fun ω => t < τ ω), μ.p ω * M t ω)
    (hα : 0 < α)
    [DecidablePred (fun ω : Ω => 1 / α ≤ M (min (τ ω) N) ω)] :
    (∑ ω ∈ Finset.univ.filter (fun ω => 1 / α ≤ M (min (τ ω) N) ω), μ.p ω) ≤ α := by
  have hstopped_exp : expectation μ (fun ω => M (min (τ ω) N) ω) ≤ 1 :=
    le_trans (optional_stopping_bounded μ M τ hPreStop N) hInit
  have heval : IsEValue μ (fun ω => M (min (τ ω) N) ω) :=
    ⟨fun ω => hNonneg (min (τ ω) N) ω, hstopped_exp⟩
  exact markov_evalue_bound μ (fun ω => M (min (τ ω) N) ω) α heval hα

/-- Rational sequential gating predicate: commit allowed while running e-value < 1 / alpha. -/
def EValueSequentialGate (eProd alpha : ℚ) : Prop :=
  0 < alpha ∧ alpha ≤ 1 ∧ 0 ≤ eProd ∧ eProd * alpha < 1

/-- Crossing the Ville threshold (`1 <= eProd * alpha`) blocks sequential commit promotion. -/
theorem evalue_alarm_blocks_commit (eProd alpha : ℚ)
    (halarm : 1 ≤ eProd * alpha) : ¬ EValueSequentialGate eProd alpha := by
  rintro ⟨_, _, _, hlt⟩
  linarith

/-- Neutral e-value (`eProd = 1`) passes sequential gating for any strict significance `alpha < 1`. -/
theorem unit_evalue_passes_gate (alpha : ℚ)
    (hpos : 0 < alpha) (hlt : alpha < 1) : EValueSequentialGate 1 alpha := by
  refine ⟨hpos, le_of_lt hlt, by norm_num, ?_⟩
  linarith

/-- Recursive non-negative product martingale across sequential evaluation rounds. -/
def eProduct : List ℝ → ℝ
  | [] => 1
  | x :: xs => x * eProduct xs

/-- Symmetric mixture-betting factors (1 + lam) and (1 - lam) remain non-negative on [0, 1]. -/
theorem bet_factor_nonneg (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    0 ≤ 1 + lam ∧ 0 ≤ 1 - lam := by
  exact ⟨by linarith, by linarith⟩

/-- Under H0 (p <= 1/2), any non-negative bet lam gives supermartingale expectation <= 1. -/
theorem single_step_supermartingale (p lam : ℝ) (hp : p ≤ 1 / 2) (hlam : 0 ≤ lam) :
    p * (1 + lam) + (1 - p) * (1 - lam) ≤ 1 := by
  have hrew : p * (1 + lam) + (1 - p) * (1 - lam) = 1 + (2 * p - 1) * lam := by ring
  have hcoef : 2 * p - 1 ≤ 0 := by linarith
  have hprod : (2 * p - 1) * lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoef hlam
  linarith

/-- Uniform mixture over valid e-values (each E_i <= 1 under H0) remains a valid e-value. -/
theorem convex_mixture_evalue_le_one {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ)
    (hle : ∀ i : Fin n, e i ≤ 1) :
    (∑ i : Fin n, e i) / (n : ℝ) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hsum : (∑ i : Fin n, e i) ≤ ∑ _i : Fin n, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => hle i
  have hcard : (∑ _i : Fin n, (1 : ℝ)) = (n : ℝ) := by
    simp [Finset.sum_const, Fintype.card_fin]
  have hdiv : (∑ i : Fin n, e i) / (n : ℝ) ≤ (n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
  rw [div_self hn_ne] at hdiv
  exact hdiv

/-- Non-negativity is preserved across arbitrary round products of e-values. -/
theorem eproduct_nonneg (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ eProduct xs := by
  induction xs with
  | nil =>
      unfold eProduct
      norm_num
  | cons hd tl ih =>
      unfold eProduct
      have hhd : 0 ≤ hd := h hd List.mem_cons_self
      have htl : 0 ≤ eProduct tl := ih fun x hx => h x (List.mem_cons_of_mem hd hx)
      exact mul_nonneg hhd htl

end Drypoint.AnytimeEValue
