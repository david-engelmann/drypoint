-- Drypoint/MultiRoundEnvelope.lean
-- Multi-round drift envelope for per-round KL and measured-TV drift policies.
--
-- Each round `r` is gated on its mean anchor KL `kl r` against its promoted parent.
-- Two standard facts are taken as hypotheses, because they are facts about the
-- measured distributions rather than about this arithmetic:
--   * Pinsker (averaged with Jensen): mean TV_r ≤ √(mean KL_r / 2), stated square-free
--     as `tv r ^ 2 ≤ kl r / 2`.
--   * Triangle inequality for TV, averaged over the SAME anchor contexts in every
--     round: total mean TV from the base ≤ Σ_r tv r.
-- From these, staying inside a per-round budget bounds total drift linearly in rounds.
-- The second part bounds it from measured per-round TV alone, for large KL budgets.

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Drypoint.MultiRoundEnvelope

/-- Pinsker certificate for one round: `0 ≤ tv` and `tv² ≤ kl / 2`. -/
def PinskerRound (tv kl : ℝ) : Prop :=
  0 ≤ tv ∧ tv ^ 2 ≤ kl / 2

/-- A round inside its KL budget moves the policy at most `ρ` in TV, when `budget / 2 ≤ ρ²`. -/
theorem round_tv_le {tv kl budget ρ : ℝ} (hρ : 0 ≤ ρ) (hb : budget / 2 ≤ ρ ^ 2)
    (hp : PinskerRound tv kl) (hk : kl ≤ budget) : tv ≤ ρ := by
  have hsq : tv ^ 2 ≤ ρ ^ 2 := by linarith [hp.2]
  nlinarith [hp.1, hρ, hsq, mul_self_nonneg (tv - ρ)]

/-- A sum over `range n` of terms each at most `c` is at most `n * c`. -/
theorem sum_range_le (f : ℕ → ℝ) (c : ℝ) :
    ∀ n : ℕ, (∀ r, r < n → f r ≤ c) → (Finset.range n).sum f ≤ (n : ℝ) * c
  | 0, _ => by simp
  | n + 1, h => by
    have ih := sum_range_le f c n (fun r hr => h r (Nat.lt_succ_of_lt hr))
    have hn := h n (Nat.lt_succ_self n)
    have hc : ((n + 1 : ℕ) : ℝ) * c = (n : ℝ) * c + c := by push_cast; ring
    rw [Finset.sum_range_succ, hc]
    linarith

/-- Multi-round envelope: `n` rounds, each inside `budget`, drift at most `n * ρ` in total. -/
theorem multi_round_tv_envelope {n : ℕ} {tv kl : ℕ → ℝ} {totalTV budget ρ : ℝ}
    (hρ : 0 ≤ ρ) (hb : budget / 2 ≤ ρ ^ 2)
    (hpinsker : ∀ r, r < n → PinskerRound (tv r) (kl r))
    (hbudget : ∀ r, r < n → kl r ≤ budget)
    (htri : totalTV ≤ (Finset.range n).sum tv) :
    totalTV ≤ (n : ℝ) * ρ :=
  le_trans htri
    (sum_range_le tv ρ n (fun r hr => round_tv_le hρ hb (hpinsker r hr) (hbudget r hr)))

/-- The default per-round budget `0.003362` nats gives `ρ = 0.041` exactly: `0.041² = 0.003362 / 2`. -/
theorem default_budget_rho : (3362 / 1000000 : ℝ) / 2 ≤ (41 / 1000 : ℝ) ^ 2 := by
  norm_num

/-- Default five-round cap: up to five rounds inside `0.003362` nats keep mean TV drift ≤ `0.205`. -/
theorem default_total_drift_cap {n : ℕ} {tv kl : ℕ → ℝ} {totalTV : ℝ} (hn : n ≤ 5)
    (hpinsker : ∀ r, r < n → PinskerRound (tv r) (kl r))
    (hbudget : ∀ r, r < n → kl r ≤ 3362 / 1000000)
    (htri : totalTV ≤ (Finset.range n).sum tv) :
    totalTV ≤ 205 / 1000 := by
  have h := multi_round_tv_envelope (ρ := 41 / 1000) (by norm_num) default_budget_rho
    hpinsker hbudget htri
  have hn' : (n : ℝ) ≤ 5 := by exact_mod_cast hn
  linarith

/-! ### Measured per-round TV

At a large KL budget, Pinsker no longer keeps a round under the cap: √(0.107584 / 2) > 0.205.
So the gate also caps each round's *measured* mean TV from its parent, on the shared anchor
contexts, and the envelope needs only the triangle inequality. Pinsker drops out. -/

/-- Rounds whose measured TV from their parent is at most `τ` drift at most `n * τ` in total. -/
theorem total_tv_le_measured_chain {n : ℕ} {tv : ℕ → ℝ} {totalTV τ : ℝ}
    (hround : ∀ r, r < n → tv r ≤ τ)
    (htri : totalTV ≤ (Finset.range n).sum tv) :
    totalTV ≤ (n : ℝ) * τ :=
  le_trans htri (sum_range_le tv τ n hround)

/-- With the per-round TV cap `0.041`, up to five rounds keep mean TV drift ≤ `0.205`,
whatever their KL budget. -/
theorem measured_total_drift_cap {n : ℕ} {tv : ℕ → ℝ} {totalTV : ℝ} (hn : n ≤ 5)
    (hround : ∀ r, r < n → tv r ≤ 41 / 1000)
    (htri : totalTV ≤ (Finset.range n).sum tv) :
    totalTV ≤ 205 / 1000 := by
  have h := total_tv_le_measured_chain hround htri
  have hn' : (n : ℝ) ≤ 5 := by exact_mod_cast hn
  linarith

/-- A three-round run splits the cap three ways: rounds with measured TV ≤ `0.068` keep
mean TV drift ≤ `0.205`. -/
theorem measured_three_round_cap {n : ℕ} {tv : ℕ → ℝ} {totalTV : ℝ} (hn : n ≤ 3)
    (hround : ∀ r, r < n → tv r ≤ 68 / 1000)
    (htri : totalTV ≤ (Finset.range n).sum tv) :
    totalTV ≤ 205 / 1000 := by
  have h := total_tv_le_measured_chain hround htri
  have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn
  linarith

/-- The Amendment 1 KL budget is outside the Pinsker envelope: one round may exceed the cap. -/
theorem amendment_budget_exceeds_pinsker_cap :
    (205 / 1000 : ℝ) ^ 2 < (107584 / 1000000 : ℝ) / 2 := by
  norm_num

/-! ### Regime-scoped drift envelopes (`rlvr`, `sft`, `hybrid`)

SFT warm-start rounds exhibit larger KL divergence from the base model than RLVR rounds
while remaining bounded in measured total variation. These theorems formalize the
hybrid composition rule (one SFT warm-start round followed by `n` RLVR rounds) and record
why an SFT round cannot share the RLVR KL ceiling. -/

/-- Hybrid warm-start envelope: one SFT round with measured TV at most `τ_sft` followed by
`n` RLVR rounds each at most `τ_rlvr` keeps total mean TV drift ≤ `τ_sft + n * τ_rlvr`. -/
theorem hybrid_warmstart_then_rlvr_cap {n : ℕ} {tv : ℕ → ℝ} {tv_sft τ_sft τ_rlvr totalTV : ℝ}
    (hsft : tv_sft ≤ τ_sft)
    (hrlvr : ∀ r, r < n → tv r ≤ τ_rlvr)
    (htri : totalTV ≤ tv_sft + (Finset.range n).sum tv) :
    totalTV ≤ τ_sft + (n : ℝ) * τ_rlvr := by
  have hsum : (Finset.range n).sum tv ≤ (n : ℝ) * τ_rlvr :=
    sum_range_le tv τ_rlvr n hrlvr
  linarith

/-- Hybrid regime cap: one SFT warm-start round (≤ `0.15`) plus up to two RLVR rounds
(each ≤ `0.068`) keep total mean TV drift ≤ `0.30` (`0.15 + 2 * 0.068 = 0.286 ≤ 0.30`). -/
theorem hybrid_sft_plus_two_rlvr_cap {n : ℕ} {tv : ℕ → ℝ} {tv_sft totalTV : ℝ}
    (hn : n ≤ 2)
    (hsft : tv_sft ≤ 15 / 100)
    (hrlvr : ∀ r, r < n → tv r ≤ 68 / 1000)
    (htri : totalTV ≤ tv_sft + (Finset.range n).sum tv) :
    totalTV ≤ 30 / 100 := by
  have h : totalTV ≤ 15 / 100 + (n : ℝ) * (68 / 1000) :=
    hybrid_warmstart_then_rlvr_cap hsft hrlvr htri
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  linarith

/-- Observed SFT KL (`1.5475` nats) exceeds the RLVR KL cap (`0.430336` nats), while its
measured TV (`0.1329`) stays inside the regime-scoped SFT per-round cap (`0.15`). -/
theorem sft_regime_exceeds_rlvr_kl_cap :
    (430336 / 1000000 : ℝ) < (15475 / 10000 : ℝ) ∧ (1329 / 10000 : ℝ) ≤ (15 / 100 : ℝ) := by
  exact ⟨by norm_num, by norm_num⟩

end Drypoint.MultiRoundEnvelope
