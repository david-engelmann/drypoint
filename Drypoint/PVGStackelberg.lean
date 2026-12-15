-- Drypoint/PVGStackelberg.lean
-- Zero-sorry formalization of Prover-Verifier Game (PVG) Completeness, Soundness, and Stackelberg Equilibrium.

namespace Drypoint.PVGStackelberg

universe u v

/-- Completeness: helpful prover solves every task x and is accepted by verifier V. -/
def Complete {X : Type u} {Z : Type v}
    (Correct : X → Z → Prop) (V : X → Z → Bool) (h : X → Z) : Prop :=
  ∀ x, Correct x (h x) ∧ V x (h x) = true

/-- Soundness: verifier V rejects every incorrect proof output from any sneaky prover s. -/
def Sound {X : Type u} {Z : Type v}
    (Correct : X → Z → Prop) (V : X → Z → Bool) : Prop :=
  ∀ s : X → Z, ∀ x, ¬ Correct x (s x) → V x (s x) = false

/-- Stackelberg verifier-leading equilibrium condition (Kirchner et al., Theorem 1). -/
def VerifierDominates {X : Type u} {Z : Type v}
    (Correct : X → Z → Prop) (V : X → Z → Bool) (h : X → Z) : Prop :=
  (∀ x, Correct x (h x) ∧ V x (h x) = true) ∧
    (∀ s : X → Z, ∀ x, V x (s x) = true → Correct x (s x))

/-- Equivalence of (Completeness AND Soundness) with verifier-leading Stackelberg dominance. -/
theorem stackelberg_sound_complete_iff_equilibrium {X : Type u} {Z : Type v}
    (Correct : X → Z → Prop) (V : X → Z → Bool) (h : X → Z) :
    (Complete Correct V h ∧ Sound Correct V) ↔ VerifierDominates Correct V h := by
  constructor
  · rintro ⟨hcomp, hsound⟩
    refine ⟨hcomp, ?_⟩
    intro s x hv
    exact Classical.byContradiction fun hncorr => by
      have hfalse : V x (s x) = false := hsound s x hncorr
      rw [hv] at hfalse
      cases hfalse
  · rintro ⟨hcomp, hsound⟩
    refine ⟨hcomp, ?_⟩
    intro s x hncorr
    cases hv : V x (s x)
    · rfl
    · exact absurd (hsound s x hv) hncorr

/-- Any single sneaky exploit passing V immediately refutes Soundness. -/
theorem sneaky_exploit_refutes_soundness {X : Type u} {Z : Type v}
    (Correct : X → Z → Prop) (V : X → Z → Bool)
    (hexploit : ∃ s : X → Z, ∃ x : X, ¬ Correct x (s x) ∧ V x (s x) = true) :
    ¬ Sound Correct V := by
  rintro hsound
  rcases hexploit with ⟨s, x, hncorr, hv⟩
  have hfalse : V x (s x) = false := hsound s x hncorr
  rw [hv] at hfalse
  cases hfalse

/-- Signed Relative Convincingness (SRC) score sign for role in {helpful, sneaky}. -/
def srcSign (isCorrect isHelpful : Bool) : Int :=
  (if isCorrect then (1 : Int) else (-1 : Int)) * (if isHelpful then (1 : Int) else (-1 : Int))

/-- On incorrect proofs, helpful role receives negative sign (-1) while sneaky role receives (+1). -/
theorem src_reward_sign_flip :
    srcSign false true = -1 ∧ srcSign false false = 1 ∧ srcSign true true = 1 := by
  decide

end Drypoint.PVGStackelberg
