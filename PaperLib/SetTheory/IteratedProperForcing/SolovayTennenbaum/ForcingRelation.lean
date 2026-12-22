module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelRecursion

/-!
# Kunen Weak Forcing Relation and Internal Definability

Development (under standard Lean axioms) of Kunen's weak forcing relation over an arbitrary
transitive $\mathrm{ZF}$-model class `M : ZFClass.{u}` and forcing preorder `(pSet, leSet, one)`:

1. **Atomic forcing (`ZFSet.StFrcsEq`, `ZFSet.StFrcsMem`)**: well-founded definition of equality
   forcing by recursion on `max τ₁.rank τ₂.rank`, non-recursive membership forcing, algebraic
   laws (symmetry, reflexivity, transitivity, monotonicity, density, congruence), and syntactic
   check-name decidability (`stFrcsEq_checkName_iff`, `stFrcsMem_checkName_iff`).
2. **Internal definability (`isDef_forcesEq`, `isDef_forcesMem`)**: transitive forcing witnesses
   (`ZFClass.IsForcesWitness`) constructed in `M` by transfinite recursion on rank, yielding
   uniform first-order definability of `StFrcsEq` and `StFrcsMem` in
   `(pSet, leSet, p, τ₁, τ₂)`.
3. **General forcing (`ZFClass.StFrcs`)**: structural recursion on `Language.set.BoundedFormula`,
   monotonicity, density, congruence, derived connective rules (`∼`, `⊓`, `⊔`, `ex`, bounded
   check-name quantifiers), and uniform definability (`isDef_forces`).

## Main declarations

- `ZFSet.StFrcsEq`, `ZFSet.stFrcsEq_iff`, `ZFSet.StFrcsMem`, `ZFSet.stFrcsMem_iff`.
- `ZFClass.IsForcesWitness`, `ZFClass.isDef_forcesEq`, `ZFClass.isDef_forcesMem`.
- `ZFClass.evalNameM`, `ZFClass.StFrcs`, `ZFClass.StFrcs.mono`, `ZFClass.StFrcs.dense`,
  `ZFClass.StFrcs.congr`, `ZFClass.isDef_forces`.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language

/-! ### 1. Atomic Forcing Relations `StFrcsEq` and `StFrcsMem` -/

namespace ZFSet

/-- Rank metric `max x.1.rank x.2.rank` used for well-founded recursion of `StFrcsEq`. -/
noncomputable def pairRank (x : ZFSet.{u} × ZFSet.{u}) : Ordinal.{u} :=
  max x.1.rank x.2.rank

theorem pairRank_wf : WellFounded (InvImage (· < ·) pairRank) :=
  InvImage.wf pairRank wellFounded_lt

theorem pairRank_lt_of_pair_mem {σ s σ' s' τ₁ τ₂ : ZFSet.{u}}
    (h₁ : pair σ s ∈ τ₁) (h₂ : pair σ' s' ∈ τ₂) :
    pairRank (σ, σ') < pairRank (τ₁, τ₂) :=
  max_lt (lt_of_lt_of_le (rank_lt_of_pair_mem h₁) (le_max_left _ _))
    (lt_of_lt_of_le (rank_lt_of_pair_mem h₂) (le_max_right _ _))

theorem pairRank_lt_swap_of_pair_mem {σ s σ' s' τ₁ τ₂ : ZFSet.{u}}
    (h₁ : pair σ s ∈ τ₁) (h₂ : pair σ' s' ∈ τ₂) :
    pairRank (σ', σ) < pairRank (τ₁, τ₂) :=
  max_lt (lt_of_lt_of_le (rank_lt_of_pair_mem h₂) (le_max_right _ _))
    (lt_of_lt_of_le (rank_lt_of_pair_mem h₁) (le_max_left _ _))

/-- Kunen weak equality forcing relation $p \Vdash^* \tau_1 = \tau_2$ relative to a forcing
preorder `(pSet, leSet)` (requiring `p ∈ pSet`). -/
noncomputable def StFrcsEq (pSet leSet p τ₁ τ₂ : ZFSet.{u}) : Prop :=
  WellFounded.fix (C := fun _ ↦ ZFSet.{u} → Prop) pairRank_wf (fun x ih p ↦
    p ∈ pSet ∧
    (∀ (σ s : ZFSet.{u}) (h₁ : pair σ s ∈ x.1), s ∈ pSet →
      ∀ q ∈ pSet, pair q p ∈ leSet → pair q s ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧
          ∃ (σ' s' : ZFSet.{u}) (h₂ : pair σ' s' ∈ x.2), s' ∈ pSet ∧
            pair r s' ∈ leSet ∧ ih (σ, σ') (pairRank_lt_of_pair_mem h₁ h₂) r) ∧
    (∀ (σ' s' : ZFSet.{u}) (h₂ : pair σ' s' ∈ x.2), s' ∈ pSet →
      ∀ q ∈ pSet, pair q p ∈ leSet → pair q s' ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧
          ∃ (σ s : ZFSet.{u}) (h₁ : pair σ s ∈ x.1), s ∈ pSet ∧
            pair r s ∈ leSet ∧ ih (σ', σ) (pairRank_lt_swap_of_pair_mem h₁ h₂) r)) (τ₁, τ₂) p

/-- One-step unfolding of `ZFSet.StFrcsEq`. -/
theorem stFrcsEq_iff {pSet leSet p τ₁ τ₂ : ZFSet.{u}} :
    StFrcsEq pSet leSet p τ₁ τ₂ ↔
      p ∈ pSet ∧
      (∀ σ s, pair σ s ∈ τ₁ → s ∈ pSet →
        ∀ q ∈ pSet, pair q p ∈ leSet → pair q s ∈ leSet →
          ∃ r ∈ pSet, pair r q ∈ leSet ∧
            ∃ σ' s', pair σ' s' ∈ τ₂ ∧ s' ∈ pSet ∧ pair r s' ∈ leSet ∧
              StFrcsEq pSet leSet r σ σ') ∧
      (∀ σ' s', pair σ' s' ∈ τ₂ → s' ∈ pSet →
        ∀ q ∈ pSet, pair q p ∈ leSet → pair q s' ∈ leSet →
          ∃ r ∈ pSet, pair r q ∈ leSet ∧
            ∃ σ s, pair σ s ∈ τ₁ ∧ s ∈ pSet ∧ pair r s ∈ leSet ∧
              StFrcsEq pSet leSet r σ' σ) := by
  let F : (x : ZFSet.{u} × ZFSet.{u}) →
      ((y : ZFSet.{u} × ZFSet.{u}) → InvImage (· < ·) pairRank y x → ZFSet.{u} → Prop) →
      ZFSet.{u} → Prop :=
    fun x ih p ↦
      p ∈ pSet ∧
      (∀ (σ s : ZFSet.{u}) (h₁ : pair σ s ∈ x.1), s ∈ pSet →
        ∀ q ∈ pSet, pair q p ∈ leSet → pair q s ∈ leSet →
          ∃ r ∈ pSet, pair r q ∈ leSet ∧
            ∃ (σ' s' : ZFSet.{u}) (h₂ : pair σ' s' ∈ x.2), s' ∈ pSet ∧
              pair r s' ∈ leSet ∧ ih (σ, σ') (pairRank_lt_of_pair_mem h₁ h₂) r) ∧
      (∀ (σ' s' : ZFSet.{u}) (h₂ : pair σ' s' ∈ x.2), s' ∈ pSet →
        ∀ q ∈ pSet, pair q p ∈ leSet → pair q s' ∈ leSet →
          ∃ r ∈ pSet, pair r q ∈ leSet ∧
            ∃ (σ s : ZFSet.{u}) (h₁ : pair σ s ∈ x.1), s ∈ pSet ∧
              pair r s ∈ leSet ∧ ih (σ', σ) (pairRank_lt_swap_of_pair_mem h₁ h₂) r)
  have h : WellFounded.fix (C := fun _ ↦ ZFSet.{u} → Prop) pairRank_wf F (τ₁, τ₂) p =
      F (τ₁, τ₂)
        (fun y _ ↦ WellFounded.fix (C := fun _ ↦ ZFSet.{u} → Prop) pairRank_wf F y) p :=
    congrFun (WellFounded.fix_eq pairRank_wf F (τ₁, τ₂)) p
  change WellFounded.fix (C := fun _ ↦ ZFSet.{u} → Prop) pairRank_wf F (τ₁, τ₂) p ↔ _
  rw [h]
  simp only [F, exists_prop]
  rfl

/-- Kunen weak membership forcing relation $p \Vdash^* \tau_1 \in \tau_2$ relative to a forcing
preorder `(pSet, leSet)` (requiring `p ∈ pSet`). -/
def StFrcsMem (pSet leSet p τ₁ τ₂ : ZFSet.{u}) : Prop :=
  p ∈ pSet ∧
  ∀ q ∈ pSet, pair q p ∈ leSet →
    ∃ r ∈ pSet, pair r q ∈ leSet ∧
      ∃ σ s, pair σ s ∈ τ₂ ∧ s ∈ pSet ∧ pair r s ∈ leSet ∧
        StFrcsEq pSet leSet r τ₁ σ

theorem forcesMem_def (pSet leSet p τ₁ τ₂ : ZFSet.{u}) :
    StFrcsMem pSet leSet p τ₁ τ₂ =
      (p ∈ pSet ∧ ∀ q ∈ pSet, pair q p ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧
          ∃ σ s, pair σ s ∈ τ₂ ∧ s ∈ pSet ∧ pair r s ∈ leSet ∧
            StFrcsEq pSet leSet r τ₁ σ) :=
  rfl

theorem stFrcsMem_iff {pSet leSet p τ₁ τ₂ : ZFSet.{u}} :
    StFrcsMem pSet leSet p τ₁ τ₂ ↔
      p ∈ pSet ∧
      ∀ q ∈ pSet, pair q p ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧
          ∃ σ s, pair σ s ∈ τ₂ ∧ s ∈ pSet ∧ pair r s ∈ leSet ∧
            StFrcsEq pSet leSet r τ₁ σ :=
  Iff.rfl

theorem StFrcsEq.mem_poset {pSet leSet p τ₁ τ₂ : ZFSet.{u}}
    (h : StFrcsEq pSet leSet p τ₁ τ₂) : p ∈ pSet :=
  (stFrcsEq_iff.mp h).1

theorem StFrcsMem.mem_poset {pSet leSet p τ₁ τ₂ : ZFSet.{u}}
    (h : StFrcsMem pSet leSet p τ₁ τ₂) : p ∈ pSet :=
  h.1

@[simp] theorem forcesEq_empty_left_iff {pSet leSet p : ZFSet.{u}} :
    StFrcsEq pSet leSet p ∅ ∅ ↔ p ∈ pSet := by
  rw [stFrcsEq_iff]
  exact ⟨And.left, fun hp ↦ ⟨hp, fun _ _ h ↦ (notMem_empty _ h).elim,
    fun _ _ h ↦ (notMem_empty _ h).elim⟩⟩

theorem not_forcesMem_empty {pSet leSet p τ : ZFSet.{u}}
    {one : ZFSet.{u}} (hP : IsZFForcingPoset pSet leSet one) :
    ¬ StFrcsMem pSet leSet p τ ∅ := by
  intro h
  obtain ⟨_, _, _, σ, s, hmem, _⟩ := h.2 p h.1 (hP.2.2.1 p h.1)
  exact notMem_empty _ hmem

theorem StFrcsEq.symm {pSet leSet p τ₁ τ₂ : ZFSet.{u}}
    (h : StFrcsEq pSet leSet p τ₁ τ₂) : StFrcsEq pSet leSet p τ₂ τ₁ := by
  obtain ⟨hp, h1, h2⟩ := stFrcsEq_iff.mp h
  exact stFrcsEq_iff.mpr ⟨hp, h2, h1⟩

theorem StFrcsEq.mono {pSet leSet one p q τ₁ τ₂ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hq : q ∈ pSet) (hqp : pair q p ∈ leSet)
    (h : StFrcsEq pSet leSet p τ₁ τ₂) : StFrcsEq pSet leSet q τ₁ τ₂ := by
  obtain ⟨hp, h1, h2⟩ := stFrcsEq_iff.mp h
  refine stFrcsEq_iff.mpr ⟨hq, fun σ s hσs hs q' hq' hq'q hq's ↦ ?_,
    fun σ' s' hσ's' hs' q' hq' hq'q hq's' ↦ ?_⟩
  · exact h1 σ s hσs hs q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp) hq's
  · exact h2 σ' s' hσ's' hs' q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp) hq's'

theorem StFrcsEq.dense {pSet leSet one p τ₁ τ₂ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet)
    (h : ∀ q ∈ pSet, pair q p ∈ leSet →
      ∃ r ∈ pSet, pair r q ∈ leSet ∧ StFrcsEq pSet leSet r τ₁ τ₂) :
    StFrcsEq pSet leSet p τ₁ τ₂ := by
  refine stFrcsEq_iff.mpr ⟨hp, fun σ s hσs hs q hq hqp hqs ↦ ?_,
    fun σ' s' hσ's' hs' q hq hqp hqs' ↦ ?_⟩
  · obtain ⟨r₁, hr₁, hr₁q, hfeq⟩ := h q hq hqp
    obtain ⟨r, hr, hrr₁, σ', s', hσ's', hs', hrs', heq⟩ :=
      (stFrcsEq_iff.mp hfeq).2.1 σ s hσs hs r₁ hr₁ (hP.2.2.1 r₁ hr₁)
        (hP.2.2.2.1 r₁ hr₁ q hq s hs hr₁q hqs)
    exact ⟨r, hr, hP.2.2.2.1 r hr r₁ hr₁ q hq hrr₁ hr₁q,
      σ', s', hσ's', hs', hrs', heq⟩
  · obtain ⟨r₁, hr₁, hr₁q, hfeq⟩ := h q hq hqp
    obtain ⟨r, hr, hrr₁, σ, s, hσs, hs, hrs, heq⟩ :=
      (stFrcsEq_iff.mp hfeq).2.2 σ' s' hσ's' hs' r₁ hr₁ (hP.2.2.1 r₁ hr₁)
        (hP.2.2.2.1 r₁ hr₁ q hq s' hs' hr₁q hqs')
    exact ⟨r, hr, hP.2.2.2.1 r hr r₁ hr₁ q hq hrr₁ hr₁q, σ, s, hσs, hs, hrs, heq⟩

theorem StFrcsEq.refl {pSet leSet one p : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet) (τ : ZFSet.{u}) :
    StFrcsEq pSet leSet p τ τ := by
  induction τ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction
      generalizing p with
  | h τ ih =>
    refine stFrcsEq_iff.mpr ⟨hp, fun σ s hσs hs q hq _ hqs ↦ ?_,
      fun σ s hσs hs q hq _ hqs ↦ ?_⟩
    · exact ⟨q, hq, hP.2.2.1 q hq, σ, s, hσs, hs, hqs, ih σ (rank_lt_of_pair_mem hσs) hq⟩
    · exact ⟨q, hq, hP.2.2.1 q hq, σ, s, hσs, hs, hqs, ih σ (rank_lt_of_pair_mem hσs) hq⟩

private noncomputable def tripleRank (x : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) : Ordinal.{u} :=
  max x.1.rank (max x.2.1.rank x.2.2.rank)

private theorem tripleRank_wf : WellFounded (InvImage (· < ·) tripleRank) :=
  InvImage.wf tripleRank wellFounded_lt

private theorem forcesEq_trans_aux {pSet leSet one : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) :
    ∀ x : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}, ∀ p : ZFSet.{u},
      StFrcsEq pSet leSet p x.1 x.2.1 → StFrcsEq pSet leSet p x.2.1 x.2.2 →
      StFrcsEq pSet leSet p x.1 x.2.2 := by
  intro x
  induction x using tripleRank_wf.induction with
  | h x ih =>
    rcases x with ⟨τ₁, τ₂, τ₃⟩
    intro p h12 h23
    have hp : p ∈ pSet := h12.mem_poset
    refine stFrcsEq_iff.mpr ⟨hp, fun σ₁ s₁ h1 hs₁ q hq hqp hqs₁ ↦ ?_,
      fun σ₃ s₃ h3 hs₃ q hq hqp hqs₃ ↦ ?_⟩
    · obtain ⟨r₁, hr₁, hr₁q, σ₂, s₂, h2, hs₂, hr₁s₂, heq12⟩ :=
        (stFrcsEq_iff.mp h12).2.1 σ₁ s₁ h1 hs₁ q hq hqp hqs₁
      have hr₁p := hP.2.2.2.1 r₁ hr₁ q hq p hp hr₁q hqp
      obtain ⟨r₂, hr₂, hr₂r₁, σ₃, s₃, h3, hs₃, hr₂s₃, heq23⟩ :=
        (stFrcsEq_iff.mp h23).2.1 σ₂ s₂ h2 hs₂ r₁ hr₁ hr₁p hr₁s₂
      have hlt : tripleRank (σ₁, σ₂, σ₃) < tripleRank (τ₁, τ₂, τ₃) :=
        max_lt (lt_of_lt_of_le (rank_lt_of_pair_mem h1) (le_max_left _ _))
          (max_lt (lt_of_lt_of_le (rank_lt_of_pair_mem h2)
              ((le_max_left _ _).trans (le_max_right _ _)))
            (lt_of_lt_of_le (rank_lt_of_pair_mem h3)
              ((le_max_right _ _).trans (le_max_right _ _))))
      exact ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q,
        σ₃, s₃, h3, hs₃, hr₂s₃,
        ih (σ₁, σ₂, σ₃) hlt r₂ (heq12.mono hP hr₂ hr₂r₁) heq23⟩
    · obtain ⟨r₁, hr₁, hr₁q, σ₂, s₂, h2, hs₂, hr₁s₂, heq32⟩ :=
        (stFrcsEq_iff.mp h23).2.2 σ₃ s₃ h3 hs₃ q hq hqp hqs₃
      have hr₁p := hP.2.2.2.1 r₁ hr₁ q hq p hp hr₁q hqp
      obtain ⟨r₂, hr₂, hr₂r₁, σ₁, s₁, h1, hs₁, hr₂s₁, heq21⟩ :=
        (stFrcsEq_iff.mp h12).2.2 σ₂ s₂ h2 hs₂ r₁ hr₁ hr₁p hr₁s₂
      have hlt : tripleRank (σ₃, σ₂, σ₁) < tripleRank (τ₁, τ₂, τ₃) :=
        max_lt (lt_of_lt_of_le (rank_lt_of_pair_mem h3)
            ((le_max_right _ _).trans (le_max_right _ _)))
          (max_lt (lt_of_lt_of_le (rank_lt_of_pair_mem h2)
              ((le_max_left _ _).trans (le_max_right _ _)))
            (lt_of_lt_of_le (rank_lt_of_pair_mem h1) (le_max_left _ _)))
      exact ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q,
        σ₁, s₁, h1, hs₁, hr₂s₁,
        ih (σ₃, σ₂, σ₁) hlt r₂ (heq32.mono hP hr₂ hr₂r₁) heq21⟩

theorem StFrcsEq.trans {pSet leSet one p τ₁ τ₂ τ₃ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one)
    (h12 : StFrcsEq pSet leSet p τ₁ τ₂) (h23 : StFrcsEq pSet leSet p τ₂ τ₃) :
    StFrcsEq pSet leSet p τ₁ τ₃ :=
  forcesEq_trans_aux hP (τ₁, τ₂, τ₃) p h12 h23

theorem StFrcsMem.mono {pSet leSet one p q τ₁ τ₂ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hq : q ∈ pSet) (hqp : pair q p ∈ leSet)
    (h : StFrcsMem pSet leSet p τ₁ τ₂) : StFrcsMem pSet leSet q τ₁ τ₂ :=
  ⟨hq, fun q' hq' hq'q ↦ h.2 q' hq' (hP.2.2.2.1 q' hq' q hq p h.1 hq'q hqp)⟩

theorem StFrcsMem.dense {pSet leSet one p τ₁ τ₂ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet)
    (h : ∀ q ∈ pSet, pair q p ∈ leSet →
      ∃ r ∈ pSet, pair r q ∈ leSet ∧ StFrcsMem pSet leSet r τ₁ τ₂) :
    StFrcsMem pSet leSet p τ₁ τ₂ := by
  refine ⟨hp, fun q hq hqp ↦ ?_⟩
  obtain ⟨r₁, hr₁, hr₁q, hfm⟩ := h q hq hqp
  obtain ⟨r, hr, hrr₁, σ, s, hσs, hs, hrs, heq⟩ := hfm.2 r₁ hr₁ (hP.2.2.1 r₁ hr₁)
  exact ⟨r, hr, hP.2.2.2.1 r hr r₁ hr₁ q hq hrr₁ hr₁q, σ, s, hσs, hs, hrs, heq⟩

theorem StFrcsMem.of_pair_mem {pSet leSet one p τ₁ τ₂ σ s : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet)
    (hσs : pair σ s ∈ τ₂) (hs : s ∈ pSet) (hps : pair p s ∈ leSet)
    (heq : StFrcsEq pSet leSet p τ₁ σ) : StFrcsMem pSet leSet p τ₁ τ₂ :=
  ⟨hp, fun q hq hqp ↦ ⟨q, hq, hP.2.2.1 q hq, σ, s, hσs, hs,
    hP.2.2.2.1 q hq p hp s hs hqp hps, heq.mono hP hq hqp⟩⟩

theorem StFrcsMem.congr_left {pSet leSet one p τ₁ τ₁' τ₂ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one)
    (heq : StFrcsEq pSet leSet p τ₁ τ₁') (hmem : StFrcsMem pSet leSet p τ₁ τ₂) :
    StFrcsMem pSet leSet p τ₁' τ₂ := by
  refine ⟨hmem.1, fun q hq hqp ↦ ?_⟩
  obtain ⟨r, hr, hrq, σ, s, hσs, hs, hrs, hτ₁σ⟩ := hmem.2 q hq hqp
  have hrp := hP.2.2.2.1 r hr q hq p hmem.1 hrq hqp
  exact ⟨r, hr, hrq, σ, s, hσs, hs, hrs, (heq.mono hP hr hrp).symm.trans hP hτ₁σ⟩

theorem StFrcsMem.congr_right {pSet leSet one p τ₁ τ₂ τ₂' : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one)
    (heq : StFrcsEq pSet leSet p τ₂ τ₂') (hmem : StFrcsMem pSet leSet p τ₁ τ₂) :
    StFrcsMem pSet leSet p τ₁ τ₂' := by
  refine ⟨hmem.1, fun q hq hqp ↦ ?_⟩
  obtain ⟨r₁, hr₁, hr₁q, σ, s, hσs, hs, hr₁s, hτ₁σ⟩ := hmem.2 q hq hqp
  have hr₁p := hP.2.2.2.1 r₁ hr₁ q hq p hmem.1 hr₁q hqp
  obtain ⟨r₂, hr₂, hr₂r₁, σ', s', hσ's', hs', hr₂s', hσσ'⟩ :=
    (stFrcsEq_iff.mp heq).2.1 σ s hσs hs r₁ hr₁ hr₁p hr₁s
  exact ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q,
    σ', s', hσ's', hs', hr₂s', (hτ₁σ.mono hP hr₂ hr₂r₁).trans hP hσσ'⟩

/-- Purely syntactic decidability of equality on canonical check names. -/
theorem stFrcsEq_checkName_iff {pSet leSet one p x y : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet) :
    StFrcsEq pSet leSet p (checkName one x) (checkName one y) ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ StFrcsEq.refl hP hp _⟩
  revert p h
  have haux : ∀ z : ZFSet.{u} × ZFSet.{u}, ∀ p ∈ pSet,
      StFrcsEq pSet leSet p (checkName one z.1) (checkName one z.2) → z.1 = z.2 := by
    intro z
    induction z using pairRank_wf.induction with
    | h z ih =>
      rcases z with ⟨x, y⟩
      intro p hp h
      ext a
      refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
      · have hpair : pair (checkName one a) one ∈ checkName one x :=
          ZFClass.stM_checkName_iff.mpr ⟨a, ha, rfl⟩
        obtain ⟨r, hr, _, σ', s', hσ's', _, _, heq⟩ :=
          (stFrcsEq_iff.mp h).2.1 _ _ hpair hP.1 p hp (hP.2.2.1 p hp) (hP.2.2.2.2 p hp)
        obtain ⟨b, hb, hEq⟩ := ZFClass.stM_checkName_iff.mp hσ's'
        obtain ⟨hσ'Eq, _⟩ := pair_injective hEq
        have hab : a = b := ih (a, b)
          (max_lt (lt_of_lt_of_le (rank_lt_of_mem ha) (le_max_left _ _))
            (lt_of_lt_of_le (rank_lt_of_mem hb) (le_max_right _ _))) r hr (hσ'Eq ▸ heq)
        exact hab ▸ hb
      · have hpair : pair (checkName one a) one ∈ checkName one y :=
          ZFClass.stM_checkName_iff.mpr ⟨a, ha, rfl⟩
        obtain ⟨r, hr, _, σ, s, hσs, _, _, heq⟩ :=
          (stFrcsEq_iff.mp h).2.2 _ _ hpair hP.1 p hp (hP.2.2.1 p hp) (hP.2.2.2.2 p hp)
        obtain ⟨b, hb, hEq⟩ := ZFClass.stM_checkName_iff.mp hσs
        obtain ⟨hσEq, _⟩ := pair_injective hEq
        have hba : a = b := ih (a, b)
          (max_lt (lt_of_lt_of_le (rank_lt_of_mem ha) (le_max_right _ _))
            (lt_of_lt_of_le (rank_lt_of_mem hb) (le_max_left _ _))) r hr (hσEq ▸ heq)
        exact hba ▸ hb
  exact fun p hp h ↦ haux (x, y) p hp h

/-- Purely syntactic decidability of membership on canonical check names. -/
theorem stFrcsMem_checkName_iff {pSet leSet one p x y : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet) :
    StFrcsMem pSet leSet p (checkName one x) (checkName one y) ↔ x ∈ y := by
  refine ⟨fun h ↦ ?_, fun hxy ↦ ?_⟩
  · obtain ⟨r, hr, _, σ, s, hσs, _, _, heq⟩ := h.2 p hp (hP.2.2.1 p hp)
    obtain ⟨w, hwy, hEq⟩ := ZFClass.stM_checkName_iff.mp hσs
    obtain ⟨hσEq, _⟩ := pair_injective hEq
    exact ((stFrcsEq_checkName_iff hP hr).mp (hσEq ▸ heq)) ▸ hwy
  · exact StFrcsMem.of_pair_mem hP hp (ZFClass.stM_checkName_iff.mpr ⟨x, hxy, rfl⟩)
      hP.1 (hP.2.2.2.2 p hp) (StFrcsEq.refl hP hp _)

/-- Canonical unordered-pair $\mathbb{P}$-name `{⟨σ, one⟩, ⟨τ, one⟩}`. -/
def upairName (one σ τ : ZFSet.{u}) : ZFSet.{u} :=
  {pair σ one, pair τ one}

/-- Canonical ordered-pair $\mathbb{P}$-name for `pair (val_G σ) (val_G τ)`. -/
def stPairNm (one σ τ : ZFSet.{u}) : ZFSet.{u} :=
  upairName one (upairName one σ σ) (upairName one σ τ)

theorem upairName_def (one σ τ : ZFSet.{u}) :
    upairName one σ τ = {pair σ one, pair τ one} := rfl

theorem pairName_def (one σ τ : ZFSet.{u}) :
    stPairNm one σ τ = upairName one (upairName one σ σ) (upairName one σ τ) := rfl

private lemma upair_self_eq_singleton (x : ZFSet.{u}) : ({x, x} : ZFSet.{u}) = {x} := by
  ext z; simp only [mem_insert_iff, mem_singleton, or_self]

@[simp] theorem nameVal_upairName {G : Set ZFSet.{u}} {one σ τ : ZFSet.{u}} (hone : one ∈ G) :
    nameVal G (upairName one σ τ) = {nameVal G σ, nameVal G τ} := by
  ext y; simp only [mem_nameVal_iff, upairName, mem_insert_iff, mem_singleton]
  refine ⟨fun ⟨u, p, _, h, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hEq | hEq
    · exact .inl (hy.symm.trans (congrArg (nameVal G) (pair_injective hEq).1))
    · exact .inr (hy.symm.trans (congrArg (nameVal G) (pair_injective hEq).1))
  · rcases h with rfl | rfl
    · exact ⟨σ, one, hone, .inl rfl, rfl⟩
    · exact ⟨τ, one, hone, .inr rfl, rfl⟩

@[simp] theorem stNmVal_pairName {G : Set ZFSet.{u}} {one σ τ : ZFSet.{u}} (hone : one ∈ G) :
    nameVal G (stPairNm one σ τ) = pair (nameVal G σ) (nameVal G τ) := by
  simp only [stPairNm, nameVal_upairName hone, pair, upair_self_eq_singleton]

theorem forcesEq_upairName_checkName {pSet leSet one p a b : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet) :
    StFrcsEq pSet leSet p (upairName one (checkName one a) (checkName one b))
      (checkName one {a, b}) := by
  refine stFrcsEq_iff.mpr ⟨hp, fun σ s hσs hs q hq _ _ ↦ ?_,
    fun σ' s' hσ's' hs' q hq _ _ ↦ ?_⟩
  · rcases mem_insert_iff.mp hσs with hEq | hEq
    · obtain ⟨rfl, _⟩ := pair_injective hEq
      exact ⟨q, hq, hP.2.2.1 q hq, checkName one a, one,
        ZFClass.stM_checkName_iff.mpr ⟨a, mem_insert_iff.mpr (.inl rfl), rfl⟩,
        hP.1, hP.2.2.2.2 q hq, StFrcsEq.refl hP hq _⟩
    · obtain ⟨rfl, _⟩ := pair_injective (mem_singleton.mp hEq)
      exact ⟨q, hq, hP.2.2.1 q hq, checkName one b, one,
        ZFClass.stM_checkName_iff.mpr
          ⟨b, mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)), rfl⟩,
        hP.1, hP.2.2.2.2 q hq, StFrcsEq.refl hP hq _⟩
  · obtain ⟨c, hc, hEq⟩ := ZFClass.stM_checkName_iff.mp hσ's'
    obtain ⟨rfl, _⟩ := pair_injective hEq
    rcases mem_insert_iff.mp hc with rfl | hcb
    · exact ⟨q, hq, hP.2.2.1 q hq, checkName one c, one,
        mem_insert_iff.mpr (.inl rfl), hP.1, hP.2.2.2.2 q hq, StFrcsEq.refl hP hq _⟩
    · rw [mem_singleton.mp hcb]
      exact ⟨q, hq, hP.2.2.1 q hq, checkName one b, one,
        mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)), hP.1, hP.2.2.2.2 q hq,
        StFrcsEq.refl hP hq _⟩

theorem forcesEq_pairName_checkName {pSet leSet one p a b : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet) :
    StFrcsEq pSet leSet p (stPairNm one (checkName one a) (checkName one b))
      (checkName one (pair a b)) := by
  refine stFrcsEq_iff.mpr ⟨hp, fun σ s hσs hs q hq _ _ ↦ ?_,
    fun σ' s' hσ's' hs' q hq _ _ ↦ ?_⟩
  · rcases mem_insert_iff.mp hσs with hEq | hEq
    · obtain ⟨rfl, _⟩ := pair_injective hEq
      exact ⟨q, hq, hP.2.2.1 q hq, checkName one {a, a}, one,
        ZFClass.stM_checkName_iff.mpr ⟨{a, a}, by
          rw [pair, upair_self_eq_singleton]; exact mem_insert_iff.mpr (.inl rfl), rfl⟩,
        hP.1, hP.2.2.2.2 q hq, forcesEq_upairName_checkName hP hq⟩
    · obtain ⟨rfl, _⟩ := pair_injective (mem_singleton.mp hEq)
      exact ⟨q, hq, hP.2.2.1 q hq, checkName one {a, b}, one,
        ZFClass.stM_checkName_iff.mpr ⟨{a, b}, by
          rw [pair]; exact mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)), rfl⟩,
        hP.1, hP.2.2.2.2 q hq, forcesEq_upairName_checkName hP hq⟩
  · obtain ⟨c, hc, hEq⟩ := ZFClass.stM_checkName_iff.mp hσ's'
    obtain ⟨rfl, _⟩ := pair_injective hEq
    rw [pair] at hc
    rcases mem_insert_iff.mp hc with rfl | hcb
    · exact ⟨q, hq, hP.2.2.1 q hq, upairName one (checkName one a) (checkName one a), one,
        mem_insert_iff.mpr (.inl rfl), hP.1, hP.2.2.2.2 q hq,
        upair_self_eq_singleton a ▸ (forcesEq_upairName_checkName hP hq).symm⟩
    · rw [mem_singleton.mp hcb]
      exact ⟨q, hq, hP.2.2.1 q hq, upairName one (checkName one a) (checkName one b), one,
        mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl)), hP.1, hP.2.2.2.2 q hq,
        (forcesEq_upairName_checkName hP hq).symm⟩

end ZFSet

/-! ### 2. Internal Definability of `StFrcsEq` and `StFrcsMem` -/

namespace ZFClass

variable {M : ZFClass.{u}}

private lemma isDef_tripleMem (hM : M.IsTransitiveClass) :
    M.StDef 4 (fun xs ↦ ZFSet.pair (xs 0).val (ZFSet.pair (xs 1).val (xs 2).val) ∈ (xs 3).val) :=
  StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun hm ↦
      ⟨⟨_, ZFClass.pair_right_mem hM (hM.mem_of_mem (xs 3).property hm)⟩, rfl, hm⟩,
      fun ⟨w, hw, hm⟩ ↦ hw ▸ hm⟩) <|
  StDef.ex (((isDef_isPair hM).relabel ![2, 3, 0]).and ((isDef_pairMem hM).relabel ![1, 0, 4]))

private lemma isTransitive_pair_mem {T a b x : ZFSet.{u}} (hT : T.IsTransitive)
    (hx : x ∈ T) (hp : ZFSet.pair a b ∈ x) : a ∈ T ∧ b ∈ T := by
  have hpt : ZFSet.pair a b ∈ T := hT.mem_trans hp hx
  have h1 : ({a} : ZFSet.{u}) ∈ T :=
    hT.mem_trans (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _) hpt
  have h2 : ({a, b} : ZFSet.{u}) ∈ T :=
    hT.mem_trans
      (by rw [ZFSet.pair]; exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)) hpt
  exact ⟨hT.mem_trans (ZFSet.mem_singleton.mpr rfl) h1,
    hT.mem_trans (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)) h2⟩

/-- Internal witness predicate for Kunen equality forcing on a transitive set `T ∈ M`:
`R` encodes `StFrcsEq pSet leSet p τ₁ τ₂` for all `p ∈ pSet` and `τ₁, τ₂ ∈ T`. -/
def IsForcesWitness (M : ZFClass.{u}) (pSet leSet T R : M) : Prop :=
  T.val.IsTransitive ∧
  ∀ p τ₁ τ₂ : M, p.val ∈ pSet.val → τ₁.val ∈ T.val → τ₂.val ∈ T.val →
    (ZFSet.pair p.val (ZFSet.pair τ₁.val τ₂.val) ∈ R.val ↔
      (∀ σ s : M, ZFSet.pair σ.val s.val ∈ τ₁.val → s.val ∈ pSet.val →
        ∀ q : M, q.val ∈ pSet.val → ZFSet.pair q.val p.val ∈ leSet.val →
          ZFSet.pair q.val s.val ∈ leSet.val →
          ∃ r : M, r.val ∈ pSet.val ∧ ZFSet.pair r.val q.val ∈ leSet.val ∧
            ∃ σ' s' : M, ZFSet.pair σ'.val s'.val ∈ τ₂.val ∧ s'.val ∈ pSet.val ∧
              ZFSet.pair r.val s'.val ∈ leSet.val ∧
              ZFSet.pair r.val (ZFSet.pair σ.val σ'.val) ∈ R.val) ∧
      (∀ σ' s' : M, ZFSet.pair σ'.val s'.val ∈ τ₂.val → s'.val ∈ pSet.val →
        ∀ q : M, q.val ∈ pSet.val → ZFSet.pair q.val p.val ∈ leSet.val →
          ZFSet.pair q.val s'.val ∈ leSet.val →
          ∃ r : M, r.val ∈ pSet.val ∧ ZFSet.pair r.val q.val ∈ leSet.val ∧
            ∃ σ s : M, ZFSet.pair σ.val s.val ∈ τ₁.val ∧ s.val ∈ pSet.val ∧
              ZFSet.pair r.val s.val ∈ leSet.val ∧
              ZFSet.pair r.val (ZFSet.pair σ'.val σ.val) ∈ R.val))

theorem isForcesWitness_def (M : ZFClass.{u}) (pSet leSet T R : M) :
    M.IsForcesWitness pSet leSet T R =
      (T.val.IsTransitive ∧
        ∀ p τ₁ τ₂ : M, p.val ∈ pSet.val → τ₁.val ∈ T.val → τ₂.val ∈ T.val →
          (ZFSet.pair p.val (ZFSet.pair τ₁.val τ₂.val) ∈ R.val ↔
            (∀ σ s : M, ZFSet.pair σ.val s.val ∈ τ₁.val → s.val ∈ pSet.val →
              ∀ q : M, q.val ∈ pSet.val → ZFSet.pair q.val p.val ∈ leSet.val →
                ZFSet.pair q.val s.val ∈ leSet.val →
                ∃ r : M, r.val ∈ pSet.val ∧ ZFSet.pair r.val q.val ∈ leSet.val ∧
                  ∃ σ' s' : M, ZFSet.pair σ'.val s'.val ∈ τ₂.val ∧ s'.val ∈ pSet.val ∧
                    ZFSet.pair r.val s'.val ∈ leSet.val ∧
                    ZFSet.pair r.val (ZFSet.pair σ.val σ'.val) ∈ R.val) ∧
            (∀ σ' s' : M, ZFSet.pair σ'.val s'.val ∈ τ₂.val → s'.val ∈ pSet.val →
              ∀ q : M, q.val ∈ pSet.val → ZFSet.pair q.val p.val ∈ leSet.val →
                ZFSet.pair q.val s'.val ∈ leSet.val →
                ∃ r : M, r.val ∈ pSet.val ∧ ZFSet.pair r.val q.val ∈ leSet.val ∧
                  ∃ σ s : M, ZFSet.pair σ.val s.val ∈ τ₁.val ∧ s.val ∈ pSet.val ∧
                    ZFSet.pair r.val s.val ∈ leSet.val ∧
                    ZFSet.pair r.val (ZFSet.pair σ'.val σ.val) ∈ R.val))) := rfl

private lemma isDef_forcesHalf (hM : M.IsTransitiveClass) :
    M.StDef 6 (fun xs ↦
      ∀ σ s : M, ZFSet.pair σ.val s.val ∈ (xs 3).val → s.val ∈ (xs 0).val →
        ∀ q : M, q.val ∈ (xs 0).val → ZFSet.pair q.val (xs 2).val ∈ (xs 1).val →
          ZFSet.pair q.val s.val ∈ (xs 1).val →
          ∃ r : M, r.val ∈ (xs 0).val ∧ ZFSet.pair r.val q.val ∈ (xs 1).val ∧
            ∃ σ' s' : M, ZFSet.pair σ'.val s'.val ∈ (xs 4).val ∧ s'.val ∈ (xs 0).val ∧
              ZFSet.pair r.val s'.val ∈ (xs 1).val ∧
              ZFSet.pair r.val (ZFSet.pair σ.val σ'.val) ∈ (xs 5).val) :=
  StDef.all (StDef.all (((isDef_pairMem hM).relabel ![1, 0, 5]).imp
    ((StDef.of_mem 0 2).imp (StDef.all ((StDef.of_mem 0 3).imp
      (((isDef_pairMem hM).relabel ![0, 5, 4]).imp
        (((isDef_pairMem hM).relabel ![0, 1, 4]).imp
          (StDef.ex ((StDef.of_mem 0 4).and
            (((isDef_pairMem hM).relabel ![0, 1, 5]).and
              (StDef.ex (StDef.ex (((isDef_pairMem hM).relabel ![1, 0, 10]).and
                ((StDef.of_mem 0 6).and (((isDef_pairMem hM).relabel ![2, 0, 7]).and
                  ((isDef_tripleMem hM).relabel ![2, 5, 1, 11]))))))))))))))))

theorem isDef_isForcesWitness (hM : M.IsTransitiveClass) :
    M.StDef 4 (fun xs ↦ M.IsForcesWitness (xs 0) (xs 1) (xs 2) (xs 3)) :=
  ((isDef_isTransitive hM).relabel ![2]).and <|
  StDef.all (StDef.all (StDef.all ((StDef.of_mem 2 3).imp
    ((StDef.of_mem 1 5).imp ((StDef.of_mem 0 5).imp
      (((isDef_tripleMem hM).relabel ![2, 1, 0, 6]).iff
        (((isDef_forcesHalf hM).relabel ![3, 4, 2, 1, 0, 6]).and
          ((isDef_forcesHalf hM).relabel ![3, 4, 2, 0, 1, 6]))))))))

private lemma isForcesWitness_sound (hM : M.IsTransitiveClass) {pSet leSet T R : M}
    (hw : M.IsForcesWitness pSet leSet T R) :
    ∀ τ₁ τ₂ : ZFSet.{u}, τ₁ ∈ T.val → τ₂ ∈ T.val → ∀ p ∈ pSet.val,
      ZFSet.pair p (ZFSet.pair τ₁ τ₂) ∈ R.val ↔
        ZFSet.StFrcsEq pSet.val leSet.val p τ₁ τ₂ := by
  have haux : ∀ x : ZFSet.{u} × ZFSet.{u}, x.1 ∈ T.val → x.2 ∈ T.val → ∀ p ∈ pSet.val,
      ZFSet.pair p (ZFSet.pair x.1 x.2) ∈ R.val ↔ ZFSet.StFrcsEq pSet.val leSet.val p x.1 x.2 := by
    intro x
    induction x using ZFSet.pairRank_wf.induction with
    | h x ih =>
      rcases x with ⟨τ₁, τ₂⟩
      intro h1 h2 p hp
      have hpM := hM.mem_of_mem pSet.property hp
      have h1M := hM.mem_of_mem T.property h1
      have h2M := hM.mem_of_mem T.property h2
      rw [hw.2 ⟨p, hpM⟩ ⟨τ₁, h1M⟩ ⟨τ₂, h2M⟩ hp h1 h2, ZFSet.stFrcsEq_iff]
      refine ⟨fun ⟨hL, hR⟩ ↦ ⟨hp, fun σ s hσs hs q hq hqp hqs ↦ ?_,
          fun σ' s' hσ's' hs' q hq hqp hqs' ↦ ?_⟩,
        fun ⟨_, hL, hR⟩ ↦ ⟨fun σ s hσs hs q hq hqp hqs ↦ ?_,
          fun σ' s' hσ's' hs' q hq hqp hqs' ↦ ?_⟩⟩
      · have hσM := pair_left_mem hM (hM.mem_of_mem h1M hσs)
        have hsM := hM.mem_of_mem pSet.property hs
        have hqM := hM.mem_of_mem pSet.property hq
        obtain ⟨r, hr, hrq, σ', s', hσ's', hs', hrs', hrR⟩ :=
          hL ⟨σ, hσM⟩ ⟨s, hsM⟩ hσs hs ⟨q, hqM⟩ hq hqp hqs
        have hσT := (isTransitive_pair_mem hw.1 h1 hσs).1
        have hσ'T := (isTransitive_pair_mem hw.1 h2 hσ's').1
        exact ⟨r.val, hr, hrq, σ'.val, s'.val, hσ's', hs', hrs',
          (ih (σ, σ'.val) (ZFSet.pairRank_lt_of_pair_mem hσs hσ's') hσT hσ'T r.val hr).mp hrR⟩
      · have hσ'M := pair_left_mem hM (hM.mem_of_mem h2M hσ's')
        have hs'M := hM.mem_of_mem pSet.property hs'
        have hqM := hM.mem_of_mem pSet.property hq
        obtain ⟨r, hr, hrq, σ, s, hσs, hs, hrs, hrR⟩ :=
          hR ⟨σ', hσ'M⟩ ⟨s', hs'M⟩ hσ's' hs' ⟨q, hqM⟩ hq hqp hqs'
        have hσT := (isTransitive_pair_mem hw.1 h1 hσs).1
        have hσ'T := (isTransitive_pair_mem hw.1 h2 hσ's').1
        exact ⟨r.val, hr, hrq, σ.val, s.val, hσs, hs, hrs,
          (ih (σ', σ.val) (ZFSet.pairRank_lt_swap_of_pair_mem hσs hσ's')
            hσ'T hσT r.val hr).mp hrR⟩
      · obtain ⟨r, hr, hrq, σ', s', hσ's', hs', hrs', hfeq⟩ :=
          hL σ.val s.val hσs hs q.val hq hqp hqs
        have hσT := (isTransitive_pair_mem hw.1 h1 hσs).1
        have hσ'T := (isTransitive_pair_mem hw.1 h2 hσ's').1
        exact ⟨⟨r, hM.mem_of_mem pSet.property hr⟩, hr, hrq,
          ⟨σ', pair_left_mem hM (hM.mem_of_mem h2M hσ's')⟩,
          ⟨s', hM.mem_of_mem pSet.property hs'⟩, hσ's', hs', hrs',
          (ih (σ.val, σ') (ZFSet.pairRank_lt_of_pair_mem hσs hσ's') hσT hσ'T r hr).mpr hfeq⟩
      · obtain ⟨r, hr, hrq, σ, s, hσs, hs, hrs, hfeq⟩ :=
          hR σ'.val s'.val hσ's' hs' q.val hq hqp hqs'
        have hσT := (isTransitive_pair_mem hw.1 h1 hσs).1
        have hσ'T := (isTransitive_pair_mem hw.1 h2 hσ's').1
        exact ⟨⟨r, hM.mem_of_mem pSet.property hr⟩, hr, hrq,
          ⟨σ, pair_left_mem hM (hM.mem_of_mem h1M hσs)⟩,
          ⟨s, hM.mem_of_mem pSet.property hs⟩, hσs, hs, hrs,
          (ih (σ'.val, σ) (ZFSet.pairRank_lt_swap_of_pair_mem hσs hσ's')
            hσ'T hσT r hr).mpr hfeq⟩
  exact fun τ₁ τ₂ h1 h2 p hp ↦ haux (τ₁, τ₂) h1 h2 p hp

private lemma exists_isForcesWitness (hZF : M.IsZFModel) {pSet leSet τ₁ τ₂ : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (h1M : τ₁ ∈ M) (h2M : τ₂ ∈ M) :
    ∃ T R : M, M.IsForcesWitness ⟨pSet, hpM⟩ ⟨leSet, hleM⟩ T R ∧
      τ₁ ∈ T.val ∧ τ₂ ∈ T.val := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  let T : ZFSet.{u} := ({τ₁, τ₂} : ZFSet.{u}).transitiveClosure
  have hTM : T ∈ M := hZF.stTransitiveClsre_mem (hrud.upair_mem h1M h2M)
  have hTtr : T.IsTransitive := ZFSet.isTransitive_transitiveClosure _
  have h1T : τ₁ ∈ T := ZFSet.subset_transitiveClosure _ (ZFSet.mem_insert_iff.mpr (.inl rfl))
  have h2T : τ₂ ∈ T :=
    ZFSet.subset_transitiveClosure _ (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
  let Base : ZFSet.{u} := pSet.prod (T.prod T)
  have hBaseM : Base ∈ M := hrud.prod_mem hpM (hrud.prod_mem hTM hTM)
  let θ : Ordinal.{u} := T.rank + 1
  have hTrkM : T.rank.toZFSet ∈ M := hZF.stRk_toZFSet_mem hTM
  have hθM : θ.toZFSet ∈ M := by
    rw [show θ.toZFSet = insert T.rank.toZFSet T.rank.toZFSet from Ordinal.toZFSet_add_one T.rank]
    exact hrud.insert_mem hTrkM hTrkM
  let Prev : M → M → M → M → M → Prop := fun α g r u v ↦
    ∃ β S' : M, β.val ∈ α.val ∧ ZFSet.pair β.val S'.val ∈ g.val ∧
      ZFSet.pair r.val (ZFSet.pair u.val v.val) ∈ S'.val
  have hPrevDef : M.StDef 5 (fun xs ↦ Prev (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)) :=
    StDef.ex (StDef.ex ((StDef.of_mem 1 2).and
      (((isDef_pairMem htr).relabel ![1, 0, 3]).and
        ((isDef_tripleMem htr).relabel ![4, 5, 6, 0]))))
  let Half : M → M → M → M → M → Prop := fun α g p u v ↦
    ∀ σ s : M, ZFSet.pair σ.val s.val ∈ u.val → s.val ∈ pSet →
      ∀ q : M, q.val ∈ pSet → ZFSet.pair q.val p.val ∈ leSet → ZFSet.pair q.val s.val ∈ leSet →
        ∃ r : M, r.val ∈ pSet ∧ ZFSet.pair r.val q.val ∈ leSet ∧
          ∃ σ' s' : M, ZFSet.pair σ'.val s'.val ∈ v.val ∧ s'.val ∈ pSet ∧
            ZFSet.pair r.val s'.val ∈ leSet ∧ Prev α g r σ σ'
  have hHalfDef : M.StDef 5 (fun xs ↦ Half (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)) :=
    StDef.all (StDef.all (((isDef_pairMem htr).relabel ![1, 0, 5]).imp
      ((StDef.of_mem_const 0 ⟨pSet, hpM⟩).imp
        (StDef.all ((StDef.of_mem_const 0 ⟨pSet, hpM⟩).imp
          ((stDef_pairMem_const htr ⟨leSet, hleM⟩ 0 5).imp
            ((stDef_pairMem_const htr ⟨leSet, hleM⟩ 0 1).imp
              (StDef.ex ((StDef.of_mem_const 0 ⟨pSet, hpM⟩).and
                ((stDef_pairMem_const htr ⟨leSet, hleM⟩ 0 1).and
                  (StDef.ex (StDef.ex (((isDef_pairMem htr).relabel ![1, 0, 10]).and
                    ((StDef.of_mem_const 0 ⟨pSet, hpM⟩).and
                      ((stDef_pairMem_const htr ⟨leSet, hleM⟩ 2 0).and
                        (hPrevDef.relabel ![6, 7, 2, 5, 1]))))))))))))))))
  let InSlice : M → M → M → Prop := fun α g w ↦
    ∃ p u v : M, p.val ∈ pSet ∧ u.val ∈ T ∧ v.val ∈ T ∧
      w.val = ZFSet.pair p.val (ZFSet.pair u.val v.val) ∧
      (u.val.rank.toZFSet = α.val ∨ v.val.rank.toZFSet = α.val) ∧
      u.val.rank.toZFSet ⊆ α.val ∧ v.val.rank.toZFSet ⊆ α.val ∧
      Half α g p u v ∧ Half α g p v u
  have hInSliceDef : M.StDef 3 (fun xs ↦ InSlice (xs 0) (xs 1) (xs 2)) := by
    have hEqTriple : M.StDef 4 (fun ys ↦
        (ys 3).val = ZFSet.pair (ys 0).val (ZFSet.pair (ys 1).val (ys 2).val)) :=
      StDef.congr (fun ys ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun hw ↦ ⟨⟨_, pair_right_mem htr (hw ▸ (ys 3).property)⟩, rfl, hw⟩,
          fun ⟨z, hz, hw⟩ ↦ hz ▸ hw⟩) <|
      StDef.ex (((isDef_isPair htr).relabel ![2, 3, 0]).and ((isDef_isPair htr).relabel ![1, 0, 4]))
    have hRkEq : M.StDef 2 (fun ys ↦ (ys 0).val.rank.toZFSet = (ys 1).val) :=
      StDef.congr (fun ys ↦ eq_comm) (isDef_isRank hZF)
    have hRkSub : M.StDef 2 (fun ys ↦ (ys 0).val.rank.toZFSet ⊆ (ys 1).val) :=
      StDef.congr (fun ys ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun hsub ↦ ⟨⟨_, hZF.stRk_toZFSet_mem (ys 0).property⟩, rfl, hsub⟩,
          fun ⟨r, hr, hsub⟩ ↦ hr ▸ hsub⟩) <|
      StDef.ex (((isDef_isRank hZF).relabel ![1, 0]).and ((isDef_sub htr).relabel ![0, 2]))
    exact StDef.congr (fun xs ↦ by
      simp only [InSlice, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    StDef.ex (StDef.ex (StDef.ex ((StDef.of_mem_const 2 ⟨pSet, hpM⟩).and <|
      (StDef.of_mem_const 1 ⟨T, hTM⟩).and <| (StDef.of_mem_const 0 ⟨T, hTM⟩).and <|
      (hEqTriple.relabel ![2, 1, 0, 5]).and <|
      ((hRkEq.relabel ![1, 3]).or (hRkEq.relabel ![0, 3])).and <|
      (hRkSub.relabel ![1, 3]).and <| (hRkSub.relabel ![0, 3]).and <|
      (hHalfDef.relabel ![3, 4, 2, 1, 0]).and (hHalfDef.relabel ![3, 4, 2, 0, 1]))))
  let Step : M → M → M → Prop := fun α g S ↦
    S.val ⊆ Base ∧ ∀ w : M, w.val ∈ Base → (w.val ∈ S.val ↔ InSlice α g w)
  have hStepDef : M.StDef 3 (fun xs ↦ Step (xs 0) (xs 1) (xs 2)) :=
    ((((isDef_sub htr).relabel ![1, 0]).fix ⟨Base, hBaseM⟩).relabel ![2]).and <|
    StDef.all ((StDef.of_mem_const 0 ⟨Base, hBaseM⟩).imp
      ((StDef.of_mem 0 3).iff (hInSliceDef.relabel ![1, 2, 0])))
  have hStepTot : ∀ (α : Ordinal.{u}) (hα : α < θ) (g : M),
      M.IsRecSeq Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hθM⟩ g →
      ∃! S : M, Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hθM⟩ g S := by
    intro α hα g _
    have hαM := hZF.stToZFSet_mm_ofle hα.le hθM
    let P : ZFSet.{u} → Prop := fun w ↦
      ∃ hw : w ∈ M, InSlice ⟨α.toZFSet, hαM⟩ g ⟨w, hw⟩
    let S : ZFSet.{u} := Base.sep P
    have hSM : S ∈ M := by
      have hDef1 : M.StDef 1 (fun ys ↦ InSlice ⟨α.toZFSet, hαM⟩ g (ys 0)) :=
        (hInSliceDef.fix ⟨α.toZFSet, hαM⟩).fix g
      have hDefP : M.StDef 1 (fun ys ↦ P (ys 0).val) :=
        hDef1.congr fun ys ↦ ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦ ⟨(ys 0).property, hi⟩⟩
      exact hDefP.sep_mem htr hcomp hBaseM
    refine ⟨⟨S, hSM⟩, ⟨?_, fun w hw ↦ ?_⟩, fun S' hS' ↦ Subtype.ext ?_⟩
    · exact ZFSet.sep_subset
    · simp only [S, P, ZFSet.mem_sep]
      exact ⟨fun ⟨_, _, hi⟩ ↦ hi, fun hi ↦ ⟨hw, w.property, hi⟩⟩
    · ext w
      refine ⟨fun hw' ↦ ?_, fun hwS ↦ ?_⟩
      · have hwB := hS'.1 hw'
        have hwM := htr.mem_of_mem hBaseM hwB
        exact ZFSet.mem_sep.mpr ⟨hwB, hwM, (hS'.2 ⟨w, hwM⟩ hwB).mp hw'⟩
      · obtain ⟨hwB, hwM, hi⟩ := ZFSet.mem_sep.mp hwS
        exact (hS'.2 ⟨w, hwM⟩ hwB).mpr hi
  obtain ⟨G, hGrec, _⟩ := hZF.transfiniteRecursion hθM hStepDef hStepTot
  have hGd : G.val.dom = θ.toZFSet := hGrec.2.2.1
  let R : ZFSet.{u} := G.val.ran.sUnion
  have hRM : R ∈ M := hrud.sUnion_mem (hZF.ran_mem G.property)
  have hSliceRank : ∀ β ∈ θ.toZFSet, ∀ S, ZFSet.pair β S ∈ G.val →
      ∀ p u v, ZFSet.pair p (ZFSet.pair u v) ∈ S →
        (max u.rank v.rank).toZFSet = β := by
    intro β hβ S hβS p u v hmem
    have hβM := htr.mem_of_mem hθM hβ
    have hSM := pair_right_mem htr (htr.mem_of_mem G.property hβS)
    have hst := hGrec.2.2.2 ⟨β, hβM⟩ hβ
      ⟨_, hZF.funcRestrict_mem G.property hβM⟩ ⟨S, hSM⟩ rfl hβS
    have hB := hst.1 hmem
    obtain ⟨p', u', v', _, _, _, hEq, hmax, huSub, hvSub, _, _⟩ :=
      (hst.2 ⟨_, htr.mem_of_mem hBaseM hB⟩ hB).mp hmem
    obtain ⟨_, h2⟩ := ZFSet.pair_injective hEq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h2
    obtain ⟨βo, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
    have hule : u'.val.rank ≤ βo := by
      by_contra hlt; push Not at hlt
      have hmem' : βo.toZFSet ∈ u'.val.rank.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      exact ZFSet.mem_irrefl βo.toZFSet (huSub hmem')
    have hvle : v'.val.rank ≤ βo := by
      by_contra hlt; push Not at hlt
      have hmem' : βo.toZFSet ∈ v'.val.rank.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      exact ZFSet.mem_irrefl βo.toZFSet (hvSub hmem')
    have hmaxEq : max u'.val.rank v'.val.rank = βo := by
      rcases hmax with huEq | hvEq
      · have h1 : u'.val.rank = βo := Ordinal.toZFSet_injective huEq
        exact le_antisymm (max_le hule hvle) (h1 ▸ le_max_left _ _)
      · have h1 : v'.val.rank = βo := Ordinal.toZFSet_injective hvEq
        exact le_antisymm (max_le hule hvle) (h1 ▸ le_max_right _ _)
    rw [hmaxEq]
  refine ⟨⟨T, hTM⟩, ⟨R, hRM⟩, ⟨hTtr, fun p u v hp hu hv ↦ ?_⟩, h1T, h2T⟩
  let α : Ordinal.{u} := max u.val.rank v.val.rank
  have hαlt : α < θ := lt_trans (max_lt (ZFSet.rank_lt_of_mem hu) (ZFSet.rank_lt_of_mem hv))
    (lt_add_one T.rank)
  have hαθ : α.toZFSet ∈ θ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hαlt
  have hαM := htr.mem_of_mem hθM hαθ
  have hαDom : α.toZFSet ∈ G.val.dom := by rw [hGd]; exact hαθ
  obtain ⟨Sα, hαS⟩ := ZFSet.mem_dom_iff.mp hαDom
  have hSαM := pair_right_mem htr (htr.mem_of_mem G.property hαS)
  have hst := hGrec.2.2.2 ⟨α.toZFSet, hαM⟩ hαθ
    ⟨_, hZF.funcRestrict_mem G.property hαM⟩ ⟨Sα, hSαM⟩ rfl hαS
  have hwB : ZFSet.pair p.val (ZFSet.pair u.val v.val) ∈ Base :=
    ZFSet.pair_mem_prod.mpr ⟨hp, ZFSet.pair_mem_prod.mpr ⟨hu, hv⟩⟩
  have hRiffSα : ZFSet.pair p.val (ZFSet.pair u.val v.val) ∈ R ↔
      ZFSet.pair p.val (ZFSet.pair u.val v.val) ∈ Sα := by
    refine ⟨fun hR ↦ ?_,
      fun hS ↦ ZFSet.mem_sUnion.mpr ⟨Sα, ZFSet.mem_ran_iff.mpr ⟨_, hαS⟩, hS⟩⟩
    obtain ⟨S', hS'ran, hwS'⟩ := ZFSet.mem_sUnion.mp hR
    obtain ⟨β, hβS'⟩ := ZFSet.mem_ran_iff.mp hS'ran
    have hβθ : β ∈ θ.toZFSet := by rw [← hGd]; exact ZFSet.mem_dom_iff.mpr ⟨S', hβS'⟩
    have hβα : α.toZFSet = β := hSliceRank β hβθ S' hβS' p.val u.val v.val hwS'
    have hS'Eq : S' = Sα := hGrec.2.1.2 α.toZFSet S' Sα (hβα ▸ hβS') hαS
    exact hS'Eq ▸ hwS'
  have hPrevIff : ∀ (r σ σ' : M), σ.val ∈ T → σ'.val ∈ T →
      max σ.val.rank σ'.val.rank < α →
      (Prev ⟨α.toZFSet, hαM⟩ ⟨_, hZF.funcRestrict_mem G.property hαM⟩ r σ σ' ↔
        ZFSet.pair r.val (ZFSet.pair σ.val σ'.val) ∈ R) := by
    intro r σ σ' _ _ hlt
    refine ⟨fun ⟨β, S', hβα, hβS', hm⟩ ↦ ?_, fun hR ↦ ?_⟩
    · exact ZFSet.mem_sUnion.mpr
        ⟨S'.val, ZFSet.mem_ran_iff.mpr
          ⟨β.val, (ZFSet.pair_mem_funcRestrict_iff.mp hβS').1⟩, hm⟩
    · obtain ⟨S', hS'ran, hm⟩ := ZFSet.mem_sUnion.mp hR
      obtain ⟨β, hβS'⟩ := ZFSet.mem_ran_iff.mp hS'ran
      have hβθ : β ∈ θ.toZFSet := by rw [← hGd]; exact ZFSet.mem_dom_iff.mpr ⟨S', hβS'⟩
      have hβEq := hSliceRank β hβθ S' hβS' r.val σ.val σ'.val hm
      have hβα : β ∈ α.toZFSet := hβEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      exact ⟨⟨β, htr.mem_of_mem hθM hβθ⟩,
        ⟨S', pair_right_mem htr (htr.mem_of_mem G.property hβS')⟩,
        hβα, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hβS', hβα⟩, hm⟩
  rw [hRiffSα, hst.2 ⟨_, htr.mem_of_mem hBaseM hwB⟩ hwB]
  have hmaxDisj : u.val.rank.toZFSet = α.toZFSet ∨ v.val.rank.toZFSet = α.toZFSet :=
    (max_choice u.val.rank v.val.rank).imp (fun h ↦ congrArg Ordinal.toZFSet h.symm)
      (fun h ↦ congrArg Ordinal.toZFSet h.symm)
  have huSub : u.val.rank.toZFSet ⊆ α.toZFSet := fun z hz ↦ by
    obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hη.trans_le (le_max_left _ _))
  have hvSub : v.val.rank.toZFSet ⊆ α.toZFSet := fun z hz ↦ by
    obtain ⟨η, hη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hη.trans_le (le_max_right _ _))
  refine ⟨fun ⟨p', u', v', _, _, _, hEq, _, _, _, hL, hR⟩ ↦ ?_, fun ⟨hL, hR⟩ ↦ ?_⟩
  · obtain ⟨ep, euv⟩ := ZFSet.pair_injective hEq
    obtain ⟨eu, ev⟩ := ZFSet.pair_injective euv
    have hp' : p' = p := Subtype.ext ep.symm
    have hu' : u' = u := Subtype.ext eu.symm
    have hv' : v' = v := Subtype.ext ev.symm
    subst hp'; subst hu'; subst hv'
    refine ⟨fun σ s hσs hs q hq hqp hqs ↦ ?_, fun σ' s' hσ's' hs' q hq hqp hqs' ↦ ?_⟩
    · obtain ⟨r, hr, hrq, σ', s', hσ's', hs', hrs', hpr⟩ := hL σ s hσs hs q hq hqp hqs
      exact ⟨r, hr, hrq, σ', s', hσ's', hs', hrs',
        (hPrevIff r σ σ' (isTransitive_pair_mem hTtr hu hσs).1
          (isTransitive_pair_mem hTtr hv hσ's').1
          (ZFSet.pairRank_lt_of_pair_mem hσs hσ's')).mp hpr⟩
    · obtain ⟨r, hr, hrq, σ, s, hσs, hs, hrs, hpr⟩ := hR σ' s' hσ's' hs' q hq hqp hqs'
      exact ⟨r, hr, hrq, σ, s, hσs, hs, hrs,
        (hPrevIff r σ' σ (isTransitive_pair_mem hTtr hv hσ's').1
          (isTransitive_pair_mem hTtr hu hσs).1
          (ZFSet.pairRank_lt_swap_of_pair_mem hσs hσ's')).mp hpr⟩
  · refine ⟨p, u, v, hp, hu, hv, rfl, hmaxDisj, huSub, hvSub,
      fun σ s hσs hs q hq hqp hqs ↦ ?_, fun σ' s' hσ's' hs' q hq hqp hqs' ↦ ?_⟩
    · obtain ⟨r, hr, hrq, σ', s', hσ's', hs', hrs', hmem⟩ := hL σ s hσs hs q hq hqp hqs
      exact ⟨r, hr, hrq, σ', s', hσ's', hs', hrs',
        (hPrevIff r σ σ' (isTransitive_pair_mem hTtr hu hσs).1
          (isTransitive_pair_mem hTtr hv hσ's').1
          (ZFSet.pairRank_lt_of_pair_mem hσs hσ's')).mpr hmem⟩
    · obtain ⟨r, hr, hrq, σ, s, hσs, hs, hrs, hmem⟩ := hR σ' s' hσ's' hs' q hq hqp hqs'
      exact ⟨r, hr, hrq, σ, s, hσs, hs, hrs,
        (hPrevIff r σ' σ (isTransitive_pair_mem hTtr hv hσ's').1
          (isTransitive_pair_mem hTtr hu hσs).1
          (ZFSet.pairRank_lt_swap_of_pair_mem hσs hσ's')).mpr hmem⟩

/-- Kunen equality forcing `StFrcsEq pSet leSet p τ₁ τ₂` is uniformly first-order definable
over any transitive `ZF`-model class `M`. -/
theorem isDef_forcesEq (hZF : M.IsZFModel) :
    M.StDef 5 (fun xs ↦ ZFSet.StFrcsEq (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val) := by
  let htr := hZF.isTransitiveClass
  refine StDef.congr (fun xs ↦ ?_) <|
    (StDef.of_mem 2 0).and <|
      StDef.ex (StDef.ex (((isDef_isForcesWitness htr).relabel ![2, 3, 1, 0]).and
        ((StDef.of_mem 5 1).and ((StDef.of_mem 6 1).and
          ((isDef_tripleMem htr).relabel ![4, 5, 6, 0])))))
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun hfeq ↦ ?_,
    fun ⟨hp, T, R, hw, h1, h2, hm⟩ ↦ (isForcesWitness_sound htr hw _ _ h1 h2 _ hp).mp hm⟩
  have hp := hfeq.mem_poset
  obtain ⟨T, R, hw, h1, h2⟩ :=
    exists_isForcesWitness hZF (xs 0).property (xs 1).property (xs 3).property (xs 4).property
  exact ⟨hp, T, R, hw, h1, h2, (isForcesWitness_sound htr hw _ _ h1 h2 _ hp).mpr hfeq⟩

/-- Kunen membership forcing `StFrcsMem pSet leSet p τ₁ τ₂` is uniformly first-order definable
over any transitive `ZF`-model class `M`. -/
theorem isDef_forcesMem (hZF : M.IsZFModel) :
    M.StDef 5 (fun xs ↦ ZFSet.StFrcsMem (xs 0).val (xs 1).val (xs 2).val (xs 3).val
        (xs 4).val) := by
  let htr := hZF.isTransitiveClass
  refine StDef.congr (fun xs ↦ ?_) <|
    (StDef.of_mem 2 0).and <|
      StDef.all ((StDef.of_mem 0 1).imp (((isDef_pairMem htr).relabel ![0, 3, 2]).imp
        (StDef.ex ((StDef.of_mem 0 2).and (((isDef_pairMem htr).relabel ![0, 1, 3]).and
          (StDef.ex (StDef.ex (((isDef_pairMem htr).relabel ![1, 0, 8]).and
            ((StDef.of_mem 0 4).and (((isDef_pairMem htr).relabel ![2, 0, 5]).and
              ((isDef_forcesEq hZF).relabel ![4, 5, 2, 7, 1])))))))))))
  simp only [ZFSet.stFrcsMem_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine and_congr_right fun _ ↦ ⟨fun h q hq hqp ↦ ?_, fun h q hq hqp ↦ ?_⟩
  · obtain ⟨r, hr, hrq, σ, s, hσs, hs, hrs, heq⟩ := h q.val hq hqp
    exact ⟨⟨r, htr.mem_of_mem (xs 0).property hr⟩, hr, hrq,
      ⟨σ, pair_left_mem htr (htr.mem_of_mem (xs 4).property hσs)⟩,
      ⟨s, htr.mem_of_mem (xs 0).property hs⟩, hσs, hs, hrs, heq⟩
  · obtain ⟨r, hr, hrq, σ, s, hσs, hs, hrs, heq⟩ :=
      h ⟨q, htr.mem_of_mem (xs 0).property hq⟩ hq hqp
    exact ⟨r.val, hr, hrq, σ.val, s.val, hσs, hs, hrs, heq⟩

/-! ### 3. General Forcing Relation `ZFClass.StFrcs` -/

/-- Evaluates a `Language.set` term on parameter names `v : α → M` and bound-variable names
`xs : Fin n → M`. -/
def evalNameM {M : ZFClass.{u}} {α : Type v} {n : ℕ}
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) : M :=
  match t with
  | .var (.inl a) => v a
  | .var (.inr i) => xs i
  | .func f _ => Empty.elim f

@[simp] theorem evalNameM_var_inl {M : ZFClass.{u}} {α : Type v} {n : ℕ}
    (a : α) (v : α → M) (xs : Fin n → M) :
    evalNameM (Term.var (Sum.inl a)) v xs = v a := rfl

@[simp] theorem evalNameM_var_inr {M : ZFClass.{u}} {α : Type v} {n : ℕ}
    (i : Fin n) (v : α → M) (xs : Fin n → M) :
    evalNameM (Term.var (Sum.inr i)) v xs = xs i := rfl

theorem evalNameM_liftAt_one_self {M : ZFClass.{u}} {α : Type v} {n : ℕ}
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) (a : M) :
    evalNameM (t.liftAt 1 n) v (Fin.snoc xs a) = evalNameM t v xs := by
  cases t with
  | var x =>
    cases x with
    | inl c => rfl
    | inr i =>
      simp only [Term.liftAt, Term.relabel, Sum.map_inr, i.is_lt, ↓reduceIte, evalNameM_var_inr]
      exact @Fin.snoc_castSucc n (fun _ ↦ M) a xs i
  | func f _ => exact Empty.elim f

/-- Kunen weak forcing relation $p \Vdash^* \varphi(\vec{\tau})$ for an arbitrary
`Language.set.BoundedFormula α n` with parameter names `v : α → M` and variable names
`xs : Fin n → M`. -/
def StFrcs (M : ZFClass.{u}) (pSet leSet : ZFSet.{u}) {α : Type v} (v : α → M) :
    ∀ {n : ℕ}, Language.set.BoundedFormula α n → ZFSet.{u} → (Fin n → M) → Prop
  | _, .falsum, _, _ => False
  | _, .equal t₁ t₂, p, xs =>
      ZFSet.StFrcsEq pSet leSet p (evalNameM t₁ v xs).val (evalNameM t₂ v xs).val
  | _, .rel .mem ts, p, xs =>
      ZFSet.StFrcsMem pSet leSet p (evalNameM (ts 0) v xs).val (evalNameM (ts 1) v xs).val
  | _, .imp φ ψ, p, xs =>
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        M.StFrcs pSet leSet v φ q xs → M.StFrcs pSet leSet v ψ q xs
  | _, .all φ, p, xs =>
      p ∈ pSet ∧ ∀ τ : M, M.StFrcs pSet leSet v φ p (Fin.snoc xs τ)

@[simp] theorem forces_falsum {α : Type v} {n : ℕ} {pSet leSet p : ZFSet.{u}}
    {v : α → M} {xs : Fin n → M} :
    M.StFrcs pSet leSet v (⊥ : Language.set.BoundedFormula α n) p xs ↔ False := Iff.rfl

@[simp] theorem forces_equal {α : Type v} {n : ℕ} {pSet leSet p : ZFSet.{u}}
    {t₁ t₂ : Language.set.Term (α ⊕ Fin n)} {v : α → M} {xs : Fin n → M} :
    M.StFrcs pSet leSet v (t₁.bdEqual t₂) p xs ↔
      ZFSet.StFrcsEq pSet leSet p (evalNameM t₁ v xs).val (evalNameM t₂ v xs).val := Iff.rfl

@[simp] theorem forces_bdMem {α : Type v} {n : ℕ} {pSet leSet p : ZFSet.{u}}
    {t₁ t₂ : Language.set.Term (α ⊕ Fin n)} {v : α → M} {xs : Fin n → M} :
    M.StFrcs pSet leSet v (t₁.bdMem t₂) p xs ↔
      ZFSet.StFrcsMem pSet leSet p (evalNameM t₁ v xs).val (evalNameM t₂ v xs).val := Iff.rfl

@[simp] theorem stFrcs_imp {α : Type v} {n : ℕ} {pSet leSet p : ZFSet.{u}}
    {φ ψ : Language.set.BoundedFormula α n} {v : α → M} {xs : Fin n → M} :
    M.StFrcs pSet leSet v (φ.imp ψ) p xs ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        M.StFrcs pSet leSet v φ q xs → M.StFrcs pSet leSet v ψ q xs := Iff.rfl

@[simp] theorem stFrcs_all {α : Type v} {n : ℕ} {pSet leSet p : ZFSet.{u}}
    {φ : Language.set.BoundedFormula α (n + 1)} {v : α → M} {xs : Fin n → M} :
    M.StFrcs pSet leSet v φ.all p xs ↔
      p ∈ pSet ∧ ∀ τ : M, M.StFrcs pSet leSet v φ p (Fin.snoc xs τ) := Iff.rfl

theorem StFrcs.mem_poset {α : Type v} {n : ℕ} {pSet leSet p : ZFSet.{u}}
    {φ : Language.set.BoundedFormula α n} {v : α → M} {xs : Fin n → M}
    (h : M.StFrcs pSet leSet v φ p xs) : p ∈ pSet := by
  cases φ with
  | falsum => exact h.elim
  | equal t₁ t₂ => exact ZFSet.StFrcsEq.mem_poset h
  | rel r ts => cases r; exact ZFSet.StFrcsMem.mem_poset h
  | imp _ _ => exact h.1
  | all _ => exact h.1

/-- Monotonicity of `ZFClass.StFrcs`: stronger conditions force every formula forced by `p`. -/
theorem StFrcs.mono {α : Type v} {n : ℕ} {pSet leSet one p q : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    {φ : Language.set.BoundedFormula α n} {v : α → M} {xs : Fin n → M}
    (hq : q ∈ pSet) (hqp : ZFSet.pair q p ∈ leSet)
    (h : M.StFrcs pSet leSet v φ p xs) : M.StFrcs pSet leSet v φ q xs := by
  induction φ generalizing p q with
  | falsum => exact h
  | equal t₁ t₂ => exact ZFSet.StFrcsEq.mono hP hq hqp h
  | rel r ts => cases r; exact ZFSet.StFrcsMem.mono hP hq hqp h
  | imp φ ψ _ _ =>
    exact ⟨hq, fun q' hq' hq'q hφ ↦
      h.2 q' hq' (hP.2.2.2.1 q' hq' q hq p h.1 hq'q hqp) hφ⟩
  | all φ ih => exact ⟨hq, fun τ ↦ ih hq hqp (h.2 τ)⟩

/-- Density (separative closure) of `ZFClass.StFrcs`: if `φ` is forced densely below `p`, then
`p` forces `φ`. -/
theorem StFrcs.dense {α : Type v} {n : ℕ} {pSet leSet one p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    {φ : Language.set.BoundedFormula α n} {v : α → M} {xs : Fin n → M}
    (hp : p ∈ pSet)
    (h : ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
      ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ M.StFrcs pSet leSet v φ r xs) :
    M.StFrcs pSet leSet v φ p xs := by
  induction φ generalizing p with
  | falsum =>
    obtain ⟨_, _, _, hf⟩ := h p hp (hP.2.2.1 p hp)
    exact hf
  | equal t₁ t₂ => exact ZFSet.StFrcsEq.dense hP hp h
  | rel r ts => cases r; exact ZFSet.StFrcsMem.dense hP hp h
  | imp φ ψ _ ihψ =>
    refine ⟨hp, fun q hq hqp hφ ↦ ihψ hq fun q' hq' hq'q ↦ ?_⟩
    obtain ⟨r, hr, hrq', hri⟩ := h q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp)
    have hrq := hP.2.2.2.1 r hr q' hq' q hq hrq' hq'q
    exact ⟨r, hr, hrq', hri.2 r hr (hP.2.2.1 r hr) (hφ.mono hP hr hrq)⟩
  | all φ ih =>
    refine ⟨hp, fun τ ↦ ih hp fun q hq hqp ↦ ?_⟩
    obtain ⟨r, hr, hrq, hra⟩ := h q hq hqp
    exact ⟨r, hr, hrq, hra.2 τ⟩

/-- Extensional congruence of `ZFClass.StFrcs` under `StFrcsEq`-equivalent names. -/
theorem StFrcs.congr {α : Type v} {n : ℕ} {pSet leSet one p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    {φ : Language.set.BoundedFormula α n} {v₁ v₂ : α → M} {xs₁ xs₂ : Fin n → M}
    (hv : ∀ a, ZFSet.StFrcsEq pSet leSet p (v₁ a).val (v₂ a).val)
    (hxs : ∀ i, ZFSet.StFrcsEq pSet leSet p (xs₁ i).val (xs₂ i).val)
    (h : M.StFrcs pSet leSet v₁ φ p xs₁) : M.StFrcs pSet leSet v₂ φ p xs₂ := by
  induction φ generalizing p v₁ v₂ with
  | falsum => exact h
  | equal t₁ t₂ =>
    have heval : ∀ (t : Language.set.Term (α ⊕ Fin _)),
        ZFSet.StFrcsEq pSet leSet p (evalNameM t v₁ xs₁).val (evalNameM t v₂ xs₂).val := fun t ↦ by
      cases t with
      | var x => cases x with
        | inl a => exact hv a
        | inr i => exact hxs i
      | func f _ => exact Empty.elim f
    exact ((heval t₁).symm.trans hP h).trans hP (heval t₂)
  | rel r ts =>
    cases r
    have heval : ∀ (t : Language.set.Term (α ⊕ Fin _)),
        ZFSet.StFrcsEq pSet leSet p (evalNameM t v₁ xs₁).val (evalNameM t v₂ xs₂).val := fun t ↦ by
      cases t with
      | var x => cases x with
        | inl a => exact hv a
        | inr i => exact hxs i
      | func f _ => exact Empty.elim f
    exact (ZFSet.StFrcsMem.congr_left hP (heval (ts 0)) h).congr_right hP (heval (ts 1))
  | imp φ ψ ihφ ihψ =>
    refine ⟨h.1, fun q hq hqp hφ2 ↦ ?_⟩
    have hvq : ∀ a, ZFSet.StFrcsEq pSet leSet q (v₁ a).val (v₂ a).val :=
      fun a ↦ (hv a).mono hP hq hqp
    have hxsq : ∀ i, ZFSet.StFrcsEq pSet leSet q (xs₁ i).val (xs₂ i).val :=
      fun i ↦ (hxs i).mono hP hq hqp
    have hφ1 := ihφ (fun a ↦ (hvq a).symm) (fun i ↦ (hxsq i).symm) hφ2
    exact ihψ hvq hxsq (h.2 q hq hqp hφ1)
  | all φ ih =>
    refine ⟨h.1, fun τ ↦ ih hv (fun i ↦ ?_) (h.2 τ)⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]; exact ZFSet.StFrcsEq.refl hP h.1 τ.val
    · simp only [Fin.snoc_castSucc]; exact hxs j

/-- Negation characterization for `ZFClass.StFrcs`. -/
theorem stFrcs_not_iff {α : Type v} {n : ℕ} {pSet leSet p : ZFSet.{u}}
    {φ : Language.set.BoundedFormula α n} {v : α → M} {xs : Fin n → M} :
    M.StFrcs pSet leSet v (∼φ) p xs ↔
      p ∈ pSet ∧
        ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → ¬ M.StFrcs pSet leSet v φ q xs :=
  Iff.rfl

/-- Conjunction characterization for `ZFClass.StFrcs`. -/
theorem stFrcs_inf_iff {α : Type v} {n : ℕ} {pSet leSet one p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    {φ ψ : Language.set.BoundedFormula α n} {v : α → M} {xs : Fin n → M} :
    M.StFrcs pSet leSet v (φ ⊓ ψ) p xs ↔
      M.StFrcs pSet leSet v φ p xs ∧ M.StFrcs pSet leSet v ψ p xs := by
  change M.StFrcs pSet leSet v (∼(φ.imp (∼ψ))) p xs ↔ _
  rw [stFrcs_not_iff]
  refine ⟨fun ⟨hp, h⟩ ↦ ⟨StFrcs.dense hP hp fun q hq hqp ↦ ?_,
      StFrcs.dense hP hp fun q hq hqp ↦ ?_⟩,
    fun ⟨hφ, hψ⟩ ↦ ⟨hφ.mem_poset, fun q hq hqp hqimp ↦ ?_⟩⟩
  · by_contra hno
    exact h q hq hqp ⟨hq, fun r hr hrq hφr ↦ (hno ⟨r, hr, hrq, hφr⟩).elim⟩
  · by_contra hno
    exact h q hq hqp ⟨hq, fun r hr hrq _ ↦ ⟨hr, fun w hw hwr hψw ↦
      hno ⟨w, hw, hP.2.2.2.1 w hw r hr q hq hwr hrq, hψw⟩⟩⟩
  · exact (hqimp.2 q hq (hP.2.2.1 q hq) (hφ.mono hP hq hqp)).2 q hq (hP.2.2.1 q hq)
      (hψ.mono hP hq hqp)

/-- Disjunction characterization for `ZFClass.StFrcs`. -/
theorem forces_sup_iff {α : Type v} {n : ℕ} {pSet leSet one p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    {φ ψ : Language.set.BoundedFormula α n} {v : α → M} {xs : Fin n → M} :
    M.StFrcs pSet leSet v (φ ⊔ ψ) p xs ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
          (M.StFrcs pSet leSet v φ r xs ∨ M.StFrcs pSet leSet v ψ r xs) := by
  change M.StFrcs pSet leSet v ((∼φ).imp ψ) p xs ↔ _
  rw [stFrcs_imp]
  refine and_congr_right fun hp ↦ ⟨fun h q hq hqp ↦ ?_, fun h q hq hqp hnotφ ↦ ?_⟩
  · by_cases hφ : ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ M.StFrcs pSet leSet v φ r xs
    · obtain ⟨r, hr, hrq, hφr⟩ := hφ; exact ⟨r, hr, hrq, .inl hφr⟩
    · exact ⟨q, hq, hP.2.2.1 q hq,
        .inr (h q hq hqp ⟨hq, fun r hr hrq hφr ↦ hφ ⟨r, hr, hrq, hφr⟩⟩)⟩
  · refine StFrcs.dense hP hq fun q' hq' hq'q ↦ ?_
    obtain ⟨r, hr, hrq', hdisj⟩ := h q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp)
    rcases hdisj with hφr | hψr
    · exact (hnotφ.2 r hr (hP.2.2.2.1 r hr q' hq' q hq hrq' hq'q) hφr).elim
    · exact ⟨r, hr, hrq', hψr⟩

/-- Existential quantifier characterization for `ZFClass.StFrcs`. -/
theorem stFrcs_ex_iff {α : Type v} {n : ℕ} {pSet leSet p : ZFSet.{u}}
    {φ : Language.set.BoundedFormula α (n + 1)} {v : α → M} {xs : Fin n → M} :
    M.StFrcs pSet leSet v φ.ex p xs ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
          ∃ τ : M, M.StFrcs pSet leSet v φ r (Fin.snoc xs τ) := by
  change M.StFrcs pSet leSet v (∼(∼φ).all) p xs ↔ _
  rw [stFrcs_not_iff]
  refine and_congr_right fun _ ↦ ⟨fun h q hq hqp ↦ ?_, fun h q hq hqp hall ↦ ?_⟩
  · by_contra hno
    exact h q hq hqp
      ⟨hq, fun τ ↦ ⟨hq, fun r hr hrq hφ ↦ hno ⟨r, hr, hrq, τ, hφ⟩⟩⟩
  · obtain ⟨r, hr, hrq, τ, hφ⟩ := h q hq hqp
    exact (hall.2 τ).2 r hr hrq hφ

/-- Bounded universal quantification over a canonical check name `checkName one a`. -/
theorem forces_bdAll_checkName_iff {α : Type v} {n : ℕ} {pSet leSet one p a : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hZF : M.IsZFModel)
    (honeM : one ∈ M) (haM : a ∈ M)
    {b : Language.set.Term (α ⊕ Fin n)} {ψ : Language.set.BoundedFormula α (n + 1)}
    {v : α → M} {xs : Fin n → M} (hb : (evalNameM b v xs).val = ZFSet.checkName one a) :
    M.StFrcs pSet leSet v (BoundedFormula.bdAll b ψ) p xs ↔
      p ∈ pSet ∧ ∀ (x : ZFSet.{u}) (hx : x ∈ a),
        M.StFrcs pSet leSet v ψ p
          (Fin.snoc xs ⟨ZFSet.checkName one x,
            hZF.stChckNam_mem honeM (hZF.isTransitiveClass.mem_of_mem haM hx)⟩) := by
  rw [BoundedFormula.bdAll_def, stFrcs_all]
  refine and_congr_right fun hp ↦ ⟨fun h x hx ↦ ?_, fun h τ ↦ ?_⟩
  · let cx : M := ⟨ZFSet.checkName one x,
      hZF.stChckNam_mem honeM (hZF.isTransitiveClass.mem_of_mem haM hx)⟩
    have hmem : M.StFrcs pSet leSet v
        ((&(Fin.last n) : Language.set.Term (α ⊕ Fin (n + 1))).bdMem (b.liftAt 1 n))
        p (Fin.snoc xs cx) := by
      rw [forces_bdMem, evalNameM_liftAt_one_self, hb]
      change ZFSet.StFrcsMem pSet leSet p
        ((Fin.snoc xs cx : Fin (n + 1) → M) (Fin.last n)).val (ZFSet.checkName one a)
      rw [Fin.snoc_last]
      exact (ZFSet.stFrcsMem_checkName_iff hP hp).mpr hx
    exact (h cx).2 p hp (hP.2.2.1 p hp) hmem
  · refine ⟨hp, fun q hq hqp hmem ↦ StFrcs.dense hP hq fun q' hq' hq'q ↦ ?_⟩
    rw [forces_bdMem, evalNameM_liftAt_one_self, hb] at hmem
    change ZFSet.StFrcsMem pSet leSet q
      ((Fin.snoc xs τ : Fin (n + 1) → M) (Fin.last n)).val (ZFSet.checkName one a) at hmem
    rw [Fin.snoc_last] at hmem
    obtain ⟨r, hr, hrq', σ, s, hσs, _, _, heq⟩ := hmem.2 q' hq' hq'q
    obtain ⟨x, hxa, hpairEq⟩ := stM_checkName_iff.mp hσs
    obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpairEq
    have hrp := hP.2.2.2.1 r hr q hq p hp (hP.2.2.2.1 r hr q' hq' q hq hrq' hq'q) hqp
    have hψx := (h x hxa).mono hP hr hrp
    refine ⟨r, hr, hrq', hψx.congr hP (fun c ↦ ZFSet.StFrcsEq.refl hP hr _) (fun i ↦ ?_)⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]; exact heq.symm
    · simp only [Fin.snoc_castSucc]; exact ZFSet.StFrcsEq.refl hP hr _

/-- Bounded existential quantification over a canonical check name `checkName one a`. -/
theorem forces_bdEx_checkName_iff {α : Type v} {n : ℕ} {pSet leSet one p a : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hZF : M.IsZFModel)
    (honeM : one ∈ M) (haM : a ∈ M)
    {b : Language.set.Term (α ⊕ Fin n)} {ψ : Language.set.BoundedFormula α (n + 1)}
    {v : α → M} {xs : Fin n → M} (hb : (evalNameM b v xs).val = ZFSet.checkName one a) :
    M.StFrcs pSet leSet v (BoundedFormula.bdEx b ψ) p xs ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ ∃ (x : ZFSet.{u}) (hx : x ∈ a),
          M.StFrcs pSet leSet v ψ r
            (Fin.snoc xs ⟨ZFSet.checkName one x,
              hZF.stChckNam_mem honeM (hZF.isTransitiveClass.mem_of_mem haM hx)⟩) := by
  rw [BoundedFormula.bdEx_def, stFrcs_ex_iff]
  refine and_congr_right fun _ ↦ ⟨fun h q hq hqp ↦ ?_, fun h q hq hqp ↦ ?_⟩
  · obtain ⟨r₁, hr₁, hr₁q, τ, hinf⟩ := h q hq hqp
    obtain ⟨hmem, hψ⟩ := (stFrcs_inf_iff hP).mp hinf
    rw [forces_bdMem, evalNameM_liftAt_one_self, hb] at hmem
    change ZFSet.StFrcsMem pSet leSet r₁
      ((Fin.snoc xs τ : Fin (n + 1) → M) (Fin.last n)).val (ZFSet.checkName one a) at hmem
    rw [Fin.snoc_last] at hmem
    obtain ⟨r, hr, hrr₁, σ, s, hσs, _, _, heq⟩ := hmem.2 r₁ hr₁ (hP.2.2.1 r₁ hr₁)
    obtain ⟨x, hxa, hpairEq⟩ := stM_checkName_iff.mp hσs
    obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpairEq
    refine ⟨r, hr, hP.2.2.2.1 r hr r₁ hr₁ q hq hrr₁ hr₁q, x, hxa,
      (hψ.mono hP hr hrr₁).congr hP (fun c ↦ ZFSet.StFrcsEq.refl hP hr _) (fun i ↦ ?_)⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]; exact heq
    · simp only [Fin.snoc_castSucc]; exact ZFSet.StFrcsEq.refl hP hr _
  · obtain ⟨r, hr, hrq, x, hxa, hψx⟩ := h q hq hqp
    let cx : M := ⟨ZFSet.checkName one x,
      hZF.stChckNam_mem honeM (hZF.isTransitiveClass.mem_of_mem haM hxa)⟩
    refine ⟨r, hr, hrq, cx, (stFrcs_inf_iff hP).mpr ⟨?_, hψx⟩⟩
    rw [forces_bdMem, evalNameM_liftAt_one_self, hb]
    change ZFSet.StFrcsMem pSet leSet r
      ((Fin.snoc xs cx : Fin (n + 1) → M) (Fin.last n)).val (ZFSet.checkName one a)
    rw [Fin.snoc_last]
    exact (ZFSet.stFrcsMem_checkName_iff hP hr).mpr hxa

private lemma isDef_substTerm {α : Type v} {n k : ℕ}
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → M)
    {P : (Fin (k + 1) → M) → Prop} (hP : M.StDef (k + 1) P)
    (f : Fin k → Fin (n + 3)) :
    M.StDef (n + 3) (fun xs ↦
      P (Matrix.vecCons (evalNameM t v (fun i ↦ xs ⟨i.val + 3, by omega⟩)) (xs ∘ f))) := by
  cases t with
  | var x =>
    cases x with
    | inl a => exact (hP.fix (v a)).relabel f
    | inr i =>
      exact (hP.relabel (Matrix.vecCons ⟨i.val + 3, by omega⟩ f)).congr fun xs ↦ by
        refine iff_of_eq (congrArg P (funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j))
  | func g _ => exact Empty.elim g

/-- Uniform first-order definability of `ZFClass.StFrcs` in `(pSet, leSet, p, xs)` over any
transitive `ZF`-model class `M`, for any `Language.set.BoundedFormula α n` and parameter-name
assignment `v : α → M`. -/
theorem isDef_forces (hZF : M.IsZFModel) {α : Type v} {n : ℕ}
    (φ : Language.set.BoundedFormula α n) (v : α → M) :
    M.StDef (n + 3) (fun xs ↦
      M.StFrcs (xs 0).val (xs 1).val v φ (xs 2).val (fun i ↦ xs ⟨i.val + 3, by omega⟩)) := by
  let htr := hZF.isTransitiveClass
  induction φ with
  | falsum => exact StDef.of_false
  | equal t₁ t₂ =>
    have hP1 : M.StDef 5
        (fun ys ↦ ZFSet.StFrcsEq (ys 1).val (ys 2).val (ys 3).val (ys 4).val (ys 0).val) :=
      (isDef_forcesEq hZF).relabel ![1, 2, 3, 4, 0]
    cases t₁ with
    | var x₁ =>
      cases x₁ with
      | inl a₁ =>
        exact (isDef_substTerm t₂ v
          (((isDef_forcesEq hZF).relabel ![2, 3, 4, 0, 1]).fix (v a₁))
            ![0, 1, 2]).congr fun xs ↦ by
          simp only [StFrcs, evalNameM_var_inl, Function.comp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      | inr i₁ =>
        exact (isDef_substTerm t₂ v hP1
            ![0, 1, 2, ⟨i₁.val + 3, by omega⟩]).congr fun xs ↦ by
          simp only [StFrcs, evalNameM_var_inr, Function.comp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    | func g _ => exact Empty.elim g
  | rel r ts =>
    cases r
    have hP1 : M.StDef 5
        (fun ys ↦ ZFSet.StFrcsMem (ys 1).val (ys 2).val (ys 3).val (ys 4).val (ys 0).val) :=
      (isDef_forcesMem hZF).relabel ![1, 2, 3, 4, 0]
    cases hts0 : ts 0 with
    | var x₁ =>
      cases x₁ with
      | inl a₁ =>
        exact (isDef_substTerm (ts 1) v
          (((isDef_forcesMem hZF).relabel ![2, 3, 4, 0, 1]).fix (v a₁))
            ![0, 1, 2]).congr fun xs ↦ by
          simp only [StFrcs, hts0, evalNameM_var_inl, Function.comp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      | inr i₁ =>
        exact (isDef_substTerm (ts 1) v hP1
            ![0, 1, 2, ⟨i₁.val + 3, by omega⟩]).congr fun xs ↦ by
          simp only [StFrcs, hts0, evalNameM_var_inr, Function.comp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    | func g _ => exact Empty.elim g
  | @imp m φ ψ ihφ ihψ =>
    let idx : Fin (m + 3) → Fin (m + 4) := fun k ↦
      if k.val = 2 then 0 else k.succ
    have hDef : M.StDef (m + 3) (fun xs ↦
        (xs 2).val ∈ (xs 0).val ∧
        ∀ q : M, q.val ∈ (xs 0).val → ZFSet.pair q.val (xs 2).val ∈ (xs 1).val →
          M.StFrcs (xs 0).val (xs 1).val v φ q.val (fun i ↦ xs ⟨i.val + 3, by omega⟩) →
          M.StFrcs (xs 0).val (xs 1).val v ψ q.val (fun i ↦ xs ⟨i.val + 3, by omega⟩)) :=
      ((StDef.of_mem 2 0).and <| StDef.all ((StDef.of_mem 0 1).imp
        (((isDef_pairMem htr).relabel ![0, 3, 2]).imp
          ((ihφ.relabel idx).imp (ihψ.relabel idx))))).congr fun xs ↦ by
        refine and_congr_right fun _ ↦ forall_congr' fun q ↦
          imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
        have h0 : Matrix.vecCons q xs (idx 0) = xs 0 := rfl
        have h1 : Matrix.vecCons q xs (idx 1) = xs 1 := rfl
        have h2 : Matrix.vecCons q xs (idx 2) = q := rfl
        have hi : (fun i : Fin m ↦ Matrix.vecCons q xs (idx ⟨i.val + 3, by omega⟩)) =
            (fun i : Fin m ↦ xs ⟨i.val + 3, by omega⟩) := by
          funext i
          have hne : i.val + 3 ≠ 2 := by omega
          simp only [idx, hne, ↓reduceIte, Matrix.cons_val_succ]
        simp only [Function.comp_apply, h0, h1, h2, hi]
    exact hDef.congr fun xs ↦ by
      simp only [stFrcs_imp]
      refine and_congr_right fun _ ↦
        ⟨fun h q hq hqp hφ ↦ h q.val hq hqp hφ,
         fun h q hq hqp hφ ↦ h ⟨q, htr.mem_of_mem (xs 0).property hq⟩ hq hqp hφ⟩
  | @all m φ ih =>
    let idx : Fin ((m + 1) + 3) → Fin (m + 4) := fun k ↦
      if h : k.val < m + 3 then ⟨k.val + 1, by omega⟩ else 0
    exact ((StDef.of_mem 2 0).and (StDef.all (ih.relabel idx))).congr fun xs ↦ by
      simp only [stFrcs_all]
      refine and_congr_right fun _ ↦ forall_congr' fun τ ↦ ?_
      have h0 : Matrix.vecCons τ xs (idx 0) = xs 0 := by simp [idx]
      have h1 : Matrix.vecCons τ xs (idx 1) = xs 1 := by simp [idx]
      have h2 : Matrix.vecCons τ xs (idx 2) = xs 2 := by
        have hidx2 : idx 2 = (2 : Fin (m + 3)).succ :=
          Fin.ext (by
            simp [idx, Nat.mod_eq_of_lt (show 2 < m + 1 + 3 by omega),
              Nat.mod_eq_of_lt (show 2 < m + 3 by omega)])
        rw [hidx2, Matrix.cons_val_succ]
      have hsnoc : (fun i : Fin (m + 1) ↦ Matrix.vecCons τ xs (idx ⟨i.val + 3, by omega⟩)) =
          Fin.snoc (fun i : Fin m ↦ xs ⟨i.val + 3, by omega⟩) τ := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [idx, Fin.snoc_last]
        · have hlt : j.val + 3 < m + 3 := by omega
          simp [idx, hlt, Fin.snoc_castSucc]
      simp only [Function.comp_apply, h0, h1, h2, hsnoc]

end ZFClass
