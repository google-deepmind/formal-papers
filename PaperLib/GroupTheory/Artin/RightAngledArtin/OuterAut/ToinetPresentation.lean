module

public import PaperLib.GroupTheory.Artin.RightAngledArtin.OuterAut.PartialConjRewrite
public import PaperLib.GroupTheory.RightAngledArtin.OuterAut.SupportGraph
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Toinet's Presentation of the Pure Symmetric Automorphism Group `PSA(A(Γ))`

For a simple graph `Γ : SimpleGraph V`, this module defines Toinet's presentation
`PresentedGroup (toinetRelators Γ)` on partial conjugation generators `PartialConjGen Γ`,
establishes the canonical homomorphism `toinetHom Γ` into `pureSymmetricAutSubgroup Γ`, classifies
the nesting relations between deleted-star components of nonadjacent vertices, and proves
Toinet's Presentation Theorem (`toinetEquiv`) that for finite `V`, `toinetHom Γ` is a group
isomorphism `PresentedGroup (toinetRelators Γ) ≃* pureSymmetricAutSubgroup Γ` via bounded-height
confluence on `psaWordNorm`.

## Main definitions

- `PaperLib.RightAngledArtinGroup.PartialConjGen`: generator index type
  `Σ v : V, (deletedStar Γ v).ConnectedComponent`.
- `PaperLib.RightAngledArtinGroup.IsToinetCommPair`,
  `PaperLib.RightAngledArtinGroup.toinetRelators`: the five commuting configurations
  `(R1)` and the SIL-pair relations `(R2)`.
- `PaperLib.RightAngledArtinGroup.toinetHom`: canonical presentation homomorphism.

## Main results

- `PaperLib.RightAngledArtinGroup.commute_of_isToinetCommPair`,
  `PaperLib.RightAngledArtinGroup.commute_sil_of_toinetRelators`,
  `PaperLib.RightAngledArtinGroup.commute_pconjSub_of_isToinetCommPair`,
  `PaperLib.RightAngledArtinGroup.commute_pconjSub_sil`: commutation relations in the
  presented group and in `pureSymmetricAutSubgroup Γ`.
- `PaperLib.RightAngledArtinGroup.deletedStarComponentSet_cases_of_not_adj`:
  exhaustive classification of pairs of deleted-star components for distinct nonadjacent vertices.
- `PaperLib.RightAngledArtinGroup.toinetEquiv`: Toinet's isomorphism theorem for
  finite `V` under standard Lean axioms.

## References

- E. Toinet, *A finitely presented subgroup of the automorphism group of a right-angled Artin
  group*, J. Group Theory **15** (2012), no. 6, 811--822.
- N. Koban and A. Piggott, *The Bieri--Neumann--Strebel invariant of the pure symmetric
  automorphisms of a right-angled Artin group*, Illinois J. Math. **58** (2014), no. 1, 27--41.
-/

public section
noncomputable section
namespace PaperLib.RightAngledArtinGroup
open _root_.SimpleGraph hiding support
open _root_.SimpleGraph.RightAngledArtinGroup

section GeneratorsAndRelators
variable {V : Type*}

/-- Generator index type for Toinet's presentation of `PSA(A(Γ))`: pairs `(v, C)` of a vertex
`v : V` and a connected component `C` of `deletedStar Γ v`. -/
abbrev PartialConjGen (Γ : SimpleGraph V) : Type _ :=
  Σ v : V, (deletedStar Γ v).ConnectedComponent

/-- The five commuting configurations `(R1)` between two partial conjugation generators `p` and `q`
in Toinet's presentation of `PSA(A(Γ))`. -/
def IsToinetCommPair (Γ : SimpleGraph V) (p q : PartialConjGen Γ) : Prop :=
  p.1 = q.1 ∨ Γ.Adj p.1 q.1 ∨
    (Disjoint (deletedStarComponentSet Γ p.1 p.2) (deletedStarComponentSet Γ q.1 q.2) ∧
      p.1 ∉ deletedStarComponentSet Γ q.1 q.2 ∧
      q.1 ∉ deletedStarComponentSet Γ p.1 p.2) ∨
    (deletedStarComponentSet Γ p.1 p.2 ⊆ deletedStarComponentSet Γ q.1 q.2 ∧
      p.1 ∈ deletedStarComponentSet Γ q.1 q.2) ∨
    (deletedStarComponentSet Γ q.1 q.2 ⊆ deletedStarComponentSet Γ p.1 p.2 ∧
      q.1 ∈ deletedStarComponentSet Γ p.1 p.2)

/-- Definitional characterization of `SimpleGraph.RightAngledArtinGroup.IsToinetCommPair`. -/
theorem isToinetCommPair_iff (Γ : SimpleGraph V) (p q : PartialConjGen Γ) :
    IsToinetCommPair Γ p q ↔
      p.1 = q.1 ∨ Γ.Adj p.1 q.1 ∨
        (Disjoint (deletedStarComponentSet Γ p.1 p.2) (deletedStarComponentSet Γ q.1 q.2) ∧
          p.1 ∉ deletedStarComponentSet Γ q.1 q.2 ∧
          q.1 ∉ deletedStarComponentSet Γ p.1 p.2) ∨
        (deletedStarComponentSet Γ p.1 p.2 ⊆ deletedStarComponentSet Γ q.1 q.2 ∧
          p.1 ∈ deletedStarComponentSet Γ q.1 q.2) ∨
        (deletedStarComponentSet Γ q.1 q.2 ⊆ deletedStarComponentSet Γ p.1 p.2 ∧
          q.1 ∈ deletedStarComponentSet Γ p.1 p.2) := by rfl

/-- Symmetry of `IsToinetCommPair`. -/
theorem IsToinetCommPair.symm {Γ : SimpleGraph V} {p q : PartialConjGen Γ}
    (h : IsToinetCommPair Γ p q) : IsToinetCommPair Γ q p := by
  rcases h with h | h | ⟨hd, hp, hq⟩ | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl ⟨hd.symm, hq, hp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- Toinet's defining relators for `PSA(A(Γ))`: commuting relations `(R1)` for `IsToinetCommPair`
and SIL-pair relations `(R2)` `[P_v^L * P_v^{[w]_v}, P_w^L] = 1` for every common deleted-star
component `L` of nonadjacent distinct vertices `v` and `w`. -/
def toinetRelators (Γ : SimpleGraph V) : Set (FreeGroup (PartialConjGen Γ)) :=
  { r | ∃ p q : PartialConjGen Γ, IsToinetCommPair Γ p q ∧
          r = FreeGroup.of p * FreeGroup.of q * (FreeGroup.of p)⁻¹ * (FreeGroup.of q)⁻¹ } ∪
  { r | ∃ (v w : V) (hvw : v ≠ w) (hnadj : ¬ Γ.Adj v w)
          (L_v : (deletedStar Γ v).ConnectedComponent)
          (L_w : (deletedStar Γ w).ConnectedComponent),
          deletedStarComponentSet Γ v L_v = deletedStarComponentSet Γ w L_w ∧
          r = (FreeGroup.of (⟨v, L_v⟩ : PartialConjGen Γ) *
                FreeGroup.of (⟨v, deletedStarComponent Γ v
                  (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)⟩ : PartialConjGen Γ)) *
              FreeGroup.of (⟨w, L_w⟩ : PartialConjGen Γ) *
              (FreeGroup.of (⟨v, L_v⟩ : PartialConjGen Γ) *
                FreeGroup.of (⟨v, deletedStarComponent Γ v
                  (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)⟩ : PartialConjGen Γ))⁻¹ *
              (FreeGroup.of (⟨w, L_w⟩ : PartialConjGen Γ))⁻¹ }

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.toinetRelators`. -/
theorem toinetRelators_def (Γ : SimpleGraph V) :
    toinetRelators Γ =
      { r | ∃ p q : PartialConjGen Γ, IsToinetCommPair Γ p q ∧
              r = FreeGroup.of p * FreeGroup.of q * (FreeGroup.of p)⁻¹ * (FreeGroup.of q)⁻¹ } ∪
      { r | ∃ (v w : V) (hvw : v ≠ w) (hnadj : ¬ Γ.Adj v w)
              (L_v : (deletedStar Γ v).ConnectedComponent)
              (L_w : (deletedStar Γ w).ConnectedComponent),
              deletedStarComponentSet Γ v L_v = deletedStarComponentSet Γ w L_w ∧
              r = (FreeGroup.of (⟨v, L_v⟩ : PartialConjGen Γ) *
                    FreeGroup.of (⟨v, deletedStarComponent Γ v
                      (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)⟩ :
                      PartialConjGen Γ)) *
                  FreeGroup.of (⟨w, L_w⟩ : PartialConjGen Γ) *
                  (FreeGroup.of (⟨v, L_v⟩ : PartialConjGen Γ) *
                    FreeGroup.of (⟨v, deletedStarComponent Γ v
                      (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)⟩ :
                      PartialConjGen Γ))⁻¹ *
                  (FreeGroup.of (⟨w, L_w⟩ : PartialConjGen Γ))⁻¹ } := by rfl

private lemma commute_of_commutator_eq_one {G : Type*} [Group G] {a b : G}
    (h : a * b * a⁻¹ * b⁻¹ = 1) : Commute a b := by
  rw [Commute, SemiconjBy]; calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = b * a := by rw [h, one_mul]

private lemma commutator_eq_one_of_commute {G : Type*} [Group G] {a b : G}
    (h : Commute a b) : a * b * a⁻¹ * b⁻¹ = 1 := by rw [h.eq]; group

/-- Generators forming a Toinet commuting pair `(R1)` commute in
`PresentedGroup (toinetRelators Γ)`. -/
theorem commute_of_isToinetCommPair {Γ : SimpleGraph V} {p q : PartialConjGen Γ}
    (h : IsToinetCommPair Γ p q) :
    Commute (PresentedGroup.of (rels := toinetRelators Γ) p)
      (PresentedGroup.of (rels := toinetRelators Γ) q) := by
  apply commute_of_commutator_eq_one
  have h1 := PresentedGroup.one_of_mem (rels := toinetRelators Γ) (Or.inl ⟨p, q, h, rfl⟩)
  simpa only [map_mul, map_inv, PresentedGroup.of] using h1

/-- The SIL-pair relation `(R2)` holds in `PresentedGroup (toinetRelators Γ)`. -/
theorem commute_sil_of_toinetRelators {Γ : SimpleGraph V} {v w : V} (hvw : v ≠ w)
    (hnadj : ¬ Γ.Adj v w) {L_v : (deletedStar Γ v).ConnectedComponent}
    {L_w : (deletedStar Γ w).ConnectedComponent}
    (hL : deletedStarComponentSet Γ v L_v = deletedStarComponentSet Γ w L_w) :
    Commute
      (PresentedGroup.of (rels := toinetRelators Γ) ⟨v, L_v⟩ *
        PresentedGroup.of (rels := toinetRelators Γ)
          ⟨v, deletedStarComponent Γ v
            (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)⟩)
      (PresentedGroup.of (rels := toinetRelators Γ) ⟨w, L_w⟩) := by
  apply commute_of_commutator_eq_one
  have h1 := PresentedGroup.one_of_mem (rels := toinetRelators Γ)
    (Or.inr ⟨v, w, hvw, hnadj, L_v, L_w, hL, rfl⟩)
  simpa only [map_mul, map_inv, PresentedGroup.of] using h1

private lemma disjoint_deletedStarComponentSet_of_ne {Γ : SimpleGraph V} {v : V}
    {C₁ C₂ : (deletedStar Γ v).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (deletedStarComponentSet Γ v C₁) (deletedStarComponentSet Γ v C₂) :=
  Set.disjoint_left.mpr fun _ hu₁ hu₂ ↦ hne (hu₁.2.symm.trans hu₂.2)

private lemma self_notMem_deletedStarComponentSet (Γ : SimpleGraph V) (v : V)
    (C : (deletedStar Γ v).ConnectedComponent) : v ∉ deletedStarComponentSet Γ v C :=
  fun hv ↦ notMem_closedStar_of_mem_deletedStarComponentSet hv (self_mem_closedStar Γ v)

private lemma pconjSub_comm_of_disjoint {Γ : SimpleGraph V} {v w : V}
    {C : (deletedStar Γ v).ConnectedComponent} {D : (deletedStar Γ w).ConnectedComponent}
    (hdisj : Disjoint (deletedStarComponentSet Γ v C) (deletedStarComponentSet Γ w D))
    (hvD : v ∉ deletedStarComponentSet Γ w D) (hwC : w ∉ deletedStarComponentSet Γ v C) :
    Commute (pconjSub Γ v C) (pconjSub Γ w D) := by
  apply Subtype.ext; apply MulEquiv.toMonoidHom_injective; refine Γ.raag_hom_ext fun u ↦ ?_
  simp only [Subgroup.coe_mul, coe_pconjSub, MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
  by_cases huC : u ∈ deletedStarComponentSet Γ v C
  · simp [huC, Set.disjoint_left.mp hdisj huC, hvD]
  · by_cases huD : u ∈ deletedStarComponentSet Γ w D <;> simp [huC, huD, hwC]

private lemma pconjSub_comm_of_nested {Γ : SimpleGraph V} {v w : V}
    {C : (deletedStar Γ v).ConnectedComponent} {D : (deletedStar Γ w).ConnectedComponent}
    (hsub : deletedStarComponentSet Γ v C ⊆ deletedStarComponentSet Γ w D)
    (hvD : v ∈ deletedStarComponentSet Γ w D) :
    Commute (pconjSub Γ v C) (pconjSub Γ w D) := by
  have hwC : w ∉ deletedStarComponentSet Γ v C := fun h ↦
    self_notMem_deletedStarComponentSet Γ w D (hsub h)
  apply Subtype.ext; apply MulEquiv.toMonoidHom_injective; refine Γ.raag_hom_ext fun u ↦ ?_
  simp only [Subgroup.coe_mul, coe_pconjSub, MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
  by_cases huC : u ∈ deletedStarComponentSet Γ v C
  · simp only [partialConj_raagGen_of_mem Γ w D (hsub huC), partialConj_raagGen_of_mem Γ v C huC,
      map_mul, map_inv, partialConj_raagGen_of_notMem Γ v C hwC,
      partialConj_raagGen_of_mem Γ w D hvD]; group
  · by_cases huD : u ∈ deletedStarComponentSet Γ w D <;> simp [huC, huD, hwC]

/-- Partial conjugations in a Toinet commuting pair `(R1)` commute in
`pureSymmetricAutSubgroup Γ`. -/
theorem commute_pconjSub_of_isToinetCommPair {Γ : SimpleGraph V} {p q : PartialConjGen Γ}
    (h : IsToinetCommPair Γ p q) :
    Commute (pconjSub Γ p.1 p.2) (pconjSub Γ q.1 q.2) := by
  rcases p with ⟨v, C⟩; rcases q with ⟨w, D⟩
  rcases h with rfl | hadj | ⟨hdisj, hvD, hwC⟩ | ⟨hsub, hvD⟩ | ⟨hsub, hwC⟩
  · by_cases hCD : C = D
    · subst hCD; exact Commute.refl _
    · exact pconjSub_comm_of_disjoint (disjoint_deletedStarComponentSet_of_ne hCD)
        (self_notMem_deletedStarComponentSet Γ v D) (self_notMem_deletedStarComponentSet Γ v C)
  · have hvD : v ∉ deletedStarComponentSet Γ w D := fun hv ↦
      notMem_closedStar_of_mem_deletedStarComponentSet hv
        (mem_closedStar_iff.mpr (Or.inr hadj.symm))
    have hwC : w ∉ deletedStarComponentSet Γ v C := fun hw ↦
      notMem_closedStar_of_mem_deletedStarComponentSet hw (mem_closedStar_iff.mpr (Or.inr hadj))
    have hvw_comm := Γ.commute_raagGen_of_adj hadj
    apply Subtype.ext; apply MulEquiv.toMonoidHom_injective; refine Γ.raag_hom_ext fun u ↦ ?_
    simp only [Subgroup.coe_mul, coe_pconjSub, MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
    by_cases huC : u ∈ deletedStarComponentSet Γ v C <;>
      by_cases huD : u ∈ deletedStarComponentSet Γ w D
    · simp only [partialConj_raagGen_of_mem Γ w D huD, partialConj_raagGen_of_mem Γ v C huC,
        map_mul, map_inv, partialConj_raagGen_of_notMem Γ v C hwC,
        partialConj_raagGen_of_notMem Γ w D hvD]
      calc _ = (Γ.raagGen w * Γ.raagGen v) * Γ.raagGen u * (Γ.raagGen w * Γ.raagGen v)⁻¹ := by group
        _ = (Γ.raagGen v * Γ.raagGen w) * Γ.raagGen u * (Γ.raagGen v * Γ.raagGen w)⁻¹ := by
              rw [hvw_comm.eq]
        _ = _ := by group
    · simp [huC, huD, hvD]
    · simp [huC, huD, hwC]
    · simp [huC, huD]
  · exact pconjSub_comm_of_disjoint hdisj hvD hwC
  · exact pconjSub_comm_of_nested hsub hvD
  · exact (pconjSub_comm_of_nested hsub hwC).symm

/-- The SIL-pair relation `(R2)` holds in `pureSymmetricAutSubgroup Γ`. -/
theorem commute_pconjSub_sil {Γ : SimpleGraph V} {v w : V} (hvw : v ≠ w)
    (hnadj : ¬ Γ.Adj v w) {L_v : (deletedStar Γ v).ConnectedComponent}
    {L_w : (deletedStar Γ w).ConnectedComponent}
    (hL : deletedStarComponentSet Γ v L_v = deletedStarComponentSet Γ w L_w) :
    Commute
      (pconjSub Γ v L_v *
        pconjSub Γ v (deletedStarComponent Γ v
          (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)))
      (pconjSub Γ w L_w) := by
  let hw_not_v : w ∉ closedStar Γ v := fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj
  let C_w := deletedStarComponent Γ v hw_not_v
  have hw_mem_Cw := mem_deletedStarComponentSet_self Γ v hw_not_v
  have hw_not_Lv : w ∉ deletedStarComponentSet Γ v L_v :=
    hL ▸ self_notMem_deletedStarComponentSet Γ w L_w
  have hv_not_Lv := self_notMem_deletedStarComponentSet Γ v L_v
  have hv_not_Lw : v ∉ deletedStarComponentSet Γ w L_w := hL ▸ hv_not_Lv
  have hdisj_LC :=
    disjoint_deletedStarComponentSet_of_ne (fun h : L_v = C_w ↦ hw_not_Lv (h ▸ hw_mem_Cw))
  apply Subtype.ext; apply MulEquiv.toMonoidHom_injective; refine Γ.raag_hom_ext fun u ↦ ?_
  simp only [Subgroup.coe_mul, coe_pconjSub, MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
  change partialConj Γ v L_v (partialConj Γ v C_w (partialConj Γ w L_w (Γ.raagGen u))) =
    partialConj Γ w L_w (partialConj Γ v L_v (partialConj Γ v C_w (Γ.raagGen u)))
  by_cases huL : u ∈ deletedStarComponentSet Γ v L_v
  · simp only [partialConj_raagGen_of_mem Γ w L_w (hL ▸ huL),
      partialConj_raagGen_of_notMem Γ v C_w (Set.disjoint_left.mp hdisj_LC huL),
      partialConj_raagGen_of_mem Γ v L_v huL, map_mul, map_inv,
      partialConj_raagGen_of_mem Γ v C_w hw_mem_Cw, partialConj_raagGen_of_notMem Γ v L_v hv_not_Lv,
      partialConj_raagGen_of_notMem Γ v L_v hw_not_Lv,
      partialConj_raagGen_of_notMem Γ w L_w hv_not_Lw]; group
  · by_cases huCw : u ∈ deletedStarComponentSet Γ v C_w <;>
      simp [huL, hL ▸ huL, huCw, hv_not_Lv, hv_not_Lw]

/-- Canonical homomorphism from Toinet's presented group to `pureSymmetricAutSubgroup Γ`, sending
each generator `PresentedGroup.of ⟨v, C⟩` to `pconjSub Γ v C`. -/
def toinetHom (Γ : SimpleGraph V) :
    PresentedGroup (toinetRelators Γ) →* pureSymmetricAutSubgroup Γ :=
  PresentedGroup.toGroup (f := fun p : PartialConjGen Γ ↦ pconjSub Γ p.1 p.2) fun r hr ↦ by
    rcases hr with ⟨p, q, hpq, rfl⟩ | ⟨v, w, hvw, hnadj, L_v, L_w, hL, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      exact commutator_eq_one_of_commute (commute_pconjSub_of_isToinetCommPair hpq)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      exact commutator_eq_one_of_commute (commute_pconjSub_sil hvw hnadj hL)

/-- Evaluating `toinetHom Γ` on a presentation generator `PresentedGroup.of p`. -/
@[simp] theorem toinetHom_of (Γ : SimpleGraph V) (p : PartialConjGen Γ) :
    toinetHom Γ (PresentedGroup.of p) = pconjSub Γ p.1 p.2 := PresentedGroup.toGroup.of _
end GeneratorsAndRelators

section ComponentNesting
variable {V : Type*}

private lemma deletedStarComponentSet_disjoint_closedStar_of_notMem {Γ : SimpleGraph V} {v w : V}
    (hnadj : ¬ Γ.Adj v w) {C : (deletedStar Γ v).ConnectedComponent}
    (hw : w ∉ deletedStarComponentSet Γ v C) :
    Disjoint (deletedStarComponentSet Γ v C) (closedStar Γ w) :=
  Set.disjoint_left.mpr fun _ hx hx_st ↦
    (mem_closedStar_iff.mp hx_st).elim (fun h ↦ hw (h ▸ hx)) fun hwx ↦
      hnadj (adj_deletedStarComponentSet_of_notMem hx hw hwx.symm)

private lemma exists_deletedStarComponent_subset_of_notMem {Γ : SimpleGraph V} {v w : V}
    (hnadj : ¬ Γ.Adj v w) {C : (deletedStar Γ v).ConnectedComponent}
    (hw : w ∉ deletedStarComponentSet Γ v C) :
    ∃ D : (deletedStar Γ w).ConnectedComponent,
      deletedStarComponentSet Γ v C ⊆ deletedStarComponentSet Γ w D := by
  have hdisj := deletedStarComponentSet_disjoint_closedStar_of_notMem hnadj hw
  obtain ⟨u₀, hu₀⟩ := deletedStarComponentSet_nonempty Γ v C
  refine ⟨deletedStarComponent Γ w (Set.disjoint_left.mp hdisj hu₀), fun u hu ↦
    ⟨Set.disjoint_left.mp hdisj hu, ?_⟩⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (hu.2.trans hu₀.2.symm)
  have lift_reach : ∀ {a b : ((closedStar Γ v)ᶜ : Set V)},
      (deletedStar Γ v).Walk a b → a.val ∈ deletedStarComponentSet Γ v C →
      ∃ (ha : a.val ∉ closedStar Γ w) (hb : b.val ∉ closedStar Γ w),
        (deletedStar Γ w).Reachable ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
    intro a b q; induction q with
    | nil => intro ha; exact ⟨Set.disjoint_left.mp hdisj ha, Set.disjoint_left.mp hdisj ha, .refl _⟩
    | @cons x y _ hxy _ ih =>
      intro hx
      obtain ⟨hy_w, hz_w, hreach⟩ :=
        ih ⟨y.property, (ConnectedComponent.sound hxy.reachable).symm.trans hx.2⟩
      have hx_w := Set.disjoint_left.mp hdisj hx
      exact ⟨hx_w, hz_w,
        Reachable.trans (show (deletedStar Γ w).Adj ⟨x.val, hx_w⟩ ⟨y.val,
          hy_w⟩ from hxy).reachable hreach⟩
  obtain ⟨_, _, hreach⟩ := lift_reach p hu; exact ConnectedComponent.sound hreach

private lemma deletedStarComponentSet_eq_of_subset_notMem {Γ : SimpleGraph V} {v w : V}
    (hnadj : ¬ Γ.Adj v w) {C : (deletedStar Γ v).ConnectedComponent}
    {D : (deletedStar Γ w).ConnectedComponent}
    (hsub : deletedStarComponentSet Γ v C ⊆ deletedStarComponentSet Γ w D)
    (hvD : v ∉ deletedStarComponentSet Γ w D) :
    deletedStarComponentSet Γ v C = deletedStarComponentSet Γ w D := by
  obtain ⟨C', hsub'⟩ := exists_deletedStarComponent_subset_of_notMem (fun h ↦ hnadj h.symm) hvD
  obtain ⟨u₀, hu₀⟩ := deletedStarComponentSet_nonempty Γ v C
  have hCC' : C = C' := hu₀.2.symm.trans (hsub' (hsub hu₀)).2
  exact Set.Subset.antisymm hsub (hCC' ▸ hsub')

/-- **Component Nesting Classification**: for nonadjacent vertices `v, w` and components
`C` of `Γ - st(v)` and `D` of `Γ - st(w)`, either `(⟨v, C⟩, ⟨w, D⟩)` is a Toinet commuting pair
`(R1)`, or `C` and `D` coincide (`S_C = S_D`), or they are disjoint with one containing the other's
base vertex (yielding a shared SIL component), or each contains the other's base vertex. -/
theorem deletedStarComponentSet_cases_of_not_adj {Γ : SimpleGraph V} {v w : V}
    (hnadj : ¬ Γ.Adj v w) (C : (deletedStar Γ v).ConnectedComponent)
    (D : (deletedStar Γ w).ConnectedComponent) :
    IsToinetCommPair Γ ⟨v, C⟩ ⟨w, D⟩ ∨
      deletedStarComponentSet Γ v C = deletedStarComponentSet Γ w D ∨
      (Disjoint (deletedStarComponentSet Γ v C) (deletedStarComponentSet Γ w D) ∧
        w ∈ deletedStarComponentSet Γ v C ∧ v ∉ deletedStarComponentSet Γ w D ∧
        ∃ L_v : (deletedStar Γ v).ConnectedComponent,
          deletedStarComponentSet Γ v L_v = deletedStarComponentSet Γ w D) ∨
      (Disjoint (deletedStarComponentSet Γ v C) (deletedStarComponentSet Γ w D) ∧
        v ∈ deletedStarComponentSet Γ w D ∧ w ∉ deletedStarComponentSet Γ v C ∧
        ∃ L_w : (deletedStar Γ w).ConnectedComponent,
          deletedStarComponentSet Γ w L_w = deletedStarComponentSet Γ v C) ∨
      (w ∈ deletedStarComponentSet Γ v C ∧ v ∈ deletedStarComponentSet Γ w D) := by
  by_cases hwC : w ∈ deletedStarComponentSet Γ v C <;>
    by_cases hvD : v ∈ deletedStarComponentSet Γ w D
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hwC, hvD⟩)))
  · obtain ⟨L_v, hsub⟩ := exists_deletedStarComponent_subset_of_notMem (fun h ↦ hnadj h.symm) hvD
    by_cases hLC : L_v = C
    · subst hLC; exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsub, hwC⟩))))
    · have hdisj := (disjoint_deletedStarComponentSet_of_ne (Ne.symm hLC)).mono_right hsub
      have hwL := Set.disjoint_left.mp (disjoint_deletedStarComponentSet_of_ne (Ne.symm hLC)) hwC
      exact Or.inr (Or.inr (Or.inl ⟨hdisj, hwC, hvD, L_v,
        (deletedStarComponentSet_eq_of_subset_notMem (fun h ↦ hnadj h.symm) hsub hwL).symm⟩))
  · obtain ⟨L_w, hsub⟩ := exists_deletedStarComponent_subset_of_notMem hnadj hwC
    by_cases hLD : L_w = D
    · subst hLD; exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsub, hvD⟩))))
    · have hdisj := (disjoint_deletedStarComponentSet_of_ne hLD).mono_left hsub
      have hvL := Set.disjoint_left.mp (disjoint_deletedStarComponentSet_of_ne (Ne.symm hLD)) hvD
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hdisj, hvD, hwC, L_w,
        (deletedStarComponentSet_eq_of_subset_notMem hnadj hsub hvL).symm⟩)))
  · obtain ⟨D', hsub⟩ := exists_deletedStarComponent_subset_of_notMem hnadj hwC
    by_cases hD'D : D' = D
    · subst hD'D; exact Or.inr (Or.inl (deletedStarComponentSet_eq_of_subset_notMem hnadj hsub hvD))
    · exact Or.inl (Or.inr (Or.inr (Or.inl
        ⟨(disjoint_deletedStarComponentSet_of_ne hD'D).mono_left hsub, hvD, hwC⟩)))
end ComponentNesting

section ShufflePeelingAndHelpers
variable {V : Type*}

private lemma commute_raagGen_zpow_of_mem_link {Γ : SimpleGraph V} {v : V}
    {c : Γ.RightAngledArtinGroup} (hc : c ∈ parabolicSubgroup Γ (Γ.neighborSet v)) (m : ℤ) :
    Commute c (Γ.raagGen v ^ m) := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact (commute_raagGen_zpow_iff hm).mpr
      ((mem_parabolicSubgroup_iff_support_subset.mp hc).trans (Set.subset_insert v _))

private lemma partialConj_zpow_raagGen_of_notMem (Γ : SimpleGraph V) (v : V)
    (C : (deletedStar Γ v).ConnectedComponent) (m : ℤ) {u : V}
    (hu : u ∉ deletedStarComponentSet Γ v C) :
    (partialConj Γ v C ^ m) (Γ.raagGen u) = Γ.raagGen u := by
  induction m using Int.induction_on with
  | zero => simp
  | succ _ ih =>
    rw [zpow_add, zpow_one, MulAut.mul_apply, partialConj_raagGen_of_notMem Γ v C hu, ih]
  | pred _ ih =>
    rw [zpow_sub, zpow_one, MulAut.mul_apply,
      show (partialConj Γ v C)⁻¹ = (partialConj Γ v C).symm from rfl,
      partialConj_symm_raagGen_of_notMem Γ v C hu, ih]

private lemma partialConj_zpow_raagGen_of_mem (Γ : SimpleGraph V) (v : V)
    (C : (deletedStar Γ v).ConnectedComponent) (m : ℤ) {u : V}
    (hu : u ∈ deletedStarComponentSet Γ v C) :
    (partialConj Γ v C ^ m) (Γ.raagGen u) =
      Γ.raagGen v ^ m * Γ.raagGen u * (Γ.raagGen v ^ m)⁻¹ := by
  have hv := self_notMem_deletedStarComponentSet Γ v C
  induction m using Int.induction_on with
  | zero => simp
  | succ _ ih =>
    rw [zpow_add, zpow_one, MulAut.mul_apply, partialConj_raagGen_of_mem Γ v C hu, map_mul,
      map_mul, map_inv, ih, partialConj_zpow_raagGen_of_notMem Γ v C _ hv, zpow_add, zpow_one]
    group
  | pred _ ih =>
    rw [zpow_sub, zpow_one, MulAut.mul_apply,
      show (partialConj Γ v C)⁻¹ = (partialConj Γ v C).symm from rfl,
      partialConj_symm_raagGen_of_mem Γ v C hu, map_mul, map_mul, map_inv, ih,
      partialConj_zpow_raagGen_of_notMem Γ v C _ hv, zpow_sub, zpow_one]; group

private lemma minConj_mul_pconjSub_of_notMem (Γ : SimpleGraph V) (φ : pureSymmetricAutSubgroup Γ)
    (v : V) (C : (deletedStar Γ v).ConnectedComponent) (m : ℤ) {u : V}
    (hu : u ∉ deletedStarComponentSet Γ v C) :
    minConj Γ (φ * pconjSub Γ v C ^ m) u = minConj Γ φ u := by
  refine (eq_minConj_of_noRightDivIn ?_ (noRightDivIn_closedStar_minConj Γ φ u)).symm
  simp only [Subgroup.coe_mul, Subgroup.coe_zpow, coe_pconjSub, MulAut.mul_apply]
  rw [partialConj_zpow_raagGen_of_notMem Γ v C m hu, minConj_spec]

private lemma apply_mul_pconjSub_of_mem (Γ : SimpleGraph V) (φ : pureSymmetricAutSubgroup Γ)
    (v : V) (C : (deletedStar Γ v).ConnectedComponent) (m : ℤ) {u : V}
    (hu : u ∈ deletedStarComponentSet Γ v C) :
    (φ * pconjSub Γ v C ^ m).val (Γ.raagGen u) =
      (minConj Γ φ v * Γ.raagGen v ^ m * (minConj Γ φ v)⁻¹ * minConj Γ φ u) * Γ.raagGen u *
        (minConj Γ φ v * Γ.raagGen v ^ m * (minConj Γ φ v)⁻¹ * minConj Γ φ u)⁻¹ := by
  simp only [Subgroup.coe_mul, Subgroup.coe_zpow, coe_pconjSub, MulAut.mul_apply]
  rw [partialConj_zpow_raagGen_of_mem Γ v C m hu, map_mul, map_mul, map_inv, map_zpow,
    minConj_spec Γ φ v, minConj_spec Γ φ u, conj_zpow]; group

private lemma leftVertexExp_of_reduced_link_vertex_tail {Γ : SimpleGraph V} {v : V}
    {Wl Wt : List (Syllable V)} {k : ℤ} (hk : k ≠ 0)
    (hred : IsReducedSyllableWord Γ (Wl ++ [(v, ⟨k, hk⟩)] ++ Wt))
    (hWl : ∀ s ∈ Wl, s.1 ∈ Γ.neighborSet v) :
    leftVertexExp Γ v (evalSyllableWord Γ (Wl ++ [(v, ⟨k, hk⟩)] ++ Wt)) = k := by
  have hWl_red : IsReducedSyllableWord Γ Wl :=
    hred.of_prefix ⟨[(v, ⟨k, hk⟩)] ++ Wt, by simp [List.append_assoc]⟩
  have hWl_mem : evalSyllableWord Γ Wl ∈ parabolicSubgroup Γ (Γ.neighborSet v) := by
    rw [mem_parabolicSubgroup_iff_support_subset]; intro w hw
    obtain ⟨s, hs, rfl⟩ := (mem_support_evalSyllableWord_of_isReducedSyllableWord hWl_red).mp hw
    exact hWl s hs
  have hvWt_red : IsReducedSyllableWord Γ ((v, ⟨k, hk⟩) :: Wt) :=
    hred.of_suffix ⟨Wl, by simp [List.append_assoc]⟩
  obtain ⟨c', h', hc', hno_lk, heval_t, -⟩ := exists_left_link_factor Γ v (evalSyllableWord Γ Wt)
  obtain ⟨Wc', hWc', heval_c'⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq c'
  obtain ⟨Wh', hWh', heval_h'⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq h'
  have hsh_t := (evalSyllableWord_eq_evalSyllableWord_iff
    (hvWt_red.of_suffix ⟨[(v, ⟨k, hk⟩)], rfl⟩)
    (isReducedSyllableWord_append_of_noLeftDivIn hWc' hWh' (heval_c'.symm ▸ hc')
      (heval_h'.symm ▸ hno_lk))).mp (by rw [evalSyllableWord_append, heval_c', heval_h', heval_t])
  have hsh_vc := SyllableShuffleEquiv.cons_append_of_adj (v, ⟨k, hk⟩) Wh' fun a ha ↦
    mem_parabolicSubgroup_iff_support_subset.mp hc'
      (heval_c' ▸ (mem_support_evalSyllableWord_of_isReducedSyllableWord hWc').mpr ⟨a, ha, rfl⟩)
  have hred_vh' : IsReducedSyllableWord Γ ((v, ⟨k, hk⟩) :: Wh') :=
    (hsh_vc.isReducedSyllableWord_iff.mp
      ((hsh_t.cons _).isReducedSyllableWord_iff.mp hvWt_red)).of_suffix ⟨Wc', rfl⟩
  have hno_st : NoLeftDivIn Γ (closedStar Γ v) h' := noLeftDivIn_iff.mpr fun w hw ↦ by
    rcases mem_closedStar_iff.mp hw with rfl | hadj
    · rw [hasLeftDiv_iff]; rintro ⟨U, hU, hevalU, m, hm, U', rfl⟩
      have hshU := (evalSyllableWord_eq_evalSyllableWord_iff hWh' hU).mp
        (heval_h'.trans hevalU.symm)
      obtain ⟨t, ht0, ht1, _⟩ := (isReducedSyllableWord_iff.mp
        ((hshU.cons _).isReducedSyllableWord_iff.mp hred_vh'))
        ⟨0, by simp⟩ ⟨1, by simp⟩ (Fin.mk_lt_mk.mpr (by decide)) rfl
      change 0 < t.val at ht0; change t.val < 1 at ht1; omega
    · exact noLeftDivIn_iff.mp hno_lk w hadj
  have hcomm := (commute_raagGen_zpow_of_mem_link hc' k).symm
  refine leftVertexExp_eq_of_decomp (Subgroup.mul_mem _ hWl_mem hc') hno_st ?_
  simp only [evalSyllableWord_append, evalSyllableWord_singleton, heval_t]
  calc _ = evalSyllableWord Γ Wl * (Γ.raagGen v ^ k * c') * h' := by group
    _ = evalSyllableWord Γ Wl * (c' * Γ.raagGen v ^ k) * h' := by rw [hcomm.eq]
    _ = _ := by group

private lemma exists_reduced_concat_of_leftVertexExp {Γ : SimpleGraph V} {v : V} {k : ℤ}
    (hk : k ≠ 0) {a b : Γ.RightAngledArtinGroup} (hnoA : NoRightDivIn Γ (closedStar Γ v) a)
    (hlv : leftVertexExp Γ v (a⁻¹ * b) = k) :
    ∃ (c h : Γ.RightAngledArtinGroup) (Wa Wc Wh : List (Syllable V)),
      c ∈ parabolicSubgroup Γ (Γ.neighborSet v) ∧ b = a * c * Γ.raagGen v ^ k * h ∧
      IsReducedSyllableWord Γ Wa ∧ evalSyllableWord Γ Wa = a ∧
      IsReducedSyllableWord Γ Wc ∧ evalSyllableWord Γ Wc = c ∧
      IsReducedSyllableWord Γ Wh ∧ evalSyllableWord Γ Wh = h ∧
      (∀ s ∈ Wc, Γ.Adj v s.1) ∧
      IsReducedSyllableWord Γ (Wa ++ Wc ++ [(v, ⟨k, hk⟩)] ++ Wh) ∧
      evalSyllableWord Γ (Wa ++ Wc ++ [(v, ⟨k, hk⟩)] ++ Wh) = b := by
  obtain ⟨c, hc, h, hnoH, heq, -⟩ := leftVertexExp_spec Γ v (a⁻¹ * b)
  rw [hlv] at heq
  have hb : b = a * c * Γ.raagGen v ^ k * h := by simpa [mul_assoc] using congrArg (a * ·) heq
  obtain ⟨Wa, hWa, hevalA⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq a
  obtain ⟨Wc, hWc, hevalC⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq c
  obtain ⟨Wh, hWh, hevalH⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq h
  refine ⟨c, h, Wa, Wc, Wh, hc, hb, hWa, hevalA, hWc, hevalC, hWh, hevalH, fun s hs ↦
    mem_parabolicSubgroup_iff_support_subset.mp hc
      (hevalC ▸ (mem_support_evalSyllableWord_of_isReducedSyllableWord hWc).mpr ⟨s, hs, rfl⟩),
    isReducedSyllableWord_concat_closedStar hWa hWc hWh (hevalA.symm ▸ hnoA) (hevalC.symm ▸ hc) hk
      (hevalH.symm ▸ hnoH), ?_⟩
  simp only [evalSyllableWord_append, evalSyllableWord_singleton, hevalA, hevalC, hevalH, hb,
    mul_assoc]

private lemma syllableShuffleEquiv_reverse {Γ : SimpleGraph V} {W₁ W₂ : List (Syllable V)}
    (h : SyllableShuffleEquiv Γ W₁ W₂) : SyllableShuffleEquiv Γ W₁.reverse W₂.reverse := by
  rw [syllableShuffleEquiv_def] at h
  exact h.rec
    (fun _ _ ⟨pre, suf, a, b, hadj⟩ ↦ .of_step (by
      simpa only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append] using SyllableShuffleStep.swap suf.reverse pre.reverse b a hadj.symm))
    (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm) fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂

private lemma syllableShuffleEquiv_snoc_iff {Γ : SimpleGraph V} {W U : List (Syllable V)}
    {t : Syllable V} :
    SyllableShuffleEquiv Γ W (U ++ [t]) ↔
      ∃ pre suf : List (Syllable V), W = pre ++ [t] ++ suf ∧
        (∀ s ∈ suf, Γ.Adj t.1 s.1) ∧ SyllableShuffleEquiv Γ (pre ++ suf) U := by
  constructor
  · intro h
    obtain ⟨pre', suf', hWrev, hpre', hsh'⟩ := SyllableShuffleEquiv.cons_iff.mp
      (by simpa [List.reverse_append] using (syllableShuffleEquiv_reverse h).symm :
        SyllableShuffleEquiv Γ (t :: U.reverse) W.reverse)
    exact ⟨suf'.reverse, pre'.reverse,
      by simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse hWrev,
      fun s hs ↦ hpre' s (List.mem_reverse.mp hs),
      by simpa [List.reverse_append] using (syllableShuffleEquiv_reverse hsh').symm⟩
  · rintro ⟨pre, suf, rfl, hsuf, hsh⟩
    have h1 : SyllableShuffleEquiv Γ (t :: U.reverse) (suf.reverse ++ t :: pre.reverse) :=
      SyllableShuffleEquiv.cons_iff.mpr ⟨suf.reverse, pre.reverse, rfl,
        fun s hs ↦ hsuf s (List.mem_reverse.mp hs), by
          simpa [List.reverse_append] using (syllableShuffleEquiv_reverse hsh).symm⟩
    simpa [List.reverse_append, List.append_assoc] using (syllableShuffleEquiv_reverse h1).symm

private lemma peel_right_of_noRightDiv {Γ : SimpleGraph V} {v : V} {k : ℤ} {hk : k ≠ 0}
    {W_a W_b R : List (Syllable V)} (hW_a : IsReducedSyllableWord Γ W_a)
    (hnoA : NoRightDivIn Γ (closedStar Γ v) (evalSyllableWord Γ W_a))
    (havoid : ∀ (R₀ : List (Syllable V)) (t : Syllable V), R₀ ++ [t] <+: R → t.1 = v →
      ∀ (W_c' W_h' : List (Syllable V)), (∀ s ∈ W_c', Γ.Adj v s.1) → (∀ s ∈ W_h', Γ.Adj v s.1) →
      ¬ SyllableShuffleEquiv Γ (W_a ++ W_c' ++ W_h') (W_b ++ R₀)) :
    ∀ {W_c W_h : List (Syllable V)}, (∀ s ∈ W_c, Γ.Adj v s.1) →
      SyllableShuffleEquiv Γ (W_a ++ W_c ++ [(v, ⟨k, hk⟩)] ++ W_h) (W_b ++ R) →
      ∃ W_c' W_h' : List (Syllable V), (∀ s ∈ W_c', Γ.Adj v s.1) ∧
        SyllableShuffleEquiv Γ (W_a ++ W_c' ++ [(v, ⟨k, hk⟩)] ++ W_h') W_b := by
  let sv : Syllable V := (v, ⟨k, hk⟩)
  induction R using List.reverseRecOn with
  | nil => intro W_c W_h hW_c hsh; exact ⟨W_c, W_h, hW_c, by simpa using hsh⟩
  | append_singleton R₀ t ih =>
    intro W_c W_h hW_c hsh
    obtain ⟨pre, suf, heq, hsuf, hsh'⟩ := syllableShuffleEquiv_snoc_iff.mp
      (by simpa [List.append_assoc] using hsh :
        SyllableShuffleEquiv Γ (W_a ++ W_c ++ [sv] ++ W_h) ((W_b ++ R₀) ++ [t]))
    have hsplit : W_a ++ (W_c ++ sv :: W_h) = pre ++ t :: suf := by
      simpa [List.append_assoc] using heq
    have ih' : ∀ {W_c W_h : List (Syllable V)}, (∀ s ∈ W_c, Γ.Adj v s.1) →
        SyllableShuffleEquiv Γ (W_a ++ W_c ++ [sv] ++ W_h) (W_b ++ R₀) →
        ∃ W_c' W_h' : List (Syllable V), (∀ s ∈ W_c', Γ.Adj v s.1) ∧
          SyllableShuffleEquiv Γ (W_a ++ W_c' ++ [sv] ++ W_h') W_b :=
      fun hWc hsh₀ ↦ ih (fun R₁ s hpref hs Wc' Wh' hWc' hWh' ↦
        havoid R₁ s (hpref.trans ⟨[t], rfl⟩) hs Wc' Wh' hWc' hWh') hWc hsh₀
    rcases List.append_eq_append_iff.mp hsplit with ⟨E, rfl, hE⟩ | ⟨E, hWa_eq, hE⟩
    · rcases List.append_eq_append_iff.mp hE with ⟨_ | ⟨a, E₂'⟩, rfl, hE₂⟩ | ⟨_ | ⟨a, E₂'⟩, rfl,
      hE₂⟩
      · simp only [List.nil_append, List.cons.injEq] at hE₂; rcases hE₂ with ⟨rfl, rfl⟩
        exact (havoid R₀ sv ⟨[], by simp⟩ rfl W_c W_h hW_c hsuf
          (by simpa [List.append_assoc] using hsh')).elim
      · simp only [List.cons_append, List.cons.injEq] at hE₂; rcases hE₂ with ⟨rfl, _⟩
        exact ih' (W_c := W_c) (W_h := E₂' ++ suf) hW_c (by simpa [List.append_assoc] using hsh')
      · simp only [List.nil_append, List.cons.injEq] at hE₂; rcases hE₂ with ⟨rfl, rfl⟩
        exact (havoid R₀ sv ⟨[], by simp⟩ rfl E suf (by simpa using hW_c) hsuf
          (by simpa [List.append_assoc] using hsh')).elim
      · simp only [List.cons_append, List.cons.injEq] at hE₂; rcases hE₂ with ⟨rfl, rfl⟩
        exact ih' (W_c := E ++ E₂') (W_h := W_h)
          (fun s hs ↦ hW_c s (by simp only [List.mem_append, List.mem_cons] at hs ⊢; tauto))
          (by simpa [List.append_assoc] using hsh')
    · rcases E with _ | ⟨a, E'⟩
      · simp only [List.append_nil, List.nil_append] at hWa_eq hE; subst hWa_eq
        rcases W_c with _ | ⟨a, W_c'⟩
        · simp only [List.nil_append, List.cons.injEq] at hE; rcases hE with ⟨rfl, rfl⟩
          exact (havoid R₀ sv ⟨[], by simp⟩ rfl [] suf (by simp) hsuf
            (by simpa [List.append_assoc] using hsh')).elim
        · simp only [List.cons_append, List.cons.injEq] at hE; rcases hE with ⟨rfl, rfl⟩
          exact ih' (W_c := W_c') (W_h := W_h) (fun s hs ↦ hW_c s (List.mem_cons_of_mem _ hs))
            (by simpa [List.append_assoc] using hsh')
      · simp only [List.cons_append, List.cons.injEq] at hE; rcases hE with ⟨rfl, rfl⟩
        have hsh_a : SyllableShuffleEquiv Γ W_a ((pre ++ E') ++ [t]) :=
          syllableShuffleEquiv_snoc_iff.mpr ⟨pre, E', by simpa [List.append_assoc] using hWa_eq,
            fun s hs ↦ hsuf s (by simp [hs]), .refl _⟩
        have hmem_st := mem_closedStar_iff.mpr (Or.inr (hsuf sv (by simp)).symm)
        exact (noRightDivIn_iff.mp hnoA t.1 hmem_st
          (hasRightDiv_iff.mpr ⟨(pre ++ E') ++ [t], hsh_a.isReducedSyllableWord_iff.mp hW_a,
            hsh_a.evalSyllableWord_eq.symm, pre ++ E', t.2.val, t.2.property, rfl⟩)).elim

private lemma leftVertexExp_mul_right_of_noRightDivIn_disjoint {Γ : SimpleGraph V}
    {v : V} {S : Set V} (hvS : v ∉ S) {a b d : Γ.RightAngledArtinGroup}
    (hnoA : NoRightDivIn Γ (closedStar Γ v) a) (hnoB : NoRightDivIn Γ S b)
    (hd : d ∈ parabolicSubgroup Γ S) :
    leftVertexExp Γ v (a⁻¹ * b) = leftVertexExp Γ v (a⁻¹ * (b * d)) := by
  obtain ⟨Wb, hWb, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq b
  obtain ⟨Wd, hWd, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq d
  have hbd_red := isReducedSyllableWord_append_of_noRightDivIn hWb hWd hnoB hd
  have hfwd : ∀ k : ℤ, k ≠ 0 → leftVertexExp Γ v (a⁻¹ * evalSyllableWord Γ Wb) = k →
      leftVertexExp Γ v (a⁻¹ * (evalSyllableWord Γ Wb * evalSyllableWord Γ Wd)) = k :=
    fun k hk hlk ↦ by
    obtain ⟨c, h, Wa, Wc, Wh, -, hb, -, hevalA, -, hevalC, -, hevalH, hWc_adj, hred, heval⟩ :=
      exists_reduced_concat_of_leftVertexExp hk hnoA hlk
    have hsh_b := (evalSyllableWord_eq_evalSyllableWord_iff hred hWb).mp heval
    have hred_suf : IsReducedSyllableWord Γ (Wc ++ [(v, ⟨k, hk⟩)] ++ (Wh ++ Wd)) :=
      (by simpa [List.append_assoc] using
        (hsh_b.append_right Wd).isReducedSyllableWord_iff.mpr hbd_red :
          IsReducedSyllableWord Γ (Wa ++ (Wc ++ [(v, ⟨k, hk⟩)] ++ (Wh ++ Wd)))).of_suffix ⟨Wa, rfl⟩
    have hres := leftVertexExp_of_reduced_link_vertex_tail hk hred_suf hWc_adj
    rwa [show evalSyllableWord Γ (Wc ++ [(v, ⟨k, hk⟩)] ++ (Wh ++ Wd)) =
        a⁻¹ * (evalSyllableWord Γ Wb * evalSyllableWord Γ Wd) by
      simp only [evalSyllableWord_append, evalSyllableWord_singleton, hevalC, hevalH]; rw [hb]
      group] at hres
  have hbwd : ∀ k' : ℤ, k' ≠ 0 →
      leftVertexExp Γ v (a⁻¹ * (evalSyllableWord Γ Wb * evalSyllableWord Γ Wd)) = k' →
      leftVertexExp Γ v (a⁻¹ * evalSyllableWord Γ Wb) = k' := fun k' hk' hlk' ↦ by
    obtain ⟨c', h', Wa, Wc', Wh', -, -, hWa, hevalA, -, -, -, -, hWc'_adj, hred, heval⟩ :=
      exists_reduced_concat_of_leftVertexExp hk' hnoA hlk'
    have hsh := (evalSyllableWord_eq_evalSyllableWord_iff hred hbd_red).mp
      (heval.trans (evalSyllableWord_append Γ Wb Wd).symm)
    obtain ⟨Wc'', Wh'', hWc'', hsh_b⟩ := peel_right_of_noRightDiv (v := v) (hk := hk') hWa
      (hevalA.symm ▸ hnoA)
      (fun _ t hpref htv _ _ _ _ _ ↦ hvS (htv ▸ mem_parabolicSubgroup_iff_support_subset.mp hd
        ((mem_support_evalSyllableWord_of_isReducedSyllableWord hWd).mpr
          ⟨t, hpref.subset (by simp), rfl⟩))) hWc'_adj hsh
    have hred_suf : IsReducedSyllableWord Γ (Wc'' ++ [(v, ⟨k', hk'⟩)] ++ Wh'') :=
      (by simpa [List.append_assoc] using hsh_b.isReducedSyllableWord_iff.mpr hWb :
        IsReducedSyllableWord Γ (Wa ++ (Wc'' ++ [(v, ⟨k', hk'⟩)] ++ Wh''))).of_suffix ⟨Wa, rfl⟩
    have hres := leftVertexExp_of_reduced_link_vertex_tail hk' hred_suf hWc''
    rwa [show evalSyllableWord Γ (Wc'' ++ [(v, ⟨k', hk'⟩)] ++ Wh'') =
        a⁻¹ * evalSyllableWord Γ Wb by
      have h1 := hsh_b.evalSyllableWord_eq
      simp only [evalSyllableWord_append, evalSyllableWord_singleton, hevalA] at h1 ⊢
      rw [← h1]; group] at hres
  by_cases hk : leftVertexExp Γ v (a⁻¹ * evalSyllableWord Γ Wb) = 0
  · rw [hk]; symm; by_contra hk'; exact hk' ((hbwd _ hk' rfl).symm.trans hk)
  · exact (hfwd _ hk rfl).symm

private lemma toFinsuppInt_apply_eq_zero_of_notMem_support {Γ : SimpleGraph V} {u : V}
    {g : Γ.RightAngledArtinGroup} (hu : u ∉ support g) : (Γ.toFinsuppInt g).toAdd u = 0 := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq g
  have hno : ∀ s ∈ W, s.1 ≠ u := fun s hs hsu ↦
    hu ((mem_support_evalSyllableWord_of_isReducedSyllableWord hW).mpr ⟨s, hs, hsu⟩)
  clear hu hW; induction W with
  | nil => simp
  | cons s W ih =>
    rw [evalSyllableWord_cons, map_mul, map_zpow, toFinsuppInt_raagGen, toAdd_mul, toAdd_zpow,
      toAdd_ofAdd, add_apply, smul_apply,
      Finsupp.single_eq_of_ne (hno s List.mem_cons_self).symm, smul_zero, zero_add]
    exact ih fun t ht ↦ hno t (List.mem_cons_of_mem _ ht)

private lemma conj_phi_raagGen_zpow_mem_link {Γ : SimpleGraph V} (φ : pureSymmetricAutSubgroup Γ)
    {u v : V} (hadj : Γ.Adj u v) (n : ℤ) :
    (minConj Γ φ u)⁻¹ * φ.val (Γ.raagGen v ^ n) * minConj Γ φ u ∈
      parabolicSubgroup Γ (Γ.neighborSet u) := by
  let z := (minConj Γ φ u)⁻¹ * φ.val (Γ.raagGen v ^ n) * minConj Γ φ u
  have hz_comm : Commute z (Γ.raagGen u) := by
    have h1 := (((Γ.commute_raagGen_of_adj hadj.symm).zpow_left n).map φ.val)
    rw [minConj_spec Γ φ u] at h1; have h2 := h1.conj (minConj Γ φ u)⁻¹
    rwa [show (minConj Γ φ u)⁻¹ * φ.val (Γ.raagGen v ^ n) * (minConj Γ φ u)⁻¹⁻¹ = z by simp [z],
      show (minConj Γ φ u)⁻¹ * (minConj Γ φ u * Γ.raagGen u * (minConj Γ φ u)⁻¹) *
        (minConj Γ φ u)⁻¹⁻¹ = Γ.raagGen u by group] at h2
  obtain ⟨y, hy⟩ := mem_parabolicSubgroup_def.mp
    (mem_parabolicSubgroup_iff_support_subset.mpr (commute_raagGen_right_iff.mp hz_comm))
  set p := closedStarEquivProd Γ u y
  have hz_decomp : z = Γ.raagGen u ^ p.1.toAdd * induceHom Γ (Γ.neighborSet u) p.2 := by
    rw [← hy, ← (closedStarEquivProd Γ u).symm_apply_apply y, show (closedStarEquivProd Γ u) y =
      (p.1, p.2) from rfl, closedStarEquivProd_symm_apply, map_mul, map_zpow, induceHom_raagGen,
      induceHom_induceHomOfSubset]
  have hphi_v : Γ.toFinsuppInt (φ.val (Γ.raagGen v)) =
      Multiplicative.ofAdd (Finsupp.single v 1) := by
    obtain ⟨g, hg⟩ := φ.property v
    rw [hg, map_mul, map_mul, map_inv, toFinsuppInt_raagGen, mul_right_comm, mul_inv_cancel,
      one_mul]
  have hz_ab : (Γ.toFinsuppInt z).toAdd u = 0 := by
    have h1 : (Γ.toFinsuppInt z).toAdd = n • Finsupp.single v (1 : ℤ) := by
      simp only [z, map_mul, map_inv, map_zpow, hphi_v, toAdd_mul, toAdd_inv, toAdd_zpow,
        toAdd_ofAdd]; abel
    rw [h1, smul_apply, Finsupp.single_eq_of_ne hadj.ne, smul_zero]
  have hc_ab : (Γ.toFinsuppInt (induceHom Γ (Γ.neighborSet u) p.2)).toAdd u = 0 :=
    toFinsuppInt_apply_eq_zero_of_notMem_support fun hu_mem ↦
      Γ.loopless.irrefl u (mem_parabolicSubgroup_iff_support_subset.mp
        (mem_parabolicSubgroup_def.mpr ⟨p.2, rfl⟩) hu_mem)
  have hm0 : p.1.toAdd = 0 := by
    have h1 := congrArg (fun x ↦ (Γ.toFinsuppInt x).toAdd u) hz_decomp
    rw [hz_ab, map_mul, map_zpow, toFinsuppInt_raagGen, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
      add_apply, hc_ab, add_zero, smul_apply, Finsupp.single_eq_same,
      zsmul_eq_mul, mul_one] at h1
    exact h1.symm
  change z ∈ parabolicSubgroup Γ (Γ.neighborSet u)
  rw [hz_decomp, hm0, zpow_zero, one_mul]; exact mem_parabolicSubgroup_def.mpr ⟨p.2, rfl⟩
end ShufflePeelingAndHelpers

section DiamondAndNormBounds
variable {V : Type*}

private lemma wordLength_minConj_lt_of_compLeftExp_ne_zero {Γ : SimpleGraph V}
    (φ : pureSymmetricAutSubgroup Γ) {v w : V} {C : (deletedStar Γ v).ConnectedComponent}
    (hw : w ∈ deletedStarComponentSet Γ v C) (hk : compLeftExp Γ φ v C ≠ 0) :
    wordLength (minConj Γ φ v) < wordLength (minConj Γ φ w) := by
  obtain ⟨c, hc, h, hnoH, heq, -⟩ := leftVertexExp_spec Γ v ((minConj Γ φ v)⁻¹ * minConj Γ φ w)
  rw [← compLeftExp_eq_leftVertexExp Γ φ v hw] at heq
  have hgw : minConj Γ φ w = minConj Γ φ v * c * Γ.raagGen v ^ compLeftExp Γ φ v C * h := by
    simpa [mul_assoc] using congrArg (minConj Γ φ v * ·) heq
  rw [hgw, wordLength_concat_closedStar (noRightDivIn_closedStar_minConj Γ φ v) hc hk hnoH]
  have := Int.natAbs_pos.mpr hk; omega

private lemma pairProj_eq_nil_of_adj {Γ : SimpleGraph V} {v w : V} (hnadj : ¬ Γ.Adj v w)
    {W : List (Syllable V)} (hW : ∀ s ∈ W, Γ.Adj v s.1) : pairProj v w W = [] := by
  rw [pairProj_def, List.filter_eq_nil_iff]; intro s hs; simp only [decide_eq_true_eq]
  rintro (rfl | rfl)
  · exact Γ.loopless.irrefl _ (hW s hs)
  · exact hnadj (hW s hs)

private lemma case5_ordering_side {Γ : SimpleGraph V} (φ : pureSymmetricAutSubgroup Γ)
    {v w : V} (hnadj : ¬ Γ.Adj v w) {W_gv W_gw W_c1 W_h1 R : List (Syllable V)}
    {k : ℤ} (hk : k ≠ 0) (hW_gv : IsReducedSyllableWord Γ W_gv)
    (hW_gw : IsReducedSyllableWord Γ W_gw) (heval_gv : evalSyllableWord Γ W_gv = minConj Γ φ v)
    (heval_gw : evalSyllableWord Γ W_gw = minConj Γ φ w) (hW_c1 : ∀ s ∈ W_c1, Γ.Adj v s.1)
    (hsh : SyllableShuffleEquiv Γ (W_gv ++ W_c1 ++ [(v, ⟨k, hk⟩)] ++ W_h1) (W_gw ++ R))
    (hlen : (pairProj v w W_gv).length < (pairProj v w W_gw).length) :
    leftVertexExp Γ v ((minConj Γ φ v)⁻¹ * minConj Γ φ w) = k := by
  obtain ⟨W_c1', W_h1', hW_c1', hsh_gw⟩ := peel_right_of_noRightDiv (hk := hk) hW_gv
    (heval_gv.symm ▸ noRightDivIn_closedStar_minConj Γ φ v)
    (fun _ _ _ _ Wc' Wh' hWc' hWh' hsh₀ ↦ by
      have hpp := hsh₀.pairProj_eq hnadj
      rw [pairProj_append, pairProj_append, pairProj_eq_nil_of_adj hnadj hWc',
        pairProj_eq_nil_of_adj hnadj hWh', List.append_nil, List.append_nil, pairProj_append] at hpp
      have hl := congrArg List.length hpp; simp only [List.length_append] at hl; omega)
    hW_c1 hsh
  have hred_suf : IsReducedSyllableWord Γ (W_c1' ++ [(v, ⟨k, hk⟩)] ++ W_h1') :=
    (by simpa [List.append_assoc] using hsh_gw.isReducedSyllableWord_iff.mpr hW_gw :
      IsReducedSyllableWord Γ (W_gv ++ (W_c1' ++ [(v, ⟨k, hk⟩)] ++ W_h1'))).of_suffix ⟨W_gv, rfl⟩
  have hres := leftVertexExp_of_reduced_link_vertex_tail hk hred_suf hW_c1'
  rwa [show evalSyllableWord Γ (W_c1' ++ [(v, ⟨k, hk⟩)] ++ W_h1') =
      (minConj Γ φ v)⁻¹ * minConj Γ φ w by
    have h1 := hsh_gw.evalSyllableWord_eq
    simp only [evalSyllableWord_append, evalSyllableWord_singleton, heval_gv, heval_gw] at h1 ⊢
    rw [← h1]; group] at hres

private lemma case5_ordering {Γ : SimpleGraph V} (φ : pureSymmetricAutSubgroup Γ)
    {v w : V} (hvw : v ≠ w) (hnadj : ¬ Γ.Adj v w)
    {L_v : (deletedStar Γ v).ConnectedComponent} {L_w : (deletedStar Γ w).ConnectedComponent}
    (hL : deletedStarComponentSet Γ v L_v = deletedStarComponentSet Γ w L_w)
    (hk : compLeftExp Γ φ v L_v ≠ 0) (hm : compLeftExp Γ φ w L_w ≠ 0) :
    compLeftExp Γ φ v (deletedStarComponent Γ v
      (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)) = compLeftExp Γ φ v L_v ∨
    compLeftExp Γ φ w (deletedStarComponent Γ w
      (fun h ↦ (mem_closedStar_iff.mp h).elim hvw (fun h' ↦ hnadj h'.symm))) =
        compLeftExp Γ φ w L_w := by
  let hw_not_v : w ∉ closedStar Γ v := fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj
  let hv_not_w : v ∉ closedStar Γ w :=
    fun h ↦ (mem_closedStar_iff.mp h).elim hvw (fun h' ↦ hnadj h'.symm)
  obtain ⟨u, huLv⟩ := deletedStarComponentSet_nonempty Γ v L_v
  set k := compLeftExp Γ φ v L_v; set m := compLeftExp Γ φ w L_w
  obtain ⟨-, -, W_gv, W_c1, W_h1, -, -, hW_gv, heval_gv, -, -, -, -, hc1_adj, hred₁, heval₁⟩ :=
    exists_reduced_concat_of_leftVertexExp hk (noRightDivIn_closedStar_minConj Γ φ v)
      (compLeftExp_eq_leftVertexExp Γ φ v huLv).symm
  obtain ⟨-, -, W_gw, W_c2, W_h2, -, -, hW_gw, heval_gw, -, -, -, -, hc2_adj, hred₂, heval₂⟩ :=
    exists_reduced_concat_of_leftVertexExp hm (noRightDivIn_closedStar_minConj Γ φ w)
      (compLeftExp_eq_leftVertexExp Γ φ w (hL ▸ huLv)).symm
  have hsh := (evalSyllableWord_eq_evalSyllableWord_iff hred₁ hred₂).mp (heval₁.trans heval₂.symm)
  have hpp := hsh.pairProj_eq hnadj
  have hpp_c1 : pairProj v w W_c1 = [] := pairProj_eq_nil_of_adj hnadj hc1_adj
  have hpp_c2 : pairProj v w W_c2 = [] := by
    rw [pairProj_def, List.filter_eq_nil_iff]; intro s hs; simp only [decide_eq_true_eq]
    rintro (rfl | rfl)
    · exact hnadj (hc2_adj s hs).symm
    · exact Γ.loopless.irrefl _ (hc2_adj s hs)
  have hpp_v : pairProj v w [(v, ⟨k, hk⟩)] = [(v, ⟨k, hk⟩)] := by
    rw [pairProj_cons_of_mem v w (s := (v, ⟨k, hk⟩)) (Or.inl rfl), pairProj_nil]
  have hpp_w : pairProj v w [(w, ⟨m, hm⟩)] = [(w, ⟨m, hm⟩)] := by
    rw [pairProj_cons_of_mem v w (s := (w, ⟨m, hm⟩)) (Or.inr rfl), pairProj_nil]
  have hne_len : (pairProj v w W_gv).length ≠ (pairProj v w W_gw).length := by
    intro heq_len
    simp only [pairProj_append, hpp_c1, hpp_c2, hpp_v, hpp_w, List.append_nil] at hpp
    have hget := congrArg (fun L : List (Syllable V) ↦ L[(pairProj v w W_gv).length]?) hpp
    rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self, List.singleton_append,
      List.getElem?_cons_zero, heq_len, List.append_assoc, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at hget
    exact hvw (congrArg Prod.fst (Option.some.inj hget))
  rcases lt_or_gt_of_ne hne_len with hlt | hgt
  · left; rw [compLeftExp_eq_leftVertexExp Γ φ v (mem_deletedStarComponentSet_self Γ v hw_not_v)]
    exact case5_ordering_side φ hnadj hk hW_gv hW_gw heval_gv heval_gw hc1_adj
      (by simpa [List.append_assoc] using hsh) hlt
  · right; rw [compLeftExp_eq_leftVertexExp Γ φ w (mem_deletedStarComponentSet_self Γ w hv_not_w)]
    have hcomm_pp (W : List (Syllable V)) : pairProj w v W = pairProj v w W := by
      simp only [pairProj_def]; congr 1; ext s; simp [or_comm]
    exact case5_ordering_side φ (fun h ↦ hnadj h.symm) hm hW_gw hW_gv heval_gw heval_gv hc2_adj
      (by simpa [List.append_assoc] using hsh.symm) (by rwa [hcomm_pp, hcomm_pp])

private lemma exists_sil_seven_piece_decomp {Γ : SimpleGraph V} (φ : pureSymmetricAutSubgroup Γ)
    {v w u : V} {k m : ℤ} (hk : k ≠ 0) (hm : m ≠ 0)
    (hkv : leftVertexExp Γ v ((minConj Γ φ v)⁻¹ * minConj Γ φ w) = k)
    (hmw : leftVertexExp Γ w ((minConj Γ φ w)⁻¹ * minConj Γ φ u) = m) :
    ∃ c₁ h₁ c₂ h₂ : Γ.RightAngledArtinGroup,
      c₁ ∈ parabolicSubgroup Γ (Γ.neighborSet v) ∧ c₂ ∈ parabolicSubgroup Γ (Γ.neighborSet w) ∧
      minConj Γ φ w = minConj Γ φ v * c₁ * Γ.raagGen v ^ k * h₁ ∧
      minConj Γ φ u = minConj Γ φ w * c₂ * Γ.raagGen w ^ m * h₂ ∧
      leftVertexExp Γ v ((minConj Γ φ v)⁻¹ * minConj Γ φ u) = k ∧
      wordLength (minConj Γ φ u) =
        wordLength (minConj Γ φ v) + wordLength c₁ + k.natAbs + wordLength h₁ +
          wordLength c₂ + m.natAbs + wordLength h₂ := by
  obtain ⟨c₁, h₁, W_gv, W_c1, W_h1, hc₁, hgw_eq, hW_gv, heval_gv, hW_c1, heval_c1, hW_h1, heval_h1,
    hc1_adj, hred_gw, heval_gw_full⟩ :=
    exists_reduced_concat_of_leftVertexExp hk (noRightDivIn_closedStar_minConj Γ φ v) hkv
  obtain ⟨c₂, h₂, W_gw, W_c2, W_h2, hc₂, hgu_eq, hW_gw, heval_gw, hW_c2, heval_c2, hW_h2, heval_h2,
    -, hred_gu, -⟩ :=
    exists_reduced_concat_of_leftVertexExp hm (noRightDivIn_closedStar_minConj Γ φ w) hmw
  have hsh_gw := (evalSyllableWord_eq_evalSyllableWord_iff hred_gw hW_gw).mp
    (heval_gw_full.trans heval_gw.symm)
  have hred_full : IsReducedSyllableWord Γ
      (W_gv ++ (W_c1 ++ [(v, ⟨k, hk⟩)] ++ (W_h1 ++ W_c2 ++ [(w, ⟨m, hm⟩)] ++ W_h2))) := by
    have h1 := (hsh_gw.append_right (W_c2 ++ [(w, ⟨m, hm⟩)] ++ W_h2)).isReducedSyllableWord_iff.mpr
      (by simpa [List.append_assoc] using hred_gu)
    simpa [List.append_assoc] using h1
  have hlexp : leftVertexExp Γ v ((minConj Γ φ v)⁻¹ * minConj Γ φ u) = k := by
    have hres := leftVertexExp_of_reduced_link_vertex_tail hk (hred_full.of_suffix ⟨W_gv,
      rfl⟩) hc1_adj
    rwa [show evalSyllableWord Γ
        (W_c1 ++ [(v, ⟨k, hk⟩)] ++ (W_h1 ++ W_c2 ++ [(w, ⟨m, hm⟩)] ++ W_h2)) =
        (minConj Γ φ v)⁻¹ * minConj Γ φ u by
      simp only [evalSyllableWord_append, evalSyllableWord_singleton, heval_c1, heval_h1, heval_c2,
        heval_h2]; rw [hgu_eq, hgw_eq]; group] at hres
  have hwl : wordLength (minConj Γ φ u) =
      wordLength (minConj Γ φ v) + wordLength c₁ + k.natAbs + wordLength h₁ +
        wordLength c₂ + m.natAbs + wordLength h₂ := by
    have heval_full : evalSyllableWord Γ
        (W_gv ++ (W_c1 ++ [(v, ⟨k, hk⟩)] ++ (W_h1 ++ W_c2 ++ [(w, ⟨m, hm⟩)] ++ W_h2))) =
        minConj Γ φ u := by
      simp only [evalSyllableWord_append, evalSyllableWord_singleton, heval_gv, heval_c1, heval_h1,
        heval_c2, heval_h2, hgu_eq, hgw_eq, mul_assoc]
    rw [← heval_full, wordLength_evalSyllableWord_of_isReducedSyllableWord hred_full,
      ← heval_gv, ← heval_c1, ← heval_h1, ← heval_c2, ← heval_h2,
      wordLength_evalSyllableWord_of_isReducedSyllableWord hW_gv,
      wordLength_evalSyllableWord_of_isReducedSyllableWord hW_c1,
      wordLength_evalSyllableWord_of_isReducedSyllableWord hW_h1,
      wordLength_evalSyllableWord_of_isReducedSyllableWord hW_c2,
      wordLength_evalSyllableWord_of_isReducedSyllableWord hW_h2]
    simp only [syllableWordLength_append, syllableWordLength_singleton]; omega
  exact ⟨c₁, h₁, c₂, h₂, hc₁, hc₂, hgw_eq, hgu_eq, hlexp, hwl⟩

private lemma compLeftExp_shared_of_sil_exps {Γ : SimpleGraph V} (φ : pureSymmetricAutSubgroup Γ)
    {v w : V} (hvw : v ≠ w) (hnadj : ¬ Γ.Adj v w)
    {L_v : (deletedStar Γ v).ConnectedComponent} {L_w : (deletedStar Γ w).ConnectedComponent}
    (hL : deletedStarComponentSet Γ v L_v = deletedStarComponentSet Γ w L_w)
    (hk : compLeftExp Γ φ v (deletedStarComponent Γ v
      (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)) ≠ 0)
    (hm : compLeftExp Γ φ w L_w ≠ 0) :
    compLeftExp Γ φ v L_v = compLeftExp Γ φ v (deletedStarComponent Γ v
      (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)) := by
  let hw_not_v : w ∉ closedStar Γ v := fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj
  obtain ⟨u, huLv⟩ := deletedStarComponentSet_nonempty Γ v L_v
  obtain ⟨-, -, -, -, -, -, -, -, hlexp, -⟩ := exists_sil_seven_piece_decomp φ hk hm
    (compLeftExp_eq_leftVertexExp Γ φ v (mem_deletedStarComponentSet_self Γ v hw_not_v)).symm
    (compLeftExp_eq_leftVertexExp Γ φ w (hL ▸ huLv)).symm
  rwa [compLeftExp_eq_leftVertexExp Γ φ v huLv]

private lemma psaWordNorm_sil_common_lt [Finite V] {Γ : SimpleGraph V}
    (φ : pureSymmetricAutSubgroup Γ) {v w : V} (hvw : v ≠ w) (hnadj : ¬ Γ.Adj v w)
    {L_v : (deletedStar Γ v).ConnectedComponent} {L_w : (deletedStar Γ w).ConnectedComponent}
    (hL : deletedStarComponentSet Γ v L_v = deletedStarComponentSet Γ w L_w)
    (hk : compLeftExp Γ φ v (deletedStarComponent Γ v
      (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)) ≠ 0)
    (hm : compLeftExp Γ φ w L_w ≠ 0) :
    let C_w := deletedStarComponent Γ v (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)
    let s_v : ℤ := if 0 < compLeftExp Γ φ v C_w then 1 else -1
    let s_w : ℤ := if 0 < compLeftExp Γ φ w L_w then 1 else -1
    psaWordNorm Γ (φ * pconjSub Γ v L_v ^ (-s_v) * pconjSub Γ v C_w ^ (-s_v) *
      pconjSub Γ w L_w ^ (-s_w)) < psaWordNorm Γ φ := by
  dsimp only; let _ := Fintype.ofFinite V
  let hw_not_v : w ∉ closedStar Γ v := fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj
  let C_w := deletedStarComponent Γ v hw_not_v
  set k := compLeftExp Γ φ v C_w; set m := compLeftExp Γ φ w L_w
  let s_v : ℤ := if 0 < k then 1 else -1; let s_w : ℤ := if 0 < m then 1 else -1
  let ψ := φ * pconjSub Γ v L_v ^ (-s_v) * pconjSub Γ v C_w ^ (-s_v) * pconjSub Γ w L_w ^ (-s_w)
  have hw_mem_Cw := mem_deletedStarComponentSet_self Γ v hw_not_v
  have hw_not_Lv : w ∉ deletedStarComponentSet Γ v L_v :=
    hL ▸ self_notMem_deletedStarComponentSet Γ w L_w
  have hv_not_Lv := self_notMem_deletedStarComponentSet Γ v L_v
  have hdisj_LC :=
    disjoint_deletedStarComponentSet_of_ne (fun h : L_v = C_w ↦ hw_not_Lv (h ▸ hw_mem_Cw))
  have hlt_Cw : ∀ u ∈ deletedStarComponentSet Γ v C_w,
      wordLength (minConj Γ ψ u) < wordLength (minConj Γ φ u) := fun u huCw ↦ by
    have huLv := Set.disjoint_right.mp hdisj_LC huCw
    have hconj : ψ.val (Γ.raagGen u) =
        (minConj Γ φ v * Γ.raagGen v ^ (-s_v) * (minConj Γ φ v)⁻¹ * minConj Γ φ u) * Γ.raagGen u *
          (minConj Γ φ v * Γ.raagGen v ^ (-s_v) * (minConj Γ φ v)⁻¹ * minConj Γ φ u)⁻¹ := by
      simp only [ψ, Subgroup.coe_mul, Subgroup.coe_zpow, coe_pconjSub, MulAut.mul_apply,
        partialConj_zpow_raagGen_of_notMem Γ w L_w _ (hL ▸ huLv),
        partialConj_zpow_raagGen_of_mem Γ v C_w _ huCw, map_mul, map_inv, map_zpow,
        partialConj_zpow_raagGen_of_notMem Γ v L_v _ hv_not_Lv,
        partialConj_zpow_raagGen_of_notMem Γ v L_v _ huLv,
        minConj_spec Γ φ v, minConj_spec Γ φ u, conj_zpow]; group
    obtain ⟨c, hc, h, hnoH, heq, -⟩ := leftVertexExp_spec Γ v ((minConj Γ φ v)⁻¹ * minConj Γ φ u)
    rw [← compLeftExp_eq_leftVertexExp Γ φ v huCw] at heq
    have hgu : minConj Γ φ u = minConj Γ φ v * c * Γ.raagGen v ^ k * h := by
      simpa [mul_assoc] using congrArg (minConj Γ φ v * ·) heq
    have hdrop := wordLength_conj_zpow_mul_lt (noRightDivIn_closedStar_minConj Γ φ v) hc hk hnoH
      s_v (fun hpos ↦ by simp [s_v, hpos]) (fun hneg ↦ by simp [s_v, not_lt.mpr hneg.le])
    rw [← hgu] at hdrop; exact lt_of_le_of_lt (wordLength_minConj_le hconj) hdrop
  have hlt_Lv : ∀ u ∈ deletedStarComponentSet Γ v L_v,
      wordLength (minConj Γ ψ u) < wordLength (minConj Γ φ u) := fun u huLv ↦ by
    have huLw : u ∈ deletedStarComponentSet Γ w L_w := hL ▸ huLv
    obtain ⟨c₁, h₁, c₂, h₂, hc₁, hc₂, hgw_eq, hgu_eq, -, hwl_gu⟩ :=
      exists_sil_seven_piece_decomp φ hk hm (compLeftExp_eq_leftVertexExp Γ φ v hw_mem_Cw).symm
        (compLeftExp_eq_leftVertexExp Γ φ w huLw).symm
    let g_cand := minConj Γ φ v * c₁ * Γ.raagGen v ^ (k - s_v) * h₁ * c₂ *
      Γ.raagGen w ^ (m - s_w) * h₂
    have hcand_eq : φ.val (Γ.raagGen v ^ (-s_v)) * φ.val (Γ.raagGen w ^ (-s_w)) * minConj Γ φ u =
        g_cand := by
      rw [map_zpow, map_zpow, minConj_spec Γ φ v, minConj_spec Γ φ w, conj_zpow, conj_zpow, hgu_eq]
      calc _ = minConj Γ φ v * Γ.raagGen v ^ (-s_v) * ((minConj Γ φ v)⁻¹ * minConj Γ φ w) *
            (Γ.raagGen w ^ (-s_w) * c₂) * Γ.raagGen w ^ m * h₂ := by group
        _ = minConj Γ φ v * (Γ.raagGen v ^ (-s_v) * c₁) * Γ.raagGen v ^ k * h₁ *
            (c₂ * Γ.raagGen w ^ (-s_w)) * Γ.raagGen w ^ m * h₂ := by
              rw [(commute_raagGen_zpow_of_mem_link hc₂ (-s_w)).symm.eq, hgw_eq]; group
        _ = minConj Γ φ v * c₁ * (Γ.raagGen v ^ (-s_v) * Γ.raagGen v ^ k) * h₁ *
            c₂ * (Γ.raagGen w ^ (-s_w) * Γ.raagGen w ^ m) * h₂ := by
              rw [(commute_raagGen_zpow_of_mem_link hc₁ (-s_v)).symm.eq]; group
        _ = g_cand := by
              rw [← zpow_add, ← zpow_add, show -s_v + k = k - s_v by omega,
                show -s_w + m = m - s_w by omega]
    have hconj : ψ.val (Γ.raagGen u) = g_cand * Γ.raagGen u * g_cand⁻¹ := by
      simp only [ψ, Subgroup.coe_mul, Subgroup.coe_zpow, coe_pconjSub, MulAut.mul_apply,
        partialConj_zpow_raagGen_of_mem Γ w L_w _ huLw, map_mul, map_inv, map_zpow,
        partialConj_zpow_raagGen_of_mem Γ v C_w _ hw_mem_Cw,
        partialConj_zpow_raagGen_of_notMem Γ v C_w _ (Set.disjoint_left.mp hdisj_LC huLv),
        partialConj_zpow_raagGen_of_notMem Γ v L_v _ hv_not_Lv,
        partialConj_zpow_raagGen_of_notMem Γ v L_v _ hw_not_Lv,
        partialConj_zpow_raagGen_of_mem Γ v L_v _ huLv]
      rw [conj_zpow, ← map_zpow, ← map_zpow, minConj_spec Γ φ u, ← hcand_eq]; group
    have hwl_cand : wordLength g_cand < wordLength (minConj Γ φ u) := by
      have h1 := wordLength_mul_le (minConj Γ φ v * c₁ * Γ.raagGen v ^ (k - s_v) * h₁ * c₂ *
        Γ.raagGen w ^ (m - s_w)) h₂
      have h2 := wordLength_mul_le (minConj Γ φ v * c₁ * Γ.raagGen v ^ (k - s_v) * h₁ * c₂)
        (Γ.raagGen w ^ (m - s_w))
      have h3 := wordLength_mul_le (minConj Γ φ v * c₁ * Γ.raagGen v ^ (k - s_v) * h₁) c₂
      have h4 := wordLength_mul_le (minConj Γ φ v * c₁ * Γ.raagGen v ^ (k - s_v)) h₁
      have h5 := wordLength_mul_le (minConj Γ φ v * c₁) (Γ.raagGen v ^ (k - s_v))
      have h6 := wordLength_mul_le (minConj Γ φ v) c₁
      rw [wordLength_raagGen_zpow] at h2 h5
      have hk_drop : (k - s_v).natAbs < k.natAbs := by
        rcases lt_or_gt_of_ne hk with hlt | hgt <;>
          [simp only [s_v, not_lt.mpr hlt.le, ↓reduceIte]; simp only [s_v, hgt,
            ↓reduceIte]] <;> omega
      have hm_drop : (m - s_w).natAbs < m.natAbs := by
        rcases lt_or_gt_of_ne hm with hlt | hgt <;>
          [simp only [s_w, not_lt.mpr hlt.le, ↓reduceIte]; simp only [s_w, hgt,
            ↓reduceIte]] <;> omega
      change wordLength (minConj Γ φ v * c₁ * Γ.raagGen v ^ (k - s_v) * h₁ * c₂ *
        Γ.raagGen w ^ (m - s_w) * h₂) < _; omega
    exact lt_of_le_of_lt (wordLength_minConj_le hconj) hwl_cand
  change psaWordNorm Γ ψ < psaWordNorm Γ φ
  rw [psaWordNorm_eq_sum, psaWordNorm_eq_sum]
  refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨w, Finset.mem_univ w, hlt_Cw w hw_mem_Cw⟩
  by_cases huCw : u ∈ deletedStarComponentSet Γ v C_w
  · exact (hlt_Cw u huCw).le
  · by_cases huLv : u ∈ deletedStarComponentSet Γ v L_v
    · exact (hlt_Lv u huLv).le
    · have heq_u : minConj Γ ψ u = minConj Γ φ u := by
        refine (eq_minConj_of_noRightDivIn ?_ (noRightDivIn_closedStar_minConj Γ φ u)).symm
        simp only [ψ, Subgroup.coe_mul, Subgroup.coe_zpow, coe_pconjSub, MulAut.mul_apply]
        rw [partialConj_zpow_raagGen_of_notMem Γ w L_w _ (hL ▸ huLv),
          partialConj_zpow_raagGen_of_notMem Γ v C_w _ huCw,
          partialConj_zpow_raagGen_of_notMem Γ v L_v _ huLv, minConj_spec]
      rw [heq_u]

private lemma compLeftExp_mul_pconjSub_of_case1234a {Γ : SimpleGraph V}
    (φ : pureSymmetricAutSubgroup Γ) {v w : V}
    {C : (deletedStar Γ v).ConnectedComponent} {D : (deletedStar Γ w).ConnectedComponent}
    (hcase : (v = w ∧ (⟨v, C⟩ : PartialConjGen Γ) ≠ ⟨w, D⟩) ∨ Γ.Adj v w ∨
      (Disjoint (deletedStarComponentSet Γ v C) (deletedStarComponentSet Γ w D) ∧
        v ∉ deletedStarComponentSet Γ w D ∧ w ∉ deletedStarComponentSet Γ v C) ∨
      (deletedStarComponentSet Γ v C ⊆ deletedStarComponentSet Γ w D ∧
        v ∈ deletedStarComponentSet Γ w D)) (m : ℤ) :
    compLeftExp Γ (φ * pconjSub Γ v C ^ m) w D = compLeftExp Γ φ w D := by
  let ψ := φ * pconjSub Γ v C ^ m
  rcases hcase with ⟨rfl, hCD⟩ | hadj | ⟨hdisj, _, hwC⟩ | ⟨hsub, hvD⟩
  · have hne : C ≠ D := fun h ↦ hCD (by subst h; rfl)
    obtain ⟨u, huD⟩ := deletedStarComponentSet_nonempty Γ v D
    rw [compLeftExp_eq_leftVertexExp Γ ψ v huD, compLeftExp_eq_leftVertexExp Γ φ v huD,
      minConj_mul_pconjSub_of_notMem Γ φ v C m (self_notMem_deletedStarComponentSet Γ v C),
      minConj_mul_pconjSub_of_notMem Γ φ v C m
        (Set.disjoint_right.mp (disjoint_deletedStarComponentSet_of_ne hne) huD)]
  · have hwC : w ∉ deletedStarComponentSet Γ v C := fun h ↦
      notMem_closedStar_of_mem_deletedStarComponentSet h (mem_closedStar_iff.mpr (Or.inr hadj))
    obtain ⟨u, huD⟩ := deletedStarComponentSet_nonempty Γ w D
    rw [compLeftExp_eq_leftVertexExp Γ ψ w huD, compLeftExp_eq_leftVertexExp Γ φ w huD,
      minConj_mul_pconjSub_of_notMem Γ φ v C m hwC]
    by_cases huC : u ∈ deletedStarComponentSet Γ v C
    · have hw_not_u : w ∉ closedStar Γ u := fun h ↦
        huD.1 ((mem_closedStar_iff.mp h).elim (· ▸ self_mem_closedStar Γ w)
          (fun h' ↦ mem_closedStar_iff.mpr (Or.inr h'.symm)))
      let g_u' := minConj Γ φ v * Γ.raagGen v ^ m * (minConj Γ φ v)⁻¹ * minConj Γ φ u
      have hd_mem : (minConj Γ ψ u)⁻¹ * g_u' ∈ parabolicSubgroup Γ (closedStar Γ u) := by
        refine mem_parabolicSubgroup_iff_support_subset.mpr (commute_raagGen_right_iff.mp ?_)
        have heq := (minConj_spec Γ ψ u).symm.trans (apply_mul_pconjSub_of_mem Γ φ v C m huC)
        rw [Commute, SemiconjBy]
        calc _ = (minConj Γ ψ u)⁻¹ * (g_u' * Γ.raagGen u * g_u'⁻¹) * g_u' := by group
          _ = (minConj Γ ψ u)⁻¹ * (minConj Γ ψ u * Γ.raagGen u * (minConj Γ ψ u)⁻¹) * g_u' := by
                rw [← heq]
          _ = _ := by group
      rw [leftVertexExp_mul_right_of_noRightDivIn_disjoint hw_not_u
          (noRightDivIn_closedStar_minConj Γ φ w) (noRightDivIn_closedStar_minConj Γ ψ u) hd_mem,
        show minConj Γ ψ u * ((minConj Γ ψ u)⁻¹ * g_u') = g_u' by group]
      have hrew : (minConj Γ φ w)⁻¹ * g_u' =
          ((minConj Γ φ w)⁻¹ * φ.val (Γ.raagGen v ^ m) * minConj Γ φ w) *
            ((minConj Γ φ w)⁻¹ * minConj Γ φ u) := by
        rw [map_zpow, minConj_spec Γ φ v, conj_zpow]; simp only [g_u']; group
      rw [hrew, leftVertexExp_mul_left_of_mem_link (conj_phi_raagGen_zpow_mem_link φ hadj.symm m)]
    · rw [minConj_mul_pconjSub_of_notMem Γ φ v C m huC]
  · obtain ⟨u, huD⟩ := deletedStarComponentSet_nonempty Γ w D
    rw [compLeftExp_eq_leftVertexExp Γ ψ w huD, compLeftExp_eq_leftVertexExp Γ φ w huD,
      minConj_mul_pconjSub_of_notMem Γ φ v C m hwC,
      minConj_mul_pconjSub_of_notMem Γ φ v C m (Set.disjoint_right.mp hdisj huD)]
  · have hwC : w ∉ deletedStarComponentSet Γ v C := fun h ↦
      self_notMem_deletedStarComponentSet Γ w D (hsub h)
    rw [compLeftExp_eq_leftVertexExp Γ ψ w hvD, compLeftExp_eq_leftVertexExp Γ φ w hvD,
      minConj_mul_pconjSub_of_notMem Γ φ v C m hwC,
      minConj_mul_pconjSub_of_notMem Γ φ v C m (self_notMem_deletedStarComponentSet Γ v C)]
end DiamondAndNormBounds

section ConfluenceAndPresentation
variable {V : Type*}

private inductive ReducesTo [Finite V] (Γ : SimpleGraph V) :
    pureSymmetricAutSubgroup Γ → PresentedGroup (toinetRelators Γ) → Prop
  | one : ReducesTo Γ 1 1
  | step {φ : pureSymmetricAutSubgroup Γ} {v : V} {C : (deletedStar Γ v).ConnectedComponent}
      {g : PresentedGroup (toinetRelators Γ)} (hk : compLeftExp Γ φ v C ≠ 0) :
      ReducesTo Γ
        (φ * pconjSub Γ v C ^ (-(if 0 < compLeftExp Γ φ v C then (1 : ℤ) else -1))) g →
      ReducesTo Γ φ
        (g * PresentedGroup.of ⟨v, C⟩ ^ (if 0 < compLeftExp Γ φ v C then (1 : ℤ) else -1))

private lemma exists_reducesTo [Finite V] (Γ : SimpleGraph V) (φ : pureSymmetricAutSubgroup Γ) :
    ∃ g : PresentedGroup (toinetRelators Γ), ReducesTo Γ φ g := by
  suffices ∀ n : ℕ, ∀ ψ : pureSymmetricAutSubgroup Γ, psaWordNorm Γ ψ = n →
      ∃ g, ReducesTo Γ ψ g from this (psaWordNorm Γ φ) φ rfl
  intro n; refine Nat.strong_induction_on n fun n ih ψ hnorm ↦ ?_
  by_cases hA2 : ∀ (v : V) (C : (deletedStar Γ v).ConnectedComponent), compLeftExp Γ ψ v C = 0
  · rw [eq_one_of_forall_compLeftExp_eq_zero ψ hA2]; exact ⟨1, .one⟩
  · push Not at hA2; obtain ⟨v, C, hk⟩ := hA2
    let s : ℤ := if 0 < compLeftExp Γ ψ v C then 1 else -1
    obtain ⟨g, hg⟩ := ih (psaWordNorm Γ (ψ * pconjSub Γ v C ^ (-s)))
      (hnorm ▸ psaWordNorm_mul_pconjSub_lt Γ ψ v C hk) _ rfl
    exact ⟨g * PresentedGroup.of ⟨v, C⟩ ^ s, .step hk hg⟩

private lemma toinetHom_eq_of_reducesTo [Finite V] {Γ : SimpleGraph V}
    {φ : pureSymmetricAutSubgroup Γ} {g : PresentedGroup (toinetRelators Γ)}
    (h : ReducesTo Γ φ g) : toinetHom Γ g = φ := by
  induction h with
  | one => exact map_one _
  | @step _ v C _ _ _ ih =>
    rw [map_mul, map_zpow, toinetHom_of, ih, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero,
      mul_one]

private lemma compLeftExp_one (Γ : SimpleGraph V) (v : V)
    (C : (deletedStar Γ v).ConnectedComponent) : compLeftExp Γ 1 v C = 0 := by
  obtain ⟨u, hu⟩ := deletedStarComponentSet_nonempty Γ v C
  rw [compLeftExp_eq_leftVertexExp Γ 1 v hu, minConj_eq_one_iff.mpr rfl,
    minConj_eq_one_iff.mpr rfl, inv_one, mul_one]
  exact leftVertexExp_eq_of_decomp (Subgroup.one_mem _) (noLeftDivIn_one _) (by simp)

private lemma reducesTo_step_rel [Finite V] {Γ : SimpleGraph V} {M : ℕ}
    (huniq : ∀ ψ : pureSymmetricAutSubgroup Γ, psaWordNorm Γ ψ < M →
      ∀ a b, ReducesTo Γ ψ a → ReducesTo Γ ψ b → a = b)
    {ψ₁ ψ₂ : pureSymmetricAutSubgroup Γ} {v : V} {C : (deletedStar Γ v).ConnectedComponent}
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hlt₁ : psaWordNorm Γ ψ₁ < M) (hlt₂ : psaWordNorm Γ ψ₂ < M)
    (heq : ψ₂ = ψ₁ * pconjSub Γ v C ^ (-ε)) {a₁ a₂ : PresentedGroup (toinetRelators Γ)}
    (hr₁ : ReducesTo Γ ψ₁ a₁) (hr₂ : ReducesTo Γ ψ₂ a₂) :
    a₁ = a₂ * PresentedGroup.of ⟨v, C⟩ ^ ε := by
  have hshift : compLeftExp Γ ψ₂ v C = -ε + compLeftExp Γ ψ₁ v C := by
    rw [heq, compLeftExp_mul_pconjSub_self]
  have hinv : ψ₁ = ψ₂ * pconjSub Γ v C ^ ε := by
    rw [heq, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  rcases hε with rfl | rfl
  · by_cases hpos : 0 < compLeftExp Γ ψ₁ v C
    · have hstep := ReducesTo.step (φ := ψ₁) (v := v) (C := C) (by omega)
        (by simp only [hpos, ↓reduceIte, ← heq]; exact hr₂)
      simp only [hpos, ↓reduceIte] at hstep; exact huniq ψ₁ hlt₁ a₁ _ hr₁ hstep
    · have hnotpos : ¬ 0 < compLeftExp Γ ψ₂ v C := by omega
      have hstep := ReducesTo.step (φ := ψ₂) (v := v) (C := C) (by omega)
        (by simp only [hnotpos, ↓reduceIte, neg_neg, ← hinv]; exact hr₁)
      simp only [hnotpos, ↓reduceIte] at hstep
      rw [huniq ψ₂ hlt₂ a₂ _ hr₂ hstep, mul_assoc, ← zpow_add]; simp
  · by_cases hneg : compLeftExp Γ ψ₁ v C < 0
    · have hnotpos : ¬ 0 < compLeftExp Γ ψ₁ v C := by omega
      have hstep := ReducesTo.step (φ := ψ₁) (v := v) (C := C) (by omega)
        (by simp only [hnotpos, ↓reduceIte, ← heq]; exact hr₂)
      simp only [hnotpos, ↓reduceIte] at hstep; exact huniq ψ₁ hlt₁ a₁ _ hr₁ hstep
    · have hpos : 0 < compLeftExp Γ ψ₂ v C := by omega
      have hstep := ReducesTo.step (φ := ψ₂) (v := v) (C := C) (by omega)
        (by simp only [hpos, ↓reduceIte, ← hinv]; exact hr₁)
      simp only [hpos, ↓reduceIte] at hstep
      rw [huniq ψ₂ hlt₂ a₂ _ hr₂ hstep, mul_assoc, ← zpow_add]; simp

private lemma sil_diamond [Finite V] {Γ : SimpleGraph V} {M : ℕ}
    (huniq : ∀ ψ : pureSymmetricAutSubgroup Γ, psaWordNorm Γ ψ < M →
      ∀ a b, ReducesTo Γ ψ a → ReducesTo Γ ψ b → a = b)
    {φ : pureSymmetricAutSubgroup Γ} (hM : psaWordNorm Γ φ = M)
    {v w : V} (hvw : v ≠ w) (hnadj : ¬ Γ.Adj v w)
    {L_v : (deletedStar Γ v).ConnectedComponent} {L_w : (deletedStar Γ w).ConnectedComponent}
    (hL : deletedStarComponentSet Γ v L_v = deletedStarComponentSet Γ w L_w)
    (hkC : compLeftExp Γ φ v (deletedStarComponent Γ v
      (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)) ≠ 0)
    (hm : compLeftExp Γ φ w L_w ≠ 0) :
    let C_w := deletedStarComponent Γ v (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)
    let s_v : ℤ := if 0 < compLeftExp Γ φ v C_w then 1 else -1
    let s_w : ℤ := if 0 < compLeftExp Γ φ w L_w then 1 else -1
    ∀ {gL gC gw : PresentedGroup (toinetRelators Γ)},
      ReducesTo Γ (φ * pconjSub Γ v L_v ^ (-s_v)) gL →
      ReducesTo Γ (φ * pconjSub Γ v C_w ^ (-s_v)) gC →
      ReducesTo Γ (φ * pconjSub Γ w L_w ^ (-s_w)) gw →
      gL * PresentedGroup.of ⟨v, L_v⟩ ^ s_v = gw * PresentedGroup.of ⟨w, L_w⟩ ^ s_w ∧
      gC * PresentedGroup.of ⟨v, C_w⟩ ^ s_v = gw * PresentedGroup.of ⟨w, L_w⟩ ^ s_w := by
  intro C_w s_v s_w gL gC gw hrL hrC hrw
  let hw_not_v : w ∉ closedStar Γ v := fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj
  have hkL_eq := compLeftExp_shared_of_sil_exps φ hvw hnadj hL hkC hm
  have hs_v_pm : s_v = 1 ∨ s_v = -1 := by dsimp [s_v]; split_ifs <;> simp
  have hs_w_pm : s_w = 1 ∨ s_w = -1 := by dsimp [s_w]; split_ifs <;> simp
  have hne_LC : (⟨v, L_v⟩ : PartialConjGen Γ) ≠ ⟨v, C_w⟩ := fun h ↦
    (hL ▸ self_notMem_deletedStarComponentSet Γ w L_w)
      ((by simpa using h : L_v = C_w) ▸ mem_deletedStarComponentSet_self Γ v hw_not_v)
  have hnorm_L : psaWordNorm Γ (φ * pconjSub Γ v L_v ^ (-s_v)) < M := by
    rw [← hM, ← show (if 0 < compLeftExp Γ φ v L_v then (1 : ℤ) else -1) = s_v by rw [hkL_eq]]
    exact psaWordNorm_mul_pconjSub_lt Γ φ v L_v (hkL_eq.symm ▸ hkC)
  have hnorm_C : psaWordNorm Γ (φ * pconjSub Γ v C_w ^ (-s_v)) < M :=
    hM ▸ psaWordNorm_mul_pconjSub_lt Γ φ v C_w hkC
  have hnorm_w : psaWordNorm Γ (φ * pconjSub Γ w L_w ^ (-s_w)) < M :=
    hM ▸ psaWordNorm_mul_pconjSub_lt Γ φ w L_w hm
  let φ_LC := φ * pconjSub Γ v L_v ^ (-s_v) * pconjSub Γ v C_w ^ (-s_v)
  let φ_wC := φ * pconjSub Γ w L_w ^ (-s_w) * pconjSub Γ v C_w ^ (-s_v)
  let φ_c := φ_LC * pconjSub Γ w L_w ^ (-s_w)
  have hnorm_LC : psaWordNorm Γ φ_LC < M := by
    have hce := compLeftExp_mul_pconjSub_of_case1234a φ (Or.inl ⟨rfl, hne_LC⟩) (-s_v)
    have hlt := psaWordNorm_mul_pconjSub_lt Γ (φ * pconjSub Γ v L_v ^ (-s_v)) v C_w (hce.symm ▸ hkC)
    rw [hce] at hlt; exact hlt.trans hnorm_L
  have hnorm_wC : psaWordNorm Γ φ_wC < M := by
    have hce : compLeftExp Γ (φ * pconjSub Γ w L_w ^ (-s_w)) v C_w = compLeftExp Γ φ v C_w := by
      rw [compLeftExp_eq_leftVertexExp Γ _ v (mem_deletedStarComponentSet_self Γ v hw_not_v),
        compLeftExp_eq_leftVertexExp Γ φ v (mem_deletedStarComponentSet_self Γ v hw_not_v),
        minConj_mul_pconjSub_of_notMem Γ φ w L_w (-s_w)
          (hL ▸ self_notMem_deletedStarComponentSet Γ v L_v),
        minConj_mul_pconjSub_of_notMem Γ φ w L_w (-s_w)
          (self_notMem_deletedStarComponentSet Γ w L_w)]
    have hlt := psaWordNorm_mul_pconjSub_lt Γ (φ * pconjSub Γ w L_w ^ (-s_w)) v C_w (hce.symm ▸ hkC)
    rw [hce] at hlt; exact hlt.trans hnorm_w
  have hnorm_c : psaWordNorm Γ φ_c < M := hM ▸ psaWordNorm_sil_common_lt φ hvw hnadj hL hkC hm
  have hcomm_LC_sub : Commute (pconjSub Γ v L_v) (pconjSub Γ v C_w) :=
    commute_pconjSub_of_isToinetCommPair (p := ⟨v, L_v⟩) (q := ⟨v, C_w⟩) (Or.inl rfl)
  have hLC_eq : φ_LC = φ * pconjSub Γ v C_w ^ (-s_v) * pconjSub Γ v L_v ^ (-s_v) := by
    simp only [φ_LC, mul_assoc, (hcomm_LC_sub.zpow_zpow (-s_v) (-s_v)).eq]
  have hc_eq : φ_c = φ_wC * pconjSub Γ v L_v ^ (-s_v) := by
    have h1 := hcomm_LC_sub.mul_zpow (-s_v)
    calc φ_c = φ * ((pconjSub Γ v L_v * pconjSub Γ v C_w) ^ (-s_v) * pconjSub Γ w L_w ^ (-s_w)) :=
            by rw [h1]; simp only [φ_c, φ_LC, mul_assoc]
      _ = φ * (pconjSub Γ w L_w ^ (-s_w) * (pconjSub Γ v L_v * pconjSub Γ v C_w) ^ (-s_v)) :=
            by rw [((commute_pconjSub_sil hvw hnadj hL).zpow_zpow (-s_v) (-s_w)).eq]
      _ = φ_wC * pconjSub Γ v L_v ^ (-s_v) := by
            rw [h1, (hcomm_LC_sub.zpow_zpow (-s_v) (-s_v)).eq]; simp only [φ_wC, mul_assoc]
  obtain ⟨gLC, hrLC⟩ := exists_reducesTo Γ φ_LC
  obtain ⟨gwC, hrwC⟩ := exists_reducesTo Γ φ_wC
  obtain ⟨gc, hrc⟩ := exists_reducesTo Γ φ_c
  have heqL := reducesTo_step_rel huniq hs_v_pm hnorm_L hnorm_LC rfl hrL hrLC
  have heqC := reducesTo_step_rel huniq hs_v_pm hnorm_C hnorm_LC hLC_eq hrC hrLC
  have heqLC := reducesTo_step_rel huniq hs_w_pm hnorm_LC hnorm_c rfl hrLC hrc
  have heqw := reducesTo_step_rel huniq hs_v_pm hnorm_w hnorm_wC rfl hrw hrwC
  have heqwC := reducesTo_step_rel huniq hs_v_pm hnorm_wC hnorm_c hc_eq hrwC hrc
  have hcomm_LC_G : Commute (PresentedGroup.of (rels := toinetRelators Γ) ⟨v, L_v⟩)
      (PresentedGroup.of (rels := toinetRelators Γ) ⟨v, C_w⟩) :=
    commute_of_isToinetCommPair (Or.inl rfl)
  have hrel_G : PresentedGroup.of (rels := toinetRelators Γ) ⟨w, L_w⟩ ^ s_w *
      (PresentedGroup.of ⟨v, C_w⟩ ^ s_v * PresentedGroup.of ⟨v, L_v⟩ ^ s_v) =
      PresentedGroup.of ⟨v, L_v⟩ ^ s_v * PresentedGroup.of ⟨v, C_w⟩ ^ s_v *
        PresentedGroup.of ⟨w, L_w⟩ ^ s_w := by
    have h1 := hcomm_LC_G.mul_zpow s_v
    rw [(hcomm_LC_G.zpow_zpow s_v s_v).eq.symm, ← h1,
      ((commute_sil_of_toinetRelators hvw hnadj hL).zpow_zpow s_v s_w).eq.symm, h1]
  have hL_eq_w : gL * PresentedGroup.of ⟨v, L_v⟩ ^ s_v = gw * PresentedGroup.of ⟨w, L_w⟩ ^ s_w := by
    rw [heqL, heqLC, heqw, heqwC]
    calc _ = gc * (PresentedGroup.of ⟨w, L_w⟩ ^ s_w *
            (PresentedGroup.of ⟨v, C_w⟩ ^ s_v * PresentedGroup.of ⟨v, L_v⟩ ^ s_v)) := by group
      _ = gc * (PresentedGroup.of ⟨v, L_v⟩ ^ s_v * PresentedGroup.of ⟨v, C_w⟩ ^ s_v *
            PresentedGroup.of ⟨w, L_w⟩ ^ s_w) := by rw [hrel_G]
      _ = _ := by group
  exact ⟨hL_eq_w, by
    have hC_eq_L : gC * PresentedGroup.of ⟨v, C_w⟩ ^ s_v = gL * PresentedGroup.of ⟨v, L_v⟩ ^ s_v :=
      by rw [heqC, heqL, mul_assoc, mul_assoc, (hcomm_LC_G.zpow_zpow s_v s_v).eq]
    exact hC_eq_L.trans hL_eq_w⟩

private lemma comm_diamond [Finite V] {Γ : SimpleGraph V} {M : ℕ}
    (huniq : ∀ ψ : pureSymmetricAutSubgroup Γ, psaWordNorm Γ ψ < M →
      ∀ a b, ReducesTo Γ ψ a → ReducesTo Γ ψ b → a = b)
    {φ : pureSymmetricAutSubgroup Γ} (hM : psaWordNorm Γ φ = M)
    {v w : V} {C : (deletedStar Γ v).ConnectedComponent} {D : (deletedStar Γ w).ConnectedComponent}
    (hcase : (v = w ∧ (⟨v, C⟩ : PartialConjGen Γ) ≠ ⟨w, D⟩) ∨ Γ.Adj v w ∨
      (Disjoint (deletedStarComponentSet Γ v C) (deletedStarComponentSet Γ w D) ∧
        v ∉ deletedStarComponentSet Γ w D ∧ w ∉ deletedStarComponentSet Γ v C) ∨
      (deletedStarComponentSet Γ v C ⊆ deletedStarComponentSet Γ w D ∧
        v ∈ deletedStarComponentSet Γ w D))
    (hk : compLeftExp Γ φ v C ≠ 0) (hm : compLeftExp Γ φ w D ≠ 0)
    {g₁ g₂ : PresentedGroup (toinetRelators Γ)}
    (hr₁ : ReducesTo Γ (φ * pconjSub Γ v C ^ (-(if 0 < compLeftExp Γ φ v C then (1 : ℤ) else -1)))
      g₁)
    (hr₂ : ReducesTo Γ (φ * pconjSub Γ w D ^ (-(if 0 < compLeftExp Γ φ w D then (1 : ℤ) else -1)))
      g₂) :
    g₁ * PresentedGroup.of ⟨v, C⟩ ^ (if 0 < compLeftExp Γ φ v C then (1 : ℤ) else -1) =
      g₂ * PresentedGroup.of ⟨w, D⟩ ^ (if 0 < compLeftExp Γ φ w D then (1 : ℤ) else -1) := by
  let s_v : ℤ := if 0 < compLeftExp Γ φ v C then 1 else -1
  let s_w : ℤ := if 0 < compLeftExp Γ φ w D then 1 else -1
  have hs_v_pm : s_v = 1 ∨ s_v = -1 := by dsimp [s_v]; split_ifs <;> simp
  have hs_w_pm : s_w = 1 ∨ s_w = -1 := by dsimp [s_w]; split_ifs <;> simp
  have hpair : IsToinetCommPair Γ ⟨v, C⟩ ⟨w, D⟩ := by
    rcases hcase with ⟨rfl, _⟩ | h | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hnorm₁ : psaWordNorm Γ (φ * pconjSub Γ v C ^ (-s_v)) < M :=
    hM ▸ psaWordNorm_mul_pconjSub_lt Γ φ v C hk
  have hnorm₂ : psaWordNorm Γ (φ * pconjSub Γ w D ^ (-s_w)) < M :=
    hM ▸ psaWordNorm_mul_pconjSub_lt Γ φ w D hm
  let φ₁₂ := φ * pconjSub Γ v C ^ (-s_v) * pconjSub Γ w D ^ (-s_w)
  have hnorm₁₂ : psaWordNorm Γ φ₁₂ < M := by
    have hce := compLeftExp_mul_pconjSub_of_case1234a φ hcase (-s_v)
    have hlt := psaWordNorm_mul_pconjSub_lt Γ (φ * pconjSub Γ v C ^ (-s_v)) w D (hce.symm ▸ hm)
    rw [hce] at hlt; exact hlt.trans hnorm₁
  have hφ₁₂_eq : φ₁₂ = φ * pconjSub Γ w D ^ (-s_w) * pconjSub Γ v C ^ (-s_v) := by
    simp only [φ₁₂, mul_assoc,
      ((commute_pconjSub_of_isToinetCommPair hpair).zpow_zpow (-s_v) (-s_w)).eq]
  obtain ⟨g₁₂, hr₁₂⟩ := exists_reducesTo Γ φ₁₂
  rw [reducesTo_step_rel huniq hs_w_pm hnorm₁ hnorm₁₂ rfl hr₁ hr₁₂,
    reducesTo_step_rel huniq hs_v_pm hnorm₂ hnorm₁₂ hφ₁₂_eq hr₂ hr₁₂, mul_assoc, mul_assoc,
    ((commute_of_isToinetCommPair hpair).zpow_zpow s_v s_w).eq]

private lemma reducesTo_unique [Finite V] (Γ : SimpleGraph V) (φ : pureSymmetricAutSubgroup Γ)
    {g₁ g₂ : PresentedGroup (toinetRelators Γ)} (h₁ : ReducesTo Γ φ g₁) (h₂ : ReducesTo Γ φ g₂) :
    g₁ = g₂ := by
  suffices ∀ M : ℕ, ∀ ψ : pureSymmetricAutSubgroup Γ, psaWordNorm Γ ψ = M →
      ∀ a b, ReducesTo Γ ψ a → ReducesTo Γ ψ b → a = b from
    this (psaWordNorm Γ φ) φ rfl g₁ g₂ h₁ h₂
  intro M; refine Nat.strong_induction_on M fun M ih ψ hM a b ha hb ↦ ?_
  have huniq : ∀ χ : pureSymmetricAutSubgroup Γ, psaWordNorm Γ χ < M →
      ∀ x y, ReducesTo Γ χ x → ReducesTo Γ χ y → x = y := fun χ hlt ↦ ih _ hlt χ rfl
  cases ha with
  | one =>
    cases hb with | one => rfl | @step _ v C _ hk _ => exact (hk (compLeftExp_one Γ v C)).elim
  | @step _ v C g₁ hk₁ hr₁ =>
    cases hb with
    | one => exact (hk₁ (compLeftExp_one Γ v C)).elim
    | @step _ w D g₂ hk₂ hr₂ =>
      by_cases hvw : v = w
      · subst hvw; by_cases hCD : C = D
        · subst hCD; rw [huniq _ (hM ▸ psaWordNorm_mul_pconjSub_lt Γ ψ v C hk₁) g₁ g₂ hr₁ hr₂]
        · exact comm_diamond huniq hM (Or.inl ⟨rfl, fun h ↦ hCD (by simpa using h)⟩) hk₁ hk₂ hr₁ hr₂
      · by_cases hadj : Γ.Adj v w
        · exact comm_diamond huniq hM (Or.inr (Or.inl hadj)) hk₁ hk₂ hr₁ hr₂
        · rcases deletedStarComponentSet_cases_of_not_adj hadj C D with
            hpair | hEq | ⟨_, hwC, _, L_v, hLv⟩ | ⟨_, hvD, _, L_w, hLw⟩ | ⟨hwC, hvD⟩
          · rcases hpair with h | h | h | h | h
            · exact (hvw h).elim
            · exact (hadj h).elim
            · exact comm_diamond huniq hM (Or.inr (Or.inr (Or.inl h))) hk₁ hk₂ hr₁ hr₂
            · exact comm_diamond huniq hM (Or.inr (Or.inr (Or.inr h))) hk₁ hk₂ hr₁ hr₂
            · exact (comm_diamond huniq hM (Or.inr (Or.inr (Or.inr h))) hk₂ hk₁ hr₂ hr₁).symm
          · rcases case5_ordering ψ hvw hadj hEq hk₁ hk₂ with hord | hord
            · let C_w := deletedStarComponent Γ v
                (fun h ↦ (mem_closedStar_iff.mp h).elim (Ne.symm hvw) hadj)
              obtain ⟨gC, hrC⟩ := exists_reducesTo Γ
                (ψ * pconjSub Γ v C_w ^ (-(if 0 < compLeftExp Γ ψ v C_w then (1 : ℤ) else -1)))
              have hr₁' : ReducesTo Γ
                  (ψ * pconjSub Γ v C ^ (-(if 0 < compLeftExp Γ ψ v C_w then (1 : ℤ) else -1)))
                  g₁ := by rwa [hord]
              have hres := (sil_diamond huniq hM hvw hadj hEq (hord.symm ▸ hk₁) hk₂ hr₁' hrC hr₂).1
              rwa [hord] at hres
            · let D_v := deletedStarComponent Γ w
                (fun h ↦ (mem_closedStar_iff.mp h).elim hvw (fun h' ↦ hadj h'.symm))
              obtain ⟨gD, hrD⟩ := exists_reducesTo Γ
                (ψ * pconjSub Γ w D_v ^ (-(if 0 < compLeftExp Γ ψ w D_v then (1 : ℤ) else -1)))
              have hr₂' : ReducesTo Γ
                  (ψ * pconjSub Γ w D ^ (-(if 0 < compLeftExp Γ ψ w D_v then (1 : ℤ) else -1)))
                  g₂ := by rwa [hord]
              have hres := (sil_diamond huniq hM (Ne.symm hvw) (fun h ↦ hadj h.symm) hEq.symm
                (hord.symm ▸ hk₂) hk₁ hr₂' hrD hr₁).1
              rw [hord] at hres; exact hres.symm
          · have hC_eq : C = deletedStarComponent Γ v
                (fun h ↦ (mem_closedStar_iff.mp h).elim (Ne.symm hvw) hadj) := hwC.2.symm
            subst hC_eq
            obtain ⟨gL, hrL⟩ := exists_reducesTo Γ
              (ψ * pconjSub Γ v L_v ^ (-(if 0 < compLeftExp Γ ψ v (deletedStarComponent Γ v
                (fun h ↦ (mem_closedStar_iff.mp h).elim (Ne.symm hvw) hadj)) then (1 : ℤ) else -1)))
            exact (sil_diamond huniq hM hvw hadj hLv hk₁ hk₂ hrL hr₁ hr₂).2
          · have hD_eq : D = deletedStarComponent Γ w
                (fun h ↦ (mem_closedStar_iff.mp h).elim hvw (fun h' ↦ hadj h'.symm)) := hvD.2.symm
            subst hD_eq
            obtain ⟨gL, hrL⟩ := exists_reducesTo Γ
              (ψ * pconjSub Γ w L_w ^ (-(if 0 < compLeftExp Γ ψ w (deletedStarComponent Γ w
                (fun h ↦ (mem_closedStar_iff.mp h).elim hvw (fun h' ↦ hadj h'.symm))) then (1 : ℤ)
                else -1)))
            exact (sil_diamond huniq hM (Ne.symm hvw) (fun h ↦ hadj h.symm)
              hLw hk₂ hk₁ hrL hr₂ hr₁).2.symm
          · have h1 := wordLength_minConj_lt_of_compLeftExp_ne_zero ψ hwC hk₁
            have h2 := wordLength_minConj_lt_of_compLeftExp_ne_zero ψ hvD hk₂; omega

private def reducesToVal [Finite V] (Γ : SimpleGraph V) (φ : pureSymmetricAutSubgroup Γ) :
    PresentedGroup (toinetRelators Γ) := (exists_reducesTo Γ φ).choose

private lemma reducesToVal_spec [Finite V] (Γ : SimpleGraph V) (φ : pureSymmetricAutSubgroup Γ) :
    ReducesTo Γ φ (reducesToVal Γ φ) := (exists_reducesTo Γ φ).choose_spec

private lemma reducesToVal_mul_pconjSub_zpow [Finite V] (Γ : SimpleGraph V)
    (φ : pureSymmetricAutSubgroup Γ) (p : PartialConjGen Γ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    reducesToVal Γ (φ * pconjSub Γ p.1 p.2 ^ ε) =
      reducesToVal Γ φ * PresentedGroup.of p ^ ε := by
  let M := max (psaWordNorm Γ φ) (psaWordNorm Γ (φ * pconjSub Γ p.1 p.2 ^ ε)) + 1
  have hneg : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> simp
  have h1 := reducesTo_step_rel (M := M) (fun ψ _ _ _ h₁ h₂ ↦ reducesTo_unique Γ ψ h₁ h₂) hneg
    (Nat.lt_succ_of_le (le_max_left _ _)) (Nat.lt_succ_of_le (le_max_right _ _))
    (by simp : φ * pconjSub Γ p.1 p.2 ^ ε = φ * pconjSub Γ p.1 p.2 ^ (-(-ε)))
    (reducesToVal_spec Γ φ) (reducesToVal_spec Γ (φ * pconjSub Γ p.1 p.2 ^ ε))
  rw [h1, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

private lemma reducesToVal_mul_toinetHom [Finite V] (Γ : SimpleGraph V)
    (g : PresentedGroup (toinetRelators Γ)) :
    ∀ φ : pureSymmetricAutSubgroup Γ,
      reducesToVal Γ (φ * toinetHom Γ g) = reducesToVal Γ φ * g := by
  induction g using PresentedGroup.induction_on with
  | H z =>
    induction z using FreeGroup.induction_on with
    | one => intro φ; simp
    | of p =>
      intro φ
      change reducesToVal Γ (φ * toinetHom Γ (PresentedGroup.of p)) =
        reducesToVal Γ φ * PresentedGroup.of p
      rw [toinetHom_of]; simpa using reducesToVal_mul_pconjSub_zpow Γ φ p (Or.inl rfl)
    | inv_of p =>
      intro φ
      have hmk : PresentedGroup.mk (toinetRelators Γ) (FreeGroup.of p)⁻¹ =
          (PresentedGroup.of (rels := toinetRelators Γ) p)⁻¹ := map_inv _ _
      rw [hmk, map_inv, toinetHom_of]; simpa using reducesToVal_mul_pconjSub_zpow Γ φ p (Or.inr rfl)
    | mul x y ihx ihy => intro φ; rw [map_mul, map_mul, ← mul_assoc, ihy, ihx, mul_assoc]

/-- **Toinet's Presentation Theorem (2012)**: for every finite simple graph `Γ`, `PSA(A(Γ))`
is canonically isomorphic to `PresentedGroup (toinetRelators Γ)`. -/
def toinetEquiv [Finite V] (Γ : SimpleGraph V) :
    PresentedGroup (toinetRelators Γ) ≃* pureSymmetricAutSubgroup Γ where
  toFun := toinetHom Γ
  invFun := reducesToVal Γ
  left_inv g := by
    have h1 := reducesToVal_mul_toinetHom Γ g 1
    have hval1 : reducesToVal Γ 1 = 1 := reducesTo_unique Γ 1 (reducesToVal_spec Γ 1) .one
    simpa [hval1] using h1
  right_inv φ := toinetHom_eq_of_reducesTo (reducesToVal_spec Γ φ)
  map_mul' := map_mul (toinetHom Γ)

/-- Evaluating `toinetEquiv Γ` on a presentation generator `PresentedGroup.of p`. -/
@[simp] theorem toinetEquiv_of [Finite V] (Γ : SimpleGraph V) (p : PartialConjGen Γ) :
    toinetEquiv Γ (PresentedGroup.of p) = pconjSub Γ p.1 p.2 := toinetHom_of Γ p

/-- `(toinetEquiv Γ).symm` sends each partial conjugation `pconjSub Γ v C` to the presentation
generator `PresentedGroup.of ⟨v, C⟩`. -/
@[simp] theorem toinetEquiv_symm_pconjSub [Finite V] (Γ : SimpleGraph V) (v : V)
    (C : (deletedStar Γ v).ConnectedComponent) :
    (toinetEquiv Γ).symm (pconjSub Γ v C) = PresentedGroup.of ⟨v, C⟩ := by
  rw [← toinetEquiv_of Γ ⟨v, C⟩, MulEquiv.symm_apply_apply]

end ConfluenceAndPresentation
end PaperLib.RightAngledArtinGroup
end
