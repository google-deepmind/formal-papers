module

public import PaperLib.GroupTheory.FreeGroup.SchreierRank
public import PaperLib.GroupTheory.Pushout.RootSplitting
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Rank
public import TauCeti.GroupTheory.Coprod.Finiteness
public import TauCeti.GroupTheory.CoprodI
public import TauCeti.GroupTheory.FreeGroup.Rank

/-!
# Internal Free Products, Free Factors, and Equal-Rank Transitivity

This module provides structural API for binary and indexed internal free products (`Monoid.Coprod`
and `Monoid.CoprodI`), group-theoretic properties of `Group.IsFreeFactor`, rank additivity and
monotonicity for free factors of finitely generated free groups, and transitivity of automorphisms
on equal-rank free factors.

## Main results

* `Monoid.Coprod.bijective_*`, `Monoid.CoprodI.bijective_*`: transport, splitting, sigma-grouping,
  and subgroup-restriction equivalences for internal free products.
* `Group.IsFreeFactor.fg`, `Group.IsFreeFactor.map_subtype`, `Group.IsFreeFactor.trans`,
  `Group.IsFreeFactor.of_coprodI_bijective`, `Group.IsFreeFactor.exists_mulAut_restrict_eq`:
  finiteness, transitivity, indexed factor extraction, and automorphism extension for free factors.
* `IsFreeGroup.rank_coprod_eq`, `IsFreeGroup.rank_le_of_isFreeFactor`,
  `IsFreeGroup.eq_top_of_isFreeFactor_of_rank_eq`,
  `IsFreeGroup.exists_mulAut_map_eq_of_isFreeFactor`: rank additivity, monotonicity, and
  equal-rank automorphism transitivity in finitely generated free groups.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Shrinit Singh, *Subgroup measures and profinite rigidity in free groups*, arXiv:2602.12815
  (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v

/-! ### 1. Structural Helper API for Internal Binary and Indexed Free Products -/

section InternalFreeProductHelpers

private def coprodAssoc {A B C : Type*} [Group A] [Group B] [Group C] :
    Monoid.Coprod A (Monoid.Coprod B C) ≃* Monoid.Coprod (Monoid.Coprod A B) C :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift
      (Monoid.Coprod.inl.comp Monoid.Coprod.inl)
      (Monoid.Coprod.lift (Monoid.Coprod.inl.comp Monoid.Coprod.inr) Monoid.Coprod.inr))
    (Monoid.Coprod.lift
      (Monoid.Coprod.lift Monoid.Coprod.inl (Monoid.Coprod.inr.comp Monoid.Coprod.inl))
      (Monoid.Coprod.inr.comp Monoid.Coprod.inr))
    (Monoid.Coprod.hom_ext
      (MonoidHom.ext fun _ ↦ by simp)
      (Monoid.Coprod.hom_ext
        (MonoidHom.ext fun _ ↦ by simp)
        (MonoidHom.ext fun _ ↦ by simp)))
    (Monoid.Coprod.hom_ext
      (Monoid.Coprod.hom_ext
        (MonoidHom.ext fun _ ↦ by simp)
        (MonoidHom.ext fun _ ↦ by simp))
      (MonoidHom.ext fun _ ↦ by simp))

private def coprodICast {ι : Type*} {M : ι → Type*} [∀ i, Group (M i)] {i j : ι} (h : i = j) :
    M i →* M j where
  toFun x := h ▸ x
  map_one' := by subst h; rfl
  map_mul' x y := by subst h; rfl

private lemma coprodI_of_cast {ι : Type*} {M : ι → Type*} [∀ i, Group (M i)] {i j : ι}
    (h : i = j) (x : M i) :
    Monoid.CoprodI.of (M := M) (i := j) (coprodICast h x) = Monoid.CoprodI.of x := by
  subst h; rfl

private lemma coprodI_of_cast_reindex {ι κ : Type*} {M : ι → Type*} [∀ i, Group (M i)]
    (e : κ ≃ ι) (k : κ) (h : e k = e (e.symm (e k))) (x : M (e k)) :
    Monoid.CoprodI.of (M := fun j ↦ M (e j)) (i := e.symm (e k)) (coprodICast h x) =
      Monoid.CoprodI.of (M := fun j ↦ M (e j)) (i := k) x := by
  have hk : e.symm (e k) = k := e.symm_apply_apply k
  revert h
  generalize e.symm (e k) = k' at hk
  subst hk
  intro _
  rfl

private def coprodIReindex {ι κ : Type*} {M : ι → Type*} [∀ i, Group (M i)] (e : κ ≃ ι) :
    Monoid.CoprodI (fun k ↦ M (e k)) ≃* Monoid.CoprodI M :=
  MonoidHom.toMulEquiv
    (Monoid.CoprodI.lift fun k ↦ Monoid.CoprodI.of (M := M) (i := e k))
    (Monoid.CoprodI.lift fun i ↦
      (Monoid.CoprodI.of (M := fun k ↦ M (e k)) (i := e.symm i)).comp
        (coprodICast (e.apply_symm_apply i).symm))
    (Monoid.CoprodI.ext_hom _ _ fun k ↦ MonoidHom.ext fun x ↦ by
      simp only [MonoidHom.comp_apply, Monoid.CoprodI.lift_of, MonoidHom.id_apply]
      exact coprodI_of_cast_reindex e k (e.apply_symm_apply (e k)).symm x)
    (Monoid.CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ by
      simp only [MonoidHom.comp_apply, Monoid.CoprodI.lift_of, MonoidHom.id_apply]
      exact coprodI_of_cast (M := M) (e.apply_symm_apply i).symm x)

private lemma of_comp_rec_eq {κ ι : Type*} (M : ι → Type*) [∀ i, Group (M i)] (f : κ → ι)
    {k₁ k₂ : κ} (hk : k₁ = k₂) (hkf : f k₂ = f k₁) (g : M (f k₂)) :
    Monoid.CoprodI.of (M := fun k ↦ M (f k)) (i := k₁)
        ((hkf.rec (motive := fun z _ ↦ M (f k₂) →* M z) (MonoidHom.id (M (f k₂)))) g) =
      Monoid.CoprodI.of (M := fun k ↦ M (f k)) (i := k₂) g := by
  subst hk; rfl

private lemma lift_comp_of_injective {ι κ : Type*} (M : ι → Type*)
    [∀ i, Group (M i)] {f : κ → ι} (hf : Function.Injective f) :
    Function.Injective (Monoid.CoprodI.lift (M := fun k ↦ M (f k))
      fun k ↦ Monoid.CoprodI.of (M := M) (i := f k)) := by
  classical
  by_cases hne : IsEmpty κ
  · have : Subsingleton (Monoid.CoprodI fun k : κ ↦ M (f k)) := ⟨fun x y ↦ by
      have h1 : ∀ z : Monoid.CoprodI (fun k : κ ↦ M (f k)), z = 1 := fun z ↦ by
        induction z using Monoid.CoprodI.induction_on with
        | one => rfl
        | of k => exact False.elim (hne.false k)
        | mul _ _ hx hy => rw [hx, hy, mul_one]
      rw [h1 x, h1 y]⟩
    exact Function.injective_of_subsingleton _
  · let ret : Monoid.CoprodI M →* Monoid.CoprodI (fun k ↦ M (f k)) :=
      Monoid.CoprodI.lift fun i ↦
        if h : ∃ k, f k = i then
          (Monoid.CoprodI.of (M := fun k ↦ M (f k)) (i := Classical.choose h)).comp
            ((Classical.choose_spec h).symm.rec
              (motive := fun z _ ↦ M i →* M z) (MonoidHom.id _))
        else 1
    have hcomp : ret.comp (Monoid.CoprodI.lift (M := fun k ↦ M (f k))
        fun k ↦ Monoid.CoprodI.of (M := M) (i := f k)) = MonoidHom.id _ := by
      refine Monoid.CoprodI.ext_hom _ _ fun k ↦ MonoidHom.ext fun g ↦ ?_
      have hex : ∃ k', f k' = f k := ⟨k, rfl⟩
      simp only [MonoidHom.comp_apply, Monoid.CoprodI.lift_of, MonoidHom.id_apply, ret,
        dite_eq_left hex]
      exact of_comp_rec_eq M f (hf (Classical.choose_spec hex)) (Classical.choose_spec hex).symm g
    exact Function.LeftInverse.injective (DFunLike.congr_fun hcomp)

private noncomputable def coprodEquivSingleErase {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (i₀ : ι) :
    Monoid.CoprodI G ≃*
      Monoid.Coprod (G i₀) (Monoid.CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.val)) := by
  classical
  let toFunHom : Monoid.CoprodI G →*
      Monoid.Coprod (G i₀) (Monoid.CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.val)) :=
    Monoid.CoprodI.lift fun i ↦
      if h : i = i₀ then Monoid.Coprod.inl.comp (h ▸ MonoidHom.id (G i₀))
      else Monoid.Coprod.inr.comp
        (Monoid.CoprodI.of (M := fun j : {j : ι // j ≠ i₀} ↦ G j.val) (i := ⟨i, h⟩))
  let invFunHom : Monoid.Coprod (G i₀) (Monoid.CoprodI (fun j : {j : ι // j ≠ i₀} ↦ G j.val)) →*
      Monoid.CoprodI G :=
    Monoid.Coprod.lift (Monoid.CoprodI.of (M := G) (i := i₀))
      (Monoid.CoprodI.lift fun j : {j : ι // j ≠ i₀} ↦ Monoid.CoprodI.of (M := G) (i := j.val))
  refine MonoidHom.toMulEquiv toFunHom invFunHom ?_ ?_
  · refine Monoid.CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ ?_
    change invFunHom (toFunHom (Monoid.CoprodI.of x)) = Monoid.CoprodI.of x
    by_cases h : i = i₀
    · subst h; simp [toFunHom, invFunHom]
    · simp [toFunHom, invFunHom, h]
  · refine Monoid.Coprod.hom_ext (by ext x; simp [toFunHom, invFunHom])
      (Monoid.CoprodI.ext_hom _ _ fun j ↦ MonoidHom.ext fun x ↦ by simp [toFunHom, invFunHom,
          j.property])

private def coprodEquivSigma {ι : Type*} {J : ι → Type*} (M : (i : ι) → J i → Type*)
    [∀ i j, Group (M i j)] :
    Monoid.CoprodI (fun p : Σ i, J i ↦ M p.1 p.2) ≃*
      Monoid.CoprodI (fun i ↦ Monoid.CoprodI (M i)) :=
  MonoidHom.toMulEquiv
    (Monoid.CoprodI.lift fun p : Σ i, J i ↦
      (Monoid.CoprodI.of (M := fun i ↦ Monoid.CoprodI (M i)) (i := p.1)).comp
        (Monoid.CoprodI.of (M := M p.1) (i := p.2)))
    (Monoid.CoprodI.lift fun i ↦ Monoid.CoprodI.lift fun j ↦
      Monoid.CoprodI.of (M := fun p : Σ i, J i ↦ M p.1 p.2) (i := ⟨i, j⟩))
    (Monoid.CoprodI.ext_hom _ _ fun ⟨i, j⟩ ↦ MonoidHom.ext fun x ↦ by simp)
    (Monoid.CoprodI.ext_hom _ _ fun i ↦ Monoid.CoprodI.ext_hom _ _ fun j ↦
      MonoidHom.ext fun x ↦ by simp)

namespace Monoid.Coprod

variable {G : Type*} [Group G] {A B : Subgroup G}

/-- If `e : A ∗ B ≃* G` restricts to subgroup inclusions on `inl` and `inr`, then `A, B` form an
internal binary free product. -/
theorem bijective_of_mulEquiv (e : Monoid.Coprod A B ≃* G) (hl : ∀ a : A, e (inl a) = a)
    (hr : ∀ b : B, e (inr b) = b) : Function.Bijective (lift A.subtype B.subtype) := by
  have heq : lift A.subtype B.subtype = e.toMonoidHom :=
    hom_ext (MonoidHom.ext fun a ↦ (hl a).symm) (MonoidHom.ext fun b ↦ (hr b).symm)
  rw [heq]
  exact e.bijective

/-- If `e : H ∗ K ≃* G` identifies `H` with `A` and `K` with `B`, then `A, B` form an internal
binary free product. -/
theorem bijective_of_mulEquiv_congr {H K : Type*} [Group H] [Group K] (e : Monoid.Coprod H K ≃* G)
    (eA : H ≃* A) (eB : K ≃* B) (hl : ∀ x : H, e (inl x) = eA x)
    (hr : ∀ y : K, e (inr y) = eB y) : Function.Bijective (lift A.subtype B.subtype) :=
  bijective_of_mulEquiv ((MulEquiv.coprodCongr eA.symm eB.symm).trans e)
    (fun a ↦ by simpa using hl (eA.symm a)) (fun b ↦ by simpa using hr (eB.symm b))

/-- Symmetry of internal binary free products. -/
theorem bijective_comm (h : Function.Bijective (lift A.subtype B.subtype)) :
    Function.Bijective (lift B.subtype A.subtype) := by
  rw [← lift_comp_swap A.subtype B.subtype]
  exact h.comp (swap_bijective (M := B) (N := A))

/-- In an internal binary free product, `A ⊔ B = ⊤`. -/
theorem bijective_sup_eq_top (h : Function.Bijective (lift A.subtype B.subtype)) :
    A ⊔ B = ⊤ := by
  rw [← A.range_subtype, ← B.range_subtype, ← range_lift]
  exact MonoidHom.range_eq_top.mpr h.2

/-- Transporting an internal binary free product along a group isomorphism `e : G ≃* G'`. -/
theorem bijective_map_mulEquiv {G' : Type*} [Group G']
    (h : Function.Bijective (lift A.subtype B.subtype)) (e : G ≃* G') :
    Function.Bijective (lift (A.map (e : G →* G')).subtype (B.map (e : G →* G')).subtype) :=
  bijective_of_mulEquiv_congr ((MulEquiv.ofBijective _ h).trans e)
    (e.subgroupMap A) (e.subgroupMap B) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- In `A ∗ B`, the ranges of `inl` and `inr` form an internal binary free product. -/
theorem bijective_inl_inr_range {M N : Type*} [Group M] [Group N] :
    Function.Bijective (lift (inl : M →* Monoid.Coprod M N).range.subtype
      (inr : N →* Monoid.Coprod M N).range.subtype) :=
  bijective_of_mulEquiv_congr (MulEquiv.refl (Monoid.Coprod M N))
    (MonoidHom.ofLeftInverse fst_apply_inl) (MonoidHom.ofLeftInverse snd_apply_inr)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

end Monoid.Coprod

namespace Monoid.CoprodI

variable {ι G : Type*} [Group G] {A : ι → Subgroup G}

/-- If `e : CoprodI (fun i ↦ ↥(A i)) ≃* G` restricts to `(A i).subtype` on each factor, then
`lift fun i ↦ (A i).subtype` is bijective. -/
theorem bijective_of_mulEquiv (e : CoprodI (fun i ↦ ↥(A i)) ≃* G)
    (he : ∀ (i : ι) (x : A i), e (of x) = x) :
    Function.Bijective (lift fun i ↦ (A i).subtype) := by
  have heq : lift (fun i ↦ (A i).subtype) = e.toMonoidHom :=
    ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ (he i x).symm
  rw [heq]
  exact e.bijective

/-- If `e : CoprodI M ≃* G` identifies each `M i` with `A i`, then `lift fun i ↦ (A i).subtype`
is bijective. -/
theorem bijective_of_mulEquiv_congr {M : ι → Type*} [∀ i, Group (M i)] (e : CoprodI M ≃* G)
    (eM : ∀ i, M i ≃* A i) (he : ∀ (i : ι) (x : M i), e (of x) = eM i x) :
    Function.Bijective (lift fun i ↦ (A i).subtype) :=
  bijective_of_mulEquiv ((MulEquiv.coprodICongr fun i ↦ (eM i).symm).trans e)
    (fun i x ↦ by simpa using he i ((eM i).symm x))

/-- In an indexed internal free product, `⨆ i, A i = ⊤`. -/
theorem bijective_iSup_eq_top (h : Function.Bijective (lift fun i ↦ (A i).subtype)) :
    ⨆ i, A i = ⊤ := by
  have hrange : (lift fun i ↦ (A i).subtype).range = ⨆ i, A i := by
    rw [range_eq_iSup (fun i ↦ ↥(A i)) (fun i ↦ (A i).subtype)]
    exact congrArg (iSup : (ι → Subgroup G) → Subgroup G) (funext fun i ↦ (A i).range_subtype)
  rw [← hrange]
  exact MonoidHom.range_eq_top.mpr h.2

/-- Transporting an indexed internal free product along a group isomorphism `e : G ≃* G'`. -/
theorem bijective_map_mulEquiv {G' : Type*} [Group G']
    (h : Function.Bijective (lift fun i ↦ (A i).subtype)) (e : G ≃* G') :
    Function.Bijective (lift fun i ↦ ((A i).map (e : G →* G')).subtype) :=
  bijective_of_mulEquiv_congr ((MulEquiv.ofBijective _ h).trans e)
    (fun i ↦ e.subgroupMap (A i)) (fun _ _ ↦ rfl)

/-- In `CoprodI H`, the factor ranges `(of (M := H) (i := i)).range` form an internal free
product. -/
theorem bijective_range_of {H : ι → Type*} [∀ i, Group (H i)] :
    Function.Bijective (lift fun i ↦ (of (M := H) (i := i)).range.subtype) := by
  classical
  exact bijective_of_mulEquiv_congr (MulEquiv.refl (CoprodI H))
    (fun i ↦ MonoidHom.ofLeftInverse (of_leftInverse i)) (fun _ _ ↦ rfl)

/-- Restricting an indexed internal free product along an injective index map `f : κ → ι`. -/
theorem bijective_subgroupOf_iSup {κ : Type*} (h : Function.Bijective (lift fun i ↦ (A i).subtype))
    {f : κ → ι} (hf : Function.Injective f) :
    Function.Bijective (lift fun k : κ ↦ ((A (f k)).subgroupOf (⨆ k' : κ, A (f k'))).subtype) := by
  let H : Subgroup G := ⨆ k' : κ, A (f k')
  let φ : CoprodI (fun k : κ ↦ ↥((A (f k)).subgroupOf H)) →* H :=
    lift fun k ↦ ((A (f k)).subgroupOf H).subtype
  refine ⟨?_, ?_⟩
  · let eFac : ∀ k : κ, ↥((A (f k)).subgroupOf H) ≃* ↥(A (f k)) := fun k ↦
      Subgroup.subgroupOfEquivOfLe (le_iSup (fun k' ↦ A (f k')) k)
    let eCongr : CoprodI (fun k : κ ↦ ↥((A (f k)).subgroupOf H)) ≃*
        CoprodI (fun k : κ ↦ ↥(A (f k))) := MulEquiv.coprodICongr eFac
    let incl : CoprodI (fun k : κ ↦ ↥(A (f k))) →* CoprodI (fun i : ι ↦ ↥(A i)) :=
      lift fun k ↦ of (M := fun i ↦ ↥(A i)) (i := f k)
    have hcomp : H.subtype.comp φ = (lift fun i ↦ (A i).subtype).comp (incl.comp eCongr) :=
      ext_hom _ _ fun k ↦ MonoidHom.ext fun x ↦ by simp [φ, incl, eCongr, eFac]
    intro x y hxy
    have hxy' : (H.subtype.comp φ) x = (H.subtype.comp φ) y := congrArg H.subtype hxy
    rw [hcomp] at hxy'
    exact eCongr.injective ((lift_comp_of_injective (fun i ↦ ↥(A i)) hf) (h.1 hxy'))
  · rw [← MonoidHom.range_eq_top, range_eq_iSup]; simp_rw [Subgroup.range_subtype]
    apply Subgroup.map_injective H.subtype_injective
    rw [Subgroup.map_iSup, Subgroup.map_top, Subgroup.range_subtype]
    exact congrArg iSup (funext fun k ↦
      Subgroup.map_subgroupOf_eq_of_le (le_iSup (fun k' ↦ A (f k')) k))

/-- Splitting off a single factor `A i₀` from an indexed internal free product. -/
theorem bijective_splitSingle (h : Function.Bijective (lift fun i ↦ (A i).subtype)) (i₀ : ι) :
    Function.Bijective
      (Monoid.Coprod.lift (A i₀).subtype (⨆ j : {j : ι // j ≠ i₀}, A j.val).subtype) := by
  let H : Subgroup G := ⨆ j : {j : ι // j ≠ i₀}, A j.val
  let eFac : ∀ j : {j : ι // j ≠ i₀}, ↥(A j.val) ≃* ↥((A j.val).subgroupOf H) := fun j ↦
    (Subgroup.subgroupOfEquivOfLe (le_iSup (fun k : {k : ι // k ≠ i₀} ↦ A k.val) j)).symm
  let eRest : CoprodI (fun j : {j : ι // j ≠ i₀} ↦ ↥(A j.val)) ≃* H :=
    (MulEquiv.coprodICongr eFac).trans
      (MulEquiv.ofBijective _ (bijective_subgroupOf_iSup h Subtype.coe_injective))
  let eA := MulEquiv.ofBijective _ h
  let e : Monoid.Coprod (↥(A i₀)) H ≃* G :=
    (MulEquiv.coprodCongr (MulEquiv.refl _) eRest.symm).trans
      ((coprodEquivSingleErase i₀).symm.trans eA)
  refine Monoid.Coprod.bijective_of_mulEquiv e (fun a ↦ ?_) fun b ↦ ?_
  · have h1 : (coprodEquivSingleErase i₀).symm (Monoid.Coprod.inl a) =
        of (M := fun t ↦ ↥(A t)) (i := i₀) a := by
      simp [coprodEquivSingleErase]
    change eA ((coprodEquivSingleErase i₀).symm (Monoid.Coprod.inl a)) = (a : G)
    rw [h1]
    simp [eA]
  · obtain ⟨w, rfl⟩ := eRest.surjective b
    induction w using induction_on with
    | one => simp [e]
    | of j x =>
      have h1 : e (Monoid.Coprod.inr (eRest (of (i := j) x))) =
          eA ((coprodEquivSingleErase i₀).symm (Monoid.Coprod.inr (of (i := j) x))) := by
        simp [e]
      rw [h1]
      change eA (lift (fun k : {k : ι // k ≠ i₀} ↦ of (M := fun t ↦ ↥(A t)) (i := k.val))
        (of (i := j) x)) = (eRest (of (i := j) x) : G)
      rw [lift_of]
      simp [eA, eRest, eFac]
    | mul u v hu hv => simp only [map_mul, Subgroup.coe_mul] at hu hv ⊢; rw [hu, hv]

/-- Associativity for sigma-indexed internal free products: outer joined subgroups form an
internal free product. -/
theorem bijective_sigma_outer {J : ι → Type*} {B : (i : ι) → J i → Subgroup G}
    (h : Function.Bijective (lift fun p : Σ i, J i ↦ (B p.1 p.2).subtype)) :
    Function.Bijective (lift fun i : ι ↦ (⨆ d : J i, B i d).subtype) := by
  let A : ι → Subgroup G := fun i ↦ ⨆ d : J i, B i d
  let eFac : ∀ i (d : J i), ↥(B i d) ≃* ↥((B i d).subgroupOf (A i)) := fun i d ↦
    (Subgroup.subgroupOfEquivOfLe (le_iSup (fun d' : J i ↦ B i d') d)).symm
  have hFactor : ∀ i : ι,
      Function.Bijective (lift fun d : J i ↦ ((B i d).subgroupOf (A i)).subtype) := fun i ↦
    bijective_subgroupOf_iSup h (f := fun d : J i ↦ (⟨i, d⟩ : Σ k, J k)) fun _ _ hEq ↦
      eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
  let eInner : ∀ i, CoprodI (fun d : J i ↦ ↥(B i d)) ≃* ↥(A i) := fun i ↦
    (MulEquiv.coprodICongr (eFac i)).trans (MulEquiv.ofBijective _ (hFactor i))
  let eB := MulEquiv.ofBijective _ h
  let e : CoprodI (fun i ↦ ↥(A i)) ≃* G :=
    (MulEquiv.coprodICongr fun i ↦ (eInner i).symm).trans
      ((coprodEquivSigma (fun i d ↦ ↥(B i d))).symm.trans eB)
  refine bijective_of_mulEquiv e fun i x ↦ ?_
  obtain ⟨w, rfl⟩ := (eInner i).surjective x
  induction w using induction_on with
  | one => simp [e]
  | of d y =>
    have h1 : e (of (i := i) (eInner i (of (i := d) y))) =
        eB ((coprodEquivSigma (fun i d ↦ ↥(B i d))).symm (of (i := i) (of (i := d) y))) := by
      simp [e]
    rw [h1]
    change eB (of (M := fun p : Σ k, J k ↦ ↥(B p.1 p.2)) (i := ⟨i, d⟩) y) =
      (eInner i (of (i := d) y) : G)
    simp [eB, eInner, eFac]
  | mul u v hu hv => simp only [map_mul, Subgroup.coe_mul] at hu hv ⊢; rw [hu, hv]

/-- Reindexing an indexed internal free product along a bijection `e : κ ≃ ι`. -/
theorem bijective_reindex {κ : Type*}
    (hA : Function.Bijective (lift fun i ↦ (A i).subtype)) (e : κ ≃ ι) :
    Function.Bijective (lift fun k ↦ (A (e k)).subtype) :=
  bijective_of_mulEquiv ((coprodIReindex e).trans (MulEquiv.ofBijective _ hA)) fun k x ↦ by
    change (MulEquiv.ofBijective _ hA)
      (of (M := fun i ↦ ↥(A i)) (i := e k) x) = (x : G)
    simp

/-- Turning a binary internal free product into a `Bool`-indexed internal free product. -/
theorem bijective_bool_of_coprod {A B : Subgroup G}
    (hAB : Function.Bijective (Monoid.Coprod.lift A.subtype B.subtype)) :
    Function.Bijective (lift fun b : Bool ↦ (if b then A else B).subtype) := by
  let eAB := MulEquiv.ofBijective _ hAB
  let M : Bool → Type _ := fun b ↦ ↥(if b then A else B)
  let e : CoprodI M ≃* G :=
    ((boolEquivCoprod M).trans (MulEquiv.coprodComm (M := ↥B) (N := ↥A))).trans eAB
  refine bijective_of_mulEquiv e fun b x ↦ ?_
  cases b with
  | true =>
    simp [e, boolEquivCoprod_of_true, eAB]
  | false =>
    simp [e, boolEquivCoprod_of_false, eAB]

/-- Refining each factor of an indexed internal free product into a binary free product yields a
`(Σ _ : ι, Bool)`-indexed internal free product. -/
theorem bijective_sigma_split
    (hA : Function.Bijective (lift fun i ↦ (A i).subtype))
    (B C : ∀ i, Subgroup (A i))
    (hBC : ∀ i, Function.Bijective (Monoid.Coprod.lift (B i).subtype (C i).subtype)) :
    Function.Bijective (lift fun p : Σ _ : ι, Bool ↦
      (if p.2 then (B p.1).map (A p.1).subtype else (C p.1).map (A p.1).subtype).subtype) := by
  let F : (i : ι) → Bool → Subgroup G := fun i b ↦
    if b then (B i).map (A i).subtype else (C i).map (A i).subtype
  have hInner : ∀ i, Function.Bijective
      (lift fun b : Bool ↦ ((F i b).subgroupOf (A i)).subtype) := by
    intro i
    have hEq : (fun b : Bool ↦ (F i b).subgroupOf (A i)) =
        fun b : Bool ↦ if b then B i else C i := by
      ext b x
      cases b <;> simp [F, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    have hAux : ∀ (f₁ f₂ : Bool → Subgroup (A i)), f₁ = f₂ →
        Function.Bijective (lift fun b ↦ (f₂ b).subtype) →
        Function.Bijective (lift fun b ↦ (f₁ b).subtype) := by
      rintro f₁ _ rfl h; exact h
    exact hAux _ _ hEq (bijective_bool_of_coprod (hBC i))
  have hF_le : ∀ _i b, F _i b ≤ A _i := fun _ b ↦ by cases b <;> exact Subgroup.map_subtype_le _
  let eInner : ∀ i, CoprodI (fun b : Bool ↦ ↥(F i b)) ≃* ↥(A i) := fun i ↦
    (MulEquiv.coprodICongr fun b ↦ (Subgroup.subgroupOfEquivOfLe (hF_le i b)).symm).trans
      (MulEquiv.ofBijective _ (hInner i))
  let eA := MulEquiv.ofBijective _ hA
  let e : CoprodI (fun p : Σ _ : ι, Bool ↦ ↥(F p.1 p.2)) ≃* G :=
    ((coprodEquivSigma (fun i b ↦ ↥(F i b))).trans
      (MulEquiv.coprodICongr eInner)).trans eA
  refine bijective_of_mulEquiv e fun ⟨i, b⟩ x ↦ ?_
  change eA ((MulEquiv.coprodICongr eInner) (of (i := i) (of (i := b) x))) = (x : G)
  rw [MulEquiv.coprodICongr_apply_of]
  change (eInner i (of (i := b) x) : G) = (x : G)
  simp [eInner]

end Monoid.CoprodI

end InternalFreeProductHelpers

/-! ### 2. API for `Group.IsFreeFactor` and Indexed Free Products -/

namespace Group

section FreeFactorAPI

variable {G : Type u} [Group G] {H : Subgroup G}

/-- Every free factor of a finitely generated group is finitely generated as a `Group`. -/
theorem IsFreeFactor.group_fg [Group.FG G] (hH : Group.IsFreeFactor G H) : Group.FG H := by
  obtain ⟨K, hK⟩ := Group.isFreeFactor_iff.mp hH
  let eK := MulEquiv.ofBijective _ hK
  have _ : Group.FG (Monoid.Coprod H K) :=
    Group.fg_of_surjective (f := eK.symm.toMonoidHom) eK.symm.surjective
  exact Group.fg_of_surjective (Monoid.Coprod.fst_surjective (M := H) (N := K))

/-- Every free factor of a finitely generated group is finitely generated as a `Subgroup`. -/
theorem IsFreeFactor.fg [Group.FG G] (hH : Group.IsFreeFactor G H) : H.FG :=
  (Group.fg_iff_subgroup_fg H).mp hH.group_fg

/-- Every free factor of a free group is itself a free group. -/
theorem IsFreeFactor.isFreeGroup [IsFreeGroup G] (_hH : Group.IsFreeFactor G H) : IsFreeGroup H :=
  inferInstance

/-- Transport of `Group.IsFreeFactor` along a group isomorphism. -/
theorem IsFreeFactor.map_mulEquiv {G' : Type*} [Group G'] (hH : Group.IsFreeFactor G H)
    (e : G ≃* G') : Group.IsFreeFactor G' (H.map (e : G →* G')) := by
  obtain ⟨K, hK⟩ := Group.isFreeFactor_iff.mp hH
  exact Group.isFreeFactor_iff.mpr ⟨K.map (e : G →* G'), Monoid.Coprod.bijective_map_mulEquiv hK e⟩

/-- Isomorphism invariance of `Group.IsFreeFactor`. -/
theorem isFreeFactor_map_mulEquiv_iff {G' : Type*} [Group G'] (e : G ≃* G') :
    Group.IsFreeFactor G' (H.map (e : G →* G')) ↔ Group.IsFreeFactor G H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have h' := h.map_mulEquiv e.symm
  simpa only [Subgroup.map_map, ← MulEquiv.toMonoidHom_trans, MulEquiv.self_trans_symm,
    MulEquiv.toMonoidHom_refl, Subgroup.map_id] using h'

/-- Conjugating a free factor produces a free factor. -/
theorem IsFreeFactor.conj (hH : Group.IsFreeFactor G H) (g : G) :
    Group.IsFreeFactor G (H.map (MulAut.conj g : G →* G)) :=
  hH.map_mulEquiv (MulAut.conj g)

/-- Transitivity of free factors in `map P.subtype` form: if `A` is a free factor of `P` and `P`
is a free factor of `G`, then `A.map P.subtype` is a free factor of `G`. -/
theorem IsFreeFactor.map_subtype {P : Subgroup G} {A : Subgroup P}
    (hA : Group.IsFreeFactor P A) (hP : Group.IsFreeFactor G P) :
    Group.IsFreeFactor G (A.map P.subtype) := by
  obtain ⟨B, hAB⟩ := Group.isFreeFactor_iff.mp hA
  obtain ⟨Q, hPQ⟩ := Group.isFreeFactor_iff.mp hP
  let eAB := MulEquiv.ofBijective _ hAB
  let ePQ := MulEquiv.ofBijective _ hPQ
  let e1 : Monoid.Coprod (Monoid.Coprod A B) Q ≃* G :=
    (MulEquiv.coprodCongr eAB (MulEquiv.refl Q)).trans ePQ
  let e : Monoid.Coprod A (Monoid.Coprod B Q) ≃* G := coprodAssoc.trans e1
  let f : Monoid.Coprod B Q →* G := e.toMonoidHom.comp Monoid.Coprod.inr
  have hf_inj : Function.Injective f := e.injective.comp Monoid.Coprod.inr_injective
  let eA : A ≃* ↥(A.map P.subtype) := Subgroup.equivMapOfInjective A P.subtype P.subtype_injective
  let eK : Monoid.Coprod B Q ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun x y hxy ↦ hf_inj (congrArg Subtype.val hxy), f.rangeRestrict_surjective⟩
  refine Group.isFreeFactor_iff.mpr ⟨f.range,
    Monoid.Coprod.bijective_of_mulEquiv_congr e eA eK (fun a ↦ ?_) (fun _ ↦ rfl)⟩
  change e1 (coprodAssoc (Monoid.Coprod.inl a)) = (a : G)
  simp [e1, coprodAssoc, eAB, ePQ]

/-- Transitivity of free factors: if `A ≤ P`, `A.subgroupOf P` is a free factor of `P`, and `P` is
a free factor of `G`, then `A` is a free factor of `G`. -/
theorem IsFreeFactor.trans {A P : Subgroup G} (hAP : A ≤ P)
    (hA : Group.IsFreeFactor P (A.subgroupOf P)) (hP : Group.IsFreeFactor G P) :
    Group.IsFreeFactor G A := by
  simpa only [Subgroup.map_subgroupOf_eq_of_le hAP] using hA.map_subtype hP

/-- Every factor `A i` in an indexed internal free product is a free factor of `G`. -/
theorem IsFreeFactor.of_coprodI_bijective {ι : Type*} {A : ι → Subgroup G}
    (hA : Function.Bijective (Monoid.CoprodI.lift fun i ↦ (A i).subtype)) (i : ι) :
    Group.IsFreeFactor G (A i) :=
  Group.isFreeFactor_iff.mpr
    ⟨⨆ j : {j : ι // j ≠ i}, A j.val, Monoid.CoprodI.bijective_splitSingle hA i⟩

/-- For any subset `S` of indices in an indexed internal free product, the subgroup `⨆ i ∈ S, A i`
is a free factor of `G`. -/
theorem IsFreeFactor.iSup_mem_of_coprodI_bijective {ι : Type*} {A : ι → Subgroup G}
    (hA : Function.Bijective (Monoid.CoprodI.lift fun i ↦ (A i).subtype)) (S : Set ι) :
    Group.IsFreeFactor G (⨆ i ∈ S, A i) := by
  classical
  let J : Bool → Type _ := fun b ↦ if b then ↥S else ↥(Sᶜ)
  let eIdx : (Σ b : Bool, J b) ≃ ι :=
    { toFun := fun p ↦ match p with
        | ⟨true, x⟩ => x.val
        | ⟨false, x⟩ => x.val
      invFun := fun i ↦ if hi : i ∈ S then ⟨true, ⟨i, hi⟩⟩ else ⟨false, ⟨i, hi⟩⟩
      left_inv := fun p ↦ by
        rcases p with ⟨b, x⟩
        cases b with
        | true => simp [J, x.property]
        | false =>
          have hx : x.val ∉ S := x.property
          simp [J, hx]
      right_inv := fun i ↦ by by_cases hi : i ∈ S <;> simp [hi] }
  have hSig : Function.Bijective
      (Monoid.CoprodI.lift fun p : Σ b : Bool, J b ↦ (A (eIdx p)).subtype) :=
    Monoid.CoprodI.bijective_reindex hA eIdx
  have hOut : Function.Bijective
      (Monoid.CoprodI.lift fun b : Bool ↦ (⨆ d : J b, A (eIdx ⟨b, d⟩)).subtype) :=
    Monoid.CoprodI.bijective_sigma_outer hSig
  have hTrue : Group.IsFreeFactor G (⨆ d : J true, A (eIdx ⟨true, d⟩)) :=
    IsFreeFactor.of_coprodI_bijective hOut true
  have hEq : (⨆ d : J true, A (eIdx ⟨true, d⟩)) = ⨆ i ∈ S, A i := by
    rw [iSup_subtype']
    rfl
  rwa [hEq] at hTrue

/-- Any automorphism of a free factor `A ≤ G` extends to an automorphism of `G`. -/
theorem IsFreeFactor.exists_mulAut_restrict_eq {A : Subgroup G} (hA : Group.IsFreeFactor G A)
    (e : MulAut A) : ∃ φ : MulAut G, ∀ a : A, φ a = e a := by
  obtain ⟨K, hK⟩ := Group.isFreeFactor_iff.mp hA
  let eK := MulEquiv.ofBijective _ hK
  refine ⟨(eK.symm.trans (MulEquiv.coprodCongr e (MulEquiv.refl K))).trans eK, fun a ↦ ?_⟩
  change eK (MulEquiv.coprodCongr e (MulEquiv.refl K) (eK.symm (a : G))) = (e a : G)
  have hsym : eK.symm (a : G) = Monoid.Coprod.inl a := by
    apply eK.injective
    simp [eK]
  rw [hsym]
  simp [eK]

end FreeFactorAPI

end Group

/-! ### 3. Rank Additivity, Monotonicity, and Equal-Rank Transitivity in Free Groups -/

namespace IsFreeGroup

/-- Canonical isomorphism `FreeGroup (α ⊕ β) ≃* FreeGroup α ∗ FreeGroup β`. -/
def freeGroupSumEquivCoprod (α β : Type*) :
    FreeGroup (α ⊕ β) ≃* Monoid.Coprod (FreeGroup α) (FreeGroup β) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift (Sum.elim (fun a ↦ Monoid.Coprod.inl (FreeGroup.of a))
      (fun b ↦ Monoid.Coprod.inr (FreeGroup.of b))))
    (Monoid.Coprod.lift (FreeGroup.map Sum.inl) (FreeGroup.map Sum.inr))
    (FreeGroup.ext_hom _ _ fun s ↦ by
      cases s with
      | inl a => simp
      | inr b => simp)
    (Monoid.Coprod.hom_ext
      (FreeGroup.ext_hom _ _ fun a ↦ by simp)
      (FreeGroup.ext_hom _ _ fun b ↦ by simp))

@[simp]
theorem freeGroupSumEquivCoprod_apply_map_inl {α β : Type*} (u : FreeGroup α) :
    freeGroupSumEquivCoprod α β (FreeGroup.map Sum.inl u) = Monoid.Coprod.inl u := by
  have h : (freeGroupSumEquivCoprod α β).toMonoidHom.comp (FreeGroup.map Sum.inl) =
      Monoid.Coprod.inl :=
    FreeGroup.ext_hom _ _ fun a ↦ by simp [freeGroupSumEquivCoprod]
  exact DFunLike.congr_fun h u

/-- Any two finitely generated free groups of the same rank are isomorphic. -/
theorem nonempty_mulEquiv_of_rank_eq {G H : Type*} [Group G] [Group H]
    [IsFreeGroup G] [IsFreeGroup H] [Group.FG G] [Group.FG H]
    (hr : Group.rank G = Group.rank H) : Nonempty (G ≃* H) := by
  have _ : Finite (Generators G) := IsFreeGroup.finite_generators
  have _ : Finite (Generators H) := IsFreeGroup.finite_generators
  have hcard : Nat.card (Generators G) = Nat.card (Generators H) := by
    rw [← IsFreeGroup.rank_eq_card_generators G, ← IsFreeGroup.rank_eq_card_generators H, hr]
  obtain ⟨e⟩ := Finite.card_eq.mp hcard
  exact ⟨((IsFreeGroup.toFreeGroup G).trans (FreeGroup.freeGroupCongr e)).trans
    (IsFreeGroup.toFreeGroup H).symm⟩

/-- Rank additivity for free products of finitely generated free groups. -/
theorem rank_coprod_eq (A B : Type*) [Group A] [Group B]
    [IsFreeGroup A] [IsFreeGroup B] [Group.FG A] [Group.FG B] :
    Group.rank (Monoid.Coprod A B) = Group.rank A + Group.rank B := by
  obtain ⟨eA⟩ := nonempty_mulEquiv_of_rank_eq (G := A) (H := FreeGroup (Fin (Group.rank A)))
    (by rw [FreeGroup.rank_eq_card, Nat.card_fin])
  obtain ⟨eB⟩ := nonempty_mulEquiv_of_rank_eq (G := B) (H := FreeGroup (Fin (Group.rank B)))
    (by rw [FreeGroup.rank_eq_card, Nat.card_fin])
  let e : Monoid.Coprod A B ≃* FreeGroup (Fin (Group.rank A + Group.rank B)) :=
    ((MulEquiv.coprodCongr eA eB).trans (freeGroupSumEquivCoprod _ _).symm).trans
      (FreeGroup.freeGroupCongr finSumFinEquiv)
  have _ : Monoid.FG A := Group.fg_iff_monoid_fg.mp inferInstance
  have _ : Monoid.FG B := Group.fg_iff_monoid_fg.mp inferInstance
  have _ : Group.FG (Monoid.Coprod A B) := Group.fg_iff_monoid_fg.mpr inferInstance
  rw [Group.rank_congr e, FreeGroup.rank_eq_card, Nat.card_fin]

/-- **Rank monotonicity for free factors of free groups**: if `H` is a free factor of a finitely
generated free group `G`, then `Group.rank H ≤ Group.rank G`. -/
theorem rank_le_of_isFreeFactor {G : Type*} [Group G] [IsFreeGroup G] [Group.FG G]
    {H : Subgroup G} [Group.FG H] (hH : Group.IsFreeFactor G H) :
    Group.rank H ≤ Group.rank G := by
  obtain ⟨K, hK⟩ := Group.isFreeFactor_iff.mp hH
  let eK := MulEquiv.ofBijective _ hK
  have _ : Group.FG (Monoid.Coprod H K) :=
    Group.fg_of_surjective (f := eK.symm.toMonoidHom) eK.symm.surjective
  have _ : Group.FG K := Group.fg_of_surjective (Monoid.Coprod.snd_surjective (M := H) (N := K))
  have _ : IsFreeGroup H := inferInstance
  have _ : IsFreeGroup K := inferInstance
  have hr : Group.rank G = Group.rank H + Group.rank K := by
    rw [← Group.rank_congr eK, rank_coprod_eq H K]
  omega

/-- **Rank equality criterion for free factors of free groups**: if a free factor `H` of a
finitely generated free group `G` has the same rank as `G`, then `H = ⊤`. -/
theorem eq_top_of_isFreeFactor_of_rank_eq {G : Type*} [Group G] [IsFreeGroup G] [Group.FG G]
    {H : Subgroup G} [Group.FG H] (hH : Group.IsFreeFactor G H)
    (hr : Group.rank H = Group.rank G) : H = ⊤ := by
  obtain ⟨K, hK⟩ := Group.isFreeFactor_iff.mp hH
  let eK := MulEquiv.ofBijective _ hK
  have _ : Group.FG (Monoid.Coprod H K) :=
    Group.fg_of_surjective (f := eK.symm.toMonoidHom) eK.symm.surjective
  have _ : Group.FG K := Group.fg_of_surjective (Monoid.Coprod.snd_surjective (M := H) (N := K))
  have _ : IsFreeGroup H := inferInstance
  have _ : IsFreeGroup K := inferInstance
  have hrG : Group.rank G = Group.rank H + Group.rank K := by
    rw [← Group.rank_congr eK, rank_coprod_eq H K]
  have hK0 : Group.rank K = 0 := by omega
  have _ : Subsingleton K := Group.rank_eq_zero_iff.mp hK0
  have hKbot : K = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : K) 1)
  have hsup := Monoid.Coprod.bijective_sup_eq_top hK
  simpa only [hKbot, sup_bot_eq] using hsup

/-- **Equal-rank free-factor transitivity**: if `A` and `B` are free factors of a finitely
generated free group `G` with `Group.rank A = Group.rank B`, then there is an automorphism of `G`
mapping `A` onto `B`. -/
theorem exists_mulAut_map_eq_of_isFreeFactor {G : Type u} [Group G] [IsFreeGroup G]
    [Group.FG G] {A B : Subgroup G} (hA : Group.IsFreeFactor G A)
    (hB : Group.IsFreeFactor G B) [Group.FG A] [Group.FG B]
    (hr : Group.rank A = Group.rank B) :
    ∃ φ : MulAut G, A.map φ.toMonoidHom = B := by
  obtain ⟨K, hAK⟩ := Group.isFreeFactor_iff.mp hA
  obtain ⟨L, hBL⟩ := Group.isFreeFactor_iff.mp hB
  let eAK := MulEquiv.ofBijective _ hAK
  let eBL := MulEquiv.ofBijective _ hBL
  have _ : Group.FG (Monoid.Coprod A K) :=
    Group.fg_of_surjective (f := eAK.symm.toMonoidHom) eAK.symm.surjective
  have _ : Group.FG (Monoid.Coprod B L) :=
    Group.fg_of_surjective (f := eBL.symm.toMonoidHom) eBL.symm.surjective
  have _ : Group.FG K := Group.fg_of_surjective (Monoid.Coprod.snd_surjective (M := A) (N := K))
  have _ : Group.FG L := Group.fg_of_surjective (Monoid.Coprod.snd_surjective (M := B) (N := L))
  have _ : IsFreeGroup A := inferInstance
  have _ : IsFreeGroup B := inferInstance
  have _ : IsFreeGroup K := inferInstance
  have _ : IsFreeGroup L := inferInstance
  have hrK : Group.rank K = Group.rank L := by
    have h1 : Group.rank G = Group.rank A + Group.rank K := by
      rw [← Group.rank_congr eAK, rank_coprod_eq A K]
    have h2 : Group.rank G = Group.rank B + Group.rank L := by
      rw [← Group.rank_congr eBL, rank_coprod_eq B L]
    omega
  obtain ⟨eAB⟩ := nonempty_mulEquiv_of_rank_eq hr
  obtain ⟨eKL⟩ := nonempty_mulEquiv_of_rank_eq hrK
  let φ : MulAut G :=
    (eAK.symm.trans (MulEquiv.coprodCongr eAB eKL)).trans eBL
  refine ⟨φ, ?_⟩
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hsym : eAK.symm a = Monoid.Coprod.inl ⟨a, ha⟩ := by
      apply eAK.injective; simp [eAK]
    change eBL (MulEquiv.coprodCongr eAB eKL (eAK.symm a)) ∈ B
    rw [hsym]
    have hcomp : MulEquiv.coprodCongr eAB eKL (Monoid.Coprod.inl ⟨a, ha⟩) =
        Monoid.Coprod.inl (eAB ⟨a, ha⟩) := by simp
    rw [hcomp]
    change (eAB ⟨a, ha⟩ : G) ∈ B
    exact (eAB ⟨a, ha⟩).property
  · intro hx
    refine ⟨(eAB.symm ⟨x, hx⟩ : G), (eAB.symm ⟨x, hx⟩).property, ?_⟩
    have hsym : eAK.symm ((eAB.symm ⟨x, hx⟩ : A) : G) =
        Monoid.Coprod.inl (eAB.symm ⟨x, hx⟩) := by
      apply eAK.injective; simp [eAK]
    change eBL (MulEquiv.coprodCongr eAB eKL (eAK.symm _)) = x
    rw [hsym]
    have hcomp : MulEquiv.coprodCongr eAB eKL (Monoid.Coprod.inl (eAB.symm ⟨x, hx⟩)) =
        Monoid.Coprod.inl ⟨x, hx⟩ := by simp
    rw [hcomp]
    rfl

/-- Extending an automorphism of a free factor `A` of a group `G` to an automorphism of `G`. -/
theorem exists_mulAut_restrict_eq_of_isFreeFactor {G : Type u} [Group G]
    {A : Subgroup G} (hA : Group.IsFreeFactor G A) (e : MulAut A) :
    ∃ φ : MulAut G, ∀ a : A, φ a = e a :=
  hA.exists_mulAut_restrict_eq e

end IsFreeGroup

end
