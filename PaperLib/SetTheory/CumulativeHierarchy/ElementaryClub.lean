/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.IteratedProperForcing.CountableClub
public import PaperLib.SetTheory.CumulativeHierarchy.ElementarySubmodel

import Mathlib.ModelTheory.Skolem

/-!
# Countable Elementary Submodel Clubs and Embeddings into $H(\Omega)$

This module bridges club and stationary filter combinatorics on $[X]^{\le\omega}$
(`Set.CountableSubset`) with first-order elementary submodels `ℰ ≺ M`
(`ZFSet.IsElementarySubmodel`) in the language `FirstOrder.Language.setTheory` ($\mathcal{L}_\in$).

## Main definitions

* `ZFSet.ofCountableSubset`: extracts the ZFC set `M.sep (· ∈ a)` determined by
  `a : Set.CountableSubset M.toSubstructure`.
* `ZFSet.toCountableSubset`: converts a countable $\mathcal{L}_\in$-elementary substructure `S` of
  `M.toSubstructure` into an element of `Set.CountableSubset M.toSubstructure`.

## Main results

* **Counting and substructure bridge**: `ZFSet.ofCountableSubset_def`,
  `ZFSet.mem_ofCountableSubset_iff`, `ZFSet.ofCountableSubset_subset`,
  `ZFSet.ofCountableSubset_mono`, `ZFSet.submodelSubstructure_ofCountableSubset_mem_iff`,
  `ZFSet.card_ofCountableSubset_le_aleph0`, `ZFSet.toCountableSubset_def`,
  `ZFSet.mem_toCountableSubset_iff`, `ZFSet.ofCountableSubset_toCountableSubset_eq`, and
  `ZFSet.isElementarySubmodel_ofCountableSubset_toCountableSubset`.
* **Countable elementary submodel clubs**: `ZFSet.isClub_isElementarySubmodel` (for any infinite
  `M : ZFSet.{u}` and countable seed `s`), `ZFSet.isClub_isElementarySubmodel_hereditarilyLt`
  (specialized to `H_ Θ` for `ℵ₀ ≤ Θ`), stationary intersection preservation
  (`ZFSet.isStationary_inter_isElementarySubmodel_hereditarilyLt`), and membership-fiber separation
  closure `ZFSet.IsElementarySubmodel.sep_mem_mem`.
* **Canonical embeddings into regular $H(\Omega)$**: powerset closure under a cardinal bound
  (`ZFSet.powerset_mem_hereditarilyLt_of_pow_card_lt`) and embedding any `X : Type u` onto a set
  `X_zf ∈ H_ Ω` with `powerset X_zf ∈ H_ Ω` for a regular cardinal `Ω > ℵ₀`
  (`ZFSet.exists_regular_hereditarilyLt_embedding`).
* **Examples on $H(\aleph_1)$**: countable elementary submodels of `H_ ℵ₁` containing `∅` and `ω`
  (`ZFSet.exists_countable_isElementarySubmodel_aleph_one`), and failure of both $\omega$-chain
  closure and cofinality for finite subsets of `(H_ ℵ₁).toSubstructure`
  (`ZFSet.not_isClub_finite_ofCountableSubset_aleph_one`).

## Implementation notes

* `ZFSet.isClub_isElementarySubmodel` proves $\omega$-chain closure by applying the Tarski–Vaught
  criterion (`FirstOrder.Language.Substructure.isElementary_of_exists`) to a common upper stage
  `Finset.univ.sup ks` along the chain, and proves cofinality via downward Löwenheim–Skolem
  (`FirstOrder.Language.exists_elementarySubstructure_card_eq` from `Mathlib.ModelTheory.Skolem`).
* `ZFSet.exists_regular_hereditarilyLt_embedding` takes the successor regular cardinal
  `Ω = Order.succ (max ℵ₀ (2 ^ #X))` and realizes `X` on the von Neumann initial ordinal
  `(#X).ord.toZFSet`.

## References

* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  doi:10.1007/3-540-44761-x, ISBN 978-3-540-44085-7.
* L. Soukup, *Elementary submodels in infinite combinatorics*, Discrete Mathematics **311**
  (2011), 1585–1598, doi:10.1016/j.disc.2011.01.025.
* S. Shelah, *Proper and Improper Forcing*, 2nd ed., Springer-Verlag, Berlin, 1998,
  doi:10.1007/978-3-662-12831-2, ISBN 978-3-540-51700-9.
* Tanmay Inamdar, *A Ramsey theorem for the reals*, arXiv:2405.18431 (2024) (source licensed
  under CC BY 4.0).

## Tags

set theory, elementary submodel, club, stationary set, hereditarily smaller sets,
Lowenheim-Skolem
-/

public section

universe u

namespace ZFSet

open FirstOrder FirstOrder.Language Cardinal Set

/-! ### 1. Counting and substructure bridge -/

section SubstructureBridge

/-- Extracts the ZFC set `M.sep (· ∈ a)` corresponding to `a : CountableSubset M.toSubstructure`.
-/
noncomputable def ofCountableSubset (M : ZFSet.{u}) (a : CountableSubset M.toSubstructure) :
    ZFSet.{u} :=
  M.sep fun z ↦ ∃ hz : z ∈ M.toSubstructure, ⟨z, hz⟩ ∈ a

/-- Definitional unfolding of `ZFSet.ofCountableSubset`. -/
theorem ofCountableSubset_def (M : ZFSet.{u}) (a : CountableSubset M.toSubstructure) :
    ofCountableSubset M a =
      M.sep fun z ↦ ∃ hz : z ∈ M.toSubstructure, ⟨z, hz⟩ ∈ a := by
  rfl

/-- Membership characterization for `ZFSet.ofCountableSubset`. -/
@[simp, grind =]
theorem mem_ofCountableSubset_iff {M : ZFSet.{u}} {a : CountableSubset M.toSubstructure}
    {x : ZFSet.{u}} :
    x ∈ ofCountableSubset M a ↔ ∃ hx : x ∈ M.toSubstructure, ⟨x, hx⟩ ∈ a := by
  rw [ofCountableSubset_def, mem_sep]
  exact ⟨And.right, fun h ↦ ⟨mem_toSubstructure_iff.mp h.1, h⟩⟩

/-- Every `ofCountableSubset M a` is a subset of `M`. -/
theorem ofCountableSubset_subset {M : ZFSet.{u}} (a : CountableSubset M.toSubstructure) :
    ofCountableSubset M a ⊆ M :=
  ofCountableSubset_def M a ▸ sep_subset

/-- `ofCountableSubset M` is monotone with respect to inclusion on
`CountableSubset M.toSubstructure`. -/
theorem ofCountableSubset_mono (M : ZFSet.{u}) : Monotone (ofCountableSubset M) :=
  fun _ _ hab _ hx ↦
    let ⟨hxM, hxa⟩ := mem_ofCountableSubset_iff.mp hx
    mem_ofCountableSubset_iff.mpr ⟨hxM, hab hxa⟩

/-- Membership of `x : M.toSubstructure` in `submodelSubstructure M (ofCountableSubset M a)` agrees
with membership in `a`. -/
theorem submodelSubstructure_ofCountableSubset_mem_iff {M : ZFSet.{u}}
    {a : CountableSubset M.toSubstructure} {x : M.toSubstructure} :
    x ∈ submodelSubstructure M (ofCountableSubset M a) ↔ x ∈ a := by
  rw [mem_submodelSubstructure_iff, mem_ofCountableSubset_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨x.property, hx⟩⟩

/-- Every `ofCountableSubset M a` has cardinality at most `ℵ₀`. -/
theorem card_ofCountableSubset_le_aleph0 {M : ZFSet.{u}} (a : CountableSubset M.toSubstructure) :
    (ofCountableSubset M a).card ≤ Cardinal.aleph0 := by
  have heq : #(ofCountableSubset M a : Type (u + 1)) = #a :=
    Cardinal.mk_congr
      { toFun := fun x ↦ ⟨⟨x.val, (mem_ofCountableSubset_iff.mp x.property).1⟩,
          (mem_ofCountableSubset_iff.mp x.property).2⟩
        invFun := fun y ↦
          ⟨y.val.val, mem_ofCountableSubset_iff.mpr ⟨y.val.property, y.property⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hle : #(ofCountableSubset M a : Type (u + 1)) ≤ Cardinal.aleph0.{u + 1} :=
    heq.symm ▸ Cardinal.mk_le_aleph0
  rwa [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_le] at hle

/-- Converts a countable elementary substructure `S` of `M.toSubstructure` into an element of
`CountableSubset M.toSubstructure`. -/
def toCountableSubset {M : ZFSet.{u}}
    (S : Language.setTheory.ElementarySubstructure M.toSubstructure) [Countable S] :
    CountableSubset M.toSubstructure :=
  ⟨{x : M.toSubstructure | x ∈ S},
    Set.countable_coe_iff.mp (Countable.of_equiv (S : Type (u + 1))
      ⟨fun x ↦ ⟨x.val, x.property⟩, fun x ↦ ⟨x.val, x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)⟩

/-- Definitional unfolding of `ZFSet.toCountableSubset`. -/
theorem toCountableSubset_def {M : ZFSet.{u}}
    (S : Language.setTheory.ElementarySubstructure M.toSubstructure) [Countable S] :
    toCountableSubset S =
      ⟨{x : M.toSubstructure | x ∈ S},
        Set.countable_coe_iff.mp (Countable.of_equiv (S : Type (u + 1))
          ⟨fun x ↦ ⟨x.val, x.property⟩, fun x ↦ ⟨x.val, x.property⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩)⟩ := by
  rfl

/-- Membership characterization for `ZFSet.toCountableSubset`. -/
@[simp, grind =]
theorem mem_toCountableSubset_iff {M : ZFSet.{u}}
    (S : Language.setTheory.ElementarySubstructure M.toSubstructure) [Countable S]
    {x : M.toSubstructure} :
    x ∈ toCountableSubset S ↔ x ∈ S := by
  rw [toCountableSubset_def, CountableSubset.mem_mk]; rfl

/-- Converting a countable elementary substructure `S` to `CountableSubset` and back to `ZFSet`
recovers `ofElementarySubstructure S`. -/
theorem ofCountableSubset_toCountableSubset_eq {M : ZFSet.{u}}
    (S : Language.setTheory.ElementarySubstructure M.toSubstructure) [Countable S] :
    ofCountableSubset M (toCountableSubset S) = ofElementarySubstructure S := by
  ext z; simp

/-- For every countable elementary substructure `S` of `M.toSubstructure`,
`ofCountableSubset M (toCountableSubset S)` is an elementary submodel of `M`. -/
theorem isElementarySubmodel_ofCountableSubset_toCountableSubset {M : ZFSet.{u}}
    (S : Language.setTheory.ElementarySubstructure M.toSubstructure) [Countable S] :
    IsElementarySubmodel (ofCountableSubset M (toCountableSubset S)) M :=
  (ofCountableSubset_toCountableSubset_eq S).symm ▸ isElementarySubmodel_ofElementarySubstructure S

end SubstructureBridge

/-! ### 2. Countable elementary submodel club theorems -/

section ElementaryClubs

/-- **Club of Countable Elementary Submodels**: for any infinite `M : ZFSet.{u}` (`ℵ₀ ≤ M.card`)
and any countable `s : Set M.toSubstructure`, the family of countable subsets `a` whose associated
ZFC set `ofCountableSubset M a` is an elementary submodel of `M` containing `s` is a club in
`CountableSubset M.toSubstructure`. -/
theorem isClub_isElementarySubmodel {M : ZFSet.{u}} (hM : Cardinal.aleph0 ≤ M.card)
    {s : Set M.toSubstructure} (hs : s.Countable) :
    CountableSubset.IsClub
      {a : CountableSubset M.toSubstructure |
        IsElementarySubmodel (ofCountableSubset M a) M ∧ s ⊆ (a : Set M.toSubstructure)} := by
  constructor
  · -- Step 1: Verify ω-chain closure via Tarski–Vaught at a common upper stage `N`.
    intro f hf hmem
    have helem : ∀ n, IsElementarySubmodel (ofCountableSubset M (f n)) M := fun n ↦ (hmem n).1
    refine ⟨isElementarySubmodel_iff.mpr ⟨ofCountableSubset_subset _,
      Substructure.isElementary_of_exists _ fun n φ x b hφ ↦ ?_⟩,
      (hmem 0).2.trans (CountableSubset.le_omegaSup f 0)⟩
    choose ks hks using fun j : Fin n ↦ CountableSubset.mem_omegaSup_iff.mp
      (submodelSubstructure_ofCountableSubset_mem_iff.mp (x j).property)
    let N : ℕ := Finset.univ.sup ks
    have hN : ∀ j : Fin n, ks j ≤ N := fun j ↦ Finset.le_sup (Finset.mem_univ j)
    let E := (helem N).toElementarySubstructure
    let xE : Fin n → E := fun j ↦
      ⟨(x j).val, submodelSubstructure_ofCountableSubset_mem_iff.mpr (hf (hN j) (hks j))⟩
    have hx_eq : E.subtype ∘ xE =
        ((↑) : submodelSubstructure M (ofCountableSubset M (CountableSubset.omegaSup f)) →
          M.toSubstructure) ∘ x := rfl
    have hexM : φ.ex.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ xE) :=
      BoundedFormula.realize_ex.mpr ⟨b, by
        rw [hx_eq]; rwa [Subsingleton.elim (E.subtype ∘ Empty.elim) default]⟩
    obtain ⟨c, hc⟩ :=
      BoundedFormula.realize_ex.mp ((E.subtype.map_boundedFormula φ.ex Empty.elim xE).mp hexM)
    have hcM := (E.subtype.map_boundedFormula φ Empty.elim (Fin.snoc xE c)).mpr hc
    rw [Fin.comp_snoc, hx_eq] at hcM
    have hc_mem :
        c.val ∈ submodelSubstructure M (ofCountableSubset M (CountableSubset.omegaSup f)) :=
      submodelSubstructure_ofCountableSubset_mem_iff.mpr
        (CountableSubset.le_omegaSup f N
          (submodelSubstructure_ofCountableSubset_mem_iff.mp c.property))
    exact ⟨⟨c.val, hc_mem⟩, by rwa [Subsingleton.elim default (E.subtype ∘ Empty.elim)]⟩
  · -- Step 2: Verify cofinality via downward Löwenheim–Skolem over `a ∪ s`.
    intro a
    let t : Set M.toSubstructure := (a : Set M.toSubstructure) ∪ s
    have ht : t.Countable := (CountableSubset.countable_coe a).union hs
    have h1 : Cardinal.aleph0 ≤ Cardinal.lift.{u + 1, u} Cardinal.aleph0 := by
      rw [Cardinal.lift_aleph0]
    have h2 : Cardinal.lift.{u + 1} #t ≤
        Cardinal.lift.{u + 1} (Cardinal.lift.{u + 1, u} Cardinal.aleph0) := by
      rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.lift_aleph0]
      have : Countable t := ht.to_subtype
      exact Cardinal.mk_le_aleph0
    have h3 : Cardinal.lift.{u + 1} Language.setTheory.card ≤
        Cardinal.lift.{0} (Cardinal.lift.{u + 1, u} Cardinal.aleph0) := by
      rw [setTheory.card_eq_one, Cardinal.lift_one, Cardinal.lift_id'.{0, u + 1}]
      exact Cardinal.one_le_aleph0.trans h1
    have h4 : Cardinal.lift.{u + 1} (Cardinal.lift.{u + 1, u} Cardinal.aleph0) ≤
        Cardinal.lift.{u + 1} #(M.toSubstructure) := by
      rw [cardinalMk_toSubstructure, Cardinal.lift_id, Cardinal.lift_id, Cardinal.lift_le]
      exact hM
    obtain ⟨S, htS, hScard⟩ := FirstOrder.Language.exists_elementarySubstructure_card_eq
      Language.setTheory t (Cardinal.lift.{u + 1, u} Cardinal.aleph0) h1 h2 h3 h4
    rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.lift_aleph0] at hScard
    have : Countable S := Cardinal.mk_le_aleph0_iff.mp hScard.le
    refine ⟨toCountableSubset S,
      ⟨isElementarySubmodel_ofCountableSubset_toCountableSubset S, fun z hz ↦
        (mem_toCountableSubset_iff S).mpr (htS (Set.mem_union_right _ hz))⟩,
      fun z hz ↦ (mem_toCountableSubset_iff S).mpr (htS (Set.mem_union_left _ hz))⟩

/-- **Club of Countable Elementary Submodels of $H(\Theta)$**: when `ℵ₀ ≤ Θ`, for any countable
`seed ⊆ H_ Θ`, the family of `a : CountableSubset (H_ Θ).toSubstructure` such that
`ofCountableSubset (H_ Θ) a ≺ H_ Θ` and `seed ⊆ ofCountableSubset (H_ Θ) a` is a club in
`CountableSubset (H_ Θ).toSubstructure`. -/
theorem isClub_isElementarySubmodel_hereditarilyLt {Θ : Cardinal.{u}}
    (hΘ : Cardinal.aleph0 ≤ Θ) {seed : Set ZFSet.{u}} (hsub : seed ⊆ H_ Θ)
    (hcnt : seed.Countable) :
    CountableSubset.IsClub
      {a : CountableSubset (H_ Θ).toSubstructure |
        IsElementarySubmodel (ofCountableSubset (H_ Θ) a) (H_ Θ) ∧
          ∀ x ∈ seed, x ∈ ofCountableSubset (H_ Θ) a} := by
  let s : Set (H_ Θ).toSubstructure := {y : (H_ Θ).toSubstructure | y.val ∈ seed}
  have hs : s.Countable := hcnt.preimage Subtype.coe_injective
  have hHcard : Cardinal.aleph0 ≤ (H_ Θ).card :=
    card_hereditarilyLt_aleph0.symm.trans_le (card_mono (hereditarilyLt_mono hΘ))
  have heq :
      {a : CountableSubset (H_ Θ).toSubstructure |
        IsElementarySubmodel (ofCountableSubset (H_ Θ) a) (H_ Θ) ∧
          s ⊆ (a : Set (H_ Θ).toSubstructure)} =
      {a : CountableSubset (H_ Θ).toSubstructure |
        IsElementarySubmodel (ofCountableSubset (H_ Θ) a) (H_ Θ) ∧
          ∀ x ∈ seed, x ∈ ofCountableSubset (H_ Θ) a} := by
    ext a
    refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
    · exact mem_ofCountableSubset_iff.mpr
        ⟨mem_toSubstructure_iff.mpr (hsub hx), h (show ⟨x, hsub hx⟩ ∈ s from hx)⟩
    · obtain ⟨_, hya⟩ := mem_ofCountableSubset_iff.mp (h y.val hy)
      exact hya
  exact heq ▸ isClub_isElementarySubmodel hHcard hs

/-- Intersecting any stationary family in `CountableSubset (H_ Θ).toSubstructure` (`ℵ₀ ≤ Θ`)
with the club of countable elementary submodels containing a countable `seed ⊆ H_ Θ` preserves
stationarity. -/
theorem isStationary_inter_isElementarySubmodel_hereditarilyLt {Θ : Cardinal.{u}}
    (hΘ : Cardinal.aleph0 ≤ Θ) {seed : Set ZFSet.{u}} (hsub : seed ⊆ H_ Θ)
    (hcnt : seed.Countable)
    {𝒮 : Set (CountableSubset (H_ Θ).toSubstructure)} (h𝒮 : CountableSubset.IsStationary 𝒮) :
    CountableSubset.IsStationary
      (𝒮 ∩ {a : CountableSubset (H_ Θ).toSubstructure |
        IsElementarySubmodel (ofCountableSubset (H_ Θ) a) (H_ Θ) ∧
          ∀ x ∈ seed, x ∈ ofCountableSubset (H_ Θ) a}) :=
  h𝒮.inter_isClub (isClub_isElementarySubmodel_hereditarilyLt hΘ hsub hcnt)

/-- When `A, y ∈ ℰ ≺ H_ Θ`, the subfamily `A.sep (fun z ↦ y ∈ z)` belongs to `ℰ`. -/
theorem IsElementarySubmodel.sep_mem_mem {Θ : Cardinal.{u}} {ℰ A y : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hA : A ∈ ℰ) (hy : y ∈ ℰ) :
    A.sep (fun z ↦ y ∈ z) ∈ ℰ := by
  refine hℰ.sep_mem_of_definable hA (definable_of_iff (fun v ↦ ?_) (definable_exists
    (definable_and (definable_coe_eq_const (Fin.last 1) (hℰ.subset hy) hy)
      (definable_mem (Fin.last 1) (Fin.castSucc 0)))))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨_, hw, hmem⟩ ↦ hw ▸ hmem, fun hyv ↦ ⟨⟨y, hℰ.subset hy⟩, rfl, hyv⟩⟩

end ElementaryClubs

/-! ### 3. Canonical embeddings into regular $H(\Omega)$ -/

section RegularEmbeddings

/-- When `ℵ₀ ≤ Θ`, `x ∈ H_ Θ`, and `(2 : Cardinal.{u}) ^ x.card < Θ`, the powerset `powerset x`
belongs to `H_ Θ`. -/
theorem powerset_mem_hereditarilyLt_of_pow_card_lt {Θ : Cardinal.{u}}
    (hΘ : Cardinal.aleph0 ≤ Θ) {x : ZFSet.{u}} (hx : x ∈ H_ Θ)
    (hpow : (2 : Cardinal.{u}) ^ x.card < Θ) : powerset x ∈ H_ Θ := by
  rw [mem_hereditarilyLt_iff, transitiveClosure_powerset]
  refine card_union_le.trans_lt (Cardinal.add_lt_of_lt hΘ ?_ (mem_hereditarilyLt_iff.mp hx))
  rw [card_powerset]
  exact hpow

/-- **Canonical Embedding into Regular $H(\Omega)$**: every type `X : Type u` embeds onto a set
`X_zf ∈ H_ Ω` for a regular cardinal `Ω > ℵ₀` such that `powerset X_zf ∈ H_ Ω` as well. -/
theorem exists_regular_hereditarilyLt_embedding (X : Type u) :
    ∃ (Ω : Cardinal.{u}) (X_zf : ZFSet.{u}) (e : X ↪ ZFSet.{u}),
      Cardinal.aleph0 < Ω ∧ Ω.IsRegular ∧ X_zf ∈ H_ Ω ∧ powerset X_zf ∈ H_ Ω ∧
        (∀ x : X, e x ∈ X_zf) ∧ (∀ z ∈ X_zf, ∃ x : X, e x = z) := by
  -- Step 1: Take regular `Ω = (max ℵ₀ (2 ^ #X))⁺` so `X_zf = (#X).ord` and `𝒫(X_zf)` lie in `H_ Ω`.
  let μ : Cardinal.{u} := max Cardinal.aleph0 ((2 : Cardinal.{u}) ^ #X)
  let Ω : Cardinal.{u} := Order.succ μ
  have hμ_aleph0 : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hΩ_aleph0 : Cardinal.aleph0 < Ω := hμ_aleph0.trans_lt (Order.lt_succ μ)
  have hΩ_reg : Ω.IsRegular := Cardinal.isRegular_succ hμ_aleph0
  have hpow_lt : (2 : Cardinal.{u}) ^ #X < Ω := (le_max_right _ _).trans_lt (Order.lt_succ μ)
  have hX_lt : #X < Ω := (Cardinal.cantor #X).trans hpow_lt
  let X_zf : ZFSet.{u} := (#X).ord.toZFSet
  have hX_zf_H : X_zf ∈ H_ Ω := by
    rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet,
      Cardinal.card_ord]
    exact hX_lt
  have hpow_H : powerset X_zf ∈ H_ Ω := by
    refine powerset_mem_hereditarilyLt_of_pow_card_lt hΩ_aleph0.le hX_zf_H ?_
    rwa [Ordinal.card_toZFSet, Cardinal.card_ord]
  -- Step 2: Transport a bijection `X ≃ (#X).ord.ToType` into an embedding `e : X ↪ ZFSet`.
  have hmk : #X = #(#X).ord.ToType := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  obtain ⟨σ⟩ := Cardinal.eq.mp hmk
  let e : X ↪ ZFSet.{u} :=
    { toFun := fun x ↦ ((σ x).toOrd : Ordinal.{u}).toZFSet
      inj' := fun _ _ h ↦
        σ.injective (Ordinal.ToType.mk.symm.injective
          (Subtype.ext (Ordinal.toZFSet_injective h))) }
  refine ⟨Ω, X_zf, e, hΩ_aleph0, hΩ_reg, hX_zf_H, hpow_H, ?_, ?_⟩
  · intro x
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (σ x).toOrd.property
  · intro z hz
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    let i : (#X).ord.ToType := Ordinal.ToType.mk ⟨α, hα⟩
    refine ⟨σ.symm i, ?_⟩
    change ((σ (σ.symm i)).toOrd : Ordinal.{u}).toZFSet = α.toZFSet
    rw [σ.apply_symm_apply]
    exact congrArg Ordinal.toZFSet
      (congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨α, hα⟩))

end RegularEmbeddings

/-! ### 4. Examples on $H(\aleph_1)$ -/

section Examples

/-- There exists a countable elementary submodel of `H_ ℵ₁` containing both `∅` and `ω`. -/
theorem exists_countable_isElementarySubmodel_aleph_one :
    ∃ a : CountableSubset (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure,
      IsElementarySubmodel (ofCountableSubset (H_ (Cardinal.aleph 1)) a)
        (H_ (Cardinal.aleph 1)) ∧
        (∅ : ZFSet.{u}) ∈ ofCountableSubset (H_ (Cardinal.aleph 1)) a ∧
        (Ordinal.omega0 : Ordinal.{u}).toZFSet ∈
          ofCountableSubset (H_ (Cardinal.aleph 1)) a := by
  let seed : Set ZFSet.{u} := {∅, (Ordinal.omega0 : Ordinal.{u}).toZFSet}
  have hΘ : Cardinal.aleph0 ≤ (Cardinal.aleph 1 : Cardinal.{u}) := Cardinal.aleph0_lt_aleph_one.le
  have hsub : seed ⊆ H_ (Cardinal.aleph 1 : Cardinal.{u}) := fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact empty_mem_hereditarilyLt hΘ
    · rw [Set.mem_singleton_iff.mp hz']
      change (Ordinal.omega0 : Ordinal.{u}).toZFSet ∈ H_ (Cardinal.aleph 1 : Cardinal.{u})
      rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet,
        Ordinal.card_omega0]
      exact Cardinal.aleph0_lt_aleph_one
  have hcnt : seed.Countable := (Set.countable_singleton _).insert _
  obtain ⟨a, ha_elem, ha_seed⟩ :=
    (isClub_isElementarySubmodel_hereditarilyLt hΘ hsub hcnt).nonempty
  exact ⟨a, ha_elem, ha_seed ∅ (Set.mem_insert _ _),
    ha_seed (Ordinal.omega0 : Ordinal.{u}).toZFSet (Set.mem_insert_of_mem _ rfl)⟩

/-- The family of finite countable subsets of `(H_ ℵ₁).toSubstructure` is neither $\omega$-chain
closed nor cofinal (and in particular not a club). -/
theorem not_isClub_finite_ofCountableSubset_aleph_one :
    ¬ CountableSubset.IsOmegaChainClosed
        {a : CountableSubset (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure |
          (a : Set (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure).Finite} ∧
      ¬ IsCofinal
        {a : CountableSubset (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure |
          (a : Set (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure).Finite} ∧
      ¬ CountableSubset.IsClub
        {a : CountableSubset (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure |
          (a : Set (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure).Finite} := by
  -- Step 1: Inject `ℕ` into `(H_ ℵ₁).toSubstructure` via finite von Neumann ordinals.
  have hnat_H : ∀ k : ℕ, (k : Ordinal.{u}).toZFSet ∈ H_ (Cardinal.aleph 1 : Cardinal.{u}) := by
    intro k
    rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet, Ordinal.card_nat]
    exact (Cardinal.natCast_lt_aleph0 (n := k)).trans Cardinal.aleph0_lt_aleph_one
  let g : ℕ → (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure :=
    fun k ↦ ⟨(k : Ordinal.{u}).toZFSet, mem_toSubstructure_iff.mpr (hnat_H k)⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦
    Nat.cast_injective (Ordinal.toZFSet_injective (congrArg Subtype.val h))
  -- Step 2: Refute ω-chain closure using the ascending chain of finite initial segments `g[0..n)`.
  let f : ℕ → CountableSubset (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure :=
    fun n ↦ CountableSubset.ofList ((List.range n).map g)
  have hf_mono : Monotone f := by
    intro m n hmn x hx
    rw [CountableSubset.mem_ofList_iff, List.mem_map] at hx ⊢
    obtain ⟨k, hk, hkx⟩ := hx
    exact ⟨k, List.mem_range.mpr ((List.mem_range.mp hk).trans_le hmn), hkx⟩
  have hf_fin : ∀ n,
      (f n : Set (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure).Finite := fun n ↦
    CountableSubset.finite_setOf_mem_list ((List.range n).map g)
  have hsub_range :
      Set.range g ⊆
        (CountableSubset.omegaSup f :
          Set (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure) := by
    rintro _ ⟨k, rfl⟩
    refine CountableSubset.mem_omegaSup_iff.mpr ⟨k + 1, ?_⟩
    rw [CountableSubset.mem_ofList_iff, List.mem_map]
    exact ⟨k, List.mem_range.mpr (Nat.lt_succ_self k), rfl⟩
  have hnot_closed :
      ¬ CountableSubset.IsOmegaChainClosed
          {a : CountableSubset (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure |
            (a : Set (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure).Finite} := fun hcl ↦
    Set.infinite_range_of_injective hg_inj ((hcl f hf_mono hf_fin).subset hsub_range)
  -- Step 3: Refute cofinality using the countable infinite subset `Set.range g`.
  let a0 : CountableSubset (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure :=
    ⟨Set.range g, Set.countable_range g⟩
  have hnot_cof :
      ¬ IsCofinal
          {a : CountableSubset (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure |
            (a : Set (H_ (Cardinal.aleph 1 : Cardinal.{u})).toSubstructure).Finite} := by
    intro hcof
    obtain ⟨b, hb_fin, hab⟩ := hcof a0
    exact Set.infinite_range_of_injective hg_inj (hb_fin.subset hab)
  exact ⟨hnot_closed, hnot_cof, fun hclub ↦ hnot_closed hclub.isOmegaChainClosed⟩

end Examples

end ZFSet
