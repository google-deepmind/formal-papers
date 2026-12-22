/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.ContinuousMap.ZeroSetGraph.Basic

/-!
# Bose--Das Realcompact Graph Rigidity for $\Gamma(C(X))$

This module develops the poset of nonempty zero sets, the Stone--Čech homeomorphism induced by
a zero-set intersection graph isomorphism, and **Bose--Das's graph rigidity theorem** for
realcompact spaces. All results are proved unconditionally under standard Lean axioms:

1. **Poset of nonempty zero sets (`ContinuousMap.NonemptyZeroSet`,
   `ContinuousMap.nonemptyZeroSetOrderIsoOfGraphIso`)**: every graph isomorphism
   $\varphi \colon \Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$ induces an order isomorphism
   $\Psi_\varphi \colon \mathcal{Z}^*(X) \simeq_{\mathrm{o}} \mathcal{Z}^*(Y)$ on nonempty zero
   sets that preserves and reflects nonempty intersections, unions, and nonempty countable
   intersections.
2. **Stone--Čech homeomorphism (`ContinuousMap.stoneCechHomeomorphOfZeroSetGraphIso`)**:
   Every graph isomorphism $\varphi \colon \Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$
   canonically induces a homeomorphism $\beta X \simeq_{\mathrm{t}} \beta Y$ satisfying
   $p \in \overline{\eta_X(A)}^{\beta X} \iff
   e(p) \in \overline{\eta_Y(\Psi_\varphi(A))}^{\beta Y}$.
3. **Bose--Das realcompact graph rigidity (`ContinuousMap.homeomorphOfZeroSetGraphIso`,
   `ContinuousMap.realRingEquivOfZeroSetGraphIso`)**: for any realcompact spaces $X$ and $Y$,
   every graph isomorphism $\Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$ restricts to a
   homeomorphism $X \simeq_{\mathrm{t}} Y$, inducing a ring isomorphism
   $C(X, \mathbb{R}) \simeq+* C(Y, \mathbb{R})$ and establishing the four-way equivalence among
   $\Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$, $X \simeq_{\mathrm{t}} Y$,
   $C(X, \mathbb{R}) \simeq+* C(Y, \mathbb{R})$, and
   $C(X, \mathbb{R}_{\ge 0}) \simeq+* C(Y, \mathbb{R}_{\ge 0})$, with concrete witnesses on
   $\mathbb{R}$ and $[0, 1]$.

## Main definitions

* `ContinuousMap.NonemptyZeroSet`: bundled nonempty zero sets of $C(X, \mathbb{R})$.
* `ContinuousMap.NonemptyZeroSet.ofNonunit`: map sending a nonunit vertex $u \in V(\Gamma(C(X)))$
  to its zero set in `ContinuousMap.NonemptyZeroSet X`.
* `ContinuousMap.nonemptyZeroSetOrderIsoOfGraphIso`: order isomorphism
  `NonemptyZeroSet X ≃o NonemptyZeroSet Y` induced by a zero-set graph isomorphism.
* `ContinuousMap.stoneCechHomeomorphOfZeroSetGraphIso`: canonical Stone--Čech homeomorphism
  $\beta X \simeq_{\mathrm{t}} \beta Y$ induced by a zero-set graph isomorphism.
* `ContinuousMap.homeomorphOfZeroSetGraphIso`: restricted homeomorphism $X \simeq_{\mathrm{t}} Y$
  for realcompact spaces $X$ and $Y$.
* `ContinuousMap.realRingEquivOfZeroSetGraphIso`: induced ring isomorphism
  $C(X, \mathbb{R}) \simeq+* C(Y, \mathbb{R})$ for realcompact spaces $X$ and $Y$.

## Main results

* `ContinuousMap.nonemptyZeroSetOrderIsoOfGraphIso_inter_nonempty_iff`,
  `ContinuousMap.nonemptyZeroSetOrderIsoOfGraphIso_inter`,
  `ContinuousMap.nonemptyZeroSetOrderIsoOfGraphIso_union`,
  `ContinuousMap.nonemptyZeroSetOrderIsoOfGraphIso_iInter_nonempty`: preservation of nonempty
  intersections, binary joins, and nonempty countable intersections.
* `ContinuousMap.mem_closure_stoneCechUnit_iff_stoneCechHomeomorph`: Stone--Čech closure
  matching for `ContinuousMap.stoneCechHomeomorphOfZeroSetGraphIso`.
* `ContinuousMap.stoneCechUnit_homeomorphOfZeroSetGraphIso`,
  `ContinuousMap.mem_zeroSet_homeomorphOfZeroSetGraphIso_iff`: intertwining of
  `ContinuousMap.homeomorphOfZeroSetGraphIso` with `stoneCechUnit` and zero sets.
* `ContinuousMap.nonempty_zeroSetGraph_iso_iff_nonempty_homeomorph`,
  `ContinuousMap.nonempty_zeroSetGraph_iso_iff_nonempty_realRingEquiv`,
  `ContinuousMap.nonempty_zeroSetGraph_iso_iff_nonempty_nnrealRingEquiv`: four-way rigidity
  equivalences for realcompact spaces.
* `ContinuousMap.not_nonempty_zeroSetGraph_iso_real_Icc`,
  `ContinuousMap.nonempty_zeroSetGraph_iso_real`,
  `ContinuousMap.exists_ne_refl_zeroSetGraph_iso_real`: concrete witnesses on $\mathbb{R}$ and
  $[0, 1]$.

## References

* F. Azarpanah and M. Motamedi, *Zero-divisor graph of $C(X)$*, Acta Math. Hungar. 108 (2005),
  25--36, `doi:10.1007/s10474-005-0205-z`.
* L. Gillman and M. Jerison, *Rings of Continuous Functions*, Springer, 1960,
  `doi:10.1007/978-1-4615-7819-2`.
* E. Hewitt, *Rings of real-valued continuous functions. I*, Trans. Amer. Math. Soc. 64 (1948),
  45--99, `doi:10.1090/s0002-9947-1948-0026239-9`.
* R. C. Walker, *The Stone--Čech Compactification*, Springer, 1974,
  `doi:10.1007/978-3-642-61935-9`.
* Soumi Basu, Bedanta Bose, *Zero-Set Intersection Graph On C+(X)*, arXiv:2407.08235 (2024)
  (source licensed under CC BY 4.0).

## Tags

zero-set intersection graph, realcompact space, Stone-Cech compactification, Hewitt rigidity
-/

public section

open Filter Set Topology
open scoped NNReal

namespace ContinuousMap

universe u v

/-! ### 1. Poset of nonempty zero sets and induced order isomorphism -/

section NonemptyZeroSets

/-- A nonempty zero set of $C(X, \mathbb{R})$, bundled as a subset of $X$ belonging to
`TopologicalSpace.zeroSets X` that is nonempty. -/
@[ext]
structure NonemptyZeroSet (X : Type u) [TopologicalSpace X] where
  /-- The underlying subset of $X$. -/
  carrier : Set X
  /-- Witness that `carrier` belongs to `TopologicalSpace.zeroSets X`. -/
  mem_zeroSets' : carrier ∈ TopologicalSpace.zeroSets X
  /-- Witness that `carrier` is nonempty. -/
  nonempty' : carrier.Nonempty

namespace NonemptyZeroSet

variable {X : Type u} [TopologicalSpace X]

/-- `SetLike` instance viewing a `NonemptyZeroSet X` as a subset of $X$. -/
instance instSetLike : SetLike (NonemptyZeroSet X) X where
  coe := carrier
  coe_injective _ _ := NonemptyZeroSet.ext

/-- Partial order on `NonemptyZeroSet X` by inclusion of underlying subsets. -/
instance instPartialOrder : PartialOrder (NonemptyZeroSet X) :=
  PartialOrder.ofSetLike (NonemptyZeroSet X)

/-- Coercion of `⟨c, hm, hne⟩` as a `Set X`. -/
@[simp, grind =]
lemma coe_mk (c : Set X) (hm : c ∈ TopologicalSpace.zeroSets X) (hne : c.Nonempty) :
    ((⟨c, hm, hne⟩ : NonemptyZeroSet X) : Set X) = c :=
  rfl

/-- Membership characterization for `NonemptyZeroSet.mk`. -/
@[simp, grind =]
lemma mem_mk {c : Set X} {hm : c ∈ TopologicalSpace.zeroSets X} {hne : c.Nonempty} {x : X} :
    x ∈ (⟨c, hm, hne⟩ : NonemptyZeroSet X) ↔ x ∈ c :=
  Iff.rfl

/-- Definitional unfolding of membership in `NonemptyZeroSet X`. -/
lemma mem_def {A : NonemptyZeroSet X} {x : X} : x ∈ A ↔ x ∈ A.carrier :=
  Iff.rfl

/-- Order characterization on `NonemptyZeroSet X` as subset inclusion. -/
theorem le_iff_subset {A B : NonemptyZeroSet X} : A ≤ B ↔ (A : Set X) ⊆ (B : Set X) :=
  Iff.rfl

/-- Every `A : NonemptyZeroSet X` belongs to `TopologicalSpace.zeroSets X`. -/
theorem mem_zeroSets (A : NonemptyZeroSet X) : (A : Set X) ∈ TopologicalSpace.zeroSets X :=
  A.mem_zeroSets'

/-- Every `A : NonemptyZeroSet X` is nonempty as a subset of $X$. -/
theorem nonempty (A : NonemptyZeroSet X) : (A : Set X).Nonempty :=
  A.nonempty'

/-- Every `A : NonemptyZeroSet X` is closed in $X$. -/
theorem isClosed (A : NonemptyZeroSet X) : IsClosed (A : Set X) :=
  TopologicalSpace.isClosed_of_mem_zeroSets A.mem_zeroSets

/-- Every `A : NonemptyZeroSet X` is a $G_\delta$ subset of $X$. -/
theorem isGδ (A : NonemptyZeroSet X) : IsGδ (A : Set X) :=
  TopologicalSpace.isGδ_of_mem_zeroSets A.mem_zeroSets

/-- Construct a `NonemptyZeroSet X` from a nonunit vertex $u \in V(\Gamma(C(X)))$. -/
@[expose]
def ofNonunit (u : {f : C(X, ℝ) // ¬ IsUnit f}) : NonemptyZeroSet X where
  carrier := u.val.zeroSet
  mem_zeroSets' := ⟨u.val, rfl⟩
  nonempty' := Set.ne_empty_iff_nonempty.mp (mt (isUnit_iff_zeroSet_eq_empty u.val).mpr u.property)

/-- Definitional unfolding of `NonemptyZeroSet.ofNonunit`. -/
@[simp, grind =]
theorem coe_ofNonunit (u : {f : C(X, ℝ) // ¬ IsUnit f}) :
    (ofNonunit u : Set X) = u.val.zeroSet :=
  rfl

/-- Every `A : NonemptyZeroSet X` is the zero set of a nonunit vertex in $\Gamma(C(X))$. -/
theorem exists_nonunit (A : NonemptyZeroSet X) :
    ∃ u : {f : C(X, ℝ) // ¬ IsUnit f}, u.val.zeroSet = (A : Set X) := by
  obtain ⟨f, hf⟩ := TopologicalSpace.mem_zeroSets_iff.mp A.mem_zeroSets
  have hf_nu : ¬ IsUnit f := by
    rw [isUnit_iff_zeroSet_eq_empty, hf]
    exact A.nonempty.ne_empty
  exact ⟨⟨f, hf_nu⟩, hf⟩

/-- `SemilatticeSup` instance on `NonemptyZeroSet X` given by binary union. -/
instance instSemilatticeSup : SemilatticeSup (NonemptyZeroSet X) where
  sup A B :=
    ⟨(A : Set X) ∪ (B : Set X),
      TopologicalSpace.union_mem_zeroSets A.mem_zeroSets B.mem_zeroSets,
      A.nonempty.mono Set.subset_union_left⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ hA hB := Set.union_subset hA hB

/-- Underlying set of the supremum in `NonemptyZeroSet X`. -/
@[simp, grind =]
theorem coe_sup (A B : NonemptyZeroSet X) :
    ((A ⊔ B : NonemptyZeroSet X) : Set X) = (A : Set X) ∪ (B : Set X) :=
  rfl

/-- When $X$ is nonempty, `Set.univ` is the greatest element of `NonemptyZeroSet X`. -/
instance instOrderTop [Nonempty X] : OrderTop (NonemptyZeroSet X) where
  top :=
    ⟨Set.univ, TopologicalSpace.mem_zeroSets_iff.mpr ⟨0, by ext x; simp⟩, Set.univ_nonempty⟩
  le_top _ := Set.subset_univ _

/-- Underlying set of `⊤ : NonemptyZeroSet X` when $X$ is nonempty. -/
@[simp, grind =]
theorem coe_top [Nonempty X] : ((⊤ : NonemptyZeroSet X) : Set X) = Set.univ :=
  rfl

end NonemptyZeroSet

section GraphOrderIso

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every graph isomorphism $\varphi \colon \Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$ induces
an order isomorphism between `NonemptyZeroSet X` and `NonemptyZeroSet Y`. -/
noncomputable def nonemptyZeroSetOrderIsoOfGraphIso (φ : zeroSetGraph X ≃g zeroSetGraph Y) :
    NonemptyZeroSet X ≃o NonemptyZeroSet Y := by
  classical
  let toFn (A : NonemptyZeroSet X) : NonemptyZeroSet Y :=
    NonemptyZeroSet.ofNonunit (φ (Classical.choose A.exists_nonunit))
  let invFn (B : NonemptyZeroSet Y) : NonemptyZeroSet X :=
    NonemptyZeroSet.ofNonunit (φ.symm (Classical.choose B.exists_nonunit))
  have hto : ∀ u : {f : C(X, ℝ) // ¬ IsUnit f},
      (toFn (NonemptyZeroSet.ofNonunit u) : Set Y) = (φ u).val.zeroSet := fun u ↦ by
    let u' := Classical.choose (NonemptyZeroSet.ofNonunit u).exists_nonunit
    have hu' : u'.val.zeroSet = u.val.zeroSet :=
      Classical.choose_spec (NonemptyZeroSet.ofNonunit u).exists_nonunit
    exact (zeroSet_eq_iff_of_zeroSetGraph_iso φ u' u).mp hu'
  have hinv : ∀ v : {g : C(Y, ℝ) // ¬ IsUnit g},
      (invFn (NonemptyZeroSet.ofNonunit v) : Set X) = (φ.symm v).val.zeroSet := fun v ↦ by
    let v' := Classical.choose (NonemptyZeroSet.ofNonunit v).exists_nonunit
    have hv' : v'.val.zeroSet = v.val.zeroSet :=
      Classical.choose_spec (NonemptyZeroSet.ofNonunit v).exists_nonunit
    exact (zeroSet_eq_iff_of_zeroSetGraph_iso φ.symm v' v).mp hv'
  refine
    { toFun := toFn
      invFun := invFn
      left_inv := fun A ↦ SetLike.coe_injective ?_
      right_inv := fun B ↦ SetLike.coe_injective ?_
      map_rel_iff' := fun {A B} ↦ ?_ }
  · let u := Classical.choose A.exists_nonunit
    have hu : u.val.zeroSet = (A : Set X) := Classical.choose_spec A.exists_nonunit
    change (invFn (NonemptyZeroSet.ofNonunit (φ u)) : Set X) = (A : Set X)
    rw [hinv (φ u), φ.symm_apply_apply u, hu]
  · let v := Classical.choose B.exists_nonunit
    have hv : v.val.zeroSet = (B : Set Y) := Classical.choose_spec B.exists_nonunit
    change (toFn (NonemptyZeroSet.ofNonunit (φ.symm v)) : Set Y) = (B : Set Y)
    rw [hto (φ.symm v), φ.apply_symm_apply v, hv]
  · let u := Classical.choose A.exists_nonunit
    let v := Classical.choose B.exists_nonunit
    have hu : u.val.zeroSet = (A : Set X) := Classical.choose_spec A.exists_nonunit
    have hv : v.val.zeroSet = (B : Set X) := Classical.choose_spec B.exists_nonunit
    change (φ u).val.zeroSet ⊆ (φ v).val.zeroSet ↔ (A : Set X) ⊆ (B : Set X)
    rw [← hu, ← hv]
    exact (zeroSet_subset_iff_of_zeroSetGraph_iso φ u v).symm

/-- Action of `nonemptyZeroSetOrderIsoOfGraphIso φ` on `NonemptyZeroSet.ofNonunit u`. -/
@[simp, grind =]
theorem nonemptyZeroSetOrderIsoOfGraphIso_ofNonunit (φ : zeroSetGraph X ≃g zeroSetGraph Y)
    (u : {f : C(X, ℝ) // ¬ IsUnit f}) :
    nonemptyZeroSetOrderIsoOfGraphIso φ (NonemptyZeroSet.ofNonunit u) =
      NonemptyZeroSet.ofNonunit (φ u) := by
  apply SetLike.coe_injective
  let u' := Classical.choose (NonemptyZeroSet.ofNonunit u).exists_nonunit
  have hu' : u'.val.zeroSet = u.val.zeroSet :=
    Classical.choose_spec (NonemptyZeroSet.ofNonunit u).exists_nonunit
  exact (zeroSet_eq_iff_of_zeroSetGraph_iso φ u' u).mp hu'

/-- `nonemptyZeroSetOrderIsoOfGraphIso φ.symm` equals `(nonemptyZeroSetOrderIsoOfGraphIso φ).symm`.
-/
@[simp]
theorem nonemptyZeroSetOrderIsoOfGraphIso_symm (φ : zeroSetGraph X ≃g zeroSetGraph Y) :
    nonemptyZeroSetOrderIsoOfGraphIso φ.symm = (nonemptyZeroSetOrderIsoOfGraphIso φ).symm := by
  ext B x
  obtain ⟨v, hv⟩ := B.exists_nonunit
  have hB : B = NonemptyZeroSet.ofNonunit v := SetLike.coe_injective hv.symm
  rw [hB, nonemptyZeroSetOrderIsoOfGraphIso_ofNonunit]
  have hL : (nonemptyZeroSetOrderIsoOfGraphIso φ) (NonemptyZeroSet.ofNonunit (φ.symm v)) =
      NonemptyZeroSet.ofNonunit v := by
    rw [nonemptyZeroSetOrderIsoOfGraphIso_ofNonunit, φ.apply_symm_apply]
  have hR := congrArg (nonemptyZeroSetOrderIsoOfGraphIso φ).symm hL
  rw [OrderIso.symm_apply_apply] at hR
  rw [← hR]

/-- `nonemptyZeroSetOrderIsoOfGraphIso φ` preserves and reflects nonempty intersections. -/
theorem nonemptyZeroSetOrderIsoOfGraphIso_inter_nonempty_iff
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) (A B : NonemptyZeroSet X) :
    ((A : Set X) ∩ (B : Set X)).Nonempty ↔
      ((nonemptyZeroSetOrderIsoOfGraphIso φ A : Set Y) ∩
        (nonemptyZeroSetOrderIsoOfGraphIso φ B : Set Y)).Nonempty := by
  by_cases hAB : A = B
  · subst hAB
    simp only [Set.inter_self]
    exact ⟨fun _ ↦ (nonemptyZeroSetOrderIsoOfGraphIso φ A).nonempty, fun _ ↦ A.nonempty⟩
  · obtain ⟨u, hu⟩ := A.exists_nonunit
    obtain ⟨v, hv⟩ := B.exists_nonunit
    have hA : A = NonemptyZeroSet.ofNonunit u := SetLike.coe_injective hu.symm
    have hB : B = NonemptyZeroSet.ofNonunit v := SetLike.coe_injective hv.symm
    have huv : u ≠ v := fun h ↦ hAB (by rw [hA, hB, h])
    have hφuv : φ u ≠ φ v := φ.injective.ne huv
    rw [hA, hB, nonemptyZeroSetOrderIsoOfGraphIso_ofNonunit,
      nonemptyZeroSetOrderIsoOfGraphIso_ofNonunit]
    simp only [NonemptyZeroSet.coe_ofNonunit]
    have h1 : (u.val.zeroSet ∩ v.val.zeroSet).Nonempty ↔ (zeroSetGraph X).Adj u v :=
      ⟨fun h ↦ ⟨huv, h⟩, fun h ↦ h.2⟩
    have h2 : ((φ u).val.zeroSet ∩ (φ v).val.zeroSet).Nonempty ↔
        (zeroSetGraph Y).Adj (φ u) (φ v) :=
      ⟨fun h ↦ ⟨hφuv, h⟩, fun h ↦ h.2⟩
    rw [h1, h2, φ.map_rel_iff]

/-- When $A \cap B \neq \emptyset$, `nonemptyZeroSetOrderIsoOfGraphIso φ` maps $A \cap B$ to
$\Psi_\varphi(A) \cap \Psi_\varphi(B)$. -/
theorem nonemptyZeroSetOrderIsoOfGraphIso_inter (φ : zeroSetGraph X ≃g zeroSetGraph Y)
    (A B : NonemptyZeroSet X) (h : ((A : Set X) ∩ (B : Set X)).Nonempty) :
    ((nonemptyZeroSetOrderIsoOfGraphIso φ ⟨(A : Set X) ∩ (B : Set X),
      TopologicalSpace.inter_mem_zeroSets A.mem_zeroSets B.mem_zeroSets, h⟩ : NonemptyZeroSet Y) :
        Set Y) =
      (nonemptyZeroSetOrderIsoOfGraphIso φ A : Set Y) ∩
        (nonemptyZeroSetOrderIsoOfGraphIso φ B : Set Y) := by
  let Ψ := nonemptyZeroSetOrderIsoOfGraphIso φ
  let C : NonemptyZeroSet X :=
    ⟨(A : Set X) ∩ (B : Set X), TopologicalSpace.inter_mem_zeroSets A.mem_zeroSets B.mem_zeroSets,
      h⟩
  have hAB' : ((Ψ A : Set Y) ∩ (Ψ B : Set Y)).Nonempty :=
    (nonemptyZeroSetOrderIsoOfGraphIso_inter_nonempty_iff φ A B).mp h
  let D : NonemptyZeroSet Y :=
    ⟨(Ψ A : Set Y) ∩ (Ψ B : Set Y),
      TopologicalSpace.inter_mem_zeroSets (Ψ A).mem_zeroSets (Ψ B).mem_zeroSets, hAB'⟩
  refine Set.Subset.antisymm (Set.subset_inter (Ψ.monotone Set.inter_subset_left)
    (Ψ.monotone Set.inter_subset_right)) ?_
  have hD_le : Ψ.symm D ≤ C := by
    have h1 : Ψ.symm D ≤ A := (OrderIso.symm_apply_le Ψ).mpr Set.inter_subset_left
    have h2 : Ψ.symm D ≤ B := (OrderIso.symm_apply_le Ψ).mpr Set.inter_subset_right
    exact Set.subset_inter h1 h2
  exact (OrderIso.symm_apply_le Ψ).mp hD_le

/-- `nonemptyZeroSetOrderIsoOfGraphIso φ` preserves binary unions. -/
theorem nonemptyZeroSetOrderIsoOfGraphIso_union (φ : zeroSetGraph X ≃g zeroSetGraph Y)
    (A B : NonemptyZeroSet X) :
    ((nonemptyZeroSetOrderIsoOfGraphIso φ (A ⊔ B) : NonemptyZeroSet Y) : Set Y) =
      (nonemptyZeroSetOrderIsoOfGraphIso φ A : Set Y) ∪
        (nonemptyZeroSetOrderIsoOfGraphIso φ B : Set Y) := by
  rw [(nonemptyZeroSetOrderIsoOfGraphIso φ).map_sup A B, NonemptyZeroSet.coe_sup]

/-- `nonemptyZeroSetOrderIsoOfGraphIso φ` preserves nonemptiness of countable intersections. -/
theorem nonemptyZeroSetOrderIsoOfGraphIso_iInter_nonempty (φ : zeroSetGraph X ≃g zeroSetGraph Y)
    (A : ℕ → NonemptyZeroSet X) (h : (⋂ n, (A n : Set X)).Nonempty) :
    (⋂ n, (nonemptyZeroSetOrderIsoOfGraphIso φ (A n) : Set Y)).Nonempty := by
  let C : NonemptyZeroSet X :=
    ⟨⋂ n, (A n : Set X), TopologicalSpace.iInter_mem_zeroSets fun n ↦ (A n).mem_zeroSets, h⟩
  have hsub : (nonemptyZeroSetOrderIsoOfGraphIso φ C : Set Y) ⊆
      ⋂ n, (nonemptyZeroSetOrderIsoOfGraphIso φ (A n) : Set Y) :=
    Set.subset_iInter fun n ↦ (nonemptyZeroSetOrderIsoOfGraphIso φ).monotone (Set.iInter_subset _ n)
  exact (nonemptyZeroSetOrderIsoOfGraphIso φ C).nonempty.mono hsub

end GraphOrderIso

end NonemptyZeroSets

/-! ### 2. Stone--Čech homeomorphism induced by a zero-set graph isomorphism -/

section StoneCechHelpers

private lemma preimage_stoneCechUnit_Iic_mem_zeroSets {Z : Type*} [TopologicalSpace Z]
    (χ : C(StoneCech Z, ℝ)) (r : ℝ) :
    stoneCechUnit ⁻¹' (χ ⁻¹' Set.Iic r) ∈ TopologicalSpace.zeroSets Z :=
  TopologicalSpace.preimage_mem_zeroSets_of_continuous continuous_stoneCechUnit
    (TopologicalSpace.preimage_Iic_mem_zeroSets χ r)

private lemma preimage_stoneCechUnit_Ici_mem_zeroSets {Z : Type*} [TopologicalSpace Z]
    (χ : C(StoneCech Z, ℝ)) (r : ℝ) :
    stoneCechUnit ⁻¹' (χ ⁻¹' Set.Ici r) ∈ TopologicalSpace.zeroSets Z :=
  TopologicalSpace.preimage_mem_zeroSets_of_continuous continuous_stoneCechUnit
    (TopologicalSpace.preimage_Ici_mem_zeroSets χ r)

private lemma preimage_stoneCechUnit_Iic_nonempty {Z : Type*} [TopologicalSpace Z]
    (χ : C(StoneCech Z, ℝ)) {r : ℝ} {p : StoneCech Z} (hp : χ p < r) :
    (stoneCechUnit ⁻¹' (χ ⁻¹' Set.Iic r)).Nonempty := by
  obtain ⟨_, hmem, z, rfl⟩ := denseRange_stoneCechUnit.inter_open_nonempty {z | χ z < r}
    (isOpen_lt χ.continuous continuous_const) ⟨p, hp⟩
  exact ⟨z, le_of_lt hmem⟩

private lemma preimage_stoneCechUnit_Ici_nonempty {Z : Type*} [TopologicalSpace Z]
    (χ : C(StoneCech Z, ℝ)) {r : ℝ} {p : StoneCech Z} (hp : r < χ p) :
    (stoneCechUnit ⁻¹' (χ ⁻¹' Set.Ici r)).Nonempty := by
  obtain ⟨_, hmem, z, rfl⟩ := denseRange_stoneCechUnit.inter_open_nonempty {z | r < χ z}
    (isOpen_lt continuous_const χ.continuous) ⟨p, hp⟩
  exact ⟨z, le_of_lt hmem⟩

private def stoneCechIicZeroSet {Z : Type*} [TopologicalSpace Z]
    (χ : C(StoneCech Z, ℝ)) {r : ℝ} {p : StoneCech Z} (hp : χ p < r) : NonemptyZeroSet Z :=
  ⟨stoneCechUnit ⁻¹' (χ ⁻¹' Set.Iic r),
    preimage_stoneCechUnit_Iic_mem_zeroSets χ r,
    preimage_stoneCechUnit_Iic_nonempty χ hp⟩

private def stoneCechIciZeroSet {Z : Type*} [TopologicalSpace Z]
    (χ : C(StoneCech Z, ℝ)) {r : ℝ} {p : StoneCech Z} (hp : r < χ p) : NonemptyZeroSet Z :=
  ⟨stoneCechUnit ⁻¹' (χ ⁻¹' Set.Ici r),
    preimage_stoneCechUnit_Ici_mem_zeroSets χ r,
    preimage_stoneCechUnit_Ici_nonempty χ hp⟩

private lemma mem_closure_stoneCechUnit_preimage_Iic {Z : Type*} [TopologicalSpace Z]
    (χ : C(StoneCech Z, ℝ)) {r : ℝ} {p : StoneCech Z} (hp : χ p < r) :
    p ∈ closure (stoneCechUnit '' (stoneCechIicZeroSet χ hp : Set Z)) := by
  refine closure_mono ?_ (denseRange_stoneCechUnit.open_subset_closure_inter
    (isOpen_lt χ.continuous continuous_const) hp)
  rintro _ ⟨hz, z, rfl⟩
  exact ⟨z, le_of_lt hz, rfl⟩

private lemma mem_closure_stoneCechUnit_preimage_Ici {Z : Type*} [TopologicalSpace Z]
    (χ : C(StoneCech Z, ℝ)) {r : ℝ} {p : StoneCech Z} (hp : r < χ p) :
    p ∈ closure (stoneCechUnit '' (stoneCechIciZeroSet χ hp : Set Z)) := by
  refine closure_mono ?_ (denseRange_stoneCechUnit.open_subset_closure_inter
    (isOpen_lt continuous_const χ.continuous) hp)
  rintro _ ⟨hz, z, rfl⟩
  exact ⟨z, le_of_lt hz, rfl⟩

private lemma closure_stoneCechUnit_preimage_subset {Z : Type*} [TopologicalSpace Z]
    (χ : C(StoneCech Z, ℝ)) {s : Set ℝ} (hs : IsClosed s) :
    closure (stoneCechUnit '' (stoneCechUnit ⁻¹' (χ ⁻¹' s))) ⊆ χ ⁻¹' s :=
  closure_minimal (fun _ ⟨_, hz, heq⟩ ↦ heq ▸ hz) (hs.preimage χ.continuous)

end StoneCechHelpers

section StoneCechHomeomorph

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

private lemma nonempty_of_zeroSetGraph_iso_left (φ : zeroSetGraph X ≃g zeroSetGraph Y)
    [Nonempty X] : Nonempty Y := by
  rw [← nonempty_nonunit_real_iff]
  exact ⟨φ (zeroSetGraphZero X)⟩

private lemma isEmpty_of_zeroSetGraph_iso_iff (φ : zeroSetGraph X ≃g zeroSetGraph Y) :
    IsEmpty X ↔ IsEmpty Y := by
  rw [← isEmpty_nonunit_real_iff (X := X), ← isEmpty_nonunit_real_iff (X := Y)]
  exact ⟨fun h ↦ ⟨fun v ↦ h.false (φ.symm v)⟩, fun h ↦ ⟨fun u ↦ h.false (φ u)⟩⟩

private lemma isEmpty_stoneCech_of_isEmpty {A : Type*} [TopologicalSpace A] [IsEmpty A] :
    IsEmpty (StoneCech A) := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨_, _, a, _⟩ := denseRange_stoneCechUnit.inter_open_nonempty Set.univ isOpen_univ
    ⟨p, Set.mem_univ p⟩
  exact IsEmpty.false a

private lemma existsUnique_stoneCech_image_of_nonempty [Nonempty X] [Nonempty Y]
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) (p : StoneCech X) :
    ∃! q : StoneCech Y, ∀ A : NonemptyZeroSet X,
      p ∈ closure (stoneCechUnit '' (A : Set X)) →
      q ∈ closure (stoneCechUnit '' ((nonemptyZeroSetOrderIsoOfGraphIso φ A : NonemptyZeroSet Y) :
        Set Y)) := by
  classical
  let Ψ := nonemptyZeroSetOrderIsoOfGraphIso φ
  let S := {A : NonemptyZeroSet X // p ∈ closure (stoneCechUnit '' (A : Set X))}
  let Z : S → Set (StoneCech Y) := fun A ↦ closure (stoneCechUnit '' (Ψ A.val : Set Y))
  -- Step 1: Existence by compactness of `StoneCech Y` and the finite intersection property.
  have hne : (⋂ A : S, Z A).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint (Set.univ : Set (StoneCech Y)) (⋂ A : S, Z A) := by
      rw [hempty]; exact disjoint_empty _
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed Z (fun _ ↦ isClosed_closure) hdisj
    rw [Set.disjoint_iff_inter_eq_empty, Set.univ_inter] at ht
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ] at ht
      have hne_sc : (Set.univ : Set (StoneCech Y)).Nonempty :=
        ⟨stoneCechUnit (Classical.arbitrary Y), Set.mem_univ _⟩
      rw [ht] at hne_sc
      exact Set.not_nonempty_empty hne_sc
    · have hfin : ∀ s : Finset S, s.Nonempty →
          (⋂ A ∈ s, (A.val : Set X)) ∈ TopologicalSpace.zeroSets X ∧
            p ∈ closure (stoneCechUnit '' (⋂ A ∈ s, (A.val : Set X))) := by
        intro s hs
        refine Finset.Nonempty.cons_induction (fun a ↦ ?_) (fun a s has _hs ih ↦ ?_) hs
        · simpa using ⟨a.val.mem_zeroSets, a.property⟩
        · rw [Finset.cons_eq_insert, Finset.set_biInter_insert]
          obtain ⟨hs_z, hs_cl⟩ := ih
          refine ⟨TopologicalSpace.inter_mem_zeroSets a.val.mem_zeroSets hs_z, ?_⟩
          rw [TopologicalSpace.closure_stoneCechUnit_inter_of_mem_zeroSets a.val.mem_zeroSets hs_z]
          exact ⟨a.property, hs_cl⟩
      obtain ⟨hinter_z, hinter_cl⟩ := hfin t ht_ne
      have hinter_ne : (⋂ A ∈ t, (A.val : Set X)).Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty] at he
        rw [he, Set.image_empty, closure_empty] at hinter_cl
        exact hinter_cl
      let C : NonemptyZeroSet X := ⟨⋂ A ∈ t, (A.val : Set X), hinter_z, hinter_ne⟩
      have hC_sub : ∀ A ∈ t, (Ψ C : Set Y) ⊆ (Ψ A.val : Set Y) := fun A hAt ↦
        Ψ.monotone (Set.biInter_subset_of_mem hAt)
      obtain ⟨y, hy⟩ := (Ψ C).nonempty
      have hy_in : stoneCechUnit y ∈ ⋂ A ∈ t, Z A := Set.mem_iInter₂.mpr fun A hAt ↦
        subset_closure ⟨y, hC_sub A hAt hy, rfl⟩
      rw [ht] at hy_in
      exact hy_in
  -- Step 2: Uniqueness by Urysohn separation in the normal space `StoneCech Y`.
  obtain ⟨q, hq⟩ := hne
  refine ⟨q, fun A hA ↦ Set.mem_iInter.mp hq ⟨A, hA⟩, fun q' hq' ↦ ?_⟩
  by_contra hne_q
  have : NormalSpace (StoneCech Y) := NormalSpace.of_compactSpace_r1Space
  obtain ⟨χ, hχq', hχq, _⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hne_q)
  have hχq'0 : χ q' = 0 := hχq' (Set.mem_singleton q')
  have hχq1 : χ q = 1 := hχq (Set.mem_singleton q)
  have hq'lt : χ q' < 1 / 2 := by rw [hχq'0]; norm_num
  have hqgt : 1 / 2 < χ q := by rw [hχq1]; norm_num
  let B₁ := stoneCechIicZeroSet χ hq'lt
  let B₂ := stoneCechIciZeroSet χ hqgt
  have hB_sup : B₁ ⊔ B₂ = ⊤ := SetLike.coe_injective <| by
    rw [NonemptyZeroSet.coe_sup, NonemptyZeroSet.coe_top, Set.eq_univ_iff_forall]
    intro y
    exact le_total (χ (stoneCechUnit y)) (1 / 2)
  have hA_sup : ((Ψ.symm B₁ : NonemptyZeroSet X) : Set X) ∪
      ((Ψ.symm B₂ : NonemptyZeroSet X) : Set X) = Set.univ := by
    have := congrArg SetLike.coe (Ψ.symm.map_sup B₁ B₂)
    rw [hB_sup, OrderIso.map_top, NonemptyZeroSet.coe_top] at this
    exact this.symm
  have hcl_union : closure (stoneCechUnit '' (Ψ.symm B₁ : Set X)) ∪
      closure (stoneCechUnit '' (Ψ.symm B₂ : Set X)) = Set.univ := by
    rw [← closure_union, ← Set.image_union, hA_sup, Set.image_univ,
      denseRange_stoneCechUnit.closure_range]
  rcases hcl_union ▸ Set.mem_univ p with hp1 | hp2
  · have hq_in := Set.mem_iInter.mp hq ⟨Ψ.symm B₁, hp1⟩
    simp only [Z, OrderIso.apply_symm_apply] at hq_in
    have hle : χ q ≤ 1 / 2 := closure_stoneCechUnit_preimage_subset χ isClosed_Iic hq_in
    rw [hχq1] at hle
    norm_num at hle
  · have hq'_in := hq' (Ψ.symm B₂) hp2
    rw [OrderIso.apply_symm_apply] at hq'_in
    have hle : 1 / 2 ≤ χ q' := closure_stoneCechUnit_preimage_subset χ isClosed_Ici hq'_in
    rw [hχq'0] at hle
    norm_num at hle

private noncomputable def stoneCechMapOfNonempty [Nonempty X] [Nonempty Y]
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) (p : StoneCech X) : StoneCech Y :=
  (existsUnique_stoneCech_image_of_nonempty φ p).choose

private lemma stoneCechMapOfNonempty_mem [Nonempty X] [Nonempty Y]
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) (p : StoneCech X) (A : NonemptyZeroSet X)
    (hp : p ∈ closure (stoneCechUnit '' (A : Set X))) :
    stoneCechMapOfNonempty φ p ∈
      closure (stoneCechUnit '' ((nonemptyZeroSetOrderIsoOfGraphIso φ A : NonemptyZeroSet Y) :
        Set Y)) :=
  (existsUnique_stoneCech_image_of_nonempty φ p).choose_spec.1 A hp

private lemma stoneCechMapOfNonempty_iff [Nonempty X] [Nonempty Y]
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) (p : StoneCech X) (A : NonemptyZeroSet X) :
    p ∈ closure (stoneCechUnit '' (A : Set X)) ↔
      stoneCechMapOfNonempty φ p ∈
        closure (stoneCechUnit '' ((nonemptyZeroSetOrderIsoOfGraphIso φ A : NonemptyZeroSet Y) :
          Set Y)) := by
  refine ⟨stoneCechMapOfNonempty_mem φ p A, fun hq ↦ ?_⟩
  by_contra hp
  obtain ⟨ψ, hψc, hψp, hψcl⟩ := CompletelyRegularSpace.completely_regular p
    (closure (stoneCechUnit '' (A : Set X))) isClosed_closure hp
  let g : C(StoneCech X, ℝ) := ⟨fun z ↦ (ψ z : ℝ), continuous_subtypeVal.comp hψc⟩
  have hplt : g p < 1 / 2 := by change (ψ p : ℝ) < 1 / 2; rw [hψp]; norm_num
  let A₀ := stoneCechIicZeroSet g hplt
  have hpA₀ : p ∈ closure (stoneCechUnit '' (A₀ : Set X)) :=
    mem_closure_stoneCechUnit_preimage_Iic g hplt
  have hdisj_X : Disjoint (A₀ : Set X) (A : Set X) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    rintro ⟨x, hx0, hxA⟩
    have hle : (ψ (stoneCechUnit x) : ℝ) ≤ 1 / 2 := hx0
    have h1 : (ψ (stoneCechUnit x) : ℝ) = 1 :=
      congrArg Subtype.val (hψcl (subset_closure ⟨x, hxA, rfl⟩))
    linarith
  have hdisj_Y :
      Disjoint ((nonemptyZeroSetOrderIsoOfGraphIso φ A₀ : NonemptyZeroSet Y) : Set Y)
        ((nonemptyZeroSetOrderIsoOfGraphIso φ A : NonemptyZeroSet Y) : Set Y) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
      ← nonemptyZeroSetOrderIsoOfGraphIso_inter_nonempty_iff φ A₀ A,
      Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty]
    exact hdisj_X
  have hdisj_sc := TopologicalSpace.disjoint_closure_stoneCechUnit_of_mem_zeroSets
    (nonemptyZeroSetOrderIsoOfGraphIso φ A₀).mem_zeroSets
    (nonemptyZeroSetOrderIsoOfGraphIso φ A).mem_zeroSets hdisj_Y
  exact Set.disjoint_left.mp hdisj_sc (stoneCechMapOfNonempty_mem φ p A₀ hpA₀) hq

private lemma continuous_stoneCechMapOfNonempty [Nonempty X] [Nonempty Y]
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) : Continuous (stoneCechMapOfNonempty φ) := by
  let Ψ := nonemptyZeroSetOrderIsoOfGraphIso φ
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_nhds]
  intro V hVo hfpV
  have : NormalSpace (StoneCech Y) := NormalSpace.of_compactSpace_r1Space
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    hVo.isClosed_compl (Set.disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr hfpV))
  have hχfp : χ (stoneCechMapOfNonempty φ p) = 0 := hχ0 (Set.mem_singleton _)
  by_cases hB : (stoneCechUnit ⁻¹' (χ ⁻¹' Set.Ici (1 / 2))).Nonempty
  · let B : NonemptyZeroSet Y :=
      ⟨stoneCechUnit ⁻¹' (χ ⁻¹' Set.Ici (1 / 2)),
        preimage_stoneCechUnit_Ici_mem_zeroSets χ (1 / 2), hB⟩
    let U : Set (StoneCech X) := (closure (stoneCechUnit '' (Ψ.symm B : Set X)))ᶜ
    have hUo : IsOpen U := isClosed_closure.isOpen_compl
    have hfp_not : stoneCechMapOfNonempty φ p ∉ closure (stoneCechUnit '' (B : Set Y)) := by
      intro hmem
      have hle : 1 / 2 ≤ χ (stoneCechMapOfNonempty φ p) :=
        closure_stoneCechUnit_preimage_subset χ isClosed_Ici hmem
      rw [hχfp] at hle
      norm_num at hle
    have hpU : p ∈ U := by
      intro hmem
      have h := (stoneCechMapOfNonempty_iff φ p (Ψ.symm B)).mp hmem
      rw [OrderIso.apply_symm_apply] at h
      exact hfp_not h
    refine Filter.mem_of_superset (hUo.mem_nhds hpU) fun p' hp' ↦ ?_
    have hfp'_not : stoneCechMapOfNonempty φ p' ∉ closure (stoneCechUnit '' (B : Set Y)) := by
      intro hmem
      apply hp'
      have h := (stoneCechMapOfNonempty_iff φ p' (Ψ.symm B)).mpr
      rw [OrderIso.apply_symm_apply] at h
      exact h hmem
    by_contra hnotV
    have h1 : χ (stoneCechMapOfNonempty φ p') = 1 := hχ1 hnotV
    have hgt : 1 / 2 < χ (stoneCechMapOfNonempty φ p') := by rw [h1]; norm_num
    exact hfp'_not (mem_closure_stoneCechUnit_preimage_Ici χ hgt)
  · refine Filter.mem_of_superset Filter.univ_mem fun p' _ ↦ ?_
    by_contra hnotV
    have h1 : χ (stoneCechMapOfNonempty φ p') = 1 := hχ1 hnotV
    have hgt : 1 / 2 < χ (stoneCechMapOfNonempty φ p') := by rw [h1]; norm_num
    exact hB (preimage_stoneCechUnit_Ici_nonempty χ hgt)

private lemma stoneCechMapOfNonempty_left_inv {A : Type*} {B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [Nonempty A] [Nonempty B]
    (φ : zeroSetGraph A ≃g zeroSetGraph B) (p : StoneCech A) :
    stoneCechMapOfNonempty φ.symm (stoneCechMapOfNonempty φ p) = p := by
  let p' := stoneCechMapOfNonempty φ.symm (stoneCechMapOfNonempty φ p)
  by_contra hne
  have : NormalSpace (StoneCech A) := NormalSpace.of_compactSpace_r1Space
  obtain ⟨χ, hχp, hχp', _⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr (Ne.symm hne))
  have hχp0 : χ p = 0 := hχp (Set.mem_singleton p)
  have hχp'1 : χ p' = 1 := hχp' (Set.mem_singleton p')
  have hplt : χ p < 1 / 2 := by rw [hχp0]; norm_num
  let S := stoneCechIicZeroSet χ hplt
  have hqS := (stoneCechMapOfNonempty_iff φ p S).mp (mem_closure_stoneCechUnit_preimage_Iic χ hplt)
  have hp'S := (stoneCechMapOfNonempty_iff φ.symm (stoneCechMapOfNonempty φ p)
    (nonemptyZeroSetOrderIsoOfGraphIso φ S)).mp hqS
  rw [nonemptyZeroSetOrderIsoOfGraphIso_symm, OrderIso.symm_apply_apply] at hp'S
  have hle : χ p' ≤ 1 / 2 := closure_stoneCechUnit_preimage_subset χ isClosed_Iic hp'S
  rw [hχp'1] at hle
  norm_num at hle

private noncomputable def stoneCechHomeomorphOfNonempty [Nonempty X] [Nonempty Y]
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) : StoneCech X ≃ₜ StoneCech Y where
  toFun := stoneCechMapOfNonempty φ
  invFun := stoneCechMapOfNonempty φ.symm
  left_inv := stoneCechMapOfNonempty_left_inv φ
  right_inv := stoneCechMapOfNonempty_left_inv φ.symm
  continuous_toFun := continuous_stoneCechMapOfNonempty φ
  continuous_invFun := continuous_stoneCechMapOfNonempty φ.symm

/-- Every graph isomorphism $\varphi \colon \Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$
canonically induces a homeomorphism $\beta X \simeq_{\mathrm{t}} \beta Y$. -/
noncomputable def stoneCechHomeomorphOfZeroSetGraphIso (φ : zeroSetGraph X ≃g zeroSetGraph Y) :
    StoneCech X ≃ₜ StoneCech Y := by
  classical
  exact if hX : IsEmpty X then
    have hY : IsEmpty Y := (isEmpty_of_zeroSetGraph_iso_iff φ).mp hX
    have hscX : IsEmpty (StoneCech X) := isEmpty_stoneCech_of_isEmpty
    have hscY : IsEmpty (StoneCech Y) := isEmpty_stoneCech_of_isEmpty
    { toFun := isEmptyElim
      invFun := isEmptyElim
      left_inv := isEmptyElim
      right_inv := isEmptyElim
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  else
    have hneX : Nonempty X := not_isEmpty_iff.mp hX
    have hneY : Nonempty Y := nonempty_of_zeroSetGraph_iso_left φ
    stoneCechHomeomorphOfNonempty φ

/-- `stoneCechHomeomorphOfZeroSetGraphIso φ` matches the induced order isomorphism on closures
of nonempty zero sets in $\beta X$ and $\beta Y$. -/
theorem mem_closure_stoneCechUnit_iff_stoneCechHomeomorph
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) (p : StoneCech X) (A : NonemptyZeroSet X) :
    p ∈ closure (stoneCechUnit '' (A : Set X)) ↔
      stoneCechHomeomorphOfZeroSetGraphIso φ p ∈
        closure (stoneCechUnit ''
          ((nonemptyZeroSetOrderIsoOfGraphIso φ A : NonemptyZeroSet Y) : Set Y)) := by
  classical
  by_cases hX : IsEmpty X
  · have hscX : IsEmpty (StoneCech X) := isEmpty_stoneCech_of_isEmpty
    exact isEmptyElim p
  · have hneX : Nonempty X := not_isEmpty_iff.mp hX
    have hneY : Nonempty Y := nonempty_of_zeroSetGraph_iso_left φ
    have he : stoneCechHomeomorphOfZeroSetGraphIso φ p = stoneCechMapOfNonempty φ p := by
      rw [stoneCechHomeomorphOfZeroSetGraphIso]
      split_ifs
      rfl
    rw [he]
    exact stoneCechMapOfNonempty_iff φ p A

end StoneCechHomeomorph

/-! ### 3. Bose--Das realcompact graph rigidity theorem -/

section RealcompactRigidity

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

private lemma mem_closure_stoneCechUnit_zeroSet_iff {A : Type*} [TopologicalSpace A] [T35Space A]
    (f : C(A, ℝ)) (a : A) :
    stoneCechUnit a ∈ closure (stoneCechUnit '' f.zeroSet) ↔ a ∈ f.zeroSet := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ subset_closure ⟨a, ha, rfl⟩⟩
  by_contra ha_not
  obtain ⟨U, hUo, hU⟩ := isInducing_stoneCechUnit.isOpen_iff.mp f.isClosed_zeroSet.isOpen_compl
  have haU : stoneCechUnit a ∈ U := by change a ∈ stoneCechUnit ⁻¹' U; rw [hU]; exact ha_not
  obtain ⟨_, ⟨hxU, a', ha', heq⟩⟩ := mem_closure_iff.mp ha U hUo haU
  have ha'U : a' ∈ stoneCechUnit ⁻¹' U := show stoneCechUnit a' ∈ U from heq.symm ▸ hxU
  rw [hU] at ha'U
  exact ha'U ha'

private lemma homeomorph_stoneCechUnit_mem_range_of_equiv {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] [T35Space A]
    (hB : TopologicalSpace.IsRealcompactSpace B)
    (e : StoneCech A ≃ₜ StoneCech B)
    (Ψ : NonemptyZeroSet A ≃o NonemptyZeroSet B)
    (he : ∀ (p : StoneCech A) (S : NonemptyZeroSet A),
      p ∈ closure (stoneCechUnit '' (S : Set A)) ↔
        e p ∈ closure (stoneCechUnit '' ((Ψ S : NonemptyZeroSet B) : Set B)))
    (a : A) : e (stoneCechUnit a) ∈ Set.range (stoneCechUnit (α := B)) := by
  by_contra hnot
  have hT35B : T35Space B := hB.t35Space
  -- Step 1: Separate `e (stoneCechUnit a)` from `stoneCechUnit '' B` via realcompactness of `B`.
  obtain ⟨Z, hZ, hqZ, hdisj⟩ :=
    (TopologicalSpace.isRealcompactSpace_iff_forall_zeroSet_disjoint_range B).mp hB
      (e (stoneCechUnit a)) hnot
  obtain ⟨Φ, hΦ⟩ := TopologicalSpace.mem_zeroSets_iff.mp hZ
  have hΦq : Φ (e (stoneCechUnit a)) = 0 := by rw [← mem_zeroSet_iff, hΦ]; exact hqZ
  have hΦ_ne : ∀ b : B, Φ (stoneCechUnit b) ≠ 0 := fun b hb ↦
    Set.disjoint_left.mp hdisj (hΦ ▸ hb) ⟨b, rfl⟩
  -- Step 2: Pull back shrinking neighborhoods `|Φ| ≤ 1 / (n + 1)` to force `a` into their
  -- common zero set and derive a contradiction in `B`.
  let Φ_abs : C(StoneCech B, ℝ) := ⟨fun z ↦ |Φ z|, Φ.continuous.abs⟩
  have hqO : ∀ n : ℕ, Φ_abs (e (stoneCechUnit a)) < (1 : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
    change |Φ (e (stoneCechUnit a))| < _
    rw [hΦq, abs_zero]
    positivity
  let W : ℕ → NonemptyZeroSet B := fun n ↦ stoneCechIicZeroSet Φ_abs (hqO n)
  have ha_mem : ∀ n : ℕ, a ∈ (Ψ.symm (W n) : Set A) := fun n ↦ by
    have hcl : stoneCechUnit a ∈ closure (stoneCechUnit '' (Ψ.symm (W n) : Set A)) := by
      have h := (he (stoneCechUnit a) (Ψ.symm (W n))).mpr
      rw [OrderIso.apply_symm_apply] at h
      exact h (mem_closure_stoneCechUnit_preimage_Iic Φ_abs (hqO n))
    obtain ⟨f, hf⟩ := TopologicalSpace.mem_zeroSets_iff.mp (Ψ.symm (W n)).mem_zeroSets
    rw [← hf] at hcl ⊢
    exact (mem_closure_stoneCechUnit_zeroSet_iff f a).mp hcl
  let C : NonemptyZeroSet A :=
    ⟨⋂ n : ℕ, (Ψ.symm (W n) : Set A),
      TopologicalSpace.iInter_mem_zeroSets fun n ↦ (Ψ.symm (W n)).mem_zeroSets,
      ⟨a, Set.mem_iInter.mpr ha_mem⟩⟩
  have hC_sub : (Ψ C : Set B) ⊆ ⋂ n : ℕ, (W n : Set B) := Set.subset_iInter fun n ↦
    (OrderIso.le_symm_apply Ψ).mp (Set.iInter_subset _ n)
  obtain ⟨b, hb⟩ := (Ψ C).nonempty
  have hb_inter := hC_sub hb
  have hb0 : Φ (stoneCechUnit b) = 0 := by
    by_contra hne0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hne0)
    have hle : |Φ (stoneCechUnit b)| ≤ (1 : ℝ) / ((n : ℝ) + 1) := Set.mem_iInter.mp hb_inter n
    exact lt_irrefl _ (hle.trans_lt hn)
  exact hΦ_ne b hb0

private lemma stoneCechHomeomorph_mem_range_fwd
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y)
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) (x : X) :
    stoneCechHomeomorphOfZeroSetGraphIso φ (stoneCechUnit x) ∈
      Set.range (stoneCechUnit (α := Y)) := by
  have hT35X : T35Space X := hX.t35Space
  exact homeomorph_stoneCechUnit_mem_range_of_equiv hY (stoneCechHomeomorphOfZeroSetGraphIso φ)
    (nonemptyZeroSetOrderIsoOfGraphIso φ) (mem_closure_stoneCechUnit_iff_stoneCechHomeomorph φ) x

private lemma stoneCechHomeomorph_mem_range_inv
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y)
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) (y : Y) :
    (stoneCechHomeomorphOfZeroSetGraphIso φ).symm (stoneCechUnit y) ∈
      Set.range (stoneCechUnit (α := X)) := by
  have hT35Y : T35Space Y := hY.t35Space
  exact homeomorph_stoneCechUnit_mem_range_of_equiv hX
    (stoneCechHomeomorphOfZeroSetGraphIso φ).symm (nonemptyZeroSetOrderIsoOfGraphIso φ).symm
    (fun q B ↦ by
      have h := mem_closure_stoneCechUnit_iff_stoneCechHomeomorph φ
        ((stoneCechHomeomorphOfZeroSetGraphIso φ).symm q)
        ((nonemptyZeroSetOrderIsoOfGraphIso φ).symm B)
      rw [Homeomorph.apply_symm_apply, OrderIso.apply_symm_apply] at h
      exact h.symm) y

private noncomputable def rangeHomeomorphOfZeroSetGraphIso
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y)
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) :
    Set.range (stoneCechUnit (α := X)) ≃ₜ Set.range (stoneCechUnit (α := Y)) where
  toFun p := ⟨stoneCechHomeomorphOfZeroSetGraphIso φ p.val,
    p.property.elim fun x hx ↦ hx ▸ stoneCechHomeomorph_mem_range_fwd hX hY φ x⟩
  invFun q := ⟨(stoneCechHomeomorphOfZeroSetGraphIso φ).symm q.val,
    q.property.elim fun y hy ↦ hy ▸ stoneCechHomeomorph_mem_range_inv hX hY φ y⟩
  left_inv p := Subtype.ext ((stoneCechHomeomorphOfZeroSetGraphIso φ).symm_apply_apply p.val)
  right_inv q := Subtype.ext ((stoneCechHomeomorphOfZeroSetGraphIso φ).apply_symm_apply q.val)
  continuous_toFun :=
    ((stoneCechHomeomorphOfZeroSetGraphIso φ).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((stoneCechHomeomorphOfZeroSetGraphIso φ).symm.continuous.comp
      continuous_subtypeVal).subtype_mk _

private noncomputable def homeomorphOfZeroSetGraphIsoOfNonempty [T35Space X] [T35Space Y]
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y)
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) : X ≃ₜ Y :=
  (isEmbedding_stoneCechUnit.toHomeomorph.trans
    (rangeHomeomorphOfZeroSetGraphIso hX hY φ)).trans
    isEmbedding_stoneCechUnit.toHomeomorph.symm

/-- **Bose--Das Realcompact Graph Rigidity Theorem**: for any realcompact spaces $X$ and $Y$, a
graph isomorphism $\varphi \colon \Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$ canonically
induces a homeomorphism $X \simeq_{\mathrm{t}} Y$. -/
noncomputable def homeomorphOfZeroSetGraphIso
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y)
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) : X ≃ₜ Y := by
  classical
  have _ : T35Space X := hX.t35Space
  have _ : T35Space Y := hY.t35Space
  exact if hEmpty : IsEmpty X then
    have hEmptyY : IsEmpty Y := (isEmpty_of_zeroSetGraph_iso_iff φ).mp hEmpty
    { toFun := isEmptyElim
      invFun := isEmptyElim
      left_inv := isEmptyElim
      right_inv := isEmptyElim
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  else
    homeomorphOfZeroSetGraphIsoOfNonempty hX hY φ

/-- `homeomorphOfZeroSetGraphIso` intertwines `stoneCechUnit` with
`stoneCechHomeomorphOfZeroSetGraphIso`. -/
theorem stoneCechUnit_homeomorphOfZeroSetGraphIso
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y)
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) (x : X) :
    stoneCechUnit (homeomorphOfZeroSetGraphIso hX hY φ x) =
      stoneCechHomeomorphOfZeroSetGraphIso φ (stoneCechUnit x) := by
  classical
  have hne : ¬ IsEmpty X := not_isEmpty_iff.mpr ⟨x⟩
  have _ : T35Space X := hX.t35Space
  have _ : T35Space Y := hY.t35Space
  rw [homeomorphOfZeroSetGraphIso]
  split_ifs
  simp only [homeomorphOfZeroSetGraphIsoOfNonempty, Homeomorph.trans_apply]
  have hsymm : ∀ q : Set.range (stoneCechUnit (α := Y)),
      stoneCechUnit (isEmbedding_stoneCechUnit.toHomeomorph.symm q) = q.val := fun q ↦
    congrArg Subtype.val (isEmbedding_stoneCechUnit.toHomeomorph.apply_symm_apply q)
  rw [hsymm]
  rfl

/-- `homeomorphOfZeroSetGraphIso` sends the zero set of $u$ onto the zero set of $\varphi(u)$. -/
theorem mem_zeroSet_homeomorphOfZeroSetGraphIso_iff
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y)
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) (u : {f : C(X, ℝ) // ¬ IsUnit f}) (x : X) :
    homeomorphOfZeroSetGraphIso hX hY φ x ∈ (φ u).val.zeroSet ↔ x ∈ u.val.zeroSet := by
  have hT35X : T35Space X := hX.t35Space
  have hT35Y : T35Space Y := hY.t35Space
  rw [← mem_closure_stoneCechUnit_zeroSet_iff (φ u).val, stoneCechUnit_homeomorphOfZeroSetGraphIso,
    ← mem_closure_stoneCechUnit_zeroSet_iff u.val]
  have he := mem_closure_stoneCechUnit_iff_stoneCechHomeomorph φ (stoneCechUnit x)
    (NonemptyZeroSet.ofNonunit u)
  rw [nonemptyZeroSetOrderIsoOfGraphIso_ofNonunit] at he
  exact he.symm

/-- Every graph isomorphism $\varphi \colon \Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$ between
realcompact spaces induces a ring isomorphism $C(X, \mathbb{R}) \simeq+* C(Y, \mathbb{R})$. -/
@[expose]
noncomputable def realRingEquivOfZeroSetGraphIso
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y)
    (φ : zeroSetGraph X ≃g zeroSetGraph Y) : C(X, ℝ) ≃+* C(Y, ℝ) :=
  (homeomorphOfZeroSetGraphIso hX hY φ).continuousMapRingEquiv ℝ

/-- For realcompact spaces $X$ and $Y$, $\Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$ if and
only if $X \simeq_{\mathrm{t}} Y$. -/
theorem nonempty_zeroSetGraph_iso_iff_nonempty_homeomorph
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y) :
    Nonempty (zeroSetGraph X ≃g zeroSetGraph Y) ↔ Nonempty (X ≃ₜ Y) :=
  ⟨fun ⟨φ⟩ ↦ ⟨homeomorphOfZeroSetGraphIso hX hY φ⟩, fun ⟨h⟩ ↦ ⟨h.zeroSetGraphIso⟩⟩

/-- For realcompact spaces $X$ and $Y$, $\Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$ if and
only if $C(X, \mathbb{R}) \simeq+* C(Y, \mathbb{R})$. -/
theorem nonempty_zeroSetGraph_iso_iff_nonempty_realRingEquiv
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y) :
    Nonempty (zeroSetGraph X ≃g zeroSetGraph Y) ↔ Nonempty (C(X, ℝ) ≃+* C(Y, ℝ)) :=
  (nonempty_zeroSetGraph_iso_iff_nonempty_homeomorph hX hY).trans
    (nonempty_homeomorph_iff_nonempty_realRingEquiv hX hY)

/-- For realcompact spaces $X$ and $Y$, $\Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$ if and
only if $C(X, \mathbb{R}_{\ge 0}) \simeq+* C(Y, \mathbb{R}_{\ge 0})$. -/
theorem nonempty_zeroSetGraph_iso_iff_nonempty_nnrealRingEquiv
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y) :
    Nonempty (zeroSetGraph X ≃g zeroSetGraph Y) ↔ Nonempty (C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) :=
  (nonempty_zeroSetGraph_iso_iff_nonempty_homeomorph hX hY).trans
    (nonempty_homeomorph_iff_nonempty_nnrealRingEquiv hX hY)

/-- Concrete sharpness witness for Bose--Das realcompact rigidity: $\Gamma(C(\mathbb{R}))$ and
$\Gamma(C([0, 1]))$ are non-isomorphic because $\mathbb{R}$ and $[0, 1]$ are realcompact and
non-homeomorphic ($\mathbb{R}$ is non-compact). -/
theorem not_nonempty_zeroSetGraph_iso_real_Icc :
    ¬ Nonempty (zeroSetGraph ℝ ≃g zeroSetGraph (Set.Icc (0 : ℝ) 1)) := by
  rintro ⟨φ⟩
  have hIcc : TopologicalSpace.IsRealcompactSpace (Set.Icc (0 : ℝ) 1) :=
    TopologicalSpace.IsRealcompactSpace.of_compactSpace
  let e := homeomorphOfZeroSetGraphIso TopologicalSpace.isRealcompactSpace_real hIcc φ
  have : CompactSpace ℝ := e.symm.compactSpace
  exact Real.not_isPseudocompact TopologicalSpace.IsPseudocompact.of_compactSpace

/-- Positive witness: $\Gamma(C(\mathbb{R}))$ is isomorphic to itself. -/
theorem nonempty_zeroSetGraph_iso_real :
    Nonempty (zeroSetGraph ℝ ≃g zeroSetGraph ℝ) :=
  ⟨(Homeomorph.refl ℝ).zeroSetGraphIso⟩

/-- Nontrivial automorphism witness on $\Gamma(C(\mathbb{R}))$: translation $x \mapsto x + 1$
induces a graph automorphism of $\Gamma(C(\mathbb{R}))$ distinct from the identity. -/
theorem exists_ne_refl_zeroSetGraph_iso_real :
    ∃ φ : zeroSetGraph ℝ ≃g zeroSetGraph ℝ, φ ≠ SimpleGraph.Iso.refl := by
  refine ⟨(Homeomorph.addRight (1 : ℝ)).zeroSetGraphIso, fun heq ↦ ?_⟩
  let u : {f : C(ℝ, ℝ) // ¬ IsUnit f} :=
    ⟨ContinuousMap.id ℝ, by
      rw [isUnit_iff_zeroSet_eq_empty]
      intro h0
      have : (0 : ℝ) ∈ (ContinuousMap.id ℝ).zeroSet := rfl
      rw [h0] at this
      exact this⟩
  have h := DFunLike.congr_fun (congrArg Subtype.val (congrArg (fun ψ ↦ ψ u) heq)) 0
  change (0 : ℝ) - 1 = 0 at h
  norm_num at h

end RealcompactRigidity

end ContinuousMap
