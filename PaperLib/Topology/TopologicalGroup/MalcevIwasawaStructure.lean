/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.LocallyCompactGroupLie.SolvableRadical
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.Basic

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.ZMod.Basic
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.SerreFibration.Exact

/-!
# The Malcev--Iwasawa Structure Theorem for Connected Locally Compact Groups

This module states the canonical Malcev--Iwasawa--Montgomery--Zippin structure theorem for
connected locally compact Hausdorff topological groups as a single published megatheorem,
establishes under standard Lean axioms its unconditional base cases, hypothesis-sharpness
counterexamples, a Serre fibration five-lemma for bases, and a mod-2 top-homology dimension bound
for weak homotopy equivalences between compact connected topological manifolds, and derives the
pointed subgroup-fixing Euclidean decomposition of connected finite-dimensional real Lie groups.

## Main results

* `PaperLib.TopologicalGroup.malcev_iwasawa_connected_locallyCompact`: every connected locally
  compact Hausdorff topological group `G` admits a maximal compact subgroup `K`, a natural number
  `r`, and subgroups `H : Fin r → Subgroup G` each isomorphic as a topological group to
  `Multiplicative ℝ` such that ordered multiplication `K × (∀ i, H i) → G` is a homeomorphism and
  every compact subgroup of `G` conjugates into `K`.
* `PaperLib.TopologicalGroup.isWeakHomotopyEquivalence_base_of_commSq` (standard Lean axioms):
  Serre fibration five-lemma for bases over path-connected spaces with path-connected fibers.
* `PaperLib.TopologicalGroup.finrank_le_of_isWeakHomotopyEquivalence_compact_connected` (standard
  Lean axioms): if a compact connected `d₁`-manifold maps by a weak homotopy equivalence to a
  compact connected `d₂`-manifold, then `d₂ ≤ d₁`.
* `PaperLib.TopologicalGroup.exists_maxCompact_prod_euclidean_fixing_subgroup`: for a connected
  finite-dimensional real Lie group `G` and compact subgroup `C ≤ G`, there exist a maximal compact
  subgroup `K ≥ C` and a homeomorphism `e : K × EuclideanSpace ℝ (Fin (lieDim G - lieDim K)) ≃ₜ G`
  satisfying `e (k, 0) = k` for all `k : K`.
* `PaperLib.TopologicalGroup.isWeakHomotopyEquivalence_subtype_of_isMaximalCompact`: the inclusion
  of a maximal compact subgroup into a connected finite-dimensional real Lie group is a weak
  homotopy equivalence.

## References

* A. I. Malcev, *On the theory of the Lie groups in the large*, Mat. Sb. (N.S.) 16(58) (1945),
  163--190 (MR0013168).
* K. Iwasawa, *On some types of topological groups*, Ann. of Math. (2) 50 (1949), 507--558,
  Theorems 6 and 13 (DOI: `10.2307/1969548`).
* D. Montgomery and L. Zippin, *Topological Transformation Groups*, Interscience Publishers,
  New York, 1955, §4.13, Theorem, p. 188 (MR0073104).
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer Monographs in
  Mathematics, Springer, New York, 2012, Theorem 14.1.3 (DOI: `10.1007/978-0-387-84794-8`).
* T. Tao, *Hilbert's Fifth Problem and Related Topics*, Graduate Studies in Mathematics 153,
  American Mathematical Society, Providence, RI, 2014 (DOI: `10.1090/gsm/153`).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 3.3, 4.1, and 4.2
  (ISBN: `0-521-79540-0`).
-/

public section

open CategoryTheory Set
open scoped Topology Topology.Homotopy

universe u

namespace PaperLib.TopologicalGroup

/-! ### 1. The canonical locally compact Malcev--Iwasawa megatheorem -/

/-- **Malcev--Iwasawa Structure Theorem for Connected Locally Compact Groups**
(Malcev 1945, *Mat. Sb. (N.S.)* 16(58), 163--190, MR0013168;
Iwasawa 1949, *On some types of topological groups*, *Ann. of Math.* (2) 50, 507--558,
Theorems 6 and 13, DOI: `10.2307/1969548`;
Montgomery--Zippin 1955, *Topological Transformation Groups*, Interscience, §4.13, Theorem, p. 188,
MR0073104;
Hilgert--Neeb 2012, *Structure and Geometry of Lie Groups*, Springer, Theorem 14.1.3,
DOI: `10.1007/978-0-387-84794-8`;
Tao 2014, *Hilbert's Fifth Problem and Related Topics*, AMS GSM 153, DOI: `10.1090/gsm/153`):
every connected locally compact Hausdorff topological group `G` admits a maximal compact subgroup
`K`, a natural number `r`, and subgroups `H₀, ..., H_{r-1} ≤ G` each isomorphic as a topological
group to `Multiplicative ℝ` such that ordered multiplication `K × (∀ i : Fin r, H i) → G` is a
homeomorphism and every compact subgroup of `G` is conjugate into `K`. -/
megatheorem malcev_iwasawa_connected_locallyCompact
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [ConnectedSpace G] :
    ∃ (K : Subgroup G) (r : ℕ) (H : Fin r → Subgroup G),
      K.IsMaximalCompact ∧
      (∀ i : Fin r, Nonempty (H i ≃ₜ* Multiplicative ℝ)) ∧
      IsHomeomorph (fun p : K × ((i : Fin r) → H i) ↦
        (p.1 : G) * (List.ofFn fun i : Fin r ↦ (p.2 i : G)).prod) ∧
      (∀ C : Subgroup G, IsCompact (C : Set G) →
        ∃ g : G, C ≤ K.map (MulAut.conj g).toMonoidHom)

/-! ### 2. Unconditional base cases and hypothesis-sharpness checks -/

private theorem malcev_iwasawa_of_compactSpace (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] :
    ∃ (K : Subgroup G) (r : ℕ) (H : Fin r → Subgroup G),
      K.IsMaximalCompact ∧
      (∀ i : Fin r, Nonempty (H i ≃ₜ* Multiplicative ℝ)) ∧
      IsHomeomorph (fun p : K × ((i : Fin r) → H i) ↦
        (p.1 : G) * (List.ofFn fun i : Fin r ↦ (p.2 i : G)).prod) ∧
      (∀ C : Subgroup G, IsCompact (C : Set G) →
        ∃ g : G, C ≤ K.map (MulAut.conj g).toMonoidHom) := by
  refine ⟨⊤, 0, fun i ↦ i.elim0,
    Subgroup.isMaximalCompact_iff.mpr ⟨isCompact_univ, fun H _ hH ↦ le_antisymm hH le_top⟩,
    fun i ↦ i.elim0, ?_, fun C _ ↦ ⟨1, fun x _ ↦ ⟨x, trivial, by simp⟩⟩⟩
  let e : (⊤ : Subgroup G) ×
      ((i : Fin 0) → ((fun j : Fin 0 ↦ j.elim0) i : Subgroup G)) ≃ₜ G :=
    { toFun := fun p ↦ (p.1 : G)
      invFun := fun g ↦ (⟨g, trivial⟩, fun i ↦ i.elim0)
      left_inv := fun p ↦ Prod.ext (Subtype.ext rfl) (funext fun i ↦ i.elim0)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtypeVal.comp continuous_fst
      continuous_invFun := (continuous_id.subtype_mk _).prodMk (continuous_pi fun i ↦ i.elim0) }
  have hfun : (fun p : (⊤ : Subgroup G) ×
        ((i : Fin 0) → ((fun j : Fin 0 ↦ j.elim0) i : Subgroup G)) ↦
        (p.1 : G) * (List.ofFn fun i : Fin 0 ↦ (p.2 i : G)).prod) = e := by
    ext p
    simp [e]
  rw [hfun]
  exact e.isHomeomorph

private theorem malcev_iwasawa_multiplicative_real :
    ∃ (K : Subgroup (Multiplicative ℝ)) (r : ℕ) (H : Fin r → Subgroup (Multiplicative ℝ)),
      K.IsMaximalCompact ∧
      (∀ i : Fin r, Nonempty (H i ≃ₜ* Multiplicative ℝ)) ∧
      IsHomeomorph (fun p : K × ((i : Fin r) → H i) ↦
        (p.1 : Multiplicative ℝ) * (List.ofFn fun i : Fin r ↦ (p.2 i : Multiplicative ℝ)).prod) ∧
      (∀ C : Subgroup (Multiplicative ℝ), IsCompact (C : Set (Multiplicative ℝ)) →
        ∃ g : Multiplicative ℝ, C ≤ K.map (MulAut.conj g).toMonoidHom) := by
  let eTop : (⊤ : Subgroup (Multiplicative ℝ)) ≃ₜ* Multiplicative ℝ :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_id.subtype_mk _ }
  have hbotMax : (⊥ : Subgroup (Multiplicative ℝ)).IsMaximalCompact :=
    _root_.TopologicalGroup.isMaximalCompact_multiplicative_real_iff.mpr rfl
  refine ⟨⊥, 1, fun _ ↦ ⊤, hbotMax, fun _ ↦ ⟨eTop⟩, ?_, ?_⟩
  · let e : (⊥ : Subgroup (Multiplicative ℝ)) ×
        ((i : Fin 1) → ((⊤ : Subgroup (Multiplicative ℝ)) : Subgroup (Multiplicative ℝ))) ≃ₜ
        Multiplicative ℝ :=
      { toFun := fun p ↦ (p.2 0 : Multiplicative ℝ)
        invFun := fun g ↦ (1, fun _ ↦ ⟨g, trivial⟩)
        left_inv := fun p ↦ Prod.ext (Subtype.ext (Subgroup.mem_bot.mp p.1.property).symm)
          (funext fun i ↦ by fin_cases i; rfl)
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtypeVal.comp ((continuous_apply 0).comp continuous_snd)
        continuous_invFun := continuous_const.prodMk
          (continuous_pi fun _ ↦ continuous_id.subtype_mk _) }
    have hfun : (fun p : (⊥ : Subgroup (Multiplicative ℝ)) ×
          ((i : Fin 1) → ((⊤ : Subgroup (Multiplicative ℝ)) : Subgroup (Multiplicative ℝ))) ↦
          (p.1 : Multiplicative ℝ) *
            (List.ofFn fun i : Fin 1 ↦ (p.2 i : Multiplicative ℝ)).prod) = e := by
      ext p
      have h1 : (p.1 : Multiplicative ℝ) = 1 := Subgroup.mem_bot.mp p.1.property
      simp [e, h1]
    rw [hfun]
    exact e.isHomeomorph
  · intro C hC
    refine ⟨1, ?_⟩
    have hbot : C = ⊥ := ((Subgroup.isMaximalCompact_iff.mp hbotMax).2 C hC bot_le).symm
    rw [hbot]
    exact bot_le

private theorem not_malcev_iwasawa_multiplicative_int :
    ¬ ∃ (K : Subgroup (Multiplicative ℤ)) (r : ℕ) (H : Fin r → Subgroup (Multiplicative ℤ)),
      K.IsMaximalCompact ∧
      (∀ i : Fin r, Nonempty (H i ≃ₜ* Multiplicative ℝ)) ∧
      IsHomeomorph (fun p : K × ((i : Fin r) → H i) ↦
        (p.1 : Multiplicative ℤ) * (List.ofFn fun i : Fin r ↦ (p.2 i : Multiplicative ℤ)).prod) ∧
      (∀ C : Subgroup (Multiplicative ℤ), IsCompact (C : Set (Multiplicative ℤ)) →
        ∃ g : Multiplicative ℤ, C ≤ K.map (MulAut.conj g).toMonoidHom) := by
  rintro ⟨K, r, H, hK, hH, hhomeo, _⟩
  cases r with
  | zero =>
    have hKcomp : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    have hcomp : CompactSpace (Multiplicative ℤ) := hhomeo.homeomorph.compactSpace
    have hfin : (Set.univ : Set (Multiplicative ℤ)).Finite :=
      (isCompact_univ_iff.mpr hcomp).finite_of_discrete
    have _ : Finite ℤ := Set.finite_univ_iff.mp hfin
    exact _root_.not_finite ℤ
  | succ r' =>
    obtain ⟨e⟩ := hH 0
    have hpreR : _root_.IsPreconnected (Set.univ : Set (Multiplicative ℝ)) :=
      isPreconnected_univ (α := ℝ)
    have hpreH : _root_.IsPreconnected (Set.univ : Set (H 0)) := by
      have h := hpreR.image e.symm e.symm.continuous.continuousOn
      rwa [Set.image_univ, e.symm.surjective.range_eq] at h
    have hsubH : (Set.univ : Set (H 0)).Subsingleton := by
      intro x _ y _
      by_contra hxy
      have hsep : (Set.univ : Set (H 0)) ⊆ {x} ∪ ({x}ᶜ) := fun z _ ↦ by
        by_cases hz : z = x <;> simp [hz]
      have hne := hpreH {x} ({x}ᶜ) (isOpen_discrete _) (isOpen_discrete _) hsep
        ⟨x, trivial, rfl⟩ ⟨y, trivial, fun hy ↦ hxy hy.symm⟩
      rcases hne with ⟨z, _, rfl, hz⟩
      exact hz rfl
    have hne : (Multiplicative.ofAdd (0 : ℝ)) ≠ Multiplicative.ofAdd (1 : ℝ) := by
      intro h
      exact zero_ne_one (Multiplicative.ofAdd.injective h)
    exact hne (e.symm.injective (hsubH trivial trivial))

private theorem not_malcev_iwasawa_multiplicative_nat_pi_real :
    ¬ ∃ (K : Subgroup (Multiplicative (ℕ → ℝ))) (r : ℕ)
        (H : Fin r → Subgroup (Multiplicative (ℕ → ℝ))),
      K.IsMaximalCompact ∧
      (∀ i : Fin r, Nonempty (H i ≃ₜ* Multiplicative ℝ)) ∧
      IsHomeomorph (fun p : K × ((i : Fin r) → H i) ↦
        (p.1 : Multiplicative (ℕ → ℝ)) *
          (List.ofFn fun i : Fin r ↦ (p.2 i : Multiplicative (ℕ → ℝ))).prod) ∧
      (∀ C : Subgroup (Multiplicative (ℕ → ℝ)), IsCompact (C : Set (Multiplicative (ℕ → ℝ))) →
        ∃ g : Multiplicative (ℕ → ℝ), C ≤ K.map (MulAut.conj g).toMonoidHom) := by
  rintro ⟨K, r, H, hK, hH, hhomeo, _⟩
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have _ : ∀ i : Fin r, LocallyCompactSpace (H i) := fun i ↦ by
    obtain ⟨e⟩ := hH i
    have _ : LocallyCompactSpace (Multiplicative ℝ) :=
      (inferInstance : LocallyCompactSpace ℝ)
    exact e.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have _ : LocallyCompactSpace (K × ((i : Fin r) → H i)) := inferInstance
  have _ : LocallyCompactSpace (Multiplicative (ℕ → ℝ)) :=
    hhomeo.homeomorph.symm.isOpenEmbedding.locallyCompactSpace
  let eM : (ℕ → ℝ) ≃ₜ Multiplicative (ℕ → ℝ) :=
    { toFun := Multiplicative.ofAdd
      invFun := Multiplicative.toAdd
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  have _ : LocallyCompactSpace (ℕ → ℝ) := eM.isOpenEmbedding.locallyCompactSpace
  obtain ⟨s, hs_comp, hs_nhds⟩ := exists_compact_mem_nhds (0 : ℕ → ℝ)
  rw [nhds_pi, Filter.mem_pi'] at hs_nhds
  obtain ⟨I, t, ht_nhds, ht_sub⟩ := hs_nhds
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset I
  have hsurj : Set.SurjOn (Function.eval n) s Set.univ := by
    intro y _
    refine ⟨Function.update (0 : ℕ → ℝ) n y, ht_sub ?_, ?_⟩
    · intro i hi
      have hin : i ≠ n := fun h ↦ hn (h ▸ hi)
      simpa [Function.update_of_ne hin] using mem_of_mem_nhds (ht_nhds i)
    · exact Function.update_self n y (0 : ℕ → ℝ)
  have hcompR : IsCompact (Set.univ : Set ℝ) := by
    have hEq : Function.eval n '' s = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ hsurj (Set.mem_univ y)
    rw [← hEq]
    exact hs_comp.image (continuous_apply n)
  exact not_compactSpace_iff.mpr (by infer_instance : NoncompactSpace ℝ)
    (isCompact_univ_iff.mp hcompR)

/-! ### 3. Serre fibration five-lemma for bases -/

section SerreBaseFiveLemma

variable {E₁ B₁ E₂ B₂ : TopCat.{u}} {p₁ : E₁ ⟶ B₁} {p₂ : E₂ ⟶ B₂}
  {fE : E₁ ⟶ E₂} {fB : B₁ ⟶ B₂}

private theorem map_map_fiberι (sq : CommSq fE p₁ p₂ fB) {b₁ : B₁} (e₁ : p₁.fiber b₁)
    {N : Type*} {x₂ : E₂} (hx : fE e₁.val = x₂) (w : HomotopyGroup N (p₁.fiber b₁) e₁) :
    HomotopyGroup.map fE.hom hx
        (HomotopyGroup.map (p₁.fiberι b₁).hom (TopCat.Hom.fiberι_apply p₁ b₁ e₁) w) =
      HomotopyGroup.map (p₂.fiberι (fB b₁)).hom
        ((TopCat.Hom.fiberι_apply p₂ (fB b₁) _).trans ((sq.fiberMap_apply_coe b₁ e₁).trans hx))
        (HomotopyGroup.map (sq.fiberMap b₁).hom rfl w) := by
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom (sq.fiberMap_comp_fiberι b₁)).symm _ _ w

private theorem map_proj_map (sq : CommSq fE p₁ p₂ fB) {b₁ : B₁} (e₁ : p₁.fiber b₁)
    {N : Type*} {x₂ : E₂} (hx : fE e₁.val = x₂) (hx' : p₂ x₂ = fB b₁)
    (x : HomotopyGroup N E₁ e₁.val) :
    HomotopyGroup.map p₂.hom hx' (HomotopyGroup.map fE.hom hx x) =
      HomotopyGroup.map fB.hom rfl
        (HomotopyGroup.map p₁.hom (Set.mem_singleton_iff.1 e₁.property) x) := by
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom sq.w) _ _ x

private theorem bijective_base_pi1 (hp₁ : TauCeti.TopCat.serreFibrations p₁)
    (hp₂ : TauCeti.TopCat.serreFibrations p₂) (sq : CommSq fE p₁ p₂ fB)
    {b₁ : B₁} (e₁ : p₁.fiber b₁)
    [PathConnectedSpace (p₁.fiber b₁)] [PathConnectedSpace (p₂.fiber (fB b₁))]
    (hfE : fE.hom.IsWeakHomotopyEquivalence)
    (hfF : (sq.fiberMap b₁).hom.IsWeakHomotopyEquivalence) :
    Function.Bijective (HomotopyGroup.map (N := Option (Fin 0)) fB.hom rfl :
      HomotopyGroup (Option (Fin 0)) B₁ b₁ → HomotopyGroup (Option (Fin 0)) B₂ (fB b₁)) := by
  classical
  have hx : fE e₁.val = (sq.fiberMap b₁ e₁).val := (sq.fiberMap_apply_coe b₁ e₁).symm
  have hx' : p₂ (sq.fiberMap b₁ e₁).val = fB b₁ :=
      Set.mem_singleton_iff.1 (sq.fiberMap b₁ e₁).property
  have hp₁_surj : Function.Surjective
      (HomotopyGroup.map (N := Option (Fin 0)) p₁.hom (Set.mem_singleton_iff.1 e₁.property)) := by
    intro y
    have hsub : Subsingleton (HomotopyGroup (Fin 0) (p₁.fiber b₁) e₁) :=
      (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero e₁).1 inferInstance
    exact (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp₁).2
      (Subsingleton.elim _ _)
  have hp₂_surj : Function.Surjective
      (HomotopyGroup.map (N := Option (Fin 0)) p₂.hom hx') := by
    intro y'
    have hsub : Subsingleton (HomotopyGroup (Fin 0) (p₂.fiber (fB b₁)) (sq.fiberMap b₁ e₁)) :=
      (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (sq.fiberMap b₁ e₁)).1
        inferInstance
    exact (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp₂).2
      (Subsingleton.elim _ _)
  have hE_bij : Function.Bijective
      (HomotopyGroup.map (N := Option (Fin 0)) fE.hom hx) := by
    have h := hfE.map_bijective (Option (Fin 0)) e₁.val
    generalize hgen : (sq.fiberMap b₁ e₁).val = x₂ at hx
    subst hx
    exact h
  refine ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_one
        (HomotopyGroup.mapHom (N := Option (Fin 0)) fB.hom rfl)).2 fun y hy ↦ ?_
    rw [HomotopyGroup.mapHom_apply] at hy
    obtain ⟨x, rfl⟩ := hp₁_surj y
    have hpx2 : HomotopyGroup.map p₂.hom hx' (HomotopyGroup.map fE.hom hx x) = 1 := by
      rw [map_proj_map sq e₁ hx hx' x, hy]
    obtain ⟨w₂, hw₂⟩ := (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hp₂).2
      (hpx2.trans HomotopyGroup.mk_const_eq_one.symm)
    obtain ⟨w₁, rfl⟩ := (hfF.map_bijective (Option (Fin 0)) e₁).2 w₂
    have hx_eq : HomotopyGroup.map fE.hom hx
        (HomotopyGroup.map (p₁.fiberι b₁).hom (TopCat.Hom.fiberι_apply p₁ b₁ e₁) w₁) =
        HomotopyGroup.map fE.hom hx x := by
      rw [map_map_fiberι sq e₁ hx w₁, hw₂]
    have hx_fib : x = HomotopyGroup.map (p₁.fiberι b₁).hom
        (TopCat.Hom.fiberι_apply p₁ b₁ e₁) w₁ := (hE_bij.1 hx_eq).symm
    rw [hx_fib]
    exact ((TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hp₁).1 ⟨w₁, rfl⟩).trans
      HomotopyGroup.mk_const_eq_one
  · intro y'
    obtain ⟨x', rfl⟩ := hp₂_surj y'
    obtain ⟨x, rfl⟩ := hE_bij.2 x'
    exact ⟨HomotopyGroup.map p₁.hom (Set.mem_singleton_iff.1 e₁.property) x,
      (map_proj_map sq e₁ hx hx' x).symm⟩

private theorem bijective_base_pi_succ_succ (hp₁ : TauCeti.TopCat.serreFibrations p₁)
    (hp₂ : TauCeti.TopCat.serreFibrations p₂) (sq : CommSq fE p₁ p₂ fB)
    {b₁ : B₁} (e₁ : p₁.fiber b₁) {N : Type*} [Finite N] [Nonempty N]
    (hfE : fE.hom.IsWeakHomotopyEquivalence)
    (hfF : (sq.fiberMap b₁).hom.IsWeakHomotopyEquivalence) :
    Function.Bijective (HomotopyGroup.map (N := Option N) fB.hom rfl :
      HomotopyGroup (Option N) B₁ b₁ → HomotopyGroup (Option N) B₂ (fB b₁)) := by
  classical
  have hx : fE e₁.val = (sq.fiberMap b₁ e₁).val := (sq.fiberMap_apply_coe b₁ e₁).symm
  have hx' : p₂ (sq.fiberMap b₁ e₁).val = fB b₁ :=
      Set.mem_singleton_iff.1 (sq.fiberMap b₁ e₁).property
  have hE_bijN : Function.Bijective (HomotopyGroup.map (N := N) fE.hom hx) := by
    have h := hfE.map_bijective N e₁.val
    generalize hgen : (sq.fiberMap b₁ e₁).val = x₂ at hx
    subst hx
    exact h
  have hE_bijON : Function.Bijective (HomotopyGroup.map (N := Option N) fE.hom hx) := by
    have h := hfE.map_bijective (Option N) e₁.val
    generalize hgen : (sq.fiberMap b₁ e₁).val = x₂ at hx
    subst hx
    exact h
  have hF_bijN := hfF.map_bijective N e₁
  have hF_bijON := hfF.map_bijective (Option N) e₁
  refine ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_one
        (HomotopyGroup.mapHom (N := Option N) fB.hom rfl)).2 fun y hy ↦ ?_
    rw [HomotopyGroup.mapHom_apply] at hy
    have hbdry : TauCeti.TopCat.fibrationBoundary hp₁ e₁ y = ⟦GenLoop.const⟧ := by
      apply hF_bijN.1
      rw [← TauCeti.TopCat.fibrationBoundary_map sq hp₁ hp₂, hy]
      rw [← TauCeti.TopCat.coe_fibrationBoundaryHom (N := N) hp₂ (sq.fiberMap b₁ e₁),
        map_one, HomotopyGroup.map_mk, GenLoop.map_const, HomotopyGroup.mk_const_eq_one]
    obtain ⟨x, rfl⟩ :=
      (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp₁).2 hbdry
    have hpx2 : HomotopyGroup.map p₂.hom hx' (HomotopyGroup.map fE.hom hx x) = 1 := by
      rw [map_proj_map sq e₁ hx hx' x, hy]
    obtain ⟨w₂, hw₂⟩ := (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hp₂).2
      (hpx2.trans HomotopyGroup.mk_const_eq_one.symm)
    obtain ⟨w₁, rfl⟩ := hF_bijON.2 w₂
    have hx_eq : HomotopyGroup.map fE.hom hx
        (HomotopyGroup.map (p₁.fiberι b₁).hom (TopCat.Hom.fiberι_apply p₁ b₁ e₁) w₁) =
        HomotopyGroup.map fE.hom hx x := by
      rw [map_map_fiberι sq e₁ hx w₁, hw₂]
    have hx_fib : x = HomotopyGroup.map (p₁.fiberι b₁).hom
        (TopCat.Hom.fiberι_apply p₁ b₁ e₁) w₁ := (hE_bijON.1 hx_eq).symm
    rw [hx_fib]
    exact ((TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hp₁).1 ⟨w₁, rfl⟩).trans
      HomotopyGroup.mk_const_eq_one
  · intro y'
    obtain ⟨w₁, hw₁⟩ := hF_bijN.2 (TauCeti.TopCat.fibrationBoundary hp₂ (sq.fiberMap b₁ e₁) y')
    have hiw : HomotopyGroup.map (p₁.fiberι b₁).hom (TopCat.Hom.fiberι_apply p₁ b₁ e₁) w₁ =
        ⟦GenLoop.const⟧ := by
      apply hE_bijN.1
      rw [map_map_fiberι sq e₁ hx w₁, hw₁, HomotopyGroup.map_mk, GenLoop.map_const]
      exact (TauCeti.TopCat.mem_range_fibrationBoundary_iff hp₂).1 ⟨y', rfl⟩
    obtain ⟨y₁, hy₁⟩ := (TauCeti.TopCat.mem_range_fibrationBoundary_iff hp₁).2 hiw
    have hdiff_bdry : TauCeti.TopCat.fibrationBoundary hp₂ (sq.fiberMap b₁ e₁)
        (y' * (HomotopyGroup.map fB.hom rfl y₁)⁻¹) = ⟦GenLoop.const⟧ := by
      rw [← TauCeti.TopCat.coe_fibrationBoundaryHom (N := N) hp₂ (sq.fiberMap b₁ e₁),
        map_mul, map_inv, TauCeti.TopCat.coe_fibrationBoundaryHom,
        HomotopyGroup.mk_const_eq_one,
        TauCeti.TopCat.fibrationBoundary_map sq hp₁ hp₂, hy₁, hw₁, mul_inv_cancel]
    obtain ⟨x', hx'_eq⟩ :=
      (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp₂).2 hdiff_bdry
    obtain ⟨x, rfl⟩ := hE_bijON.2 x'
    refine ⟨HomotopyGroup.map p₁.hom (Set.mem_singleton_iff.1 e₁.property) x * y₁, ?_⟩
    rw [HomotopyGroup.map_mul, ← map_proj_map sq e₁ hx hx' x, hx'_eq, inv_mul_cancel_right]

/-- **Serre Fibration Five-Lemma for Bases** (Hatcher 2002, *Algebraic Topology*, §4.2):
for a commutative square of continuous maps whose horizontal projections are Serre fibrations
between path-connected spaces with path-connected fibers over a basepoint `b₁`, if the induced
maps on total spaces and on the fiber over `b₁` are weak homotopy equivalences, then the induced
map on bases is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_base_of_commSq
    (hp₁ : TauCeti.TopCat.serreFibrations p₁) (hp₂ : TauCeti.TopCat.serreFibrations p₂)
    (sq : CommSq fE p₁ p₂ fB)
    [PathConnectedSpace B₁] [PathConnectedSpace B₂]
    {b₁ : B₁} (e₁ : p₁.fiber b₁)
    [PathConnectedSpace (p₁.fiber b₁)] [PathConnectedSpace (p₂.fiber (fB b₁))]
    (hfE : fE.hom.IsWeakHomotopyEquivalence)
    (hfF : (sq.fiberMap b₁).hom.IsWeakHomotopyEquivalence) :
    fB.hom.IsWeakHomotopyEquivalence := by
  refine ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ (x := b₁) rfl fun n ↦ ?_
  cases n with
  | zero =>
    exact (HomotopyGroup.bijective_map_iff_of_equiv fB.hom rfl (finSuccEquiv 0).symm).1
      (bijective_base_pi1 hp₁ hp₂ sq e₁ hfE hfF)
  | succ m =>
    have _ : Nonempty (Fin (m + 1)) := ⟨0⟩
    exact (HomotopyGroup.bijective_map_iff_of_equiv fB.hom rfl (finSuccEquiv (m + 1)).symm).1
      (bijective_base_pi_succ_succ hp₁ hp₂ sq e₁ hfE hfF)

end SerreBaseFiveLemma

/-! ### 4. Mod-2 top-homology dimension bound for compact connected manifolds -/

section Mod2DimensionBound

private theorem small_of_compact_chartedSpace_euclidean {M : Type u} [TopologicalSpace M]
    {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [CompactSpace M] :
    Small.{0} M := by
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M ↦ (chartAt (EuclideanSpace ℝ (Fin d)) x).source)
    (fun x ↦ (chartAt (EuclideanSpace ℝ (Fin d)) x).open_source)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩)
  classical
  have hmem : ∀ m : M, ∃ x : F, m ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x.val).source := fun m ↦ by
    have hm := hF (Set.mem_univ m)
    rw [Set.mem_iUnion₂] at hm
    rcases hm with ⟨x, hx, hmx⟩
    exact ⟨⟨x, hx⟩, hmx⟩
  let ι : M → F × EuclideanSpace ℝ (Fin d) := fun m ↦
    let x := (hmem m).choose
    (x, chartAt (EuclideanSpace ℝ (Fin d)) x.val m)
  have hinj : Function.Injective ι := by
    intro m₁ m₂ h
    have hx : (hmem m₁).choose = (hmem m₂).choose := congrArg Prod.fst h
    have hv : chartAt (EuclideanSpace ℝ (Fin d)) (hmem m₁).choose.val m₁ =
        chartAt (EuclideanSpace ℝ (Fin d)) (hmem m₂).choose.val m₂ := congrArg Prod.snd h
    rw [← hx] at hv
    have hm₁ := (hmem m₁).choose_spec
    have hm₂ := hx ▸ (hmem m₂).choose_spec
    exact (chartAt (EuclideanSpace ℝ (Fin d)) (hmem m₁).choose.val).injOn hm₁ hm₂ hv
  have _ : Small.{0} F := inferInstance
  have _ : Small.{0} (F × EuclideanSpace ℝ (Fin d)) := inferInstance
  exact small_of_injective hinj

private theorem ne_zero_topHomology_zmod2 {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {d : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] :
    ∃ γ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)), γ ≠ 0 := by
  let N : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  let eL : (TauCeti.localHomology N ({x₀} : Set M) d : ModuleCat.{0} (ZMod 2)) ≃ₗ[ZMod 2] ZMod 2 :=
    TauCeti.localHomologySingletonLinearEquiv (E := EuclideanSpace ℝ (Fin d)) N hn
      (LinearEquiv.refl (ZMod 2) (ZMod 2)) x₀
  let z : (TauCeti.localHomology N ({x₀} : Set M) d : ModuleCat.{0} (ZMod 2)) := eL.symm 1
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h1 : (1 : ZMod 2) = 0 := by
      simpa [z] using congrArg eL hz0
    exact one_ne_zero h1
  have hfix : ∀ g : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀,
      TauCeti.localHomologyTransport N M (EuclideanSpace ℝ (Fin d)) d g z = z := by
    intro g
    have hg_ne : TauCeti.localHomologyTransport N M (EuclideanSpace ℝ (Fin d)) d g z ≠ 0 := by
      intro h0
      have hinv := congrArg
        (TauCeti.localHomologyTransport N M (EuclideanSpace ℝ (Fin d)) d (inv g)) h0
      rw [← ConcreteCategory.comp_apply, ← TauCeti.localHomologyTransport_comp,
        IsIso.hom_inv_id, TauCeti.localHomologyTransport_id, ConcreteCategory.id_apply,
        map_zero] at hinv
      exact hz_ne hinv
    have hval_ne : eL (TauCeti.localHomologyTransport N M (EuclideanSpace ℝ (Fin d)) d g z) ≠ 0 :=
      fun h0 ↦ hg_ne (eL.injective (h0.trans (map_zero eL).symm))
    have hval_one :
        eL (TauCeti.localHomologyTransport N M (EuclideanSpace ℝ (Fin d)) d g z) = 1 := by
      generalize eL (TauCeti.localHomologyTransport N M (EuclideanSpace ℝ (Fin d)) d g z) = v
        at hval_ne ⊢
      fin_cases v
      · exact False.elim (hval_ne rfl)
      · rfl
    exact eL.injective (hval_one.trans (eL.apply_symm_apply 1).symm)
  obtain ⟨γ, hγ⟩ := (TauCeti.mem_range_localHomologySystemCone_π_app_iff
    (E := EuclideanSpace ℝ (Fin d)) N hn (FundamentalGroupoid.mk x₀) z).2 hfix
  obtain ⟨γ', hγ'⟩ := (TauCeti.singularHomologyπ_compl_univ_bijective M N d).2 γ
  refine ⟨γ', fun h0 ↦ hz_ne ?_⟩
  have hγ0 : γ = 0 := by
    rw [← hγ']
    exact (congrArg _ h0).trans (map_zero _)
  rw [← hγ, hγ0, map_zero]
  rfl

/-- **Dimension Monotonicity for Weak Homotopy Equivalences Between Compact Connected Manifolds**
(Hatcher 2002, *Algebraic Topology*, Theorem 3.26 & Proposition 4.21): if `M₁` and `M₂` are
compact, connected, Hausdorff topological manifolds modeled on `ℝ^{d₁}` and `ℝ^{d₂}`, and
`f : C(M₁, M₂)` is a weak homotopy equivalence, then `d₂ ≤ d₁`. -/
theorem finrank_le_of_isWeakHomotopyEquivalence_compact_connected
    {M₁ M₂ : Type u} [TopologicalSpace M₁] [TopologicalSpace M₂]
    [T2Space M₁] [T2Space M₂] [CompactSpace M₁] [CompactSpace M₂]
    [ConnectedSpace M₁] [ConnectedSpace M₂]
    {d₁ d₂ : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) M₂]
    {f : C(M₁, M₂)} (hf : f.IsWeakHomotopyEquivalence) :
    d₂ ≤ d₁ := by
  by_contra hlt
  push Not at hlt
  have _ : Small.{0} M₁ := small_of_compact_chartedSpace_euclidean (d := d₁)
  have _ : Small.{0} M₂ := small_of_compact_chartedSpace_euclidean (d := d₂)
  let _ : TopologicalSpace (Shrink.{0} M₁) :=
    TopologicalSpace.induced (equivShrink.{0} M₁).symm inferInstance
  let _ : TopologicalSpace (Shrink.{0} M₂) :=
    TopologicalSpace.induced (equivShrink.{0} M₂).symm inferInstance
  let e₁ : M₁ ≃ₜ Shrink.{0} M₁ :=
    { toEquiv := equivShrink.{0} M₁
      continuous_toFun := continuous_induced_rng.2 (by simpa using continuous_id)
      continuous_invFun := continuous_induced_dom }
  let e₂ : M₂ ≃ₜ Shrink.{0} M₂ :=
    { toEquiv := equivShrink.{0} M₂
      continuous_toFun := continuous_induced_rng.2 (by simpa using continuous_id)
      continuous_invFun := continuous_induced_dom }
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d₁)) (Shrink.{0} M₁) := e₁.chartedSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d₂)) (Shrink.{0} M₂) := e₂.chartedSpace
  have _ : T2Space (Shrink.{0} M₁) :=
    T2Space.of_injective_continuous e₁.symm.injective e₁.symm.continuous
  have _ : T2Space (Shrink.{0} M₂) :=
    T2Space.of_injective_continuous e₂.symm.injective e₂.symm.continuous
  have _ : CompactSpace (Shrink.{0} M₁) := e₁.compactSpace
  have _ : CompactSpace (Shrink.{0} M₂) := e₂.compactSpace
  have _ : ConnectedSpace (Shrink.{0} M₁) :=
    e₁.surjective.connectedSpace e₁.continuous
  have _ : ConnectedSpace (Shrink.{0} M₂) :=
    e₂.surjective.connectedSpace e₂.continuous
  let f' : C(Shrink.{0} M₁, Shrink.{0} M₂) :=
    e₂.toContinuousMap.comp (f.comp e₁.symm.toContinuousMap)
  have hf' : f'.IsWeakHomotopyEquivalence :=
    (e₁.symm.isWeakHomotopyEquivalence_comp_comp_iff e₂ f).2 hf
  let N : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
  have _ : IsIso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d₂).obj N).map
        (TopCat.ofHom f')) := hf'.isIso_singularHomologyMap N d₂
  have hzero₁ : Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d₂).obj N).obj
        (TopCat.of (Shrink.{0} M₁))) :=
    TauCeti.isZero_singularHomology_of_compactSpace (E := EuclideanSpace ℝ (Fin d₁))
      N finrank_euclideanSpace_fin hlt
  let X₂ : ModuleCat.{0} (ZMod 2) :=
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d₂).obj N).obj
      (TopCat.of (Shrink.{0} M₂))
  have hzero₂ : Limits.IsZero X₂ :=
    hzero₁.of_iso (asIso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d₂).obj N).map
        (TopCat.ofHom f'))).symm
  obtain ⟨γ, hγ⟩ := ne_zero_topHomology_zmod2 (M := Shrink.{0} M₂) (d := d₂)
  have hid : (𝟙 X₂ : X₂ ⟶ X₂) = 0 := hzero₂.eq_of_src _ _
  have hγ0 : γ = 0 := by
    have h := congrArg (fun φ : X₂ ⟶ X₂ ↦ φ.hom γ) hid
    simpa using h
  exact hγ hγ0

end Mod2DimensionBound

/-! ### 5. Pointed subgroup-fixing Euclidean decomposition for connected Lie groups -/

private def conjSubgroupContinuousMulEquiv {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (g : G) :
    K ≃ₜ* K.map (MulAut.conj g).toMonoidHom where
  toFun x := ⟨MulAut.conj g x.val, x.val, x.property, rfl⟩
  invFun y := ⟨(MulAut.conj g).symm y.val, by
    rcases y.property with ⟨x, hx, hxy⟩
    rw [← hxy]
    exact ((MulAut.conj g).symm_apply_apply x).symm ▸ hx⟩
  left_inv _ := Subtype.ext ((MulAut.conj g).symm_apply_apply _)
  right_inv _ := Subtype.ext ((MulAut.conj g).apply_symm_apply _)
  map_mul' a b := Subtype.ext (map_mul (MulAut.conj g) a.val b.val)
  continuous_toFun := ((continuous_const.mul continuous_subtypeVal).mul
    continuous_const).subtype_mk _
  continuous_invFun := ((continuous_const.mul continuous_subtypeVal).mul
    continuous_const).subtype_mk _

private noncomputable def euclideanPiRealHomeomorph (r : ℕ) :
    EuclideanSpace ℝ (Fin r) ≃ₜ (Fin r → Multiplicative ℝ) :=
  (EuclideanSpace.equiv (Fin r) ℝ).toHomeomorph.trans
    { toFun := fun f i ↦ Multiplicative.ofAdd (f i)
      invFun := fun f i ↦ Multiplicative.toAdd (f i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun i ↦ continuous_apply i
      continuous_invFun := continuous_pi fun i ↦ continuous_apply i }

private theorem isMaximalCompact_map_conj {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K : Subgroup G} (hK : K.IsMaximalCompact) (g : G) :
    (K.map (MulAut.conj g).toMonoidHom).IsMaximalCompact := by
  let e := conjSubgroupContinuousMulEquiv K g
  refine Subgroup.isMaximalCompact_iff.mpr ⟨?_, ?_⟩
  · have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    exact isCompact_iff_compactSpace.mpr e.toHomeomorph.compactSpace
  · intro L hL hKL
    have hL' : IsCompact ((L.map (MulAut.conj g⁻¹).toMonoidHom : Subgroup G) : Set G) := by
      have _ : CompactSpace L := isCompact_iff_compactSpace.mp hL
      exact isCompact_iff_compactSpace.mpr
        (conjSubgroupContinuousMulEquiv L g⁻¹).toHomeomorph.compactSpace
    have hK_le : K ≤ L.map (MulAut.conj g⁻¹).toMonoidHom := by
      intro x hx
      refine ⟨MulAut.conj g x, hKL ⟨x, hx, rfl⟩, ?_⟩
      simp [MulAut.conj_apply, mul_assoc]
    have hEq := (Subgroup.isMaximalCompact_iff.mp hK).2 _ hL' hK_le
    apply le_antisymm hKL
    intro y hy
    have hy' : MulAut.conj g⁻¹ y ∈ K := hEq ▸ ⟨y, hy, rfl⟩
    refine ⟨MulAut.conj g⁻¹ y, hy', ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

/-- **Subgroup-Fixing Malcev--Iwasawa Euclidean Decomposition for Connected Real Lie Groups**
(Malcev 1945; Iwasawa 1949, Theorem 6; Hilgert--Neeb 2012, Theorem 14.1.3(i),(iv)):
in a connected finite-dimensional real Lie group `G`, every compact subgroup `C ≤ G` is contained
in a maximal compact subgroup `K ≤ G` admitting a homeomorphism
`e : K × EuclideanSpace ℝ (Fin (lieDim G - lieDim K)) ≃ₜ G` satisfying `e (k, 0) = k` for all
`k : K`. In particular `e (1, 0) = 1` and the inclusion `K ↪ G` is a homotopy equivalence. -/
@[megatheorem_corollary]
theorem exists_maxCompact_prod_euclidean_fixing_subgroup
    {G : Type u} [Group G] [TopologicalSpace G]
    (hG : _root_.TopologicalGroup.IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    {C : Subgroup G} (hC : IsCompact (C : Set G)) :
    ∃ K : Subgroup G, C ≤ K ∧ K.IsMaximalCompact ∧
      ∃ e : K × EuclideanSpace ℝ (Fin (_root_.TopologicalGroup.lieDim G -
          _root_.TopologicalGroup.lieDim K)) ≃ₜ G,
        ∀ k : K, e (k, 0) = (k : G) := by
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : T2Space G := hG.t2Space
  have _ : LocallyCompactSpace G := hG.locallyCompactSpace
  obtain ⟨K₀, r, H₀, hK₀, hH₀, hPhi₀, hConj⟩ := malcev_iwasawa_connected_locallyCompact G
  obtain ⟨g, hCg⟩ := hConj C hC
  let K : Subgroup G := K₀.map (MulAut.conj g).toMonoidHom
  let H : Fin r → Subgroup G := fun i ↦ (H₀ i).map (MulAut.conj g).toMonoidHom
  have hK : K.IsMaximalCompact := isMaximalCompact_map_conj hK₀ g
  let eK : K₀ ≃ₜ* K := conjSubgroupContinuousMulEquiv K₀ g
  let eH : ∀ i : Fin r, H₀ i ≃ₜ* H i := fun i ↦ conjSubgroupContinuousMulEquiv (H₀ i) g
  let eConjG : G ≃ₜ G :=
    { toEquiv := (MulAut.conj g).toEquiv
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  let ePiH : ((i : Fin r) → H₀ i) ≃ₜ ((i : Fin r) → H i) :=
    Homeomorph.piCongrRight fun i ↦ (eH i).toHomeomorph
  let eDom : K × ((i : Fin r) → H i) ≃ₜ K₀ × ((i : Fin r) → H₀ i) :=
    eK.toHomeomorph.symm.prodCongr ePiH.symm
  let Ψ₁ : K × ((i : Fin r) → H i) ≃ₜ G :=
    (eDom.trans hPhi₀.homeomorph).trans eConjG
  have hΨ₁_apply : ∀ p : K × ((i : Fin r) → H i),
      Ψ₁ p = (p.1 : G) * (List.ofFn fun i : Fin r ↦ (p.2 i : G)).prod := by
    intro p
    change MulAut.conj g ((eK.symm p.1 : G) *
        (List.ofFn fun i : Fin r ↦ ((eH i).symm (p.2 i) : G)).prod) = _
    rw [map_mul, map_list_prod]
    have h1 : MulAut.conj g (eK.symm p.1 : G) = (p.1 : G) :=
      (MulAut.conj g).apply_symm_apply p.1.val
    rw [h1]
    congr 1
    rw [List.map_ofFn]
    congr 1
    congr 1
    funext i
    exact (MulAut.conj g).apply_symm_apply (p.2 i).val
  have hH_real : ∀ i : Fin r, Nonempty (H i ≃ₜ* Multiplicative ℝ) := fun i ↦ by
    obtain ⟨e⟩ := hH₀ i
    exact ⟨(eH i).symm.trans e⟩
  let eReal : ∀ i : Fin r, Multiplicative ℝ ≃ₜ* H i := fun i ↦ (hH_real i).some.symm
  let eEuclToH : EuclideanSpace ℝ (Fin r) ≃ₜ ((i : Fin r) → H i) :=
    (euclideanPiRealHomeomorph r).trans (Homeomorph.piCongrRight fun i ↦ (eReal i).toHomeomorph)
  let Ψ : K × EuclideanSpace ℝ (Fin r) ≃ₜ G :=
    ((Homeomorph.refl K).prodCongr eEuclToH).trans Ψ₁
  have hΨ_zero : ∀ k : K, Ψ (k, 0) = (k : G) := by
    intro k
    change Ψ₁ (k, eEuclToH 0) = (k : G)
    rw [hΨ₁_apply]
    have hprod : (List.ofFn fun i : Fin r ↦ ((eEuclToH 0 i : H i) : G)).prod = 1 := by
      apply List.prod_eq_one
      intro x hx
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      have h0 : eEuclToH 0 i = (1 : H i) := by
        change eReal i (Multiplicative.ofAdd ((0 : EuclideanSpace ℝ (Fin r)) i)) = 1
        simp [map_one]
      rw [h0]
      rfl
    rw [hprod, mul_one]
  -- Determine `r = lieDim G - lieDim K` by invariance of domain on a nonempty chart overlap.
  have hKclosed : IsClosed (K : Set G) := hK.isCompact.isClosed
  have hKlie : _root_.TopologicalGroup.IsFiniteDimRealLieGroup K :=
    hG.isClosed_subgroup hKclosed
  obtain ⟨cG, _⟩ := hG.exists_hasSmoothRealLieStructure_lieDim
  obtain ⟨cK, _⟩ := hKlie.exists_hasSmoothRealLieStructure_lieDim
  let φG := @chartAt _ _ _ _ cG (1 : G)
  let φK := @chartAt _ _ _ _ cK (1 : K)
  let W : Set (K × EuclideanSpace ℝ (Fin r)) := (φK.source ×ˢ Set.univ) ∩ Ψ ⁻¹' φG.source
  have hW_open : IsOpen W :=
    (φK.open_source.prod isOpen_univ).inter (φG.open_source.preimage Ψ.continuous)
  have hW_mem : ((1 : K), (0 : EuclideanSpace ℝ (Fin r))) ∈ W := by
    refine ⟨⟨@mem_chart_source _ _ _ _ cK (1 : K), trivial⟩, ?_⟩
    change Ψ ((1 : K), 0) ∈ φG.source
    rw [hΨ_zero 1]
    exact @mem_chart_source _ _ _ _ cG (1 : G)
  have _ : Nonempty W := ⟨⟨((1 : K), 0), hW_mem⟩⟩
  let g₁ : W → EuclideanSpace ℝ (Fin (_root_.TopologicalGroup.lieDim K)) ×
      EuclideanSpace ℝ (Fin r) := fun w ↦ (φK w.val.1, w.val.2)
  have hg₁ : Topology.IsOpenEmbedding g₁ := by
    have hφK_emb : Topology.IsOpenEmbedding (fun x : φK.source ↦ φK x.val) :=
      φK.isOpenEmbedding_restrict
    have hprod_emb : Topology.IsOpenEmbedding
        (fun p : φK.source × EuclideanSpace ℝ (Fin r) ↦ (φK p.1.val, p.2)) :=
      hφK_emb.prodMap (Homeomorph.refl _).isOpenEmbedding
    let incl : W → φK.source × EuclideanSpace ℝ (Fin r) :=
      fun w ↦ (⟨w.val.1, w.property.1.1⟩, w.val.2)
    have hincl : Topology.IsOpenEmbedding incl := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hind : Topology.IsInducing
            ((Prod.map (Subtype.val : φK.source → K) id) ∘ incl) :=
          Topology.IsInducing.subtypeVal
        exact Topology.IsInducing.of_comp
          (((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
            (continuous_snd.comp continuous_subtypeVal))
          (continuous_subtypeVal.prodMap continuous_id) hind
      · intro a b hab
        exact Subtype.ext (Prod.ext (congrArg (fun p ↦ p.1.val) hab)
          (congrArg (fun p : φK.source × EuclideanSpace ℝ (Fin r) ↦ p.2) hab))
      · have hrange : Set.range incl =
            (fun p : φK.source × EuclideanSpace ℝ (Fin r) ↦ (p.1.val, p.2)) ⁻¹' W := by
          ext ⟨⟨k, hk⟩, v⟩
          simp only [Set.mem_range, Set.mem_preimage, incl]
          constructor
          · rintro ⟨⟨⟨k', v'⟩, hw⟩, hEq⟩
            have hk' : k' = k := congrArg (fun p ↦ p.1.val) hEq
            have hv' : v' = v := congrArg Prod.snd hEq
            subst hk'; subst hv'; exact hw
          · intro hw
            exact ⟨⟨(k, v), hw⟩, rfl⟩
        rw [hrange]
        exact hW_open.preimage (continuous_subtypeVal.prodMap continuous_id)
    exact hprod_emb.comp hincl
  let g₂ : W → EuclideanSpace ℝ (Fin (_root_.TopologicalGroup.lieDim G)) := fun w ↦ φG (Ψ w.val)
  have hg₂ : Topology.IsOpenEmbedding g₂ := by
    let inclG : W → φG.source := fun w ↦ ⟨Ψ w.val, w.property.2⟩
    have hinclG : Topology.IsOpenEmbedding inclG := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hind : Topology.IsInducing (Ψ ∘ (Subtype.val : W → K × EuclideanSpace ℝ (Fin r))) :=
          Ψ.isInducing.comp Topology.IsInducing.subtypeVal
        exact Topology.IsInducing.of_comp
          ((Ψ.continuous.comp continuous_subtypeVal).subtype_mk _)
          continuous_subtypeVal hind
      · intro a b hab
        exact Subtype.ext (Ψ.injective (congrArg Subtype.val hab))
      · have hrange : Set.range inclG = Subtype.val ⁻¹' (Ψ '' W) := by
          ext ⟨y, hy⟩
          simp only [Set.mem_range, Set.mem_preimage, Set.mem_image, inclG]
          constructor
          · rintro ⟨⟨p, hp⟩, hEq⟩
            exact ⟨p, hp, congrArg Subtype.val hEq⟩
          · rintro ⟨p, hp, rfl⟩
            exact ⟨⟨p, hp⟩, rfl⟩
        rw [hrange]
        exact (Ψ.isOpenMap W hW_open).preimage continuous_subtypeVal
    exact φG.isOpenEmbedding_restrict.comp hinclG
  have hdim : _root_.TopologicalGroup.lieDim K + r = _root_.TopologicalGroup.lieDim G := by
    have hfr := hg₁.finrank_eq hg₂
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at hfr
    exact hfr
  have hr_eq : r = _root_.TopologicalGroup.lieDim G - _root_.TopologicalGroup.lieDim K := by
    omega
  let ePiCongr : (Fin (_root_.TopologicalGroup.lieDim G - _root_.TopologicalGroup.lieDim K) → ℝ) ≃ₜ
      (Fin r → ℝ) :=
    { toFun := fun f i ↦ f (finCongr hr_eq i)
      invFun := fun f i ↦ f (finCongr hr_eq.symm i)
      left_inv := fun f ↦ by ext i; simp
      right_inv := fun f ↦ by ext i; simp
      continuous_toFun := continuous_pi fun i ↦ continuous_apply _
      continuous_invFun := continuous_pi fun i ↦ continuous_apply _ }
  let eDim : EuclideanSpace ℝ (Fin (_root_.TopologicalGroup.lieDim G -
      _root_.TopologicalGroup.lieDim K)) ≃ₜ EuclideanSpace ℝ (Fin r) :=
    (EuclideanSpace.equiv (Fin _) ℝ).toHomeomorph.trans
      (ePiCongr.trans (EuclideanSpace.equiv (Fin r) ℝ).toHomeomorph.symm)
  refine ⟨K, hCg, hK, ((Homeomorph.refl K).prodCongr eDim).trans Ψ, fun k ↦ ?_⟩
  have heDim0 : eDim 0 = 0 := by
    ext i
    simp [eDim, ePiCongr]
  change Ψ (k, eDim 0) = (k : G)
  rw [heDim0]
  exact hΨ_zero k

/-- The inclusion `K ↪ G` of any maximal compact subgroup `K` into a connected finite-dimensional
real Lie group `G` is a weak homotopy equivalence (in fact a deformation retraction via the
subgroup-fixing Euclidean decomposition `K × ℝ^m ≃ₜ G`). -/
@[megatheorem_corollary]
theorem isWeakHomotopyEquivalence_subtype_of_isMaximalCompact
    {G : Type u} [Group G] [TopologicalSpace G]
    (hG : _root_.TopologicalGroup.IsFiniteDimRealLieGroup G) [ConnectedSpace G]
    {K : Subgroup G} (hK : K.IsMaximalCompact) :
    ContinuousMap.IsWeakHomotopyEquivalence
      (⟨K.subtype, continuous_subtypeVal⟩ : C(K, G)) := by
  obtain ⟨L, hKL, hL, e, he0⟩ :=
    exists_maxCompact_prod_euclidean_fixing_subgroup hG hK.isCompact
  have hLK : L = K := ((Subgroup.isMaximalCompact_iff.mp hK).2 L hL.isCompact hKL).symm
  subst hLK
  let m := _root_.TopologicalGroup.lieDim G - _root_.TopologicalGroup.lieDim L
  let f : C(L, G) := ⟨L.subtype, continuous_subtypeVal⟩
  let g : C(G, L) := ⟨fun x ↦ (e.symm x).1, continuous_fst.comp e.symm.continuous⟩
  have hleft : g.comp f = ContinuousMap.id L := ContinuousMap.ext fun k ↦ by
    change (e.symm (k : G)).1 = k
    have hk : e.symm (k : G) = (k, (0 : EuclideanSpace ℝ (Fin m))) :=
      e.symm_apply_eq.mpr (he0 k).symm
    rw [hk]
  let H : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id G) :=
    { toFun := fun p ↦ e ((e.symm p.2).1, (p.1 : ℝ) • (e.symm p.2).2)
      continuous_toFun := by
        refine e.continuous.comp (Continuous.prodMk
          (continuous_fst.comp (e.symm.continuous.comp continuous_snd))
          (Continuous.smul (continuous_subtypeVal.comp continuous_fst)
            (continuous_snd.comp (e.symm.continuous.comp continuous_snd))))
      map_zero_left := fun x ↦ by
        simp only [Set.Icc.coe_zero, zero_smul]
        exact he0 (e.symm x).1
      map_one_left := fun x ↦ by
        simp only [Set.Icc.coe_one, one_smul, Prod.mk.eta, Homeomorph.apply_symm_apply]
        rfl }
  exact (ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence
    { toFun := f
      invFun := g
      left_inv := hleft ▸ ContinuousMap.Homotopic.refl _
      right_inv := ⟨H⟩ })

/-- If `f : X → Y` is an open surjection onto a connected space `Y` whose fibers `f ⁻¹' {y}` are
all connected, then `X` is connected. -/
theorem connectedSpace_of_open_surjective_connected_fibers
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace Y]
    {f : X → Y} (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f)
    (hf_fib : ∀ y : Y, IsConnected (f ⁻¹' {y})) : ConnectedSpace X := by
  have _ : Nonempty X := by
    obtain ⟨y⟩ := ‹ConnectedSpace Y›.toNonempty
    obtain ⟨x, _⟩ := hf_surj y
    exact ⟨x⟩
  rw [connectedSpace_iff_clopen]
  refine ⟨inferInstance, fun U hU ↦ ?_⟩
  have hsat : ∀ x₁ x₂ : X, f x₁ = f x₂ → (x₁ ∈ U ↔ x₂ ∈ U) := fun x₁ x₂ hEq ↦ by
    have _ : ConnectedSpace (f ⁻¹' {f x₁}) := Subtype.connectedSpace (hf_fib (f x₁))
    rcases isClopen_iff.mp
        (hU.preimage (continuous_subtypeVal : Continuous (Subtype.val : f ⁻¹' {f x₁} → X))) with
        h0 | h1
    · have h0' : ∀ z : f ⁻¹' {f x₁}, z.val ∉ U := fun z hz ↦ (h0 ▸ hz : z ∈ (∅ : Set _))
      exact ⟨fun h ↦ absurd h (h0' ⟨x₁, rfl⟩), fun h ↦ absurd h (h0' ⟨x₂, hEq.symm⟩)⟩
    · have h1' : ∀ z : f ⁻¹' {f x₁}, z.val ∈ U := fun z ↦ by
        have : z ∈ Subtype.val ⁻¹' U := h1 ▸ Set.mem_univ z
        exact this
      exact ⟨fun _ ↦ h1' ⟨x₂, hEq.symm⟩, fun _ ↦ h1' ⟨x₁, rfl⟩⟩
  have hcompl : (f '' U)ᶜ = f '' Uᶜ := by
    ext y
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hxy⟩ ⟨x', hx', hxy'⟩ ↦
      hx ((hsat x' x (hxy'.trans hxy.symm)).mp hx')⟩
    obtain ⟨x, rfl⟩ := hf_surj y
    exact ⟨x, fun hx ↦ hy ⟨x, hx, rfl⟩, rfl⟩
  have hclopen : IsClopen (f '' U) :=
    ⟨by rw [← isOpen_compl_iff, hcompl]; exact hf_open Uᶜ hU.1.isOpen_compl, hf_open U hU.2⟩
  rcases isClopen_iff.mp hclopen with h0 | h1
  · left
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have : f x ∈ (∅ : Set Y) := h0 ▸ ⟨x, hx, rfl⟩
    exact this
  · right
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨x', hx', hEq⟩ : f x ∈ f '' U := h1 ▸ Set.mem_univ (f x)
    exact (hsat x' x hEq).mp hx'

end PaperLib.TopologicalGroup
