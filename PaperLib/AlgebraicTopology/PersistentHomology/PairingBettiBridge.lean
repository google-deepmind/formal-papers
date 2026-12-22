module

public import PaperLib.AlgebraicTopology.PersistentHomology.BoundaryPairing
public import PaperLib.AlgebraicTopology.PersistentHomology.BoundedInterleaving.PersistentBetti

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Homological Bridge from Simplicial $RU$ Pairings to Persistent Betti Numbers

This module proves the homological bridge theorem expressing persistent simplicial Betti numbers
and critical-value persistence multiplicities in terms of canonical $RU$ pivot pairings of ordered
$\mathbb{Z}/2\mathbb{Z}$ boundary matrices, together with a worked closed $1$-simplex example on
`Fin 2`.

## Main declarations

* `PreAbstractSimplicialComplex.persistentSimplicialBetti_eq_card_colLow`,
  `PreAbstractSimplicialComplex.persistentSimplicialBetti_eq_card_persistencePairing`,
  `PreAbstractSimplicialComplex.persistentSimplicialBetti_sub_eq_card_persistencePairing`,
  `PreAbstractSimplicialComplex.card_paired_box_eq_persistentSimplicialBetti_diff`,
  `PreAbstractSimplicialComplex.card_paired_critical_eq_persistentSimplicialBetti_diff`,
  `PreAbstractSimplicialComplex.card_unpaired_critical_eq_persistentSimplicialBetti_sub`:
  homological bridge theorem and alternating persistent Betti multiplicity formulas.
* `PreAbstractSimplicialComplex.finTwoEdgeIndexing`,
  `PreAbstractSimplicialComplex.persistencePairing_finTwoEdgeIndexing`,
  `PreAbstractSimplicialComplex.persistentSimplicialBetti_top_finTwo_one_one`,
  `PreAbstractSimplicialComplex.persistentSimplicialBetti_top_finTwo_one_two`: worked closed
  $1$-simplex example on `Fin 2` with $\beta_0^{1, 1} = 2 > 1 = \beta_0^{1, 2}$.

## References

* Abigail Hickok, *Computing Persistence Diagram Bundles*, arXiv:2210.06424 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open CategoryTheory

universe u

namespace PreAbstractSimplicialComplex

/-! ### Homological bridge to `persistentSimplicialBetti` and multiplicity formulas -/

section HomologicalBridge

variable {V : Type u}

private def IsDegZeroHomogeneous {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (idx : K.faces ≃ Fin n) (W : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ r c : Fin n, W r c ≠ 0 → (idx.symm r).val.card = (idx.symm c).val.card

private def prefixDegSubmodule {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (idx : K.faces ≃ Fin n) (M d : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {v | ∀ i : Fin n, v i ≠ 0 → i.val < M ∧ (idx.symm i).val.card = d + 1}
  add_mem' := fun {u v} hu hv i hne ↦ by
    by_cases hui : u i = 0
    · rw [Pi.add_apply, hui, zero_add] at hne; exact hv i hne
    · exact hu i hui
  zero_mem' := fun _ hne ↦ absurd rfl hne
  smul_mem' := fun _ {_} hu i hne ↦ hu i (right_ne_zero_of_mul hne)

private noncomputable def embedSubcomplexChain {K L : PreAbstractSimplicialComplex V}
    (hLK : L ≤ K) {n : ℕ} (idx : K.faces ≃ Fin n) (d : ℕ) :
    L.ZModTwoChain d →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun σ : L.Simplex d ↦
    Pi.single (idx ⟨σ.val, hLK σ.property.1⟩) (1 : ZMod 2)

private lemma embedSubcomplexChain_single {K L : PreAbstractSimplicialComplex V} (hLK : L ≤ K)
    {n : ℕ} (idx : K.faces ≃ Fin n) (d : ℕ) (σ : L.Simplex d) :
    embedSubcomplexChain hLK idx d (Finsupp.single σ (1 : ZMod 2)) =
      Pi.single (idx ⟨σ.val, hLK σ.property.1⟩) 1 := by
  simp [embedSubcomplexChain]

private lemma embedSubcomplexChain_apply_of_mem {K L : PreAbstractSimplicialComplex V}
    (hLK : L ≤ K) {n : ℕ} (idx : K.faces ≃ Fin n) (d : ℕ) (σ : L.Simplex d)
    (x : L.ZModTwoChain d) :
    embedSubcomplexChain hLK idx d x (idx ⟨σ.val, hLK σ.property.1⟩) = x σ := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y z ihy ihz => simp [ihy, ihz]
  | single τ c =>
    rw [embedSubcomplexChain, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul]
    by_cases hτσ : τ = σ
    · subst hτσ; simp
    · have hne : idx ⟨σ.val, hLK σ.property.1⟩ ≠ idx ⟨τ.val, hLK τ.property.1⟩ := fun h ↦
        hτσ (Subtype.ext (by simpa using congrArg Subtype.val (idx.injective h.symm)))
      rw [Pi.single_eq_of_ne hne, mul_zero, Finsupp.single_eq_of_ne (Ne.symm hτσ)]

private lemma embedSubcomplexChain_apply_of_not_mem {K L : PreAbstractSimplicialComplex V}
    (hLK : L ≤ K) {n : ℕ} (idx : K.faces ≃ Fin n) (d : ℕ) {i : Fin n}
    (hi : ¬ ((idx.symm i).val ∈ L ∧ (idx.symm i).val.card = d + 1)) (x : L.ZModTwoChain d) :
    embedSubcomplexChain hLK idx d x i = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y z ihy ihz => simp [ihy, ihz]
  | single τ c =>
    rw [embedSubcomplexChain, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul]
    have hne : i ≠ idx ⟨τ.val, hLK τ.property.1⟩ := fun h ↦
      hi (by subst h; simp [τ.property.1, τ.property.2])
    rw [Pi.single_eq_of_ne hne, mul_zero]

private lemma embedSubcomplexChain_injective {K L : PreAbstractSimplicialComplex V}
    (hLK : L ≤ K) {n : ℕ} (idx : K.faces ≃ Fin n) (d : ℕ) :
    Function.Injective (embedSubcomplexChain hLK idx d) := fun x y hxy ↦ by
  ext σ
  rw [← embedSubcomplexChain_apply_of_mem hLK idx d σ x,
    ← embedSubcomplexChain_apply_of_mem hLK idx d σ y, hxy]

private lemma embedSubcomplexChain_zmodTwoChainMap {K L₁ L₂ : PreAbstractSimplicialComplex V}
    (h₁₂ : L₁ ≤ L₂) (h₂K : L₂ ≤ K) {n : ℕ} (idx : K.faces ≃ Fin n) (d : ℕ)
    (x : L₁.ZModTwoChain d) :
    embedSubcomplexChain h₂K idx d (zmodTwoChainMap h₁₂ d x) =
      embedSubcomplexChain (h₁₂.trans h₂K) idx d x := by
  have hcomp : (embedSubcomplexChain h₂K idx d).comp (zmodTwoChainMap h₁₂ d) =
      embedSubcomplexChain (h₁₂.trans h₂K) idx d := by
    refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      zmodTwoChainMap_single, embedSubcomplexChain_single, Simplex.coe_mapOfLE]
  exact DFunLike.congr_fun hcomp x

private lemma embedSubcomplexChain_boundary {K L : PreAbstractSimplicialComplex V} (hLK : L ≤ K)
    {n : ℕ} (idx : K.faces ≃ Fin n) (k : ℕ) (x : L.ZModTwoChain (k + 1)) :
    embedSubcomplexChain hLK idx k (L.zmodTwoBoundary k x) =
      (K.orderedBoundaryMatrix idx).mulVec (embedSubcomplexChain hLK idx (k + 1) x) := by
  classical
  have hcomp : (embedSubcomplexChain hLK idx k).comp (L.zmodTwoBoundary k) =
      (K.orderedBoundaryMatrix idx).mulVecLin.comp (embedSubcomplexChain hLK idx (k + 1)) := by
    refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
    ext i
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      zmodTwoBoundary_single, one_smul, embedSubcomplexChain_single, Matrix.mulVecLin_apply]
    let j : Fin n := idx ⟨σ.val, hLK σ.property.1⟩
    have hmul : (K.orderedBoundaryMatrix idx).mulVec (Pi.single j 1) i =
        K.orderedBoundaryMatrix idx i j := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; rw [Pi.single_eq_of_ne hlj, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
    change embedSubcomplexChain hLK idx k (L.zmodTwoBoundaryCell σ) i =
      (K.orderedBoundaryMatrix idx).mulVec (Pi.single j 1) i
    rw [hmul, orderedBoundaryMatrix_apply]
    have hj_symm : (idx.symm j).val = σ.val := by simp [j]
    rw [hj_symm, σ.property.2]
    by_cases hi : (idx.symm i).val ∈ L ∧ (idx.symm i).val.card = k + 1
    · let τ : L.Simplex k := ⟨(idx.symm i).val, hi.1, hi.2⟩
      have hi_eq : i = idx ⟨τ.val, hLK τ.property.1⟩ := by simp [τ]
      rw [hi_eq, embedSubcomplexChain_apply_of_mem hLK idx k τ]
      have hτ_symm : (idx.symm (idx ⟨τ.val, hLK τ.property.1⟩)).val = τ.val := by simp
      rw [hτ_symm]
      split_ifs with h
      · exact zmodTwoBoundaryCell_apply_of_subset h.1
      · exact zmodTwoBoundaryCell_apply_of_not_subset fun hsub ↦
          h ⟨hsub, congrArg (· + 1) τ.property.2.symm⟩
    · rw [embedSubcomplexChain_apply_of_not_mem hLK idx k hi]
      split_ifs with h
      · exact absurd ⟨(L.isRelLowerSet_faces σ.property.1).2 h.1
          (K.isRelLowerSet_faces (idx.symm i).property).1, by omega⟩ hi
      · rfl
  exact DFunLike.congr_fun hcomp x

private lemma embedSubcomplexChain_d_next {K L : PreAbstractSimplicialComplex V} (hLK : L ≤ K)
    {n : ℕ} (idx : K.faces ≃ Fin n) (d : ℕ) (x : L.zmodTwoChainComplex.X d) :
    embedSubcomplexChain hLK idx ((ComplexShape.down ℕ).next d)
        ((L.zmodTwoChainComplex.d d ((ComplexShape.down ℕ).next d)).hom x) =
      (K.orderedBoundaryMatrix idx).mulVec (embedSubcomplexChain hLK idx d x) := by
  classical
  cases d with
  | zero =>
    have hd0 : L.zmodTwoChainComplex.d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
      L.zmodTwoChainComplex.shape 0 _ (by simp [ComplexShape.down_Rel])
    rw [hd0, ModuleCat.hom_zero, LinearMap.zero_apply]
    change embedSubcomplexChain hLK idx ((ComplexShape.down ℕ).next 0)
        (0 : L.ZModTwoChain ((ComplexShape.down ℕ).next 0)) = _
    rw [map_zero]
    ext i
    rw [Pi.zero_apply, eq_comm, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : (idx.symm j).val ∈ L ∧ (idx.symm j).val.card = 0 + 1
    · have hi_pos : 0 < (idx.symm i).val.card :=
        Finset.card_pos.mpr (K.isRelLowerSet_faces (idx.symm i).property).1
      have hD0 : K.orderedBoundaryMatrix idx i j = 0 := by
        rw [orderedBoundaryMatrix_apply]; split_ifs with h
        · omega
        · rfl
      rw [hD0, zero_mul]
    · have hx0 : embedSubcomplexChain hLK idx 0 (x : L.ZModTwoChain 0) j = 0 :=
        embedSubcomplexChain_apply_of_not_mem hLK idx 0 hj x
      change K.orderedBoundaryMatrix idx i j *
        embedSubcomplexChain hLK idx 0 (x : L.ZModTwoChain 0) j = 0
      rw [hx0, mul_zero]
  | succ k =>
    have hnext : (ComplexShape.down ℕ).next (k + 1) = k := ChainComplex.next_nat_succ k
    revert x; rw [hnext]; intro x
    have hd : (L.zmodTwoChainComplex.d (k + 1) k).hom = L.zmodTwoBoundary k := by
      rw [L.zmodTwoChainComplex_d k]; rfl
    rw [hd]
    exact embedSubcomplexChain_boundary hLK idx k x

private noncomputable def sublevelChainLinearEquiv {K : PreAbstractSimplicialComplex V}
    {P : Type*} [LinearOrder P] {w : Finset V → P} (hw : K.IsFaceMonotone w) {n : ℕ}
    {idx : K.faces ≃ Fin n} (hidx : K.IsFiltrationCompatibleIndexing w idx) (t : P) (d : ℕ) :
    (K.weightSublevel hw t).ZModTwoChain d ≃ₗ[ZMod 2]
      prefixDegSubmodule idx
        (Finset.univ.filter fun i : Fin n ↦ w (idx.symm i).val ≤ t).card d := by
  let Kt := K.weightSublevel hw t
  let Mt := (Finset.univ.filter fun i : Fin n ↦ w (idx.symm i).val ≤ t).card
  have hKt : Kt ≤ K := K.weightSublevel_le_self hw t
  have hmem_range : LinearMap.range (embedSubcomplexChain hKt idx d) =
      prefixDegSubmodule idx Mt d := by
    ext v
    change (∃ y, embedSubcomplexChain hKt idx d y = v) ↔
      ∀ i : Fin n, v i ≠ 0 → i.val < Mt ∧ (idx.symm i).val.card = d + 1
    constructor
    · rintro ⟨x, rfl⟩ i hvi
      by_cases hi : (idx.symm i).val ∈ Kt ∧ (idx.symm i).val.card = d + 1
      · exact ⟨(hidx.weight_le_iff_val_lt_card t i).mp (mem_weightSublevel_iff.mp hi.1).2, hi.2⟩
      · exact absurd (embedSubcomplexChain_apply_of_not_mem hKt idx d hi x) hvi
    · intro hv
      have hfin : Finite (Kt.Simplex d) :=
        finite_simplex_of_finite (finite_faces_weightSublevel (K.finite_faces_of_equiv_fin idx) hw
          t) d
      let _ : Fintype (Kt.Simplex d) := Fintype.ofFinite (Kt.Simplex d)
      refine ⟨Finsupp.onFinset Finset.univ (fun σ ↦ v (idx ⟨σ.val, hKt σ.property.1⟩))
        (fun _ _ ↦ Finset.mem_univ _), ?_⟩
      ext i
      by_cases hi : (idx.symm i).val ∈ Kt ∧ (idx.symm i).val.card = d + 1
      · let σ : Kt.Simplex d := ⟨(idx.symm i).val, hi.1, hi.2⟩
        have hi_eq : i = idx ⟨σ.val, hKt σ.property.1⟩ := by simp [σ]
        rw [hi_eq, embedSubcomplexChain_apply_of_mem hKt idx d σ, Finsupp.onFinset_apply]
      · rw [embedSubcomplexChain_apply_of_not_mem hKt idx d hi]
        symm; by_contra hvi
        rcases hv i hvi with ⟨hi_lt, hi_card⟩
        exact hi ⟨mem_weightSublevel_iff.mpr
          ⟨(idx.symm i).property, (hidx.weight_le_iff_val_lt_card t i).mpr hi_lt⟩, hi_card⟩
  exact (LinearEquiv.ofInjective (embedSubcomplexChain hKt idx d)
    (embedSubcomplexChain_injective hKt idx d)).trans (LinearEquiv.ofEq _ _ hmem_range)

private lemma coe_sublevelChainLinearEquiv {K : PreAbstractSimplicialComplex V}
    {P : Type*} [LinearOrder P] {w : Finset V → P} (hw : K.IsFaceMonotone w) {n : ℕ}
    {idx : K.faces ≃ Fin n} (hidx : K.IsFiltrationCompatibleIndexing w idx) (t : P) (d : ℕ)
    (x : (K.weightSublevel hw t).ZModTwoChain d) :
    ((sublevelChainLinearEquiv hw hidx t d x) : Fin n → ZMod 2) =
      embedSubcomplexChain (K.weightSublevel_le_self hw t) idx d x :=
  rfl

private lemma persistentSimplicialBetti_add_finrank_inf_eq {K : PreAbstractSimplicialComplex V}
    {P : Type*} [LinearOrder P] {w : Finset V → P} (hw : K.IsFaceMonotone w) {n : ℕ}
    {idx : K.faces ≃ Fin n} (hidx : K.IsFiltrationCompatibleIndexing w idx) (q : ℕ) {a b : P}
    (hab : a ≤ b) :
    K.persistentSimplicialBetti hw q hab +
      Module.finrank (ZMod 2)
        ((prefixDegSubmodule idx
            (Finset.univ.filter fun i : Fin n ↦ w (idx.symm i).val ≤ a).card q ⊓
          LinearMap.ker (K.orderedBoundaryMatrix idx).mulVecLin) ⊓
          (prefixDegSubmodule idx
            (Finset.univ.filter fun i : Fin n ↦ w (idx.symm i).val ≤ b).card (q + 1)).map
            (K.orderedBoundaryMatrix idx).mulVecLin :
          Submodule (ZMod 2) (Fin n → ZMod 2)) =
      Module.finrank (ZMod 2)
        (prefixDegSubmodule idx
            (Finset.univ.filter fun i : Fin n ↦ w (idx.symm i).val ≤ a).card q ⊓
          LinearMap.ker (K.orderedBoundaryMatrix idx).mulVecLin :
          Submodule (ZMod 2) (Fin n → ZMod 2)) := by
  let D := K.orderedBoundaryMatrix idx
  let A := (Finset.univ.filter fun i : Fin n ↦ w (idx.symm i).val ≤ a).card
  let B := (Finset.univ.filter fun i : Fin n ↦ w (idx.symm i).val ≤ b).card
  let Ka := K.weightSublevel hw a
  let Kb := K.weightSublevel hw b
  have hKa : Ka ≤ K := K.weightSublevel_le_self hw a
  have hKb : Kb ≤ K := K.weightSublevel_le_self hw b
  let CA := Ka.zmodTwoChainComplex
  let CB := Kb.zmodTwoChainComplex
  let φ := zmodTwoChainComplexMap (K.weightSublevel_mono hw hab)
  let ZA : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    prefixDegSubmodule idx A q ⊓ LinearMap.ker D.mulVecLin
  let ZB : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    prefixDegSubmodule idx B q ⊓ LinearMap.ker D.mulVecLin
  let BB : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    (prefixDegSubmodule idx B (q + 1)).map D.mulVecLin
  have hAB_le : A ≤ B := Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans hab⟩
  have hZA_le_ZB : ZA ≤ ZB := fun v hv ↦
    ⟨fun i hvi ↦ ⟨Nat.lt_of_lt_of_le (hv.1 i hvi).1 hAB_le, (hv.1 i hvi).2⟩, hv.2⟩
  let eAq := sublevelChainLinearEquiv hw hidx a q
  let eBq := sublevelChainLinearEquiv hw hidx b q
  let eBq1 := sublevelChainLinearEquiv hw hidx b (q + 1)
  have heAq_symm : ∀ v : prefixDegSubmodule idx A q,
      embedSubcomplexChain hKa idx q (eAq.symm v) = v.val := fun v ↦
    (coe_sublevelChainLinearEquiv hw hidx a q (eAq.symm v)).symm.trans
      (congrArg Subtype.val (eAq.apply_symm_apply v))
  have heBq_symm : ∀ v : prefixDegSubmodule idx B q,
      embedSubcomplexChain hKb idx q (eBq.symm v) = v.val := fun v ↦
    (coe_sublevelChainLinearEquiv hw hidx b q (eBq.symm v)).symm.trans
      (congrArg Subtype.val (eBq.apply_symm_apply v))
  have heBq1_symm : ∀ v : prefixDegSubmodule idx B (q + 1),
      embedSubcomplexChain hKb idx (q + 1) (eBq1.symm v) = v.val := fun v ↦
    (coe_sublevelChainLinearEquiv hw hidx b (q + 1) (eBq1.symm v)).symm.trans
      (congrArg Subtype.val (eBq1.apply_symm_apply v))
  let jA₀ : ZA →ₗ[ZMod 2] Ka.ZModTwoChain q :=
    eAq.symm.toLinearMap.comp (Submodule.inclusion inf_le_left)
  let jB₀ : ZB →ₗ[ZMod 2] Kb.ZModTwoChain q :=
    eBq.symm.toLinearMap.comp (Submodule.inclusion inf_le_left)
  let jA : ZA →ₗ[ZMod 2] CA.X q := jA₀
  let jB : ZB →ₗ[ZMod 2] CB.X q := jB₀
  have hjA : ∀ z : ZA, (CA.d q ((ComplexShape.down ℕ).next q)).hom (jA z) = 0 := fun z ↦ by
    apply embedSubcomplexChain_injective hKa idx
    rw [embedSubcomplexChain_d_next hKa idx q (jA z)]
    change D.mulVec (embedSubcomplexChain hKa idx q (eAq.symm ⟨z.val, z.property.1⟩)) =
      embedSubcomplexChain hKa idx ((ComplexShape.down ℕ).next q)
        (0 : Ka.ZModTwoChain ((ComplexShape.down ℕ).next q))
    rw [map_zero, heAq_symm ⟨z.val, z.property.1⟩]
    exact z.property.2
  have hjB : ∀ z : ZB, (CB.d q ((ComplexShape.down ℕ).next q)).hom (jB z) = 0 := fun z ↦ by
    apply embedSubcomplexChain_injective hKb idx
    rw [embedSubcomplexChain_d_next hKb idx q (jB z)]
    change D.mulVec (embedSubcomplexChain hKb idx q (eBq.symm ⟨z.val, z.property.1⟩)) =
      embedSubcomplexChain hKb idx ((ComplexShape.down ℕ).next q)
        (0 : Kb.ZModTwoChain ((ComplexShape.down ℕ).next q))
    rw [map_zero, heBq_symm ⟨z.val, z.property.1⟩]
    exact z.property.2
  let πA : ZA →ₗ[ZMod 2] CA.homology q := CA.moduleCatHomologyClass rfl jA hjA
  let πB : ZB →ₗ[ZMod 2] CB.homology q := CB.moduleCatHomologyClass rfl jB hjB
  have hπA_surj : Function.Surjective πA := by
    refine CA.moduleCatHomologyClass_surjective rfl jA hjA fun x hx ↦ ?_
    have hDx : D.mulVec (embedSubcomplexChain hKa idx q x) = 0 := by
      rw [← embedSubcomplexChain_d_next hKa idx q x, hx]
      exact map_zero (embedSubcomplexChain hKa idx ((ComplexShape.down ℕ).next q))
    exact ⟨⟨(eAq x).val, (eAq x).property, hDx⟩, eAq.symm_apply_apply x⟩
  let incAB : ZA →ₗ[ZMod 2] ZB := Submodule.inclusion hZA_le_ZB
  have hφ_j : ∀ z : ZA, (φ.f q).hom (jA z) = jB (incAB z) := fun z ↦ by
    apply embedSubcomplexChain_injective hKb idx q
    change embedSubcomplexChain hKb idx q
      (zmodTwoChainMap (K.weightSublevel_mono hw hab) q (jA₀ z)) =
      embedSubcomplexChain hKb idx q (eBq.symm ⟨z.val, (hZA_le_ZB z.property).1⟩)
    rw [embedSubcomplexChain_zmodTwoChainMap (K.weightSublevel_mono hw hab) hKb idx q (jA₀ z)]
    exact (heAq_symm ⟨z.val, z.property.1⟩).trans (heBq_symm ⟨z.val, (hZA_le_ZB z.property).1⟩).symm
  let ψ : ZA →ₗ[ZMod 2] CB.homology q := πB.comp incAB
  have hψ_eq : ∀ z : ZA, ψ z = (HomologicalComplex.homologyMap φ q).hom (πA z) := fun z ↦
    (HomologicalComplex.homologyMap_moduleCatHomologyClass rfl jA hjA φ jB hjB incAB hφ_j z).symm
  have hrange_eq :
      LinearMap.range ψ = LinearMap.range (HomologicalComplex.homologyMap φ q).hom := by
    ext y; simp only [LinearMap.mem_range]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨πA z, (hψ_eq z).symm.trans hz⟩,
      fun ⟨x, hx⟩ ↦ let ⟨z, hz⟩ := hπA_surj x; ⟨z, (hψ_eq z).trans (hz ▸ hx)⟩⟩
  have hprev : (ComplexShape.down ℕ).prev q = q + 1 := ChainComplex.prev ℕ q
  have hker_iff : ∀ z : ZA, z ∈ LinearMap.ker ψ ↔ z.val ∈ ZA ⊓ BB := fun z ↦ by
    rw [LinearMap.mem_ker, Submodule.mem_inf]
    change πB (incAB z) = 0 ↔ z.val ∈ ZA ∧ z.val ∈ BB
    rw [CB.moduleCatHomologyClass_eq_zero_iff rfl jB hjB hprev (incAB z)]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨z.property, ?_⟩, fun h ↦ ?_⟩
    · refine ⟨embedSubcomplexChain hKb idx (q + 1) y, (eBq1 y).property, ?_⟩
      change D.mulVec (embedSubcomplexChain hKb idx (q + 1) y) = z.val
      rw [← embedSubcomplexChain_boundary hKb idx q y]
      have hd_eq : (CB.d (q + 1) q).hom y = Kb.zmodTwoBoundary q y := by
        rw [Kb.zmodTwoChainComplex_d q]; rfl
      rw [← hd_eq, hy]
      exact heBq_symm ⟨z.val, (hZA_le_ZB z.property).1⟩
    · rcases h with ⟨-, w0, hw0, hw_eq⟩
      refine ⟨eBq1.symm ⟨w0, hw0⟩, ?_⟩
      apply embedSubcomplexChain_injective hKb idx q
      have hd_eq : (CB.d (q + 1) q).hom (eBq1.symm ⟨w0, hw0⟩) =
          Kb.zmodTwoBoundary q (eBq1.symm ⟨w0, hw0⟩) := by
        rw [Kb.zmodTwoChainComplex_d q]; rfl
      rw [hd_eq, embedSubcomplexChain_boundary hKb idx q, heBq1_symm ⟨w0, hw0⟩]
      change D.mulVec w0 =
        embedSubcomplexChain hKb idx q (eBq.symm ⟨z.val, (hZA_le_ZB z.property).1⟩)
      rw [heBq_symm ⟨z.val, (hZA_le_ZB z.property).1⟩]
      exact hw_eq
  let eKer : LinearMap.ker ψ ≃ₗ[ZMod 2] (ZA ⊓ BB : Submodule (ZMod 2) (Fin n → ZMod 2)) :=
    { toFun := fun z ↦ ⟨z.val.val, (hker_iff z.val).mp z.property⟩
      invFun := fun v ↦ ⟨⟨v.val, v.property.1⟩, (hker_iff ⟨v.val, v.property.1⟩).mpr v.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hbetti : K.persistentSimplicialBetti hw q hab =
      Module.finrank (ZMod 2) (LinearMap.range ψ) := by
    rw [persistentSimplicialBetti_def, CategoryTheory.persistentBetti_def,
      CategoryTheory.persistentSubmodule_def]
    have hmap : (K.persistentHomologyDiagram hw q).map (homOfLE hab) =
        HomologicalComplex.homologyMap φ q := by
      rw [persistentHomologyDiagram_map, zmodTwoHomologyFunctor_map]
    have hfin := congrArg
      (fun f : (K.persistentHomologyDiagram hw q).obj a ⟶
          (K.persistentHomologyDiagram hw q).obj b ↦
        Module.finrank (ZMod 2) (LinearMap.range f.hom)) hmap
    exact hfin.trans (congrArg
      (fun S : Submodule (ZMod 2) (CB.homology q) ↦ Module.finrank (ZMod 2) S) hrange_eq.symm)
  rw [hbetti, ← ψ.quotKerEquivRange.finrank_eq, ← eKer.finrank_eq]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker ψ)

private def extFinsetCoord {n : ℕ} (S : Finset (Fin n)) :
    (S → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearMap.pi fun i ↦ if hi : i ∈ S then
    LinearMap.proj (R := ZMod 2) (φ := fun _ : S ↦ ZMod 2) ⟨i, hi⟩ else 0

private lemma extFinsetCoord_apply {n : ℕ} (S : Finset (Fin n)) (f : S → ZMod 2) (i : Fin n) :
    extFinsetCoord S f i = if hi : i ∈ S then f ⟨i, hi⟩ else 0 := by
  dsimp [extFinsetCoord]; split_ifs <;> rfl

/-- **Homological bridge theorem for arbitrary $RU$ decompositions.** Under a filtration-compatible
simplex indexing `idx : K.faces ≃ Fin n` of a face-monotone filtration `w` into a linear order `P`
and any $RU$ decomposition `(R, U)` of `K.orderedBoundaryMatrix idx`, `persistentSimplicialBetti`
equals the number of positive `q`-simplices of weight at most `a` that are either unpaired or
paired with a `(q + 1)`-simplex of weight strictly above `b`. -/
theorem persistentSimplicialBetti_eq_card_colLow {K : PreAbstractSimplicialComplex V}
    {P : Type*} [LinearOrder P] {w : Finset V → P} (hw : K.IsFaceMonotone w) {n : ℕ}
    {idx : K.faces ≃ Fin n} (hidx : K.IsFiltrationCompatibleIndexing w idx)
    {R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hRU : (K.orderedBoundaryMatrix idx).IsRUDecomposition R U) (q : ℕ) {a b : P} (hab : a ≤ b) :
    K.persistentSimplicialBetti hw q hab =
      (Finset.univ.filter fun i : Fin n ↦
        (idx.symm i).val.card = q + 1 ∧
        R.colLow i = none ∧
        w (idx.symm i).val ≤ a ∧
        ∀ j : Fin n, R.colLow j = some i → b < w (idx.symm j).val).card := by
  obtain ⟨R₀, U₀, hU₀_uni, hRU₀, hR₀_hom, hU₀_hom, hV₀_hom⟩ :=
    K.exists_homogeneous_isRUDecomposition_orderedBoundaryMatrix idx
  simp_rw [hRU.colLow_eq hRU₀]
  let D := K.orderedBoundaryMatrix idx
  let V₀ := U₀⁻¹
  have hV₀_uni : V₀.IsUpperUnitriangular := hU₀_uni.inv
  have hU₀_det : IsUnit U₀.det := (Matrix.isUnit_iff_isUnit_det U₀).mp hU₀_uni.isUnit
  have hUV : U₀ * V₀ = 1 := U₀.mul_nonsing_inv hU₀_det
  have hVU : V₀ * U₀ = 1 := U₀.nonsing_inv_mul hU₀_det
  have hDV : D * V₀ = R₀ := hRU₀.mul_inv_eq
  have hDR : D * R₀ = 0 := hRU₀.mul_left_eq_zero (K.orderedBoundaryMatrix_mul_self idx)
  let A := (Finset.univ.filter fun i : Fin n ↦ w (idx.symm i).val ≤ a).card
  let B := (Finset.univ.filter fun i : Fin n ↦ w (idx.symm i).val ≤ b).card
  let ZA : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    prefixDegSubmodule idx A q ⊓ LinearMap.ker D.mulVecLin
  let BB : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    (prefixDegSubmodule idx B (q + 1)).map D.mulVecLin
  have hW_map : ∀ (M d : ℕ) (W : Matrix (Fin n) (Fin n) (ZMod 2)),
      W.IsUpperTriangular → IsDegZeroHomogeneous idx W →
      ∀ u ∈ prefixDegSubmodule idx M d, W.mulVec u ∈ prefixDegSubmodule idx M d := by
    intro M d W hW_tri hW_deg u hu r hne
    rw [Matrix.mulVec, dotProduct] at hne
    obtain ⟨c, -, hc_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hWrc : W r c ≠ 0 := left_ne_zero_of_mul hc_ne
    have hrc_le : r ≤ c := not_lt.mp fun hgt ↦ hWrc (hW_tri hgt)
    rcases hu c (right_ne_zero_of_mul hc_ne) with ⟨hc_lt, hc_card⟩
    exact ⟨Nat.lt_of_le_of_lt hrc_le hc_lt, (hW_deg r c hWrc).trans hc_card⟩
  let Cq : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    i.val < A ∧ (idx.symm i).val.card = q + 1 ∧ R₀.colLow i = none
  have hZA_finrank : Module.finrank (ZMod 2) ZA = Cq.card := by
    let toCoord : ZA →ₗ[ZMod 2] (Cq → ZMod 2) :=
      (LinearMap.pi fun i : Cq ↦
        LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin n ↦ ZMod 2) i.val).comp
        (U₀.mulVecLin.comp ZA.subtype)
    let fromCoord : (Cq → ZMod 2) →ₗ[ZMod 2] ZA :=
      (V₀.mulVecLin.comp (extFinsetCoord Cq)).codRestrict ZA fun f ↦ by
        refine ⟨hW_map A q V₀ hV₀_uni.isUpperTriangular hV₀_hom _ fun i hui ↦ ?_, ?_⟩
        · rw [extFinsetCoord_apply] at hui
          split_ifs at hui with hi
          · exact ⟨(Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2.1⟩
          · exact absurd rfl hui
        · change D.mulVec (V₀.mulVec (extFinsetCoord Cq f)) = 0
          rw [Matrix.mulVec_mulVec, hDV]
          ext r; rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          rw [extFinsetCoord_apply]
          split_ifs with hc
          · rw [Matrix.colLow_eq_none_iff.mp (Finset.mem_filter.mp hc).2.2.2 r, zero_mul]
          · rw [mul_zero]
    have hleft : ∀ z : ZA, fromCoord (toCoord z) = z := fun z ↦ by
      apply Subtype.ext
      change V₀.mulVec (extFinsetCoord Cq (toCoord z)) = z.val
      have hu_eq : extFinsetCoord Cq (toCoord z) = U₀.mulVec z.val := by
        ext i; rw [extFinsetCoord_apply]
        split_ifs with hi
        · rfl
        · symm; by_contra hne
          have huW := hW_map A q U₀ hU₀_uni.isUpperTriangular hU₀_hom z.val z.property.1 i hne
          have hRu : ∀ r : Fin n, ∑ c : Fin n, R₀ r c * (U₀.mulVec z.val) c = 0 := fun r ↦ by
            change (R₀.mulVec (U₀.mulVec z.val)) r = 0
            rw [Matrix.mulVec_mulVec, ← hRU₀.eq_mul]; exact congrFun z.property.2 r
          have hlow_none : R₀.colLow i = none := by
            by_contra hlow_ne
            exact hne (hRU₀.isLowReduced.eq_zero_of_sum_mul_eq_zero hRu hlow_ne)
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, huW.1, huW.2, hlow_none⟩)
      rw [hu_eq, Matrix.mulVec_mulVec, hVU, Matrix.one_mulVec]
    have hright : ∀ f : Cq → ZMod 2, toCoord (fromCoord f) = f := fun f ↦ by
      ext i
      change (U₀.mulVec (V₀.mulVec (extFinsetCoord Cq f))) i.val = f i
      rw [Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec, extFinsetCoord_apply]
      split_ifs with hi
      · rfl
      · exact absurd i.property hi
    rw [(LinearEquiv.ofLinearMap toCoord fromCoord (LinearMap.ext hright)
      (LinearMap.ext hleft)).finrank_eq, Module.finrank_pi, Fintype.card_coe]
  let Jq : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    j.val < B ∧ (idx.symm j).val.card = q + 2 ∧ R₀.colLow j ≠ none
  let JqA : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    j.val < B ∧ (idx.symm j).val.card = q + 2 ∧ ∃ i : Fin n, i.val < A ∧ R₀.colLow j = some i
  have hBB_eq : BB = (prefixDegSubmodule idx B (q + 1)).map R₀.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨U₀.mulVec v, hW_map B (q + 1) U₀ hU₀_uni.isUpperTriangular hU₀_hom v hv, ?_⟩
      change R₀.mulVec (U₀.mulVec v) = D.mulVec v
      rw [Matrix.mulVec_mulVec, ← hRU₀.eq_mul]
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨V₀.mulVec u, hW_map B (q + 1) V₀ hV₀_uni.isUpperTriangular hV₀_hom u hu, ?_⟩
      change D.mulVec (V₀.mulVec u) = R₀.mulVec u
      rw [Matrix.mulVec_mulVec, hDV]
  have hZABB_finrank :
      Module.finrank (ZMod 2) (ZA ⊓ BB : Submodule (ZMod 2) (Fin n → ZMod 2)) = JqA.card := by
    let colMap : (JqA → ZMod 2) →ₗ[ZMod 2] (ZA ⊓ BB : Submodule (ZMod 2) (Fin n → ZMod 2)) :=
      (R₀.mulVecLin.comp (extFinsetCoord JqA)).codRestrict (ZA ⊓ BB) fun μ ↦ by
        refine ⟨⟨fun r hr_ne ↦ ?_, ?_⟩, ?_⟩
        · change (R₀.mulVec (extFinsetCoord JqA μ)) r ≠ 0 at hr_ne
          rw [Matrix.mulVec, dotProduct] at hr_ne
          obtain ⟨j, -, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr_ne
          have hRrj : R₀ r j ≠ 0 := left_ne_zero_of_mul hj_ne
          have huj : extFinsetCoord JqA μ j ≠ 0 := right_ne_zero_of_mul hj_ne
          rw [extFinsetCoord_apply] at huj
          split_ifs at huj with hj
          · rcases (Finset.mem_filter.mp hj).2 with ⟨-, _, i, hiA, hlow⟩
            have hle : r ≤ i :=
              Matrix.le_of_vecLow_eq_some_of_ne_zero (Matrix.colLow_apply R₀ j ▸ hlow) hRrj
            have hr_card := hR₀_hom r j hRrj
            have hj_card := (Finset.mem_filter.mp hj).2.2.1
            exact ⟨Nat.lt_of_le_of_lt hle hiA, by omega⟩
          · exact absurd rfl huj
        · change D.mulVec (R₀.mulVec (extFinsetCoord JqA μ)) = 0
          rw [Matrix.mulVec_mulVec, hDR, Matrix.zero_mulVec]
        · rw [hBB_eq]
          refine ⟨extFinsetCoord JqA μ, fun j huj ↦ ?_, rfl⟩
          rw [extFinsetCoord_apply] at huj
          split_ifs at huj with hj
          · exact ⟨(Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2.1⟩
          · exact absurd rfl huj
    have hcol_inj : Function.Injective colMap := by
      intro μ₁ μ₂ h
      have hsub : colMap (μ₁ - μ₂) = 0 := by rw [map_sub, h, sub_self]
      have hzero : ∀ r : Fin n, ∑ j : Fin n, R₀ r j * extFinsetCoord JqA (μ₁ - μ₂) j = 0 :=
        fun r ↦ congrFun (congrArg Subtype.val hsub) r
      ext j
      have hj_ne : R₀.colLow j.val ≠ none := by
        rcases (Finset.mem_filter.mp j.property).2.2.2 with ⟨i, -, hlow⟩
        rw [hlow]; exact Option.some_ne_none i
      have hval := hRU₀.isLowReduced.eq_zero_of_sum_mul_eq_zero hzero hj_ne
      have hext : extFinsetCoord JqA (μ₁ - μ₂) j.val = (μ₁ - μ₂) j := by
        rw [extFinsetCoord_apply]; split_ifs with hj
        · rfl
        · exact absurd j.property hj
      rw [hext, Pi.sub_apply, sub_eq_zero] at hval
      exact hval
    have hcol_surj : Function.Surjective colMap := by
      rintro ⟨y, hyZA, hyBB⟩
      rw [hBB_eq] at hyBB
      obtain ⟨u, huW, rfl⟩ := hyBB
      let T : Finset (Fin n) := Jq.filter fun j ↦ u j ≠ 0
      have hy_sum : ∀ r : Fin n, (R₀.mulVec u) r = ∑ j ∈ T, u j • R₀ r j := fun r ↦ by
        rw [Matrix.mulVec, dotProduct]
        have hsup : ∑ j : Fin n, R₀ r j * u j = ∑ j ∈ T, R₀ r j * u j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ T) fun j _ hjT ↦ ?_
          by_cases huj : u j = 0
          · rw [huj, mul_zero]
          · by_cases hlow : R₀.colLow j = none
            · rw [Matrix.colLow_eq_none_iff.mp hlow r, zero_mul]
            · rcases huW j huj with ⟨hjB, hj_card⟩
              exact absurd (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjB, hj_card, hlow⟩, huj⟩) hjT
        rw [hsup]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm (R₀ r j) (u j)
      have hT_sub : T ⊆ JqA := by
        intro j₀ hj₀
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hj₀).1).2 with ⟨hj₀B, hj₀_card, hj₀_low⟩
        obtain ⟨i₀, hi₀⟩ := Option.ne_none_iff_exists'.mp hj₀_low
        obtain ⟨cStar, ⟨-, iStar, -, hmax, hvec⟩, -⟩ :=
          Matrix.vecLow_sum_smul_of_isLowReduced hRU₀.isLowReduced ⟨j₀, hj₀⟩
            (fun c hc ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2.2.2)
            (fun c hc ↦ (Finset.mem_filter.mp hc).2)
        have hi₀_le : i₀ ≤ iStar := hmax j₀ hj₀ i₀ hi₀
        have hy_eq : (fun r ↦ ∑ c ∈ T, u c • R₀ r c) = R₀.mulVec u :=
          funext fun r ↦ (hy_sum r).symm
        rw [hy_eq] at hvec
        have hiStar_lt : iStar.val < A :=
          (hyZA.1 iStar (Matrix.ne_zero_of_vecLow_eq_some hvec)).1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ j₀, hj₀B, hj₀_card, i₀, Nat.lt_of_le_of_lt hi₀_le hiStar_lt, hi₀⟩
      refine ⟨fun j ↦ u j.val, Subtype.ext ?_⟩
      ext r
      change (R₀.mulVec (extFinsetCoord JqA fun j ↦ u j.val)) r = (R₀.mulVec u) r
      rw [hy_sum r, Matrix.mulVec, dotProduct]
      have hterm_eq : ∀ j : Fin n, R₀ r j * extFinsetCoord JqA (fun j ↦ u j.val) j =
          if j ∈ JqA then R₀ r j * u j else 0 := fun j ↦ by
        rw [extFinsetCoord_apply]; split_ifs <;> simp
      simp_rw [hterm_eq, ← Finset.sum_filter, Finset.filter_univ_mem]
      symm
      refine (Finset.sum_congr rfl fun j _ ↦ mul_comm (u j) (R₀ r j)).trans ?_
      refine Finset.sum_subset hT_sub fun j hjJqA hjT ↦ ?_
      have huj0 : u j = 0 := by
        by_contra huj_ne
        rcases (Finset.mem_filter.mp hjJqA).2 with ⟨hjB, hj_card, i, -, hlow⟩
        exact hjT (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, hjB, hj_card, by simp [hlow]⟩, huj_ne⟩)
      rw [huj0, mul_zero]
    rw [(LinearEquiv.ofBijective colMap ⟨hcol_inj, hcol_surj⟩).symm.finrank_eq, Module.finrank_pi,
      Fintype.card_coe]
  let Pq : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    i.val < A ∧ (idx.symm i).val.card = q + 1 ∧ ∃ j : Fin n, j.val < B ∧ R₀.colLow j = some i
  have hPq_sub : Pq ⊆ Cq := fun i hi ↦ by
    rcases (Finset.mem_filter.mp hi).2 with ⟨hiA, hi_card, j, -, hlow⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiA, hi_card,
      hRU₀.colLow_eq_none_of_colLow_eq_some (K.orderedBoundaryMatrix_mul_self idx) hlow⟩
  have hJqA_card : JqA.card = Pq.card := by
    refine Finset.card_bij (fun j hj ↦ (R₀.colLow j).get (by
      rcases (Finset.mem_filter.mp hj).2.2.2 with ⟨i, -, hlow⟩; simp [hlow])) ?_ ?_ ?_
    · intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨hjB, hj_card, i, hiA, hlow⟩
      have hget : (R₀.colLow j).get (by simp [hlow]) = i := by simp [hlow]
      rw [hget]
      have hcard_ji := hR₀_hom i j (Matrix.colLow_eq_some_iff.mp hlow).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiA, by omega, j, hjB, hlow⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      rcases (Finset.mem_filter.mp hj₁).2.2.2 with ⟨i₁, -, hlow₁⟩
      rcases (Finset.mem_filter.mp hj₂).2.2.2 with ⟨i₂, -, hlow₂⟩
      have hi₁₂ : i₁ = i₂ := by simpa [hlow₁, hlow₂] using heq
      subst hi₁₂
      exact Matrix.isLowReduced_iff.mp hRU₀.isLowReduced hlow₁ hlow₂
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hiA, hi_card, j, hjB, hlow⟩
      have hcard_ji := hR₀_hom i j (Matrix.colLow_eq_some_iff.mp hlow).1
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjB, by omega, i, hiA, hlow⟩,
        by simp [hlow]⟩
  have hrn := persistentSimplicialBetti_add_finrank_inf_eq hw hidx q hab
  change K.persistentSimplicialBetti hw q hab + Module.finrank (ZMod 2) (ZA ⊓ BB : Submodule _ _) =
    Module.finrank (ZMod 2) ZA at hrn
  rw [hZA_finrank, hZABB_finrank, hJqA_card] at hrn
  have hsdiff_card := Finset.card_sdiff_add_card_eq_card hPq_sub
  have hbetti_sdiff : K.persistentSimplicialBetti hw q hab = (Cq \ Pq).card := by omega
  rw [hbetti_sdiff]; congr 1; ext i
  simp only [Cq, Pq, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
    not_exists]
  exact ⟨fun ⟨⟨hiA, hi_card, hlow_i⟩, hnot⟩ ↦
      ⟨hi_card, hlow_i, (hidx.weight_le_iff_val_lt_card a i).mpr hiA, fun j hj ↦
        (hidx.lt_weight_iff_card_le_val b j).mpr (not_lt.mp fun hjB ↦ hnot hiA hi_card j hjB hj)⟩,
    fun ⟨hi_card, hlow_i, hwa, hpair⟩ ↦
      ⟨⟨(hidx.weight_le_iff_val_lt_card a i).mp hwa, hi_card, hlow_i⟩, fun _ _ j hjB hj_low ↦
        not_lt_of_ge ((hidx.weight_le_iff_val_lt_card b j).mpr hjB) (hpair j hj_low)⟩⟩

/-- **Homological bridge theorem (`persistentSimplicialBetti` via `persistencePairing`).** Under a
filtration-compatible simplex indexing `idx : K.faces ≃ Fin n` of a face-monotone filtration `w`
into a linear order `P`, for every degree `q : ℕ` and all thresholds `a ≤ b` in `P`,
`K.persistentSimplicialBetti hw q hab` equals the number of positive `q`-simplices of weight at
most `a` that are either unpaired or paired with a `(q + 1)`-simplex of weight strictly greater
than `b`. -/
theorem persistentSimplicialBetti_eq_card_persistencePairing {K : PreAbstractSimplicialComplex V}
    {P : Type*} [LinearOrder P] {w : Finset V → P} (hw : K.IsFaceMonotone w) {n : ℕ}
    {idx : K.faces ≃ Fin n} (hidx : K.IsFiltrationCompatibleIndexing w idx) (q : ℕ) {a b : P}
    (hab : a ≤ b) :
    K.persistentSimplicialBetti hw q hab =
      (Finset.univ.filter fun i : Fin n ↦
        (idx.symm i).val.card = q + 1 ∧
        K.persistencePairing idx i = none ∧
        w (idx.symm i).val ≤ a ∧
        ∀ j : Fin n, K.persistencePairing idx j = some i → b < w (idx.symm j).val).card := by
  obtain ⟨U₀, -, hRU₀⟩ :=
    Classical.choose_spec (Matrix.exists_isRUDecomposition (K.orderedBoundaryMatrix idx))
  rw [persistentSimplicialBetti_eq_card_colLow hw hidx hRU₀ q hab]
  simp_rw [hRU₀.colLow_eq_persistencePairing]

/-- **Horizontal birth-strip difference formula.** For `a₀ ≤ a₁ ≤ b` in `P`, subtracting
`persistentSimplicialBetti` at `(a₀, b)` from `(a₁, b)` counts positive `q`-simplices born in
`(a₀, a₁]` that survive past `b`. -/
theorem persistentSimplicialBetti_sub_eq_card_persistencePairing
    {K : PreAbstractSimplicialComplex V} {P : Type*} [LinearOrder P] {w : Finset V → P}
    (hw : K.IsFaceMonotone w) {n : ℕ} {idx : K.faces ≃ Fin n}
    (hidx : K.IsFiltrationCompatibleIndexing w idx) (q : ℕ) {a₀ a₁ b : P}
    (ha₀₁ : a₀ ≤ a₁) (ha₁b : a₁ ≤ b) :
    K.persistentSimplicialBetti hw q ha₁b -
        K.persistentSimplicialBetti hw q (ha₀₁.trans ha₁b) =
      (Finset.univ.filter fun i : Fin n ↦
        (idx.symm i).val.card = q + 1 ∧
        K.persistencePairing idx i = none ∧
        a₀ < w (idx.symm i).val ∧ w (idx.symm i).val ≤ a₁ ∧
        ∀ j : Fin n, K.persistencePairing idx j = some i → b < w (idx.symm j).val).card := by
  rw [persistentSimplicialBetti_eq_card_persistencePairing hw hidx q ha₁b,
    persistentSimplicialBetti_eq_card_persistencePairing hw hidx q (ha₀₁.trans ha₁b)]
  let S₁ := Finset.univ.filter fun i : Fin n ↦
    (idx.symm i).val.card = q + 1 ∧ K.persistencePairing idx i = none ∧
      w (idx.symm i).val ≤ a₁ ∧
      ∀ j : Fin n, K.persistencePairing idx j = some i → b < w (idx.symm j).val
  let S₀ := Finset.univ.filter fun i : Fin n ↦
    (idx.symm i).val.card = q + 1 ∧ K.persistencePairing idx i = none ∧
      w (idx.symm i).val ≤ a₀ ∧
      ∀ j : Fin n, K.persistencePairing idx j = some i → b < w (idx.symm j).val
  have hsub : S₀ ⊆ S₁ := fun i hi ↦ by
    rcases (Finset.mem_filter.mp hi).2 with ⟨hc, hp, hw₀, hj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc, hp, hw₀.trans ha₀₁, hj⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hdiff : S₁.card - S₀.card = (S₁ \ S₀).card := by omega
  change S₁.card - S₀.card = _
  rw [hdiff]; congr 1; ext i
  simp only [S₁, S₀, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨hc, hp, hw₁, hj⟩, hnot⟩ ↦
      ⟨hc, hp, not_le.mp fun hle ↦ hnot ⟨hc, hp, hle, hj⟩, hw₁, hj⟩,
    fun ⟨hc, hp, hw₀, hw₁, hj⟩ ↦ ⟨⟨hc, hp, hw₁, hj⟩, fun h ↦ not_le_of_gt hw₀ h.2.2.1⟩⟩

/-- **Off-diagonal box multiplicity formula.** For `a₀ ≤ a₁ ≤ b₀ ≤ b₁` in `P`, the alternating
difference of persistent Betti numbers counts paired `(i, j)` of degree `q` with birth weight in
`(a₀, a₁]` and death weight in `(b₀, b₁]`. -/
theorem card_paired_box_eq_persistentSimplicialBetti_diff {K : PreAbstractSimplicialComplex V}
    {P : Type*} [LinearOrder P] {w : Finset V → P} (hw : K.IsFaceMonotone w) {n : ℕ}
    {idx : K.faces ≃ Fin n} (hidx : K.IsFiltrationCompatibleIndexing w idx) (q : ℕ)
    {a₀ a₁ b₀ b₁ : P} (ha₀₁ : a₀ ≤ a₁) (ha₁b₀ : a₁ ≤ b₀) (hb₀₁ : b₀ ≤ b₁) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦
        K.persistencePairing idx p.2 = some p.1 ∧
        (idx.symm p.1).val.card = q + 1 ∧
        a₀ < w (idx.symm p.1).val ∧ w (idx.symm p.1).val ≤ a₁ ∧
        b₀ < w (idx.symm p.2).val ∧ w (idx.symm p.2).val ≤ b₁).card =
      (K.persistentSimplicialBetti hw q ha₁b₀ -
          K.persistentSimplicialBetti hw q (ha₀₁.trans ha₁b₀)) -
        (K.persistentSimplicialBetti hw q (ha₁b₀.trans hb₀₁) -
          K.persistentSimplicialBetti hw q (ha₀₁.trans (ha₁b₀.trans hb₀₁))) := by
  rw [persistentSimplicialBetti_sub_eq_card_persistencePairing hw hidx q ha₀₁ ha₁b₀,
    persistentSimplicialBetti_sub_eq_card_persistencePairing hw hidx q ha₀₁ (ha₁b₀.trans hb₀₁)]
  let T₀ := Finset.univ.filter fun i : Fin n ↦
    (idx.symm i).val.card = q + 1 ∧ K.persistencePairing idx i = none ∧
      a₀ < w (idx.symm i).val ∧ w (idx.symm i).val ≤ a₁ ∧
      ∀ j : Fin n, K.persistencePairing idx j = some i → b₀ < w (idx.symm j).val
  let T₁ := Finset.univ.filter fun i : Fin n ↦
    (idx.symm i).val.card = q + 1 ∧ K.persistencePairing idx i = none ∧
      a₀ < w (idx.symm i).val ∧ w (idx.symm i).val ≤ a₁ ∧
      ∀ j : Fin n, K.persistencePairing idx j = some i → b₁ < w (idx.symm j).val
  have hsub : T₁ ⊆ T₀ := fun i hi ↦ by
    rcases (Finset.mem_filter.mp hi).2 with ⟨hc, hp, hgt, hle, hj⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, hc, hp, hgt, hle, fun j hjp ↦ lt_of_le_of_lt hb₀₁ (hj j hjp)⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hdiff : T₀.card - T₁.card = (T₀ \ T₁).card := by omega
  change _ = T₀.card - T₁.card
  rw [hdiff]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hpair, hc, ha₀_lt, ha₁_le, hb₀_lt, hb₁_le⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, hc,
      persistencePairing_eq_none_of_eq_some hpair, ha₀_lt, ha₁_le, fun j hj ↦ ?_⟩, fun hT₁ ↦ ?_⟩
    · rwa [persistencePairing_injective_of_eq_some hj hpair]
    · rcases (Finset.mem_filter.mp hT₁).2 with ⟨-, -, -, -, hjT₁⟩
      exact not_le_of_gt (hjT₁ p.2 hpair) hb₁_le
  · intro p₁ hp₁ p₂ hp₂ heq
    have h₁ := (Finset.mem_filter.mp hp₁).2.1
    have h₂ := (Finset.mem_filter.mp hp₂).2.1
    rw [heq] at h₁
    exact Prod.ext heq (persistencePairing_injective_of_eq_some h₁ h₂)
  · intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hi₀, hi₁⟩
    rcases (Finset.mem_filter.mp hi₀).2 with ⟨hc, hp, ha₀_lt, ha₁_le, hj₀⟩
    have hex : ∃ j : Fin n, K.persistencePairing idx j = some i ∧ w (idx.symm j).val ≤ b₁ := by
      by_contra hno; push Not at hno
      exact hi₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc, hp, ha₀_lt, ha₁_le, hno⟩)
    obtain ⟨j, hpair, hb₁_le⟩ := hex
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hpair, hc, ha₀_lt, ha₁_le,
      hj₀ j hpair, hb₁_le⟩, rfl⟩

private lemma fin_castSucc_lt_and_le_succ_iff {m : ℕ} (t k : Fin m) :
    (t.castSucc < k.succ ∧ k.succ ≤ t.succ) ↔ k.succ = t.succ := by
  refine ⟨fun ⟨hlt, hle⟩ ↦ Fin.ext ?_, fun heq ↦ ?_⟩
  · have h₁ : t.val < k.val + 1 := hlt
    have h₂ : k.val + 1 ≤ t.val + 1 := hle
    change k.val + 1 = t.val + 1
    omega
  · have hkt : k = t := Fin.succ_inj.mp heq
    subst hkt
    exact ⟨Fin.castSucc_lt_succ, le_rfl⟩

/-- **Critical-value off-diagonal persistence multiplicity formula.** Given strictly increasing
thresholds `r : Fin (m + 1) → P` (`r₀ < r₁ < ... < r_m`) covering all face weights of `K`, for
every `u < v` in `Fin m`, the number of degree-`q` pairs `(i, j)` with birth weight `r u.succ` and
death weight `r v.succ` equals `(β_q^{r_u, r_{v-1}} - β_q^{r_{u-1}, r_{v-1}}) -
(β_q^{r_u, r_v} - β_q^{r_{u-1}, r_v})`. -/
theorem card_paired_critical_eq_persistentSimplicialBetti_diff
    {K : PreAbstractSimplicialComplex V} {P : Type*} [LinearOrder P] {w : Finset V → P}
    (hw : K.IsFaceMonotone w) {n : ℕ} {idx : K.faces ≃ Fin n}
    (hidx : K.IsFiltrationCompatibleIndexing w idx) {m : ℕ} {r : Fin (m + 1) → P}
    (hr_mono : StrictMono r) (hr_cov : ∀ σ ∈ K, ∃ k : Fin m, w σ = r k.succ)
    (q : ℕ) {u v : Fin m} (huv : u < v) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦
        K.persistencePairing idx p.2 = some p.1 ∧
        (idx.symm p.1).val.card = q + 1 ∧
        w (idx.symm p.1).val = r u.succ ∧
        w (idx.symm p.2).val = r v.succ).card =
      (K.persistentSimplicialBetti hw q (hr_mono.monotone (Fin.succ_le_castSucc_iff.mpr huv)) -
          K.persistentSimplicialBetti hw q
            ((hr_mono.monotone (Fin.castSucc_le_succ u)).trans
              (hr_mono.monotone (Fin.succ_le_castSucc_iff.mpr huv)))) -
        (K.persistentSimplicialBetti hw q
            ((hr_mono.monotone (Fin.succ_le_castSucc_iff.mpr huv)).trans
              (hr_mono.monotone (Fin.castSucc_le_succ v))) -
          K.persistentSimplicialBetti hw q
            ((hr_mono.monotone (Fin.castSucc_le_succ u)).trans
              ((hr_mono.monotone (Fin.succ_le_castSucc_iff.mpr huv)).trans
                (hr_mono.monotone (Fin.castSucc_le_succ v))))) := by
  have hstep : ∀ (σ : K.faces) (t : Fin m),
      (r t.castSucc < w σ.val ∧ w σ.val ≤ r t.succ) ↔ w σ.val = r t.succ := fun σ t ↦ by
    obtain ⟨k, hk⟩ := hr_cov σ.val σ.property
    rw [hk, hr_mono.lt_iff_lt, hr_mono.le_iff_le, hr_mono.injective.eq_iff]
    exact fin_castSucc_lt_and_le_succ_iff t k
  rw [← card_paired_box_eq_persistentSimplicialBetti_diff hw hidx q
    (hr_mono.monotone (Fin.castSucc_le_succ u))
    (hr_mono.monotone (Fin.succ_le_castSucc_iff.mpr huv))
    (hr_mono.monotone (Fin.castSucc_le_succ v))]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hstep (idx.symm p.1) u, ← hstep (idx.symm p.2) v, and_assoc]

/-- **Critical-value essential (unpaired) persistence multiplicity formula.** Given strictly
increasing thresholds `r : Fin (m + 1) → P` covering all face weights of `K`, for every `u : Fin m`
the number of unpaired degree-`q` simplices of weight `r u.succ` equals
`β_q^{r_u, r_m} - β_q^{r_{u-1}, r_m}`. -/
theorem card_unpaired_critical_eq_persistentSimplicialBetti_sub
    {K : PreAbstractSimplicialComplex V} {P : Type*} [LinearOrder P] {w : Finset V → P}
    (hw : K.IsFaceMonotone w) {n : ℕ} {idx : K.faces ≃ Fin n}
    (hidx : K.IsFiltrationCompatibleIndexing w idx) {m : ℕ} {r : Fin (m + 1) → P}
    (hr_mono : StrictMono r) (hr_cov : ∀ σ ∈ K, ∃ k : Fin m, w σ = r k.succ)
    (q : ℕ) (u : Fin m) :
    (Finset.univ.filter fun i : Fin n ↦
        (idx.symm i).val.card = q + 1 ∧
        K.persistencePairing idx i = none ∧
        w (idx.symm i).val = r u.succ ∧
        ∀ j : Fin n, K.persistencePairing idx j ≠ some i).card =
      K.persistentSimplicialBetti hw q (hr_mono.monotone (Fin.le_last u.succ)) -
        K.persistentSimplicialBetti hw q
          ((hr_mono.monotone (Fin.castSucc_le_succ u)).trans
            (hr_mono.monotone (Fin.le_last u.succ))) := by
  rw [persistentSimplicialBetti_sub_eq_card_persistencePairing hw hidx q
    (hr_mono.monotone (Fin.castSucc_le_succ u)) (hr_mono.monotone (Fin.le_last u.succ))]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hstep : (r u.castSucc < w (idx.symm i).val ∧ w (idx.symm i).val ≤ r u.succ) ↔
      w (idx.symm i).val = r u.succ := by
    obtain ⟨k, hk⟩ := hr_cov (idx.symm i).val (idx.symm i).property
    rw [hk, hr_mono.lt_iff_lt, hr_mono.le_iff_le, hr_mono.injective.eq_iff]
    exact fin_castSucc_lt_and_le_succ_iff u k
  have hmax : ∀ j : Fin n, ¬ r (Fin.last m) < w (idx.symm j).val := fun j ↦ by
    obtain ⟨k, hk⟩ := hr_cov (idx.symm j).val (idx.symm j).property
    rw [hk, not_lt]; exact hr_mono.monotone (Fin.le_last k.succ)
  exact ⟨fun ⟨hc, hp, hw_eq, hunp⟩ ↦
      let ⟨hlt, hle⟩ := hstep.mpr hw_eq
      ⟨hc, hp, hlt, hle, fun j hj ↦ absurd hj (hunp j)⟩,
    fun ⟨hc, hp, hlt, hle, hj⟩ ↦
      ⟨hc, hp, hstep.mp ⟨hlt, hle⟩, fun j hjp ↦ hmax j (hj j hjp)⟩⟩

end HomologicalBridge

/-! ### Worked closed $1$-simplex example on `Fin 2` -/

section SingleEdgeWitness

private lemma mem_top_finTwo_cases (σ : (⊤ : PreAbstractSimplicialComplex (Fin 2)).faces) :
    σ.val = {0} ∨ σ.val = {1} ∨ σ.val = {0, 1} := by
  have hne : σ.val.Nonempty := σ.property
  by_cases h0 : (0 : Fin 2) ∈ σ.val <;> by_cases h1 : (1 : Fin 2) ∈ σ.val
  · exact Or.inr (Or.inr (by ext x; fin_cases x <;> simp [h0, h1]))
  · exact Or.inl (by ext x; fin_cases x <;> simp [h0, h1])
  · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1]))
  · obtain ⟨x, hx⟩ := hne
    fin_cases x
    · exact absurd hx h0
    · exact absurd hx h1

/-- Explicit simplex indexing `(⊤ : PreAbstractSimplicialComplex (Fin 2)).faces ≃ Fin 3` of the
closed $1$-simplex on `Fin 2` sending `{0} ↦ 0`, `{1} ↦ 1`, and `{0, 1} ↦ 2`. -/
def finTwoEdgeIndexing : (⊤ : PreAbstractSimplicialComplex (Fin 2)).faces ≃ Fin 3 where
  toFun σ := if σ.val = {0} then 0 else if σ.val = {1} then 1 else 2
  invFun i :=
    match i with
    | ⟨0, _⟩ => ⟨{0}, Finset.singleton_nonempty 0⟩
    | ⟨1, _⟩ => ⟨{1}, Finset.singleton_nonempty 1⟩
    | ⟨2, _⟩ => ⟨{0, 1}, ⟨0, by decide⟩⟩
  left_inv σ := by
    apply Subtype.ext; dsimp only
    rcases mem_top_finTwo_cases σ with h | h | h <;> (rw [h]; decide)
  right_inv i := by fin_cases i <;> decide

/-- Pointwise evaluation of `PreAbstractSimplicialComplex.finTwoEdgeIndexing`. -/
@[simp, grind =]
theorem finTwoEdgeIndexing_apply (σ : (⊤ : PreAbstractSimplicialComplex (Fin 2)).faces) :
    finTwoEdgeIndexing σ = if σ.val = {0} then 0 else if σ.val = {1} then 1 else 2 := by
  rfl

/-- Inverse simplex values of `PreAbstractSimplicialComplex.finTwoEdgeIndexing`. -/
@[simp]
theorem finTwoEdgeIndexing_symm_apply :
    (finTwoEdgeIndexing.symm 0).val = ({0} : Finset (Fin 2)) ∧
    (finTwoEdgeIndexing.symm 1).val = ({1} : Finset (Fin 2)) ∧
    (finTwoEdgeIndexing.symm 2).val = ({0, 1} : Finset (Fin 2)) :=
  ⟨rfl, rfl, rfl⟩

/-- `finTwoEdgeIndexing` is filtration-compatible with the real cardinality filtration
`σ ↦ (σ.card : ℝ)` on `(⊤ : PreAbstractSimplicialComplex (Fin 2))`. -/
theorem isFiltrationCompatibleIndexing_finTwoEdgeIndexing :
    (⊤ : PreAbstractSimplicialComplex (Fin 2)).IsFiltrationCompatibleIndexing
      (fun σ : Finset (Fin 2) ↦ (σ.card : ℝ)) finTwoEdgeIndexing := by
  have hlt_of_card : ∀ τ σ : (⊤ : PreAbstractSimplicialComplex (Fin 2)).faces,
      τ.val.card < σ.val.card → finTwoEdgeIndexing τ < finTwoEdgeIndexing σ := by
    intro τ σ hcard
    rw [finTwoEdgeIndexing_apply, finTwoEdgeIndexing_apply]
    rcases mem_top_finTwo_cases τ with hτ | hτ | hτ <;>
      rcases mem_top_finTwo_cases σ with hσ | hσ | hσ <;>
      rw [hτ, hσ] at hcard ⊢ <;>
      (first | decide | (exfalso; revert hcard; decide))
  exact isFiltrationCompatibleIndexing_iff.mpr
    ⟨isFaceCompatibleIndexing_iff.mpr fun _ _ hτσ ↦ hlt_of_card _ _ (Finset.card_lt_card hτσ),
      fun _ _ hlt ↦ hlt_of_card _ _ (Nat.cast_lt.mp hlt)⟩

/-- On `finTwoEdgeIndexing`, the ordered boundary matrix `D` is already column-reduced, so `(D, 1)`
is an $RU$ decomposition of `D`. -/
theorem isRUDecomposition_orderedBoundaryMatrix_finTwoEdgeIndexing :
    ((⊤ : PreAbstractSimplicialComplex (Fin 2)).orderedBoundaryMatrix
      finTwoEdgeIndexing).IsRUDecomposition
        ((⊤ : PreAbstractSimplicialComplex (Fin 2)).orderedBoundaryMatrix
          finTwoEdgeIndexing) 1 := by
  let D := (⊤ : PreAbstractSimplicialComplex (Fin 2)).orderedBoundaryMatrix finTwoEdgeIndexing
  have hcol0 : D.colLow 0 = none :=
    Matrix.colLow_eq_none_iff.mpr fun i ↦ by fin_cases i <;> simp [D, finTwoEdgeIndexing_symm_apply]
  have hcol1 : D.colLow 1 = none :=
    Matrix.colLow_eq_none_iff.mpr fun i ↦ by fin_cases i <;> simp [D, finTwoEdgeIndexing_symm_apply]
  refine Matrix.isRUDecomposition_zmodTwo_iff.mpr ⟨Matrix.isLowReduced_iff.mpr ?_,
    Matrix.isUpperUnitriangular_one, (Matrix.mul_one D).symm⟩
  intro j₁ j₂ i h₁ h₂
  fin_cases j₁ <;> fin_cases j₂
  all_goals
    first
    | rfl
    | (rw [Fin.zero_eta, hcol0] at h₁; cases h₁)
    | (rw [Fin.mk_one, hcol1] at h₁; cases h₁)
    | (rw [Fin.zero_eta, hcol0] at h₂; cases h₂)
    | (rw [Fin.mk_one, hcol1] at h₂; cases h₂)

/-- Explicit canonical persistence pairing of the closed $1$-simplex on `Fin 2`: vertex `0` is
unpaired (`none`), vertex `1` is positive (`none`), and edge `2` pairs with vertex `1`
(`some 1`). -/
theorem persistencePairing_finTwoEdgeIndexing :
    (⊤ : PreAbstractSimplicialComplex (Fin 2)).persistencePairing finTwoEdgeIndexing 0 = none ∧
    (⊤ : PreAbstractSimplicialComplex (Fin 2)).persistencePairing finTwoEdgeIndexing 1 = none ∧
    (⊤ : PreAbstractSimplicialComplex (Fin 2)).persistencePairing finTwoEdgeIndexing 2 =
      some 1 := by
  have hRU := isRUDecomposition_orderedBoundaryMatrix_finTwoEdgeIndexing
  rw [← hRU.colLow_eq_persistencePairing]
  refine ⟨Matrix.colLow_eq_none_iff.mpr fun i ↦ by
      fin_cases i <;> simp [finTwoEdgeIndexing_symm_apply],
    Matrix.colLow_eq_none_iff.mpr fun i ↦ by
      fin_cases i <;> simp [finTwoEdgeIndexing_symm_apply],
    Matrix.colLow_eq_some_iff.mpr ⟨by simp [finTwoEdgeIndexing_symm_apply], fun r hr ↦ ?_⟩⟩
  fin_cases r
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · simp [finTwoEdgeIndexing_symm_apply]

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

/-- At thresholds `(a, b) = (1, 1)` on `(⊤ : PreAbstractSimplicialComplex (Fin 2))`, both vertices
survive in $H_0$, giving $\beta_0^{1, 1} = 2$. -/
theorem persistentSimplicialBetti_top_finTwo_one_one :
    (⊤ : PreAbstractSimplicialComplex (Fin 2)).persistentSimplicialBetti
      isFaceMonotone_top_finTwo_card 0 (le_refl (1 : ℝ)) = 2 := by
  rw [persistentSimplicialBetti_eq_card_persistencePairing isFaceMonotone_top_finTwo_card
    isFiltrationCompatibleIndexing_finTwoEdgeIndexing 0 (le_refl (1 : ℝ))]
  rcases persistencePairing_finTwoEdgeIndexing with ⟨hp0, hp1, hp2⟩
  rcases finTwoEdgeIndexing_symm_apply with ⟨hs0, hs1, hs2⟩
  have hset : (Finset.univ.filter fun i : Fin 3 ↦
      (finTwoEdgeIndexing.symm i).val.card = 0 + 1 ∧
      (⊤ : PreAbstractSimplicialComplex (Fin 2)).persistencePairing finTwoEdgeIndexing i = none ∧
      ((finTwoEdgeIndexing.symm i).val.card : ℝ) ≤ 1 ∧
      ∀ j : Fin 3,
        (⊤ : PreAbstractSimplicialComplex (Fin 2)).persistencePairing finTwoEdgeIndexing j =
          some i → (1 : ℝ) < ((finTwoEdgeIndexing.symm j).val.card : ℝ)) = {0, 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rcases fin_three_cases i with rfl | rfl | rfl
    · refine iff_of_true ⟨by rw [hs0]; decide, hp0, by rw [hs0]; norm_num, fun j hj ↦ ?_⟩
        (Or.inl rfl)
      rcases fin_three_cases j with rfl | rfl | rfl <;> simp [hp0, hp1, hp2] at hj
    · refine iff_of_true ⟨by rw [hs1]; decide, hp1, by rw [hs1]; norm_num, fun j hj ↦ ?_⟩
        (Or.inr rfl)
      rcases fin_three_cases j with rfl | rfl | rfl
      · simp [hp0] at hj
      · simp [hp1] at hj
      · rw [hs2]; norm_num
    · refine iff_of_false (fun h ↦ ?_) (by decide)
      have hc := h.1; rw [hs2] at hc; exact absurd hc (by decide)
  rw [hset]; decide

/-- At thresholds `(a, b) = (1, 2)` on `(⊤ : PreAbstractSimplicialComplex (Fin 2))`, the edge
`{0, 1}` merges the two vertices so only the unpaired component survives, giving
$\beta_0^{1, 2} = 1$. -/
theorem persistentSimplicialBetti_top_finTwo_one_two :
    (⊤ : PreAbstractSimplicialComplex (Fin 2)).persistentSimplicialBetti
      isFaceMonotone_top_finTwo_card 0 (by norm_num : (1 : ℝ) ≤ 2) = 1 := by
  rw [persistentSimplicialBetti_eq_card_persistencePairing isFaceMonotone_top_finTwo_card
    isFiltrationCompatibleIndexing_finTwoEdgeIndexing 0 (by norm_num : (1 : ℝ) ≤ 2)]
  rcases persistencePairing_finTwoEdgeIndexing with ⟨hp0, hp1, hp2⟩
  rcases finTwoEdgeIndexing_symm_apply with ⟨hs0, hs1, hs2⟩
  have hset : (Finset.univ.filter fun i : Fin 3 ↦
      (finTwoEdgeIndexing.symm i).val.card = 0 + 1 ∧
      (⊤ : PreAbstractSimplicialComplex (Fin 2)).persistencePairing finTwoEdgeIndexing i = none ∧
      ((finTwoEdgeIndexing.symm i).val.card : ℝ) ≤ 1 ∧
      ∀ j : Fin 3,
        (⊤ : PreAbstractSimplicialComplex (Fin 2)).persistencePairing finTwoEdgeIndexing j =
          some i → (2 : ℝ) < ((finTwoEdgeIndexing.symm j).val.card : ℝ)) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases fin_three_cases i with rfl | rfl | rfl
    · refine iff_of_true ⟨by rw [hs0]; decide, hp0, by rw [hs0]; norm_num, fun j hj ↦ ?_⟩ rfl
      rcases fin_three_cases j with rfl | rfl | rfl <;> simp [hp0, hp1, hp2] at hj
    · refine iff_of_false (fun h ↦ ?_) (by decide)
      have h2 := h.2.2.2 2 hp2
      rw [hs2] at h2; norm_num at h2
    · refine iff_of_false (fun h ↦ ?_) (by decide)
      have hc := h.1; rw [hs2] at hc; exact absurd hc (by decide)
  rw [hset]; decide

end SingleEdgeWitness

end PreAbstractSimplicialComplex

end
