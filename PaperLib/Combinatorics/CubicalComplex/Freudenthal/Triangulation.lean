module

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.Combinatorics.CubicalComplex.Freudenthal.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Freudenthal Simplicial Triangulation of Cubical Chain Complexes over `ZMod 2`

This module constructs the Freudenthal simplicial subdivision chain map from the cubical cellular
chain complex of any cubical complex `K : CubicalComplex ι` over `ZMod 2` to the unoriented
simplicial chain complex of `orderComplex (ι → Bool)` (where `ι → Bool` carries the pointwise
Boolean partial order `false ≤ true`), proving that it commutes with boundaries, antipodal
involutions, and degree-`0` augmentations, and that maximal Freudenthal simplices in a `j`-cube
sort into monotone `j`-step paths in the hypercube graph.

## Main declarations

- **Order-complex carrier, augmentation, and antipode**: `CubicalComplex.cubeOrderComplex`,
  `PreAbstractSimplicialComplex.zmodTwoAugmentation`,
  `PreAbstractSimplicialComplex.zmodTwoAugmentation_comp_zmodTwoBoundary`,
  `PreAbstractSimplicialComplex.orderComplexAntipodeSimplex`,
  `PreAbstractSimplicialComplex.orderComplexAntipodeMap`,
  `PreAbstractSimplicialComplex.orderComplexAntipodeMap_comp_self`,
  `PreAbstractSimplicialComplex.zmodTwoBoundary_comp_orderComplexAntipodeMap`, and
  `PreAbstractSimplicialComplex.zmodTwoAugmentation_comp_orderComplexAntipodeMap`.
- **Freudenthal simplices and chain map**: `CubicalComplex.freudenthalSimplices`,
  `CubicalComplex.freudenthalCell`, `CubicalComplex.freudenthalMap`,
  `CubicalComplex.zmodTwoBoundary_comp_freudenthalMap`,
  `CubicalComplex.freudenthalMap_comp_antipodeChainMap`, and
  `CubicalComplex.zmodTwoAugmentation_comp_freudenthalMap`.
- **Monotone hypercube paths on maximal simplices**: `CubicalComplex.simplexChain`,
  `CubicalComplex.adj_simplexChain_of_mem_freudenthalSimplices`,
  `CubicalComplex.exists_adj_chain_of_mem_freudenthalSimplices`, and
  `CubicalComplex.exists_adj_chain_hypercubeGraph_of_mem_freudenthalSimplices`, together with
  positive and sharpness witnesses on `Fin 2`.

## References

* Hehui Wu, Ningyuan Yang, *A Chain-Level Borsuk--Ulam Obstruction Proof of Norine's
  Antipodal-Coloring Conjecture*, arXiv:2607.19276 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace CubicalComplex

/-- The order complex of the Boolean hypercube `ι → Bool` equipped with the coordinatewise order
`false ≤ true`, viewed as a `PreAbstractSimplicialComplex`. -/
noncomputable abbrev cubeOrderComplex (ι : Type u) : PreAbstractSimplicialComplex (ι → Bool) :=
  (TauCeti.AbstractSimplicialComplex.orderComplex (ι → Bool)).toPreAbstractSimplicialComplex

end CubicalComplex

namespace PreAbstractSimplicialComplex

section Augmentation

variable {V : Type u}

/-- The degree-`0` augmentation map `ε : K.ZModTwoChain 0 →ₗ[ZMod 2] ZMod 2` sending every
`0`-simplex to `1`. -/
noncomputable def zmodTwoAugmentation (K : PreAbstractSimplicialComplex V) :
    K.ZModTwoChain 0 →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (fun _ ↦ (1 : ZMod 2))

/-- Definitional expansion of `PreAbstractSimplicialComplex.zmodTwoAugmentation`. -/
lemma zmodTwoAugmentation_def (K : PreAbstractSimplicialComplex V) :
    K.zmodTwoAugmentation = Finsupp.linearCombination (ZMod 2) (fun _ ↦ (1 : ZMod 2)) := rfl

/-- Evaluating `K.zmodTwoAugmentation` on a single `0`-simplex chain `Finsupp.single σ a` gives
`a`. -/
@[simp, grind =]
theorem zmodTwoAugmentation_single (K : PreAbstractSimplicialComplex V) (σ : K.Simplex 0)
    (a : ZMod 2) : K.zmodTwoAugmentation (Finsupp.single σ a) = a := by
  rw [zmodTwoAugmentation_def, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- The augmentation of any simplicial `1`-boundary vanishes over `ZMod 2`: `ε ∘ ∂_0 = 0`. -/
@[simp]
theorem zmodTwoAugmentation_comp_zmodTwoBoundary (K : PreAbstractSimplicialComplex V) :
    K.zmodTwoAugmentation.comp (K.zmodTwoBoundary 0) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    zmodTwoBoundary_single, one_smul, zmodTwoBoundaryCell_def, map_sum, zmodTwoAugmentation_single,
    Finset.sum_const, Finset.card_attach, σ.card_eq, nsmul_eq_mul, mul_one]
  exact CharTwo.two_eq_zero

end Augmentation

section OrderComplexAntipode

variable {ι : Type u}

/-- Image of a `j`-simplex of `orderComplex (ι → Bool)` under the order-reversing vertex
involution `SimpleGraph.indexedCubeAntipode`. -/
noncomputable def orderComplexAntipodeSimplex {j : ℕ}
    (σ : (CubicalComplex.cubeOrderComplex ι).Simplex j) :
    (CubicalComplex.cubeOrderComplex ι).Simplex j := by
  classical
  refine ⟨σ.val.image SimpleGraph.indexedCubeAntipode, ?_, ?_⟩
  · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff]
    have hσ := σ.mem
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff] at hσ
    refine ⟨Finset.image_nonempty.mpr hσ.1, ?_⟩
    simpa only [Finset.coe_image] using
      SimpleGraph.indexedCubeAntipode_antitone.isChain_image hσ.2
  · rw [Finset.card_image_of_injective _ SimpleGraph.indexedCubeAntipode_injective, σ.card_eq]

/-- Membership characterization for `orderComplexAntipodeSimplex σ`. -/
@[simp, grind =]
theorem mem_orderComplexAntipodeSimplex_iff {j : ℕ}
    {σ : (CubicalComplex.cubeOrderComplex ι).Simplex j} {x : ι → Bool} :
    x ∈ (orderComplexAntipodeSimplex σ).val ↔ SimpleGraph.indexedCubeAntipode x ∈ σ.val := by
  classical
  change x ∈ σ.val.image SimpleGraph.indexedCubeAntipode ↔ _
  rw [Finset.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa using hy,
    fun hx ↦ ⟨SimpleGraph.indexedCubeAntipode x, hx,
      SimpleGraph.indexedCubeAntipode_indexedCubeAntipode x⟩⟩

/-- Underlying vertex finset of `orderComplexAntipodeSimplex σ` under `[DecidableEq (ι → Bool)]`. -/
theorem coe_orderComplexAntipodeSimplex [DecidableEq (ι → Bool)] {j : ℕ}
    (σ : (CubicalComplex.cubeOrderComplex ι).Simplex j) :
    (orderComplexAntipodeSimplex σ).val = σ.val.image SimpleGraph.indexedCubeAntipode := by
  ext x
  rw [mem_orderComplexAntipodeSimplex_iff, Finset.mem_image]
  exact ⟨fun hx ↦ ⟨SimpleGraph.indexedCubeAntipode x, hx,
      SimpleGraph.indexedCubeAntipode_indexedCubeAntipode x⟩,
    fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa using hy⟩

/-- Specialization of `coe_orderComplexAntipodeSimplex` to `Fin n → Bool` using
`SimpleGraph.cubeAntipode`. -/
theorem coe_orderComplexAntipodeSimplex_fin {n j : ℕ}
    (σ : (CubicalComplex.cubeOrderComplex (Fin n)).Simplex j) :
    (orderComplexAntipodeSimplex σ).val = σ.val.image SimpleGraph.cubeAntipode :=
  coe_orderComplexAntipodeSimplex σ

/-- Set-level vertex image of `orderComplexAntipodeSimplex σ`. -/
theorem coe_set_orderComplexAntipodeSimplex {j : ℕ}
    (σ : (CubicalComplex.cubeOrderComplex ι).Simplex j) :
    ((orderComplexAntipodeSimplex σ).val : Set (ι → Bool)) =
      SimpleGraph.indexedCubeAntipode '' (σ.val : Set (ι → Bool)) := by
  ext x
  rw [Finset.mem_coe, mem_orderComplexAntipodeSimplex_iff, Set.mem_image]
  exact ⟨fun hx ↦ ⟨SimpleGraph.indexedCubeAntipode x, hx,
      SimpleGraph.indexedCubeAntipode_indexedCubeAntipode x⟩,
    fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa using hy⟩

/-- Applying `orderComplexAntipodeSimplex` twice recovers the original simplex. -/
@[simp]
theorem orderComplexAntipodeSimplex_orderComplexAntipodeSimplex {j : ℕ}
    (σ : (CubicalComplex.cubeOrderComplex ι).Simplex j) :
    orderComplexAntipodeSimplex (orderComplexAntipodeSimplex σ) = σ := by
  apply Subtype.ext
  ext x
  rw [mem_orderComplexAntipodeSimplex_iff, mem_orderComplexAntipodeSimplex_iff,
    SimpleGraph.indexedCubeAntipode_indexedCubeAntipode]

/-- `orderComplexAntipodeSimplex` is an involution on `j`-simplices. -/
theorem orderComplexAntipodeSimplex_involutive (ι : Type u) (j : ℕ) :
    Function.Involutive (@orderComplexAntipodeSimplex ι j) :=
  orderComplexAntipodeSimplex_orderComplexAntipodeSimplex

/-- `orderComplexAntipodeSimplex` commutes with vertex deletion `Simplex.eraseVertex`. -/
theorem orderComplexAntipodeSimplex_eraseVertex [DecidableEq (ι → Bool)] {j : ℕ}
    (σ : (CubicalComplex.cubeOrderComplex ι).Simplex (j + 1)) {v : ι → Bool} (hv : v ∈ σ.val) :
    orderComplexAntipodeSimplex (Simplex.eraseVertex σ hv) =
      Simplex.eraseVertex (orderComplexAntipodeSimplex σ)
        ((mem_orderComplexAntipodeSimplex_iff (x := SimpleGraph.indexedCubeAntipode v)).mpr
          (by rwa [SimpleGraph.indexedCubeAntipode_indexedCubeAntipode])) := by
  apply Subtype.ext
  ext x
  simp only [mem_orderComplexAntipodeSimplex_iff, Simplex.coe_eraseVertex, Finset.mem_erase]
  exact and_congr
    ⟨fun h hx ↦ h (by rw [hx, SimpleGraph.indexedCubeAntipode_indexedCubeAntipode]),
      fun h hx ↦ h (by rw [← hx, SimpleGraph.indexedCubeAntipode_indexedCubeAntipode])⟩
    Iff.rfl

/-- `ZMod 2`-linear chain involution on `orderComplex (ι → Bool)` induced by
`orderComplexAntipodeSimplex`. -/
noncomputable def orderComplexAntipodeMap (j : ℕ) :
    (CubicalComplex.cubeOrderComplex ι).ZModTwoChain j →ₗ[ZMod 2]
      (CubicalComplex.cubeOrderComplex ι).ZModTwoChain j :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) orderComplexAntipodeSimplex

/-- Definitional expansion of `PreAbstractSimplicialComplex.orderComplexAntipodeMap`. -/
lemma orderComplexAntipodeMap_def (j : ℕ) :
    (orderComplexAntipodeMap (ι := ι) j) =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) orderComplexAntipodeSimplex := rfl

/-- Action of `orderComplexAntipodeMap` on a basis simplex chain `Finsupp.single σ a`. -/
@[simp, grind =]
theorem orderComplexAntipodeMap_single {j : ℕ}
    (σ : (CubicalComplex.cubeOrderComplex ι).Simplex j) (a : ZMod 2) :
    orderComplexAntipodeMap j (Finsupp.single σ a) =
      Finsupp.single (orderComplexAntipodeSimplex σ) a := by
  rw [orderComplexAntipodeMap_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- `orderComplexAntipodeMap` is an involution: `A_# ∘ₗ A_# = id`. -/
@[simp]
theorem orderComplexAntipodeMap_comp_self (j : ℕ) :
    (orderComplexAntipodeMap (ι := ι) j).comp (orderComplexAntipodeMap j) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp

/-- Elementwise involutivity of `orderComplexAntipodeMap`. -/
theorem orderComplexAntipodeMap_orderComplexAntipodeMap (j : ℕ)
    (z : (CubicalComplex.cubeOrderComplex ι).ZModTwoChain j) :
    orderComplexAntipodeMap j (orderComplexAntipodeMap j z) = z :=
  LinearMap.congr_fun (orderComplexAntipodeMap_comp_self j) z

/-- `orderComplexAntipodeMap` commutes with the simplicial `ZMod 2` boundary operator. -/
theorem zmodTwoBoundary_comp_orderComplexAntipodeMap (j : ℕ) :
    ((CubicalComplex.cubeOrderComplex ι).zmodTwoBoundary j).comp
        (orderComplexAntipodeMap (j + 1)) =
      (orderComplexAntipodeMap j).comp
        ((CubicalComplex.cubeOrderComplex ι).zmodTwoBoundary j) := by
  classical
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    orderComplexAntipodeMap_single, zmodTwoBoundary_single, one_smul]
  rw [zmodTwoBoundaryCell_def, zmodTwoBoundaryCell_def, map_sum]
  refine Finset.sum_bij
    (fun v _ ↦ (⟨SimpleGraph.indexedCubeAntipode v.val,
      mem_orderComplexAntipodeSimplex_iff.mp v.property⟩ : {x // x ∈ σ.val}))
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun v₁ _ v₂ _ h ↦ Subtype.ext (SimpleGraph.indexedCubeAntipode_injective
      (congrArg Subtype.val h)))
    (fun w _ ↦ ⟨⟨SimpleGraph.indexedCubeAntipode w.val,
        (mem_orderComplexAntipodeSimplex_iff (x := SimpleGraph.indexedCubeAntipode w.val)).mpr
          (by rw [SimpleGraph.indexedCubeAntipode_indexedCubeAntipode]; exact w.property)⟩,
      Finset.mem_attach _ _,
      Subtype.ext (SimpleGraph.indexedCubeAntipode_indexedCubeAntipode w.val)⟩)
    (fun v _ ↦ ?_)
  dsimp only
  rw [orderComplexAntipodeMap_single]
  refine congrArg (Finsupp.single · (1 : ZMod 2)) ?_
  have hv_mem : SimpleGraph.indexedCubeAntipode v.val ∈ σ.val :=
    mem_orderComplexAntipodeSimplex_iff.mp v.property
  have h1 := orderComplexAntipodeSimplex_eraseVertex σ hv_mem
  have h2 : Simplex.eraseVertex (orderComplexAntipodeSimplex σ)
      ((mem_orderComplexAntipodeSimplex_iff
        (x := SimpleGraph.indexedCubeAntipode (SimpleGraph.indexedCubeAntipode v.val))).mpr
        (by rwa [SimpleGraph.indexedCubeAntipode_indexedCubeAntipode])) =
      Simplex.eraseVertex (orderComplexAntipodeSimplex σ) v.property := by
    apply Subtype.ext
    simp [Simplex.coe_eraseVertex]
  exact (h1.trans h2).symm

/-- `orderComplexAntipodeMap` preserves the degree-`0` simplicial augmentation map over `ZMod 2`. -/
@[simp]
theorem zmodTwoAugmentation_comp_orderComplexAntipodeMap :
    ((CubicalComplex.cubeOrderComplex ι).zmodTwoAugmentation).comp
        (orderComplexAntipodeMap 0) =
      (CubicalComplex.cubeOrderComplex ι).zmodTwoAugmentation := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp

end OrderComplexAntipode

end PreAbstractSimplicialComplex

namespace CubicalComplex

section WeightGapHelpers

private lemma bool_eq_true_of_le {a b : Bool} (ha : a = true) (hle : a ≤ b) : b = true := by
  cases a <;> cases b <;> revert ha hle <;> decide

private def relWeight {ι : Type u} (F : Finset ι) (x : ι → Bool) : ℕ :=
  (F.filter fun i ↦ x i = true).card

private theorem relWeight_le {ι : Type u} (F : Finset ι) (x : ι → Bool) :
    relWeight F x ≤ F.card :=
  Finset.card_filter_le _ _

private theorem relWeight_mono_of_le {ι : Type u} (F : Finset ι) {x y : ι → Bool}
    (hxy : x ≤ y) : relWeight F x ≤ relWeight F y := by
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, bool_eq_true_of_le hi.2 (hxy i)⟩

private theorem relWeight_eq_zero_iff {ι : Type u} {c : Subcube ι} (hc : c.IsFiniteDim)
    {x : ι → Bool} (hx : x ∈ c.verts) :
    relWeight hc.freeFinset x = 0 ↔ x = c.lowerVertex := by
  constructor
  · intro h0
    have hempty : hc.freeFinset.filter (fun i ↦ x i = true) = ∅ := Finset.card_eq_zero.mp h0
    funext i
    rw [Subcube.lowerVertex_apply]
    cases hci : c i with
    | none =>
      have hiF : i ∈ hc.freeFinset := (Subcube.mem_freeFinset_iff hc).mpr hci
      cases hxi : x i
      · rfl
      · have hmem : i ∈ hc.freeFinset.filter (fun k ↦ x k = true) :=
          Finset.mem_filter.mpr ⟨hiF, hxi⟩
        rw [hempty] at hmem
        exact (Finset.notMem_empty i hmem).elim
    | some b => exact Subcube.mem_verts_iff.mp hx i b hci
  · rintro rfl
    rw [relWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hiF
    simp [Subcube.lowerVertex_apply, (Subcube.mem_freeFinset_iff hc).mp hiF]

private theorem relWeight_eq_card_iff {ι : Type u} {c : Subcube ι} (hc : c.IsFiniteDim)
    {x : ι → Bool} (hx : x ∈ c.verts) :
    relWeight hc.freeFinset x = hc.freeFinset.card ↔ x = c.upperVertex := by
  constructor
  · intro hcard
    have hfilt : hc.freeFinset.filter (fun i ↦ x i = true) = hc.freeFinset :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
    funext i
    rw [Subcube.upperVertex_apply]
    cases hci : c i with
    | none =>
      have hmem : i ∈ hc.freeFinset.filter (fun k ↦ x k = true) :=
        hfilt.symm ▸ (Subcube.mem_freeFinset_iff hc).mpr hci
      exact (Finset.mem_filter.mp hmem).2
    | some b => exact Subcube.mem_verts_iff.mp hx i b hci
  · rintro rfl
    rw [relWeight]
    have hfilt : hc.freeFinset.filter (fun i ↦ c.upperVertex i = true) = hc.freeFinset := by
      ext i
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hiF
      simp [Subcube.upperVertex_apply, (Subcube.mem_freeFinset_iff hc).mp hiF]
    rw [hfilt]

private theorem relWeight_lt_of_lt {ι : Type u} {c : Subcube ι} (hc : c.IsFiniteDim)
    {x y : ι → Bool} (hx : x ∈ c.verts) (hy : y ∈ c.verts) (hlt : x < y) :
    relWeight hc.freeFinset x < relWeight hc.freeFinset y := by
  obtain ⟨i, hxi_ne⟩ := Function.ne_iff.mp hlt.ne
  have hci : c i = none := by
    cases h : c i with
    | none => rfl
    | some b =>
      exact (hxi_ne ((Subcube.mem_verts_iff.mp hx i b h).trans
        (Subcube.mem_verts_iff.mp hy i b h).symm)).elim
  have hle_i : x i ≤ y i := hlt.le i
  have hxi_f : x i = false := by
    cases h1 : x i
    · rfl
    · cases h2 : y i
      · rw [h1, h2] at hle_i; exact absurd hle_i (by decide)
      · exact absurd (h1.trans h2.symm) hxi_ne
  have hyi_t : y i = true := by
    cases h2 : y i
    · cases h1 : x i
      · exact absurd (h1.trans h2.symm) hxi_ne
      · rw [h1, h2] at hle_i; exact absurd hle_i (by decide)
    · rfl
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩)
  · rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, bool_eq_true_of_le hk.2 (hlt.le k)⟩
  · have hmem : i ∈ hc.freeFinset.filter (fun k ↦ y k = true) :=
      Finset.mem_filter.mpr ⟨(Subcube.mem_freeFinset_iff hc).mpr hci, hyi_t⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact Bool.false_ne_true (hxi_f.symm.trans hmem.2)

private theorem le_of_relWeight_le {ι : Type u} {c : Subcube ι} (hc : c.IsFiniteDim)
    {x y : ι → Bool} (hx : x ∈ c.verts) (hy : y ∈ c.verts) (hcomp : x ≤ y ∨ y ≤ x)
    (hw : relWeight hc.freeFinset x ≤ relWeight hc.freeFinset y) :
    x ≤ y := by
  rcases hcomp with hxy | hyx
  · exact hxy
  · by_contra hnot
    have hlt : y < x := lt_of_le_of_ne hyx fun h ↦ hnot (h ▸ le_rfl)
    have := relWeight_lt_of_lt hc hy hx hlt
    omega

private theorem relWeight_injOn_of_isChain {ι : Type u} {c : Subcube ι} (hc : c.IsFiniteDim)
    {s : Finset (ι → Bool)} (hs_chain : IsChain (· ≤ ·) (s : Set (ι → Bool)))
    (hs_sub : (s : Set (ι → Bool)) ⊆ c.verts) :
    Set.InjOn (relWeight hc.freeFinset) (s : Set (ι → Bool)) := by
  intro x hx y hy hweq
  have hcomp : x ≤ y ∨ y ≤ x := by
    by_cases heq : x = y
    · exact Or.inl (heq ▸ le_rfl)
    · exact hs_chain hx hy heq
  exact le_antisymm
    (le_of_relWeight_le hc (hs_sub hx) (hs_sub hy) hcomp hweq.le)
    (le_of_relWeight_le hc (hs_sub hy) (hs_sub hx) hcomp.symm hweq.ge)

private theorem missing_weight_sdiff_singleton {ι : Type u} {c : Subcube ι} (hc : c.IsFiniteDim)
    {j : ℕ} (hdim : c.dim = j + 1)
    {τ : (cubeOrderComplex ι).Simplex j} (hτ_sub : (τ.val : Set (ι → Bool)) ⊆ c.verts) :
    ∃ g : ℕ, g < j + 2 ∧ Finset.range (j + 2) \ τ.val.image (relWeight hc.freeFinset) = {g} := by
  have hτ_mem := τ.mem
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff] at hτ_mem
  have hW_card : (τ.val.image (relWeight hc.freeFinset)).card = j + 1 := by
    rw [Finset.card_image_of_injOn (relWeight_injOn_of_isChain hc hτ_mem.2 hτ_sub), τ.card_eq]
  have hW_sub : τ.val.image (relWeight hc.freeFinset) ⊆ Finset.range (j + 2) := by
    intro m hm
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range]
    have hle := relWeight_le hc.freeFinset x
    have hFc := hc.card_freeFinset.trans hdim
    omega
  have hsdiff : (Finset.range (j + 2) \ τ.val.image (relWeight hc.freeFinset)).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hW_sub, Finset.card_range, hW_card]
    omega
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hsdiff
  have hg_mem := Finset.mem_sdiff.mp (hg ▸ Finset.mem_singleton_self g)
  exact ⟨g, Finset.mem_range.mp hg_mem.1, hg⟩

private theorem eq_of_agree_on_free {ι : Type u} {c : Subcube ι} (hc : c.IsFiniteDim)
    {x y : ι → Bool} (hx : x ∈ c.verts) (hy : y ∈ c.verts)
    (hfree : ∀ i ∈ hc.freeFinset, x i = y i) : x = y := by
  funext i
  cases hci : c i with
  | none => exact hfree i ((Subcube.mem_freeFinset_iff hc).mpr hci)
  | some b =>
    exact (Subcube.mem_verts_iff.mp hx i b hci).trans
      (Subcube.mem_verts_iff.mp hy i b hci).symm

end WeightGapHelpers

section FreudenthalSimplicesAndMap

variable {ι : Type u} [Fintype ι]

/-- Finite set of all `j`-simplices of `orderComplex (ι → Bool)` whose vertices lie in `c.verts`. -/
noncomputable def freudenthalSimplices (c : Subcube ι) (j : ℕ) :
    Finset ((cubeOrderComplex ι).Simplex j) := by
  classical
  exact (((Finset.univ : Finset (ι → Bool)).powerset).subtype
    (fun s ↦ s ∈ cubeOrderComplex ι ∧ s.card = j + 1)).filter
    fun σ ↦ (σ.val : Set (ι → Bool)) ⊆ c.verts

/-- Coercing `freudenthalSimplices c j` to `Set` yields all `j`-simplices contained in `c.verts`. -/
theorem coe_freudenthalSimplices (c : Subcube ι) (j : ℕ) :
    (freudenthalSimplices c j : Set ((cubeOrderComplex ι).Simplex j)) =
      {σ | (σ.val : Set (ι → Bool)) ⊆ c.verts} := by
  classical
  ext σ
  dsimp only [freudenthalSimplices]
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_subtype, Finset.mem_powerset,
    Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.subset_univ _, h⟩⟩

/-- Membership characterization for `CubicalComplex.freudenthalSimplices`. -/
@[simp, grind =]
theorem mem_freudenthalSimplices_iff {c : Subcube ι} {j : ℕ}
    {σ : (cubeOrderComplex ι).Simplex j} :
    σ ∈ freudenthalSimplices c j ↔ (σ.val : Set (ι → Bool)) ⊆ c.verts := by
  classical
  dsimp only [freudenthalSimplices]
  rw [Finset.mem_filter, Finset.mem_subtype, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.subset_univ _, h⟩⟩

/-- `orderComplexAntipodeSimplex` preserves membership in `freudenthalSimplices` while reflecting
the ambient subcube `c` to `c.antipode`. -/
theorem orderComplexAntipodeSimplex_mem_freudenthalSimplices_antipode_iff {c : Subcube ι} {j : ℕ}
    {σ : (cubeOrderComplex ι).Simplex j} :
    PreAbstractSimplicialComplex.orderComplexAntipodeSimplex σ ∈
        freudenthalSimplices c.antipode j ↔
      σ ∈ freudenthalSimplices c j := by
  rw [mem_freudenthalSimplices_iff, mem_freudenthalSimplices_iff,
    PreAbstractSimplicialComplex.coe_set_orderComplexAntipodeSimplex, Subcube.verts_antipode]
  exact Set.image_subset_image_iff SimpleGraph.indexedCubeAntipode_injective

/-- The Freudenthal `ZMod 2`-simplicial chain assigned to a cubical `j`-cell `c : K.DimCell j`,
summing `[σ]` over all `σ ∈ freudenthalSimplices c.subcube j`. -/
noncomputable def freudenthalCell (K : CubicalComplex ι) {j : ℕ} (c : K.DimCell j) :
    (cubeOrderComplex ι).ZModTwoChain j :=
  ∑ σ ∈ freudenthalSimplices c.subcube j, Finsupp.single σ (1 : ZMod 2)

/-- Definitional expansion of `CubicalComplex.freudenthalCell`. -/
lemma freudenthalCell_def (K : CubicalComplex ι) {j : ℕ} (c : K.DimCell j) :
    K.freudenthalCell c =
      ∑ σ ∈ freudenthalSimplices c.subcube j, Finsupp.single σ (1 : ZMod 2) := rfl

/-- The Freudenthal subdivision chain map
`C_j^{cell}(K; ZMod 2) →ₗ[ZMod 2] C_j^{simp}(orderComplex (ι → Bool); ZMod 2)`. -/
noncomputable def freudenthalMap (K : CubicalComplex ι) (j : ℕ) :
    K.CubicalChain (ZMod 2) j →ₗ[ZMod 2] (cubeOrderComplex ι).ZModTwoChain j :=
  Finsupp.linearCombination (ZMod 2) (K.freudenthalCell (j := j))

/-- Definitional expansion of `CubicalComplex.freudenthalMap`. -/
lemma freudenthalMap_def (K : CubicalComplex ι) (j : ℕ) :
    K.freudenthalMap j = Finsupp.linearCombination (ZMod 2) (K.freudenthalCell (j := j)) := rfl

/-- Evaluation of `K.freudenthalMap j` on a basis chain `Finsupp.single c a`. -/
@[simp, grind =]
theorem freudenthalMap_single (K : CubicalComplex ι) {j : ℕ} (c : K.DimCell j) (a : ZMod 2) :
    K.freudenthalMap j (Finsupp.single c a) = a • K.freudenthalCell c := by
  rw [freudenthalMap_def, Finsupp.linearCombination_single]

/-- `freudenthalMap` intertwines the cubical and simplicial antipodal involutions over `ZMod 2`:
`F_j ∘ₗ A_# = A_# ∘ₗ F_j`. -/
theorem freudenthalMap_comp_antipodeChainMap (K : CubicalComplex ι)
    (hinv : ∀ c ∈ K, c.antipode ∈ K) (j : ℕ) :
    (K.freudenthalMap j).comp (antipodeChainMap K hinv j) =
      (PreAbstractSimplicialComplex.orderComplexAntipodeMap j).comp (K.freudenthalMap j) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    antipodeChainMap_single, freudenthalMap_single, one_smul, freudenthalCell_def, map_sum,
    PreAbstractSimplicialComplex.orderComplexAntipodeMap_single]
  symm
  refine Finset.sum_bij (fun σ _ ↦ PreAbstractSimplicialComplex.orderComplexAntipodeSimplex σ)
    (fun σ hσ ↦ by
      rw [coe_antipodeDimCell, orderComplexAntipodeSimplex_mem_freudenthalSimplices_antipode_iff]
      exact hσ)
    (fun σ₁ _ σ₂ _ h ↦
      (PreAbstractSimplicialComplex.orderComplexAntipodeSimplex_involutive ι j).injective h)
    (fun τ hτ ↦ ⟨PreAbstractSimplicialComplex.orderComplexAntipodeSimplex τ, by
      rw [coe_antipodeDimCell] at hτ
      rwa [← orderComplexAntipodeSimplex_mem_freudenthalSimplices_antipode_iff,
        PreAbstractSimplicialComplex.orderComplexAntipodeSimplex_orderComplexAntipodeSimplex],
      PreAbstractSimplicialComplex.orderComplexAntipodeSimplex_orderComplexAntipodeSimplex τ⟩)
    (fun _ _ ↦ rfl)

/-- `freudenthalMap` preserves the degree-`0` augmentation map over `ZMod 2`:
`ε_simp ∘ₗ F_0 = ε_cell`. -/
@[simp]
theorem zmodTwoAugmentation_comp_freudenthalMap (K : CubicalComplex ι) :
    ((cubeOrderComplex ι).zmodTwoAugmentation).comp (K.freudenthalMap 0) =
      K.augmentation (ZMod 2) := by
  classical
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, freudenthalMap_single,
    one_smul, freudenthalCell_def, map_sum,
    PreAbstractSimplicialComplex.zmodTwoAugmentation_single, augmentation_single]
  obtain ⟨x, hx⟩ := c.isFiniteDim.dim_eq_zero_iff.mp c.dim_coe
  let σ₀ : (cubeOrderComplex ι).Simplex 0 :=
    ⟨{x}, by
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff]
      exact ⟨Finset.singleton_nonempty x, by simp⟩,
      Finset.card_singleton x⟩
  have hsingle : freudenthalSimplices c.subcube 0 = {σ₀} := by
    ext σ
    rw [mem_freudenthalSimplices_iff, Finset.mem_singleton, hx, Subcube.verts_vertex]
    refine ⟨fun hsub ↦ ?_, fun h ↦ by subst h; simp [σ₀]⟩
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp σ.card_eq
    have hyx : y = x := Set.mem_singleton_iff.mp (hsub (by rw [hy]; simp))
    exact Subtype.ext (hy.trans (by rw [hyx]))
  rw [hsingle, Finset.sum_singleton]

end FreudenthalSimplicesAndMap

section ChainMapProof

variable {ι : Type u}

private noncomputable def extVerts [Fintype ι] (c : Subcube ι) (τ : Finset (ι → Bool)) :
    Finset (ι → Bool) := by
  classical
  exact Finset.univ.filter fun v ↦ v ∈ c.verts ∧ v ∉ τ ∧ ∀ x ∈ τ, v ≤ x ∨ x ≤ v

private theorem mem_extVerts_iff [Fintype ι] {c : Subcube ι} {τ : Finset (ι → Bool)}
    {v : ι → Bool} :
    v ∈ extVerts c τ ↔ v ∈ c.verts ∧ v ∉ τ ∧ ∀ x ∈ τ, v ≤ x ∨ x ≤ v := by
  classical
  rw [extVerts, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

private theorem relWeight_eq_missing_of_mem_extVerts [Fintype ι] {c : Subcube ι}
    (hc : c.IsFiniteDim) {j : ℕ} (hdim : c.dim = j + 1)
    {τ : (cubeOrderComplex ι).Simplex j} (hτ_sub : (τ.val : Set (ι → Bool)) ⊆ c.verts)
    {g : ℕ} (hsdiff : Finset.range (j + 2) \ τ.val.image (relWeight hc.freeFinset) = {g})
    {v : ι → Bool} (hv : v ∈ extVerts c τ.val) :
    relWeight hc.freeFinset v = g := by
  obtain ⟨hv_verts, hv_not, hv_comp⟩ := mem_extVerts_iff.mp hv
  have hτ_mem := τ.mem
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff] at hτ_mem
  have hins_chain : IsChain (· ≤ ·) ((insert v τ.val : Finset (ι → Bool)) : Set (ι → Bool)) := by
    rw [Finset.coe_insert]
    exact hτ_mem.2.insert fun x hx _ ↦ hv_comp x hx
  have hins_sub : ((insert v τ.val : Finset (ι → Bool)) : Set (ι → Bool)) ⊆ c.verts := by
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨hv_verts, hτ_sub⟩
  have hinj := relWeight_injOn_of_isChain hc hins_chain hins_sub
  have hw_not : relWeight hc.freeFinset v ∉ τ.val.image (relWeight hc.freeFinset) := by
    rw [Finset.mem_image]
    rintro ⟨x, hx, hweq⟩
    have hveq : x = v := hinj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
      (Finset.mem_coe.mpr (Finset.mem_insert_self v τ.val)) hweq
    exact hv_not (hveq ▸ hx)
  have hw_lt : relWeight hc.freeFinset v < j + 2 := by
    have hle := relWeight_le hc.freeFinset v
    have hFc := hc.card_freeFinset.trans hdim
    omega
  have hmem : relWeight hc.freeFinset v ∈ ({g} : Finset ℕ) :=
    hsdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hw_lt, hw_not⟩
  exact Finset.mem_singleton.mp hmem

private theorem card_freudenthalSimplices_filter_subset_eq [Fintype ι] {c : Subcube ι}
    {j : ℕ} (τ : (cubeOrderComplex ι).Simplex j)
    (hτ_sub : (τ.val : Set (ι → Bool)) ⊆ c.verts) :
    ((freudenthalSimplices c (j + 1)).filter (fun σ ↦ τ.val ⊆ σ.val)).card =
      (extVerts c τ.val).card := by
  classical
  symm
  refine Finset.card_bij
    (fun v hv ↦ (⟨insert v τ.val, by
      have hv' := mem_extVerts_iff.mp hv
      have hτ_mem := τ.mem
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff] at hτ_mem ⊢
      refine ⟨⟨Finset.insert_nonempty v τ.val, ?_⟩, ?_⟩
      · rw [Finset.coe_insert]
        exact hτ_mem.2.insert fun x hx _ ↦ hv'.2.2 x hx
      · rw [Finset.card_insert_of_notMem hv'.2.1, τ.card_eq]⟩ :
        (cubeOrderComplex ι).Simplex (j + 1)))
    (fun v hv ↦ by
      have hv' := mem_extVerts_iff.mp hv
      rw [Finset.mem_filter, mem_freudenthalSimplices_iff]
      have hsub : ((insert v τ.val : Finset (ι → Bool)) : Set (ι → Bool)) ⊆ c.verts := by
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hv'.1, hτ_sub⟩
      exact ⟨hsub, Finset.subset_insert v τ.val⟩)
    (fun v₁ hv₁ v₂ _ h ↦ by
      have hv₁' := mem_extVerts_iff.mp hv₁
      have heq : insert v₁ τ.val = insert v₂ τ.val :=
        congrArg (fun σ : (cubeOrderComplex ι).Simplex (j + 1) ↦ σ.val) h
      have hmem : v₁ ∈ insert v₂ τ.val := heq ▸ Finset.mem_insert_self v₁ τ.val
      exact (Finset.mem_insert.mp hmem).resolve_right hv₁'.2.1)
    (fun σ hσ ↦ by
      rw [Finset.mem_filter, mem_freudenthalSimplices_iff] at hσ
      have hsdiff : (σ.val \ τ.val).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hσ.2, σ.card_eq, τ.card_eq]
        omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hsdiff
      rcases Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v) with ⟨hv_σ, hv_not⟩
      have hσ_mem := σ.mem
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hσ_mem
      refine ⟨v, mem_extVerts_iff.mpr ⟨hσ.1 hv_σ, hv_not, fun x hx ↦
        TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hσ_mem hv_σ (hσ.2 hx)⟩,
        Subtype.ext ?_⟩
      ext y
      simp only [Finset.mem_insert]
      refine ⟨fun hy ↦ hy.elim (fun h ↦ h ▸ hv_σ) (fun h ↦ hσ.2 h), fun hy ↦ ?_⟩
      by_cases hy_τ : y ∈ τ.val
      · exact Or.inr hy_τ
      · exact Or.inl (Finset.mem_singleton.mp (hv ▸ Finset.mem_sdiff.mpr ⟨hy, hy_τ⟩)))

private theorem mem_of_ne_missing {c : Subcube ι} (hc : c.IsFiniteDim) {j : ℕ}
    {τ : (cubeOrderComplex ι).Simplex j} {g : ℕ}
    (hsdiff : Finset.range (j + 2) \ τ.val.image (relWeight hc.freeFinset) = {g})
    {m : ℕ} (hm_lt : m < j + 2) (hm_ne : m ≠ g) :
    ∃ x ∈ τ.val, relWeight hc.freeFinset x = m := by
  have hm_mem : m ∈ τ.val.image (relWeight hc.freeFinset) := by
    by_contra hm_not
    have hsub : m ∈ ({g} : Finset ℕ) :=
      hsdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hm_lt, hm_not⟩
    exact hm_ne (Finset.mem_singleton.mp hsub)
  exact Finset.mem_image.mp hm_mem

private theorem extVerts_eq_lowerVertex_of_missing_zero [Fintype ι] {c : Subcube ι}
    (hc : c.IsFiniteDim) {j : ℕ} (hdim : c.dim = j + 1)
    {τ : (cubeOrderComplex ι).Simplex j} (hτ_sub : (τ.val : Set (ι → Bool)) ⊆ c.verts)
    (hsdiff : Finset.range (j + 2) \ τ.val.image (relWeight hc.freeFinset) = {0}) :
    extVerts c τ.val = {c.lowerVertex} := by
  have hg0_not : 0 ∉ τ.val.image (relWeight hc.freeFinset) :=
    (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_singleton_self 0)).2
  ext v
  rw [mem_extVerts_iff, Finset.mem_singleton]
  refine ⟨fun hv ↦ (relWeight_eq_zero_iff hc hv.1).mp
      (relWeight_eq_missing_of_mem_extVerts hc hdim hτ_sub hsdiff (mem_extVerts_iff.mpr hv)), ?_⟩
  rintro rfl
  refine ⟨c.lowerVertex_mem_verts, fun hmem ↦ hg0_not (Finset.mem_image.mpr
    ⟨c.lowerVertex, hmem, (relWeight_eq_zero_iff hc c.lowerVertex_mem_verts).mpr rfl⟩),
    fun x hx ↦ Or.inl (Subcube.lowerVertex_le_of_mem_verts (hτ_sub hx))⟩

private theorem extVerts_eq_upperVertex_of_missing_top [Fintype ι] {c : Subcube ι}
    (hc : c.IsFiniteDim) {j : ℕ} (hdim : c.dim = j + 1)
    {τ : (cubeOrderComplex ι).Simplex j} (hτ_sub : (τ.val : Set (ι → Bool)) ⊆ c.verts)
    (hsdiff : Finset.range (j + 2) \ τ.val.image (relWeight hc.freeFinset) = {j + 1}) :
    extVerts c τ.val = {c.upperVertex} := by
  have hF_card : hc.freeFinset.card = j + 1 := hc.card_freeFinset.trans hdim
  have hg_not : j + 1 ∉ τ.val.image (relWeight hc.freeFinset) :=
    (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_singleton_self (j + 1))).2
  ext v
  rw [mem_extVerts_iff, Finset.mem_singleton]
  refine ⟨fun hv ↦ (relWeight_eq_card_iff hc hv.1).mp
      ((relWeight_eq_missing_of_mem_extVerts hc hdim hτ_sub hsdiff
        (mem_extVerts_iff.mpr hv)).trans hF_card.symm), ?_⟩
  rintro rfl
  refine ⟨c.upperVertex_mem_verts, fun hmem ↦ hg_not (Finset.mem_image.mpr
    ⟨c.upperVertex, hmem,
      ((relWeight_eq_card_iff hc c.upperVertex_mem_verts).mpr rfl).trans hF_card⟩),
    fun x hx ↦ Or.inr (Subcube.le_upperVertex_of_mem_verts (hτ_sub hx))⟩

private theorem mem_extVerts_update_helper [Fintype ι] [DecidableEq ι] {c : Subcube ι}
    (hc : c.IsFiniteDim) {j g : ℕ} {τ : (cubeOrderComplex ι).Simplex j}
    (hτ_sub : (τ.val : Set (ι → Bool)) ⊆ c.verts)
    (hg_not : g ∉ τ.val.image (relWeight hc.freeFinset))
    {x_lo x_hi : ι → Bool} (hx_lo_mem : x_lo ∈ τ.val) (hx_hi_mem : x_hi ∈ τ.val)
    (hx_lo_w : relWeight hc.freeFinset x_lo = g - 1)
    (hx_hi_w : relWeight hc.freeFinset x_hi = g + 1)
    (hle_lohi : x_lo ≤ x_hi) (hg0 : 0 < g)
    {k : ι} (hkF : k ∈ hc.freeFinset) (hk_hi : x_hi k = true) (hk_not_lo : x_lo k ≠ true) :
    Function.update x_lo k true ∈ extVerts c τ.val := by
  have hτ_mem := τ.mem
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hτ_mem
  let v := Function.update x_lo k true
  have hv_verts : v ∈ c.verts := fun i b hci ↦ by
    have hne : i ≠ k := fun heq ↦ by
      rw [heq, (Subcube.mem_freeFinset_iff hc).mp hkF] at hci; cases hci
    dsimp only [v]
    rw [Function.update_of_ne hne]
    exact Subcube.mem_verts_iff.mp (hτ_sub hx_lo_mem) i b hci
  have hv_filt :
      hc.freeFinset.filter (fun i ↦ v i = true) =
        insert k (hc.freeFinset.filter (fun i ↦ x_lo i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, v]
    by_cases hik : i = k
    · subst hik; simp [hkF]
    · simp [hik]
  have hk_not_mem : k ∉ hc.freeFinset.filter (fun i ↦ x_lo i = true) := fun hm ↦
    hk_not_lo (Finset.mem_filter.mp hm).2
  have hv_w : relWeight hc.freeFinset v = g := by
    rw [relWeight, hv_filt, Finset.card_insert_of_notMem hk_not_mem]
    change relWeight hc.freeFinset x_lo + 1 = g
    omega
  have hv_not : v ∉ τ.val := fun hmem ↦ hg_not (Finset.mem_image.mpr ⟨v, hmem, hv_w⟩)
  refine mem_extVerts_iff.mpr ⟨hv_verts, hv_not, fun x hx ↦ ?_⟩
  have hx_neq : relWeight hc.freeFinset x ≠ g := fun hwg ↦
    hg_not (Finset.mem_image.mpr ⟨x, hx, hwg⟩)
  rcases Nat.lt_or_gt_of_ne hx_neq with hlt | hgt
  · have hcomp : x ≤ x_lo ∨ x_lo ≤ x := by
      by_cases heq : x = x_lo
      · exact Or.inl (heq ▸ le_rfl)
      · exact TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hτ_mem hx hx_lo_mem
    refine Or.inr ((le_of_relWeight_le hc (hτ_sub hx) (hτ_sub hx_lo_mem) hcomp
      (by omega)).trans fun i ↦ ?_)
    by_cases hik : i = k
    · subst hik; simp
    · simp [Function.update_of_ne hik]
  · have hcomp : x_hi ≤ x ∨ x ≤ x_hi := by
      by_cases heq : x = x_hi
      · exact Or.inl (heq ▸ le_rfl)
      · exact TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hτ_mem hx_hi_mem hx
    refine Or.inl (le_trans (fun i ↦ ?_)
      (le_of_relWeight_le hc (hτ_sub hx_hi_mem) (hτ_sub hx) hcomp (by omega)))
    by_cases hik : i = k
    · subst hik; simp [hk_hi]
    · simp [Function.update_of_ne hik, hle_lohi i]

private theorem card_extVerts_eq_two_of_missing_pos_lt [Fintype ι] {c : Subcube ι}
    (hc : c.IsFiniteDim) {j : ℕ} (hdim : c.dim = j + 1)
    {τ : (cubeOrderComplex ι).Simplex j} (hτ_sub : (τ.val : Set (ι → Bool)) ⊆ c.verts)
    {g : ℕ} (hg0 : 0 < g) (hgj : g < j + 1)
    (hsdiff : Finset.range (j + 2) \ τ.val.image (relWeight hc.freeFinset) = {g}) :
    (extVerts c τ.val).card = 2 := by
  classical
  have hg_not : g ∉ τ.val.image (relWeight hc.freeFinset) :=
    (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_singleton_self g)).2
  have hτ_mem := τ.mem
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hτ_mem
  obtain ⟨x_lo, hx_lo_mem, hx_lo_w⟩ :=
    mem_of_ne_missing hc hsdiff (m := g - 1) (by omega) (by omega)
  obtain ⟨x_hi, hx_hi_mem, hx_hi_w⟩ :=
    mem_of_ne_missing hc hsdiff (m := g + 1) (by omega) (by omega)
  have hcomp_lohi : x_lo ≤ x_hi ∨ x_hi ≤ x_lo := by
    by_cases heq : x_lo = x_hi
    · exact Or.inl (heq ▸ le_rfl)
    · exact TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex
        hτ_mem hx_lo_mem hx_hi_mem
  have hle_lohi := le_of_relWeight_le hc (hτ_sub hx_lo_mem) (hτ_sub hx_hi_mem) hcomp_lohi (by omega)
  let S_lo := hc.freeFinset.filter fun i ↦ x_lo i = true
  let S_hi := hc.freeFinset.filter fun i ↦ x_hi i = true
  have hS_sub : S_lo ⊆ S_hi := fun i hi ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
      bool_eq_true_of_le (Finset.mem_filter.mp hi).2 (hle_lohi i)⟩
  have hS_sdiff : (S_hi \ S_lo).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub]
    change relWeight hc.freeFinset x_hi - relWeight hc.freeFinset x_lo = 2
    omega
  obtain ⟨i₁, i₂, hi_ne, hi_pair⟩ := Finset.card_eq_two.mp hS_sdiff
  rcases Finset.mem_sdiff.mp (hi_pair ▸ Finset.mem_insert_self i₁ {i₂}) with ⟨hi₁_hi, hi₁_not⟩
  rcases Finset.mem_sdiff.mp (hi_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂))
    with ⟨hi₂_hi, hi₂_not⟩
  have hi₁_true := (Finset.mem_filter.mp hi₁_hi).2
  have hi₂_true := (Finset.mem_filter.mp hi₂_hi).2
  have hi₁_F := (Finset.mem_filter.mp hi₁_hi).1
  have hi₂_F := (Finset.mem_filter.mp hi₂_hi).1
  let v₁ : ι → Bool := Function.update x_lo i₁ true
  let v₂ : ι → Bool := Function.update x_lo i₂ true
  have hv₁_ne : v₁ ≠ v₂ := fun heq ↦ by
    have h1 := congrFun heq i₁
    simp only [v₁, v₂, Function.update_self, Function.update_of_ne hi_ne] at h1
    exact hi₁_not (Finset.mem_filter.mpr ⟨hi₁_F, h1.symm⟩)
  have hpair_eq : extVerts c τ.val = {v₁, v₂} := by
    ext v
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hv
      have hwv := relWeight_eq_missing_of_mem_extVerts hc hdim hτ_sub hsdiff hv
      have hv_mem := mem_extVerts_iff.mp hv
      have hv_lo := le_of_relWeight_le hc (hτ_sub hx_lo_mem) hv_mem.1
        (hv_mem.2.2 x_lo hx_lo_mem).symm (by omega)
      have hv_hi := le_of_relWeight_le hc hv_mem.1 (hτ_sub hx_hi_mem)
        (hv_mem.2.2 x_hi hx_hi_mem) (by omega)
      let S_v := hc.freeFinset.filter fun i ↦ v i = true
      have hlo_sub : S_lo ⊆ S_v := fun i hi ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
          bool_eq_true_of_le (Finset.mem_filter.mp hi).2 (hv_lo i)⟩
      have hv_sub : S_v ⊆ S_hi := fun i hi ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
          bool_eq_true_of_le (Finset.mem_filter.mp hi).2 (hv_hi i)⟩
      have hsdiff_v : (S_v \ S_lo).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hlo_sub]
        change relWeight hc.freeFinset v - relWeight hc.freeFinset x_lo = 1
        omega
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hsdiff_v
      have hk_pair : k ∈ ({i₁, i₂} : Finset ι) :=
        hi_pair ▸ Finset.sdiff_subset_sdiff hv_sub Finset.Subset.rfl
          (hk ▸ Finset.mem_singleton_self k)
      have hSv_eq : S_v = insert k S_lo := by
        ext i
        refine ⟨fun hi ↦ by
          by_cases hilo : i ∈ S_lo
          · exact Finset.mem_insert_of_mem hilo
          · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp
              (hk ▸ Finset.mem_sdiff.mpr ⟨hi, hilo⟩))),
          fun hi ↦ (Finset.mem_insert.mp hi).elim
            (fun h ↦ h ▸ Finset.sdiff_subset (hk ▸ Finset.mem_singleton_self k))
            (fun h ↦ hlo_sub h)⟩
      have hv_upd (m : ι) (hmF : m ∈ hc.freeFinset) (hm_eq : S_v = insert m S_lo) :
          v = Function.update x_lo m true := by
        refine eq_of_agree_on_free hc hv_mem.1 (fun a b hca ↦ ?_) fun i hiF ↦ ?_
        · have ham : a ≠ m := fun heq ↦ by
            rw [heq, (Subcube.mem_freeFinset_iff hc).mp hmF] at hca; cases hca
          rw [Function.update_of_ne ham]
          exact Subcube.mem_verts_iff.mp (hτ_sub hx_lo_mem) a b hca
        · by_cases him : i = m
          · subst him
            rw [Function.update_self]
            have hiSv : i ∈ S_v := hm_eq ▸ Finset.mem_insert_self i S_lo
            exact (Finset.mem_filter.mp hiSv).2
          · rw [Function.update_of_ne him]
            have hiff : v i = true ↔ x_lo i = true := by
              have h1 : i ∈ S_v ↔ i ∈ insert m S_lo := by rw [hm_eq]
              simp only [S_v, S_lo, Finset.mem_filter, Finset.mem_insert, hiF, true_and, him,
                false_or] at h1
              exact h1
            cases hvi : v i <;> cases hxoi : x_lo i <;> simp_all
      rcases Finset.mem_insert.mp hk_pair with rfl | hk2
      · exact Or.inl (hv_upd k hi₁_F hSv_eq)
      · exact Or.inr (hv_upd i₂ hi₂_F (Finset.mem_singleton.mp hk2 ▸ hSv_eq))
    · rintro (rfl | rfl)
      · exact mem_extVerts_update_helper hc hτ_sub hg_not hx_lo_mem hx_hi_mem hx_lo_w hx_hi_w
          hle_lohi hg0 hi₁_F hi₁_true (fun ht ↦ hi₁_not (Finset.mem_filter.mpr ⟨hi₁_F, ht⟩))
      · exact mem_extVerts_update_helper hc hτ_sub hg_not hx_lo_mem hx_hi_mem hx_lo_w hx_hi_w
          hle_lohi hg0 hi₂_F hi₂_true (fun ht ↦ hi₂_not (Finset.mem_filter.mpr ⟨hi₂_F, ht⟩))
  rw [hpair_eq, Finset.card_pair hv₁_ne]

private noncomputable def containingFacets {K : CubicalComplex ι} {j : ℕ}
    (c : K.DimCell (j + 1)) (τ : Finset (ι → Bool)) :
    Finset ({i : ι // i ∈ c.isFiniteDim.freeFinset} × Bool) := by
  classical
  exact (c.isFiniteDim.freeFinset.attach ×ˢ (Finset.univ : Finset Bool)).filter
    fun p ↦ (τ : Set (ι → Bool)) ⊆ (c.subcube.facet p.1.val p.2).verts

private theorem mem_containingFacets_iff {K : CubicalComplex ι} {j : ℕ}
    {c : K.DimCell (j + 1)} {τ : Finset (ι → Bool)}
    (hτ_sub : (τ : Set (ι → Bool)) ⊆ c.subcube.verts)
    {p : {i : ι // i ∈ c.isFiniteDim.freeFinset} × Bool} :
    p ∈ containingFacets c τ ↔ ∀ x ∈ τ, x p.1.val = p.2 := by
  classical
  rw [containingFacets, Finset.mem_filter]
  refine ⟨fun h x hx ↦ Subcube.mem_verts_iff.mp (h.2 hx) p.1.val p.2
      (Subcube.facet_apply_self _ _ _), fun h ↦
    ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, fun x hx k b hfb ↦ ?_⟩⟩
  by_cases hk : k = p.1.val
  · subst hk
    rw [Subcube.facet_apply_self, Option.some.injEq] at hfb
    exact hfb ▸ h x hx
  · rw [Subcube.facet_apply_of_ne hk] at hfb
    exact Subcube.mem_verts_iff.mp (hτ_sub hx) k b hfb

private theorem containingFacets_card_of_missing_zero {K : CubicalComplex ι} {j : ℕ}
    (c : K.DimCell (j + 1)) {τ : (cubeOrderComplex ι).Simplex j}
    (hτ_sub : (τ.val : Set (ι → Bool)) ⊆ c.subcube.verts)
    (hsdiff : Finset.range (j + 2) \ τ.val.image (relWeight c.isFiniteDim.freeFinset) = {0}) :
    (containingFacets c τ.val).card = 1 := by
  have hg0_not : 0 ∉ τ.val.image (relWeight c.isFiniteDim.freeFinset) :=
    (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_singleton_self 0)).2
  have hτ_mem := τ.mem
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hτ_mem
  obtain ⟨x₁, hx₁_mem, hx₁_w⟩ :=
    mem_of_ne_missing c.isFiniteDim hsdiff (m := 1) (by omega) (by decide)
  obtain ⟨x_max, hx_max_mem, hx_max_w⟩ := mem_of_ne_missing c.isFiniteDim hsdiff
    (m := j + 1) (by omega) (by omega)
  have hx_max_eq : x_max = c.subcube.upperVertex :=
    (relWeight_eq_card_iff c.isFiniteDim (hτ_sub hx_max_mem)).mp
      (hx_max_w.trans (c.isFiniteDim.card_freeFinset.trans c.dim_coe).symm)
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hx₁_w
  have hi₀_mem := Finset.mem_filter.mp (hi₀ ▸ Finset.mem_singleton_self i₀)
  have hsingle : containingFacets c τ.val = {(⟨i₀, hi₀_mem.1⟩, true)} := by
    ext p
    rw [mem_containingFacets_iff hτ_sub, Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun h x hx ↦ ?_⟩
    · have hb : p.2 = true := by
        have hmp := hp x_max hx_max_mem
        rwa [hx_max_eq, Subcube.upperVertex_apply,
          (Subcube.mem_freeFinset_iff c.isFiniteDim).mp p.1.property, eq_comm] at hmp
      have him : p.1.val ∈ ({i₀} : Finset ι) :=
        hi₀ ▸ Finset.mem_filter.mpr ⟨p.1.property, (hp x₁ hx₁_mem).trans hb⟩
      exact Prod.ext (Subtype.ext (Finset.mem_singleton.mp him)) hb
    · rw [h]
      have hx_pos : 0 < relWeight c.isFiniteDim.freeFinset x :=
        Nat.pos_of_ne_zero fun h0 ↦ hg0_not (Finset.mem_image.mpr ⟨x, hx, h0⟩)
      have hcomp : x₁ ≤ x ∨ x ≤ x₁ := by
        by_cases heq : x₁ = x
        · exact Or.inl (heq ▸ le_rfl)
        · exact TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hτ_mem hx₁_mem hx
      exact bool_eq_true_of_le hi₀_mem.2
        ((le_of_relWeight_le c.isFiniteDim (hτ_sub hx₁_mem) (hτ_sub hx) hcomp (by omega)) i₀)
  rw [hsingle, Finset.card_singleton]

private theorem containingFacets_card_of_missing_top {K : CubicalComplex ι} {j : ℕ}
    (c : K.DimCell (j + 1)) {τ : (cubeOrderComplex ι).Simplex j}
    (hτ_sub : (τ.val : Set (ι → Bool)) ⊆ c.subcube.verts)
    (hsdiff : Finset.range (j + 2) \ τ.val.image (relWeight c.isFiniteDim.freeFinset) = {j + 1}) :
    (containingFacets c τ.val).card = 1 := by
  have hgt_not : j + 1 ∉ τ.val.image (relWeight c.isFiniteDim.freeFinset) :=
    (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_singleton_self (j + 1))).2
  have hF_card : c.isFiniteDim.freeFinset.card = j + 1 :=
    c.isFiniteDim.card_freeFinset.trans c.dim_coe
  have hτ_mem := τ.mem
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hτ_mem
  obtain ⟨x_min, hx_min_mem, hx_min_w⟩ := mem_of_ne_missing c.isFiniteDim hsdiff
    (m := 0) (by omega) (by omega)
  obtain ⟨x_j, hx_j_mem, hx_j_w⟩ := mem_of_ne_missing c.isFiniteDim hsdiff
    (m := j) (by omega) (by omega)
  have hx_min_eq : x_min = c.subcube.lowerVertex :=
    (relWeight_eq_zero_iff c.isFiniteDim (hτ_sub hx_min_mem)).mp hx_min_w
  have hfalse_card : (c.isFiniteDim.freeFinset.filter fun i ↦ x_j i = false).card = 1 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := c.isFiniteDim.freeFinset)
      (p := fun i ↦ x_j i = true)
    have hnot : (c.isFiniteDim.freeFinset.filter fun i ↦ ¬ x_j i = true) =
        c.isFiniteDim.freeFinset.filter fun i ↦ x_j i = false := by
      ext i; simp
    rw [hnot] at hsum
    change relWeight c.isFiniteDim.freeFinset x_j + _ = c.isFiniteDim.freeFinset.card at hsum
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hfalse_card
  have hi₀_mem := Finset.mem_filter.mp (hi₀ ▸ Finset.mem_singleton_self i₀)
  have hsingle : containingFacets c τ.val = {(⟨i₀, hi₀_mem.1⟩, false)} := by
    ext p
    rw [mem_containingFacets_iff hτ_sub, Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun h x hx ↦ ?_⟩
    · have hb : p.2 = false := by
        have hmp := hp x_min hx_min_mem
        rwa [hx_min_eq, Subcube.lowerVertex_apply,
          (Subcube.mem_freeFinset_iff c.isFiniteDim).mp p.1.property, eq_comm] at hmp
      have him : p.1.val ∈ ({i₀} : Finset ι) :=
        hi₀ ▸ Finset.mem_filter.mpr ⟨p.1.property, (hp x_j hx_j_mem).trans hb⟩
      exact Prod.ext (Subtype.ext (Finset.mem_singleton.mp him)) hb
    · rw [h]
      have hx_le : relWeight c.isFiniteDim.freeFinset x ≤ j := by
        have hle := relWeight_le c.isFiniteDim.freeFinset x
        have hne : relWeight c.isFiniteDim.freeFinset x ≠ j + 1 := fun heq ↦
          hgt_not (Finset.mem_image.mpr ⟨x, hx, heq⟩)
        omega
      have hcomp : x ≤ x_j ∨ x_j ≤ x := by
        by_cases heq : x = x_j
        · exact Or.inl (heq ▸ le_rfl)
        · exact TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex hτ_mem hx hx_j_mem
      have hle_i := (le_of_relWeight_le c.isFiniteDim (hτ_sub hx) (hτ_sub hx_j_mem) hcomp
        (by omega)) i₀
      have hxji0 : x_j i₀ = false := hi₀_mem.2
      cases hxi : x i₀
      · rfl
      · rw [hxi, hxji0] at hle_i
        exact False.elim ((by decide : ¬ ((true : Bool) ≤ false)) hle_i)
  rw [hsingle, Finset.card_singleton]

private theorem containingFacets_eq_empty_of_missing_pos_lt {K : CubicalComplex ι}
    {j : ℕ} (c : K.DimCell (j + 1)) {τ : (cubeOrderComplex ι).Simplex j}
    (hτ_sub : (τ.val : Set (ι → Bool)) ⊆ c.subcube.verts)
    {g : ℕ} (hg0 : 0 < g) (hgj : g < j + 1)
    (hsdiff : Finset.range (j + 2) \ τ.val.image (relWeight c.isFiniteDim.freeFinset) = {g}) :
    containingFacets c τ.val = ∅ := by
  obtain ⟨x_min, hx_min_mem, hx_min_w⟩ := mem_of_ne_missing c.isFiniteDim hsdiff
    (m := 0) (by omega) (by omega)
  obtain ⟨x_max, hx_max_mem, hx_max_w⟩ := mem_of_ne_missing c.isFiniteDim hsdiff
    (m := j + 1) (by omega) (by omega)
  have hx_min_eq : x_min = c.subcube.lowerVertex :=
    (relWeight_eq_zero_iff c.isFiniteDim (hτ_sub hx_min_mem)).mp hx_min_w
  have hx_max_eq : x_max = c.subcube.upperVertex :=
    (relWeight_eq_card_iff c.isFiniteDim (hτ_sub hx_max_mem)).mp
      (hx_max_w.trans (c.isFiniteDim.card_freeFinset.trans c.dim_coe).symm)
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_containingFacets_iff hτ_sub] at hp
  have h0 := hp x_min hx_min_mem
  have h1 := hp x_max hx_max_mem
  rw [hx_min_eq, Subcube.lowerVertex_apply,
      (Subcube.mem_freeFinset_iff c.isFiniteDim).mp p.1.property]
    at h0
  rw [hx_max_eq, Subcube.upperVertex_apply,
      (Subcube.mem_freeFinset_iff c.isFiniteDim).mp p.1.property]
    at h1
  exact Bool.false_ne_true (h0.trans h1.symm)

private theorem cubicalBoundary_zmodTwo_single [LinearOrder ι] (K : CubicalComplex ι) {j : ℕ}
    (c : K.DimCell (j + 1)) :
    K.cubicalBoundary (ZMod 2) j (Finsupp.single c 1) =
      ∑ p ∈ c.isFiniteDim.freeFinset.attach ×ˢ (Finset.univ : Finset Bool),
        Finsupp.single (facetDimCell c p.1.property p.2) (1 : ZMod 2) := by
  rw [cubicalBoundary_single, one_smul, cubicalBoundaryCell_def, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : (((-1 : ℤ) ^ coordPos c.isFiniteDim.freeFinset i.val : ℤ) : ZMod 2) = 1 := by
    have h1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    rw [Int.cast_pow, h1, one_pow]
  ext d
  simp only [Fintype.sum_bool, FunLike.coe_add, Pi.add_apply]
  rw [smul_apply, ← Int.cast_smul_eq_zsmul (ZMod 2), hneg, one_smul,
    FunLike.coe_sub, Pi.sub_apply, CharTwo.sub_eq_add]

/-- The Freudenthal subdivision map commutes with boundaries over `ZMod 2`:
`∂_j^{simp} ∘ₗ F_{j + 1} = F_j ∘ₗ ∂_j^{cell}`. -/
theorem zmodTwoBoundary_comp_freudenthalMap [Fintype ι] [LinearOrder ι]
    (K : CubicalComplex ι) (j : ℕ) :
    ((cubeOrderComplex ι).zmodTwoBoundary j).comp (K.freudenthalMap (j + 1)) =
      (K.freudenthalMap j).comp (K.cubicalBoundary (ZMod 2) j) := by
  classical
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  ext τ
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
  have hlhs :
      ((cubeOrderComplex ι).zmodTwoBoundary j
          (K.freudenthalMap (j + 1) (Finsupp.single c 1))) τ =
        (((freudenthalSimplices c.subcube (j +
            1)).filter (fun σ ↦ τ.val ⊆ σ.val)).card : ZMod 2) := by
    simp only [freudenthalMap_single, one_smul, freudenthalCell_def, map_sum,
      PreAbstractSimplicialComplex.zmodTwoBoundary_single, sum_apply]
    have hsum :
        (∑ σ ∈ freudenthalSimplices c.subcube (j + 1),
            (cubeOrderComplex ι).zmodTwoBoundaryCell σ τ) =
          ∑ σ ∈ freudenthalSimplices c.subcube (j + 1),
            if τ.val ⊆ σ.val then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hsub : τ.val ⊆ σ.val
      · rw [ite_eq_left hsub, PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_subset hsub]
      · rw [ite_eq_right hsub,
          PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_not_subset hsub]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrhs :
      (K.freudenthalMap j (K.cubicalBoundary (ZMod 2) j (Finsupp.single c 1))) τ =
        ((containingFacets c τ.val).card : ZMod 2) := by
    rw [cubicalBoundary_zmodTwo_single, map_sum, sum_apply]
    have hterm :
        (∑ p ∈ c.isFiniteDim.freeFinset.attach ×ˢ (Finset.univ : Finset Bool),
            (K.freudenthalMap j (Finsupp.single (facetDimCell c p.1.property p.2) 1)) τ) =
          ∑ p ∈ c.isFiniteDim.freeFinset.attach ×ˢ (Finset.univ : Finset Bool),
            if (τ.val : Set (ι → Bool)) ⊆ (c.subcube.facet p.1.val p.2).verts then (1 : ZMod 2)
              else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [freudenthalMap_single, one_smul, freudenthalCell_def, sum_apply,
        coe_facetDimCell]
      by_cases hmem : τ ∈ freudenthalSimplices (c.subcube.facet p.1.val p.2) j
      · rw [ite_eq_left (mem_freudenthalSimplices_iff.mp hmem), Finset.sum_eq_single τ
          (fun σ _ hne ↦ Finsupp.single_eq_of_ne (Ne.symm hne))
          (fun habs ↦ (habs hmem).elim), Finsupp.single_eq_same]
      · rw [ite_eq_right fun h ↦ hmem (mem_freudenthalSimplices_iff.mpr h)]
        exact Finset.sum_eq_zero fun σ hσ ↦ Finsupp.single_eq_of_ne fun heq ↦ hmem (heq ▸ hσ)
    rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hlhs, hrhs]
  by_cases hτ_sub : (τ.val : Set (ι → Bool)) ⊆ c.subcube.verts
  · rw [card_freudenthalSimplices_filter_subset_eq τ hτ_sub]
    obtain ⟨g, hg_lt, hsdiff⟩ := missing_weight_sdiff_singleton c.isFiniteDim c.dim_coe hτ_sub
    by_cases hg0 : g = 0
    · subst hg0
      rw [extVerts_eq_lowerVertex_of_missing_zero c.isFiniteDim c.dim_coe hτ_sub hsdiff,
        Finset.card_singleton, containingFacets_card_of_missing_zero c hτ_sub hsdiff]
    · by_cases hgt : g = j + 1
      · subst hgt
        rw [extVerts_eq_upperVertex_of_missing_top c.isFiniteDim c.dim_coe hτ_sub hsdiff,
          Finset.card_singleton, containingFacets_card_of_missing_top c hτ_sub hsdiff]
      · have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
        have hg_lt' : g < j + 1 := by omega
        rw [card_extVerts_eq_two_of_missing_pos_lt c.isFiniteDim c.dim_coe hτ_sub hg_pos hg_lt'
            hsdiff,
          containingFacets_eq_empty_of_missing_pos_lt c hτ_sub hg_pos hg_lt' hsdiff,
          Finset.card_empty, Nat.cast_zero]
        decide
  · have hl_empty : (freudenthalSimplices c.subcube (j + 1)).filter (fun σ ↦ τ.val ⊆ σ.val) =
      ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      rw [Finset.mem_filter, mem_freudenthalSimplices_iff] at hσ
      exact hτ_sub ((Finset.coe_subset.mpr hσ.2).trans hσ.1)
    have hr_empty : containingFacets c τ.val = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [containingFacets, Finset.mem_filter] at hp
      have hi_free : p.1.val ∈ c.subcube.freeSet :=
        Subcube.mem_freeSet_iff.mpr ((Subcube.mem_freeFinset_iff c.isFiniteDim).mp p.1.property)
      have hsub := Subcube.le_iff_verts_subset.mp (Subcube.facet_le_of_mem_freeSet hi_free p.2)
      exact hτ_sub (hp.2.trans hsub)
    simp [hl_empty, hr_empty]

end ChainMapProof

section MonotonePaths

variable {ι : Type u}

/-- Canonical strictly increasing list of vertices of a `j`-simplex `σ` in
`orderComplex (ι → Bool)`. -/
noncomputable def simplexChain {j : ℕ} (σ : (cubeOrderComplex ι).Simplex j) :
    List (ι → Bool) := by
  classical
  let r : {x : ι → Bool // x ∈ σ.val} → {x : ι → Bool // x ∈ σ.val} → Prop :=
    fun a b ↦ (a : ι → Bool) ≤ b
  let _ : IsTrans {x : ι → Bool // x ∈ σ.val} r := ⟨fun _ _ _ ↦ le_trans⟩
  let _ : Std.Antisymm r := ⟨fun _ _ h₁ h₂ ↦ Subtype.ext (le_antisymm h₁ h₂)⟩
  let _ : Std.Total r :=
    ⟨fun a b ↦ TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex
      σ.mem a.property b.property⟩
  exact (σ.val.attach.sort r).map Subtype.val

private theorem simplexChain_props {j : ℕ} (σ : (cubeOrderComplex ι).Simplex j) :
    (simplexChain σ).length = j + 1 ∧
      (simplexChain σ).Nodup ∧
      (∀ x, x ∈ simplexChain σ ↔ x ∈ σ.val) ∧
      (simplexChain σ).Pairwise (· < ·) := by
  classical
  let r : {x : ι → Bool // x ∈ σ.val} → {x : ι → Bool // x ∈ σ.val} → Prop :=
    fun a b ↦ (a : ι → Bool) ≤ b
  let _ : IsTrans {x : ι → Bool // x ∈ σ.val} r := ⟨fun _ _ _ ↦ le_trans⟩
  let _ : Std.Antisymm r := ⟨fun _ _ h₁ h₂ ↦ Subtype.ext (le_antisymm h₁ h₂)⟩
  let _ : Std.Total r :=
    ⟨fun a b ↦ TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex
      σ.mem a.property b.property⟩
  have hdef : simplexChain σ = (σ.val.attach.sort r).map Subtype.val := by
    dsimp [simplexChain]
  have hnodup : (simplexChain σ).Nodup := by
    rw [hdef]
    exact (Finset.sort_nodup σ.val.attach r).map Subtype.val_injective
  have hpw : (simplexChain σ).Pairwise (· ≤ ·) := by
    rw [hdef]
    exact List.pairwise_map.mpr (Finset.pairwise_sort σ.val.attach r)
  refine ⟨?_, hnodup, fun x ↦ ?_, ?_⟩
  · rw [hdef, List.length_map, Finset.length_sort, Finset.card_attach, σ.card_eq]
  · rw [hdef, List.mem_map]
    simp only [Finset.mem_sort, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
  · exact (List.pairwise_and_iff.mpr ⟨hpw, hnodup⟩).imp fun h ↦ lt_of_le_of_ne h.1 h.2

/-- The length of `simplexChain σ` is `j + 1`. -/
@[simp]
theorem length_simplexChain {j : ℕ} (σ : (cubeOrderComplex ι).Simplex j) :
    (simplexChain σ).length = j + 1 :=
  (simplexChain_props σ).1

/-- `simplexChain σ` contains no duplicate vertices. -/
theorem nodup_simplexChain {j : ℕ} (σ : (cubeOrderComplex ι).Simplex j) :
    (simplexChain σ).Nodup :=
  (simplexChain_props σ).2.1

/-- A vertex belongs to `simplexChain σ` iff it belongs to `σ.1`. -/
@[simp]
theorem mem_simplexChain_iff {j : ℕ} {σ : (cubeOrderComplex ι).Simplex j} {x : ι → Bool} :
    x ∈ simplexChain σ ↔ x ∈ σ.val :=
  (simplexChain_props σ).2.2.1 x

/-- `simplexChain σ` is pairwise strictly increasing in `ι → Bool`. -/
theorem pairwise_lt_simplexChain {j : ℕ} (σ : (cubeOrderComplex ι).Simplex j) :
    (simplexChain σ).Pairwise (· < ·) :=
  (simplexChain_props σ).2.2.2

/-- Consecutive vertices of `simplexChain σ` satisfy `L[r] < L[r + 1]`. -/
theorem isChain_lt_simplexChain {j : ℕ} (σ : (cubeOrderComplex ι).Simplex j) :
    (simplexChain σ).IsChain (· < ·) :=
  (pairwise_lt_simplexChain σ).isChain

private theorem strictMono_seq_lower {j : ℕ} (f : Fin (j + 1) → ℕ)
    (hmono : ∀ r : ℕ, (hr : r + 1 < j + 1) → f ⟨r, by omega⟩ < f ⟨r + 1, hr⟩) :
    ∀ r : ℕ, (hr : r < j + 1) → r ≤ f ⟨r, hr⟩
  | 0, _ => Nat.zero_le _
  | r + 1, hr => by
    have ih := strictMono_seq_lower f hmono r (by omega)
    have hstep := hmono r hr
    omega

private theorem strictMono_seq_upper {j : ℕ} (f : Fin (j + 1) → ℕ)
    (hmono : ∀ r : ℕ, (hr : r + 1 < j + 1) → f ⟨r, by omega⟩ < f ⟨r + 1, hr⟩) :
    ∀ d r : ℕ, (hr : r + d < j + 1) → f ⟨r, by omega⟩ + d ≤ f ⟨r + d, hr⟩
  | 0, r, hr => by simp
  | d + 1, r, hr => by
    have ih := strictMono_seq_upper f hmono d r (by omega)
    have hstep : f ⟨r + d, by omega⟩ < f ⟨r + (d + 1), hr⟩ := by
      simpa only [Nat.add_assoc] using hmono (r + d) hr
    omega

private theorem strictMono_seq_range_eq {j : ℕ} (f : Fin (j + 1) → ℕ)
    (hmono : ∀ r : ℕ, (hr : r + 1 < j + 1) → f ⟨r, by omega⟩ < f ⟨r + 1, hr⟩)
    (hbound : f ⟨j, Nat.lt_succ_self j⟩ ≤ j) (k : Fin (j + 1)) : f k = k.val := by
  have hle : k.val ≤ j := Nat.lt_succ_iff.mp k.isLt
  have hl : k.val ≤ f k := by
    simpa using strictMono_seq_lower f hmono k.val k.isLt
  have hu : f k + (j - k.val) ≤ f ⟨j, Nat.lt_succ_self j⟩ := by
    have h1 := strictMono_seq_upper f hmono (j - k.val) k.val (by omega)
    have hsub : k.val + (j - k.val) = j := Nat.add_sub_of_le hle
    simpa [hsub] using h1
  omega

/-- Every maximal Freudenthal `j`-simplex inside a `j`-dimensional subcube `c` sorts via
`simplexChain` into a monotone `j`-step path in `SimpleGraph.indexedHypercubeGraph ι`. -/
theorem adj_simplexChain_of_mem_freudenthalSimplices [Fintype ι] {c : Subcube ι} {j : ℕ}
    (hc : c.dim = j) {σ : (cubeOrderComplex ι).Simplex j}
    (hσ : σ ∈ freudenthalSimplices c j) :
    ∀ r : ℕ, (hr : r + 1 < (simplexChain σ).length) →
      (SimpleGraph.indexedHypercubeGraph ι).Adj
        ((simplexChain σ)[r]'(by omega)) ((simplexChain σ)[r + 1]'hr) := by
  classical
  have hlen : (simplexChain σ).length = j + 1 := length_simplexChain σ
  have hsub := mem_freudenthalSimplices_iff.mp hσ
  let hcfin := Subcube.isFiniteDim_of_finite c
  have hF_card : hcfin.freeFinset.card = j := hcfin.card_freeFinset.trans hc
  let f : Fin (j + 1) → ℕ := fun k ↦ relWeight hcfin.freeFinset ((simplexChain σ)[k.val]'(by omega))
  have hchain := List.isChain_iff_getElem.mp (isChain_lt_simplexChain σ)
  have hL_verts : ∀ k : Fin (j + 1), (simplexChain σ)[k.val]'(by omega) ∈ c.verts := fun k ↦
    hsub (mem_simplexChain_iff.mp (List.getElem_mem (by omega)))
  have hfeq := strictMono_seq_range_eq f
    (fun r hr ↦ relWeight_lt_of_lt hcfin (hL_verts ⟨r, by omega⟩) (hL_verts ⟨r + 1, hr⟩)
      (hchain r (by omega)))
    ((relWeight_le hcfin.freeFinset _).trans_eq hF_card)
  intro r hr
  have hr' : r + 1 < j + 1 := by omega
  let x := (simplexChain σ)[r]'(by omega)
  let y := (simplexChain σ)[r + 1]'hr
  have hlt_xy : x < y := hchain r hr
  let S_x := hcfin.freeFinset.filter fun i ↦ x i = true
  let S_y := hcfin.freeFinset.filter fun i ↦ y i = true
  have hS_sub : S_x ⊆ S_y := fun i hi ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
      bool_eq_true_of_le (Finset.mem_filter.mp hi).2 (hlt_xy.le i)⟩
  have hwx : S_x.card = r := hfeq ⟨r, by omega⟩
  have hwy : S_y.card = r + 1 := hfeq ⟨r + 1, hr'⟩
  have hsdiff : (S_y \ S_x).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub, hwx, hwy]; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hsdiff
  rcases Finset.mem_sdiff.mp (hi₀ ▸ Finset.mem_singleton_self i₀) with ⟨hi₀_y, hi₀_not_x⟩
  have hi₀_F := (Finset.mem_filter.mp hi₀_y).1
  have hyi₀ := (Finset.mem_filter.mp hi₀_y).2
  have hxi₀ : x i₀ = false := by
    cases h : x i₀
    · rfl
    · exact (hi₀_not_x (Finset.mem_filter.mpr ⟨hi₀_F, h⟩)).elim
  rw [SimpleGraph.indexedHypercubeGraph_adj]
  refine ⟨i₀, fun heq ↦ Bool.false_ne_true (hxi₀.symm.trans (heq.trans hyi₀)), fun k hki ↦ ?_⟩
  cases hck : c k with
  | none =>
    have hkF := (Subcube.mem_freeFinset_iff hcfin).mpr hck
    by_cases hkx : x k = true
    · exact hkx.trans (Finset.mem_filter.mp (hS_sub (Finset.mem_filter.mpr ⟨hkF, hkx⟩))).2.symm
    · have hxk_f : x k = false := by cases h : x k <;> simp_all
      have hyk_not : k ∉ S_y := fun hmem ↦ hki (Finset.mem_singleton.mp
        (hi₀ ▸ Finset.mem_sdiff.mpr ⟨hmem, fun hx ↦ hkx (Finset.mem_filter.mp hx).2⟩))
      have hyk_f : y k = false := by
        cases h : y k
        · rfl
        · exact (hyk_not (Finset.mem_filter.mpr ⟨hkF, h⟩)).elim
      exact hxk_f.trans hyk_f.symm
  | some b =>
    exact (Subcube.mem_verts_iff.mp (hL_verts ⟨r, by omega⟩) k b hck).trans
      (Subcube.mem_verts_iff.mp (hL_verts ⟨r + 1, hr'⟩) k b hck).symm

/-- Existence form of `adj_simplexChain_of_mem_freudenthalSimplices`: every maximal Freudenthal
`j`-simplex inside a `j`-dimensional subcube `c` admits a duplicate-free monotone vertex list of
length `j + 1` forming a path in `SimpleGraph.indexedHypercubeGraph ι`. -/
theorem exists_adj_chain_of_mem_freudenthalSimplices [Fintype ι] {c : Subcube ι} {j : ℕ}
    (hc : c.dim = j) {σ : (cubeOrderComplex ι).Simplex j}
    (hσ : σ ∈ freudenthalSimplices c j) :
    ∃ L : List (ι → Bool),
      L.length = j + 1 ∧ L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ σ.val) ∧ L.IsChain (· < ·) ∧
        ∀ r : ℕ, (hr : r + 1 < L.length) →
          (SimpleGraph.indexedHypercubeGraph ι).Adj (L[r]'(by omega)) (L[r + 1]'hr) :=
  ⟨simplexChain σ, length_simplexChain σ, nodup_simplexChain σ, fun _ ↦ mem_simplexChain_iff,
    isChain_lt_simplexChain σ, adj_simplexChain_of_mem_freudenthalSimplices hc hσ⟩

/-- Specialization of `exists_adj_chain_of_mem_freudenthalSimplices` to `Fin n` and
`SimpleGraph.hypercubeGraph n`. -/
theorem exists_adj_chain_hypercubeGraph_of_mem_freudenthalSimplices {n j : ℕ}
    {c : Subcube (Fin n)} (hc : c.dim = j) {σ : (cubeOrderComplex (Fin n)).Simplex j}
    (hσ : σ ∈ freudenthalSimplices c j) :
    ∃ L : List (Fin n → Bool),
      L.length = j + 1 ∧ L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ σ.val) ∧ L.IsChain (· < ·) ∧
        ∀ r : ℕ, (hr : r + 1 < L.length) →
          (SimpleGraph.hypercubeGraph n).Adj (L[r]'(by omega)) (L[r + 1]'hr) :=
  exists_adj_chain_of_mem_freudenthalSimplices hc hσ

end MonotonePaths

section Witnesses

private def finTwoChainTwo : (cubeOrderComplex (Fin 2)).Simplex 2 :=
  ⟨{![false, false], ![true, false], ![true, true]}, by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
    exact ⟨Finset.insert_nonempty _ _, by decide⟩,
    by decide⟩

/-- Positive witness on `Fin 2`: the Freudenthal `2`-chain of the top `2`-cell in
`cube (⊤ : Subcube (Fin 2)) _` is nonzero. -/
theorem freudenthalCell_cube_top_fin_two_ne_zero :
    let hc := Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin 2))
    let K := cube (⊤ : Subcube (Fin 2)) hc
    let cTop : K.DimCell 2 :=
      ⟨⊤, self_mem_cube ⊤ hc, by rw [Subcube.dim_top, Fintype.card_fin]⟩
    K.freudenthalCell cTop ≠ 0 := by
  intro hc K cTop hzero
  have hmem : finTwoChainTwo ∈ freudenthalSimplices cTop.subcube 2 := by
    rw [mem_freudenthalSimplices_iff]
    intro y _
    simp [cTop]
  have heval := congrArg (fun f : (cubeOrderComplex (Fin 2)).ZModTwoChain 2 ↦
    f finTwoChainTwo) hzero
  rw [freudenthalCell_def, sum_apply, Finset.sum_eq_single finTwoChainTwo
    (fun τ _ hne ↦ Finsupp.single_eq_of_ne (Ne.symm hne))
    (fun habs ↦ (habs hmem).elim), Finsupp.single_eq_same, FunLike.coe_zero, Pi.zero_apply]
    at heval
  exact (by decide : (1 : ZMod 2) ≠ 0) heval

/-- Positive witness on `Fin 2`: `freudenthalSimplices (⊤ : Subcube (Fin 2)) 2` contains a maximal
simplex whose sorted `simplexChain` forms a `2`-step path in `SimpleGraph.hypercubeGraph 2`. -/
theorem exists_mem_freudenthalSimplices_top_fin_two :
    ∃ σ ∈ freudenthalSimplices (⊤ : Subcube (Fin 2)) 2,
      (simplexChain σ).length = 3 ∧
        ∀ r : ℕ, (hr : r + 1 < (simplexChain σ).length) →
          (SimpleGraph.hypercubeGraph 2).Adj
            ((simplexChain σ)[r]'(by omega)) ((simplexChain σ)[r + 1]'hr) := by
  have hmem : finTwoChainTwo ∈ freudenthalSimplices (⊤ : Subcube (Fin 2)) 2 := by
    rw [mem_freudenthalSimplices_iff]
    intro y _
    simp
  have hdim : (⊤ : Subcube (Fin 2)).dim = 2 := by rw [Subcube.dim_top, Fintype.card_fin]
  exact ⟨finTwoChainTwo, hmem, length_simplexChain finTwoChainTwo,
    adj_simplexChain_of_mem_freudenthalSimplices hdim hmem⟩

/-- Sharpness witness for `exists_adj_chain_of_mem_freudenthalSimplices`: on `Fin 2`, where
`(⊤ : Subcube (Fin 2)).dim = 2 ≠ 1`, the diagonal `1`-simplex `{![false, false], ![true, true]}`
belongs to `freudenthalSimplices (⊤ : Subcube (Fin 2)) 1`, yet its two sorted vertices are not
adjacent in `SimpleGraph.hypercubeGraph 2`. -/
theorem not_adj_chain_of_dim_ne_fin_two :
    ∃ σ ∈ freudenthalSimplices (⊤ : Subcube (Fin 2)) 1,
      ¬ (SimpleGraph.hypercubeGraph 2).Adj
        ((simplexChain σ)[0]'(by simp)) ((simplexChain σ)[1]'(by simp)) := by
  let x₀ : Fin 2 → Bool := ![false, false]
  let x₁ : Fin 2 → Bool := ![true, true]
  let σ : (cubeOrderComplex (Fin 2)).Simplex 1 :=
    ⟨{x₀, x₁}, by
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff']
      exact ⟨Finset.insert_nonempty _ _, by decide⟩,
      by decide⟩
  have hmem : σ ∈ freudenthalSimplices (⊤ : Subcube (Fin 2)) 1 := by
    rw [mem_freudenthalSimplices_iff]
    intro y _
    simp
  refine ⟨σ, hmem, fun hadj ↦ ?_⟩
  have hchain := List.isChain_iff_getElem.mp (isChain_lt_simplexChain σ)
  have hlen : (simplexChain σ).length = 2 := length_simplexChain σ
  have hm0 : (simplexChain σ)[0]'(by omega) ∈ σ.val :=
    mem_simplexChain_iff.mp (List.getElem_mem (by omega))
  have hm1 : (simplexChain σ)[1]'(by omega) ∈ σ.val :=
    mem_simplexChain_iff.mp (List.getElem_mem (by omega))
  have hlt : (simplexChain σ)[0]'(by omega) < (simplexChain σ)[1]'(by omega) :=
    hchain 0 (by omega)
  rcases Finset.mem_insert.mp hm0 with h0 | h0 <;> rcases Finset.mem_insert.mp hm1 with h1 | h1
  · rw [h0, h1] at hlt
    exact lt_irrefl _ hlt
  · rw [h0, Finset.mem_singleton.mp h1] at hadj
    revert hadj
    decide
  · rw [Finset.mem_singleton.mp h0, h1] at hlt
    exact absurd (hlt.le 0) (by decide)
  · rw [Finset.mem_singleton.mp h0, Finset.mem_singleton.mp h1] at hlt
    exact lt_irrefl _ hlt

end Witnesses

end CubicalComplex
