module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.AlgebraicTopology.SimplicialComplex.Acyclic

/-!
# Reduced Simplicial Homology, Invariance, Cone Acyclicity, and Connectedness

Augmented ordered simplicial chain complexes over arbitrary rings, reduced simplicial homology and
reduced Betti numbers over division rings, functoriality under simplicial maps and invariance under
vertex-order changes, vertex relabelings, and coefficient-ring isomorphisms, order-free reduced
Betti numbers, acyclicity of simplicial cones, degree-zero connectedness for 1-skeleta and graph
independence complexes, the reduced simplicial Euler–Poincaré formula, and concrete witnesses on
`Fin 2` and `Fin 3`.

## Main declarations

- `PaperLib.AbstractSimplicialComplex.AugmentedCell`,
  `PaperLib.AbstractSimplicialComplex.AugmentedChain`,
  `PaperLib.AbstractSimplicialComplex.augmentedChainBoundary`,
  `PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplex`,
  `PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology`,
  `PaperLib.AbstractSimplicialComplex.reducedBettiNumber`,
  `PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti`.
- `PaperLib.AbstractSimplicialComplex.augmentedOrderedSimplicialChainComplexMap`,
  `PaperLib.AbstractSimplicialComplex.reducedSimplicialHomologyLinearEquivOfInv`,
  `PaperLib.AbstractSimplicialComplex.reducedBettiNumber_eq_of_linearOrder`,
  `PaperLib.AbstractSimplicialComplex.reducedBettiNumber_eq_of_equiv`,
  `PaperLib.AbstractSimplicialComplex.reducedBettiNumber_eq_of_ringEquiv`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_equiv`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_ringEquiv`.
- `PaperLib.AbstractSimplicialComplex.reducedBettiNumber_eq_zero_of_cone`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_zero_of_cone`,
  `PaperLib.AbstractSimplicialComplex.bettiNumber_zero_eq_natCard_connectedComponent`,
  `PaperLib.AbstractSimplicialComplex.reducedBettiNumber_zero_add_one`,
  `PaperLib.AbstractSimplicialComplex.natCard_connectedComponent_oneSkeleton_eq`,
  `PaperLib.SimpleGraph.natCard_connectedComponent_compl_eq`,
  `PaperLib.AbstractSimplicialComplex.reducedEulerChar_eq_sum_orderFreeReducedBetti`.
- `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_standardSuccSimplexBoundary_one_zero`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_standardSuccSimplexBoundary_one_one`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_top_fin_three_one`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_indepComplex_bot_fin_two_zero`,
  `PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_indepComplex_top_fin_two_zero`.

## References

* Alexander Engström, *Ramsey Theory for Edge Ideals*, arXiv:2611.23485 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory

universe u v w

namespace PaperLib.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

/-! ### 1. Augmented ordered simplicial chain complex and reduced Betti numbers -/

section AugmentedComplex

variable {ι : Type u}

/-- Cell index family for the augmented ordered simplicial chain complex of `K`: `PUnit` in
degree `0` (representing the empty face) and `K.RealizationCell n` in degree `n + 1`. -/
@[reducible, expose] def AugmentedCell (K : AbstractSimplicialComplex ι) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | n + 1 => K.RealizationCell n

/-- `n`-th chain module of the augmented ordered simplicial chain complex of `K` over `R`:
`PUnit →₀ R` in degree `0` and `TauCeti.OrderedSimplicialChain K R (n - 1)` in degree `n ≥ 1`.
-/
abbrev AugmentedChain (K : AbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ) :
    Type (max u v) :=
  AugmentedCell K n →₀ R

variable [LinearOrder ι]

/-- Differential of the augmented ordered simplicial chain complex of `K` over `R`: the
augmentation map summing coefficients in degree `0`, and `TauCeti.OrderedSimplicialChain.boundary`
in positive degrees. -/
@[expose] def augmentedChainBoundary (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (n : ℕ) → AugmentedChain K R (n + 1) →ₗ[R] AugmentedChain K R n
  | 0 => Finsupp.linearCombination R fun _ : K.RealizationCell 0 ↦
      Finsupp.single PUnit.unit (1 : R)
  | n + 1 => TauCeti.OrderedSimplicialChain.boundary R n

/-- Definitional equation for `AbstractSimplicialComplex.augmentedChainBoundary`. -/
theorem augmentedChainBoundary_def (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (n : ℕ) :
    augmentedChainBoundary K R n =
      match n with
      | 0 => Finsupp.linearCombination R fun _ : K.RealizationCell 0 ↦
          Finsupp.single PUnit.unit (1 : R)
      | m + 1 => TauCeti.OrderedSimplicialChain.boundary R m :=
  rfl

/-- In degree `0`, `K.augmentedChainBoundary R 0` sends every `0`-cell to `Finsupp.single () 1`. -/
@[simp, grind =]
theorem augmentedChainBoundary_zero (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    augmentedChainBoundary K R 0 =
      Finsupp.linearCombination R
        (fun _ : K.RealizationCell 0 ↦ Finsupp.single PUnit.unit (1 : R)) :=
  rfl

/-- In degree `n + 1`, `K.augmentedChainBoundary R (n + 1)` coincides with
`TauCeti.OrderedSimplicialChain.boundary R n`. -/
@[simp, grind =]
theorem augmentedChainBoundary_succ (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (n : ℕ) :
    augmentedChainBoundary K R (n + 1) = TauCeti.OrderedSimplicialChain.boundary R n :=
  rfl

/-- Successive differentials of the augmented ordered simplicial chain complex compose to zero. -/
theorem augmentedChainBoundary_comp (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (n : ℕ) →
      (augmentedChainBoundary K R n).comp (augmentedChainBoundary K R (n + 1)) = 0
  | 0 => by
    refine Finsupp.lhom_ext' fun (c : K.RealizationCell 1) ↦ LinearMap.ext_ring ?_
    change augmentedChainBoundary K R 0
      (TauCeti.OrderedSimplicialChain.boundary R 0 (Finsupp.single c (1 : R))) = 0
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two,
      augmentedChainBoundary_zero, map_add, map_smul, map_smul,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    simp
  | n + 1 => TauCeti.OrderedSimplicialChain.boundary_boundary R n

/-- The augmented ordered simplicial chain complex `C̃_*(K; R)` indexed by `ℕ`, with
`C̃_0 = PUnit →₀ R` and `C̃_{n + 1} = C_n(K; R)`. -/
@[expose] def augmentedOrderedSimplicialChainComplex (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (AugmentedChain K R n))
    (fun n ↦ ModuleCat.ofHom (augmentedChainBoundary K R n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, augmentedChainBoundary_comp K R n]
      rfl

/-- The degree-`n` object of `K.augmentedOrderedSimplicialChainComplex R` is
`ModuleCat.of R (K.AugmentedChain R n)`. -/
@[simp]
theorem augmentedOrderedSimplicialChainComplex_X (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (n : ℕ) :
    (augmentedOrderedSimplicialChainComplex K R).X n = ModuleCat.of R (AugmentedChain K R n) :=
  rfl

/-- The differential of `K.augmentedOrderedSimplicialChainComplex R` from degree `n + 1` to `n`
identifies with `K.augmentedChainBoundary R n`. -/
@[simp]
theorem augmentedOrderedSimplicialChainComplex_d (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (n : ℕ) :
    (augmentedOrderedSimplicialChainComplex K R).d (n + 1) n =
      eqToHom (augmentedOrderedSimplicialChainComplex_X K R (n + 1)) ≫
        ModuleCat.ofHom (augmentedChainBoundary K R n) ≫
          eqToHom (augmentedOrderedSimplicialChainComplex_X K R n).symm := by
  simp only [augmentedOrderedSimplicialChainComplex, ChainComplex.of_d]
  rfl

/-- The `d`-th reduced simplicial homology module `\tilde{H}_d(K; R)` over a ring `R`, defined
as the `(d + 1)`-st homology of the augmented ordered simplicial chain complex. -/
abbrev ReducedSimplicialHomology (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (d : ℕ) : Type (max u v) :=
  ((augmentedOrderedSimplicialChainComplex K R).homology (d + 1) : Type (max u v))

private theorem aug_d_apply_eq_boundary (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (n : ℕ) (w : (augmentedOrderedSimplicialChainComplex K R).X (n + 1)) :
    (eqToIso (augmentedOrderedSimplicialChainComplex_X K R n)).toLinearEquiv
      (((augmentedOrderedSimplicialChainComplex K R).d (n + 1) n).hom w) =
    augmentedChainBoundary K R n
      ((eqToIso (augmentedOrderedSimplicialChainComplex_X K R (n + 1))).toLinearEquiv w) := by
  have hd : (augmentedOrderedSimplicialChainComplex K R).d (n + 1) n ≫
      eqToHom (augmentedOrderedSimplicialChainComplex_X K R n) =
    eqToHom (augmentedOrderedSimplicialChainComplex_X K R (n + 1)) ≫
      ModuleCat.ofHom (augmentedChainBoundary K R n) := by
    simp only [augmentedOrderedSimplicialChainComplex_d, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  exact congr(($hd).hom w)

/-- Canonical `R`-linear isomorphism between `K.ReducedSimplicialHomology R d` and the concrete
cycle-over-boundary quotient `ker (∂_d^{\mathrm{aug}}) / im (∂_{d + 1}^{\mathrm{aug}})`. -/
def reducedSimplicialHomologyEquivQuotient (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (d : ℕ) :
    ReducedSimplicialHomology K R d ≃ₗ[R]
      LinearMap.ker (augmentedChainBoundary K R d) ⧸
        (LinearMap.range (augmentedChainBoundary K R (d + 1))).comap
          (LinearMap.ker (augmentedChainBoundary K R d)).subtype :=
  let C := augmentedOrderedSimplicialChainComplex K R
  let S' := C.sc' (d + 2) (d + 1) d
  let e0 : C.homology (d + 1) ≅ S'.moduleCatLeftHomologyData.H :=
    ShortComplex.homologyMapIso (C.isoSc' (d + 2) (d + 1) d (by simp) (by simp)) ≪≫
      S'.moduleCatHomologyIso
  let eX0 := (eqToIso (augmentedOrderedSimplicialChainComplex_X K R d)).toLinearEquiv
  let eX1 := (eqToIso (augmentedOrderedSimplicialChainComplex_X K R (d + 1))).toLinearEquiv
  let eX2 := (eqToIso (augmentedOrderedSimplicialChainComplex_X K R (d + 2))).toLinearEquiv
  let fK : (S'.g.hom.ker : Type (max u v)) ≃ₗ[R]
      LinearMap.ker (augmentedChainBoundary K R d) :=
    { toFun := fun x ↦ ⟨eX1 x.val, LinearMap.mem_ker.mpr (by
        rw [← aug_d_apply_eq_boundary K R d x.val]
        have hx : (C.d (d + 1) d).hom x.val = 0 := LinearMap.mem_ker.mp x.property
        rw [hx, map_zero])⟩
      invFun := fun y ↦ ⟨eX1.symm y.val, LinearMap.mem_ker.mpr (by
        apply eX0.injective
        change eX0 ((C.d (d + 1) d).hom (eX1.symm y.val)) = eX0 0
        rw [aug_d_apply_eq_boundary K R d (eX1.symm y.val), eX1.apply_symm_apply, map_zero]
        exact LinearMap.mem_ker.mp y.property)⟩
      left_inv := fun x ↦ Subtype.ext (eX1.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (eX1.apply_symm_apply y.val)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eX1 _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX1 _ _) }
  e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
      Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
      refine ⟨eX2 w, ?_⟩
      have hw' : (C.d (d + 2) (d + 1)).hom w = x := congrArg Subtype.val hw
      have hy' : eX1 x = y := congrArg Subtype.val hxy
      rw [← aug_d_apply_eq_boundary K R (d + 1) w, hw', hy']
    · rintro ⟨u, hu⟩
      refine ⟨⟨eX1.symm y, LinearMap.mem_ker.mpr (by
        apply eX0.injective
        change eX0 ((C.d (d + 1) d).hom (eX1.symm y)) = eX0 0
        rw [aug_d_apply_eq_boundary K R d (eX1.symm y), eX1.apply_symm_apply, map_zero]
        exact LinearMap.mem_ker.mp hy)⟩,
        ⟨eX2.symm u, Subtype.ext ?_⟩, Subtype.ext (eX1.apply_symm_apply y)⟩
      apply eX1.injective
      change eX1 ((C.d (d + 2) (d + 1)).hom (eX2.symm u)) = eX1 (eX1.symm y)
      rw [aug_d_apply_eq_boundary K R (d + 1) (eX2.symm u), eX2.apply_symm_apply,
        eX1.apply_symm_apply, hu]))

/-- The `d`-th reduced simplicial Betti number
`\tilde{β}_d(K; 𝔽) = \dim_𝔽 \tilde{H}_d(K; 𝔽)` over a division ring `𝔽` (taking value
`0` when infinite-dimensional). -/
@[expose] def reducedBettiNumber (K : AbstractSimplicialComplex ι) (𝔽 : Type v)
    [DivisionRing 𝔽] (d : ℕ) : ℕ :=
  Module.finrank 𝔽 (ReducedSimplicialHomology K 𝔽 d)

/-- Definitional equation for `AbstractSimplicialComplex.reducedBettiNumber`. -/
theorem reducedBettiNumber_def (K : AbstractSimplicialComplex ι) (𝔽 : Type v)
    [DivisionRing 𝔽] (d : ℕ) :
    reducedBettiNumber K 𝔽 d = Module.finrank 𝔽 (ReducedSimplicialHomology K 𝔽 d) :=
  rfl

/-- In every positive degree `n + 1`, reduced simplicial Betti numbers coincide with ordinary
simplicial Betti numbers. -/
theorem reducedBettiNumber_succ (K : AbstractSimplicialComplex ι) (𝔽 : Type v)
    [DivisionRing 𝔽] (n : ℕ) :
    reducedBettiNumber K 𝔽 (n + 1) = K.bettiNumber 𝔽 (n + 1) :=
  (reducedSimplicialHomologyEquivQuotient K 𝔽 (n + 1)).finrank_eq

end AugmentedComplex

/-! ### 2. Functoriality, invariance, and order-free reduced Betti numbers -/

section FunctorialityAndInvariance

private theorem strictMonoOn_zero_cell {ι κ : Type*} [LinearOrder ι] [Preorder κ]
    {K : AbstractSimplicialComplex ι} (f : ι → κ) (c : K.RealizationCell 0) :
    StrictMonoOn f (c.val.val : Set ι) := by
  intro x hx y hy hxy
  have hle : c.val.val.card ≤ 1 := c.property.le
  have hxy_eq : x = y := Finset.card_le_one.mp hle x hx y hy
  exact absurd hxy_eq hxy.ne

/-- Chain map between augmented ordered simplicial chain complexes induced by a simplicial map,
acting as the identity in degree `0` and as `TauCeti.OrderedSimplicialChain.map` in positive
degrees. -/
@[expose] def augmentedOrderedSimplicialChainComplexMap {ι κ : Type u} [LinearOrder ι]
    [LinearOrder κ] {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    augmentedOrderedSimplicialChainComplex K R ⟶ augmentedOrderedSimplicialChainComplex L R where
  f n := match n with
    | 0 => eqToHom (augmentedOrderedSimplicialChainComplex_X K R 0) ≫
        eqToHom (augmentedOrderedSimplicialChainComplex_X L R 0).symm
    | m + 1 => eqToHom (augmentedOrderedSimplicialChainComplex_X K R (m + 1)) ≫
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R f m) ≫
        eqToHom (augmentedOrderedSimplicialChainComplex_X L R (m + 1)).symm
  comm' i j h := by
    subst i
    cases j with
    | zero =>
      have h0 : augmentedChainBoundary L R 0 ∘ₗ TauCeti.OrderedSimplicialChain.map R f 0 =
          augmentedChainBoundary K R 0 := by
        refine Finsupp.lhom_ext' fun (c : K.RealizationCell 0) ↦ LinearMap.ext_ring ?_
        have hc : StrictMonoOn f (c.val.val : Set ι) := strictMonoOn_zero_cell f c
        rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
          TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn f c hc (1 : R),
          augmentedChainBoundary_zero, augmentedChainBoundary_zero,
          Finsupp.linearCombination_single, LinearMap.comp_apply, Finsupp.lsingle_apply,
          Finsupp.linearCombination_single]
      simp only [augmentedOrderedSimplicialChainComplex_d, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      congr 1
      simp only [← Category.assoc]
      congr 1
      rw [← ModuleCat.ofHom_comp, h0]
    | succ m =>
      simp only [augmentedOrderedSimplicialChainComplex_d, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      congr 1
      simp only [← Category.assoc]
      congr 1
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, augmentedChainBoundary_succ,
        augmentedChainBoundary_succ, TauCeti.OrderedSimplicialChain.boundary_comp_map f m]

/-- In degree `0`, `augmentedOrderedSimplicialChainComplexMap` acts as the canonical
identification on `PUnit →₀ R`. -/
@[simp]
theorem augmentedOrderedSimplicialChainComplexMap_f_zero {ι κ : Type u}
    [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    (augmentedOrderedSimplicialChainComplexMap R f).f 0 =
      eqToHom (augmentedOrderedSimplicialChainComplex_X K R 0) ≫
        eqToHom (augmentedOrderedSimplicialChainComplex_X L R 0).symm :=
  rfl

/-- In degree `n + 1`, `augmentedOrderedSimplicialChainComplexMap` acts as
`TauCeti.OrderedSimplicialChain.map R f n`. -/
@[simp]
theorem augmentedOrderedSimplicialChainComplexMap_f_succ {ι κ : Type u}
    [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (n : ℕ) :
    (augmentedOrderedSimplicialChainComplexMap R f).f (n + 1) =
      eqToHom (augmentedOrderedSimplicialChainComplex_X K R (n + 1)) ≫
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R f n) ≫
        eqToHom (augmentedOrderedSimplicialChainComplex_X L R (n + 1)).symm :=
  rfl

/-- The identity simplicial map induces the identity chain map on augmented ordered chains. -/
@[simp]
theorem augmentedOrderedSimplicialChainComplexMap_id {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    augmentedOrderedSimplicialChainComplexMap R
        (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) =
      𝟙 _ := by
  ext n : 1
  cases n with
  | zero =>
    rw [augmentedOrderedSimplicialChainComplexMap_f_zero, eqToHom_trans, eqToHom_refl]
    rfl
  | succ m =>
    rw [augmentedOrderedSimplicialChainComplexMap_f_succ, TauCeti.OrderedSimplicialChain.map_id,
      ModuleCat.ofHom_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    rfl

/-- Composition of simplicial maps induces composition of augmented chain maps. -/
@[simp]
theorem augmentedOrderedSimplicialChainComplexMap_comp {ι κ τ : Type u}
    [LinearOrder ι] [LinearOrder κ] [LinearOrder τ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {P : AbstractSimplicialComplex τ} (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex) :
    augmentedOrderedSimplicialChainComplexMap R (g.comp f) =
      augmentedOrderedSimplicialChainComplexMap R f ≫
        augmentedOrderedSimplicialChainComplexMap R g := by
  ext n : 1
  cases n with
  | zero =>
    simp only [augmentedOrderedSimplicialChainComplexMap_f_zero, HomologicalComplex.comp_f,
      eqToHom_trans]
  | succ m =>
    simp only [augmentedOrderedSimplicialChainComplexMap_f_succ, HomologicalComplex.comp_f]
    rw [Category.assoc, Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, ← Category.assoc (ModuleCat.ofHom _),
      ← ModuleCat.ofHom_comp, TauCeti.OrderedSimplicialChain.map_comp, Category.assoc]

/-- Mutually inverse simplicial maps induce an `R`-linear isomorphism on reduced simplicial
homology in every degree `d`. -/
def reducedSimplicialHomologyLinearEquivOfInv {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (R : Type v) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hgf : g.comp f =
      PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
    (hfg : f.comp g =
      PreAbstractSimplicialComplex.SimplicialMap.id L.toPreAbstractSimplicialComplex)
    (d : ℕ) :
    ReducedSimplicialHomology K R d ≃ₗ[R] ReducedSimplicialHomology L R d :=
  let eC : augmentedOrderedSimplicialChainComplex K R ≅
      augmentedOrderedSimplicialChainComplex L R :=
    { hom := augmentedOrderedSimplicialChainComplexMap R f
      inv := augmentedOrderedSimplicialChainComplexMap R g
      hom_inv_id := by
        rw [← augmentedOrderedSimplicialChainComplexMap_comp, hgf,
          augmentedOrderedSimplicialChainComplexMap_id]
      inv_hom_id := by
        rw [← augmentedOrderedSimplicialChainComplexMap_comp, hfg,
          augmentedOrderedSimplicialChainComplexMap_id] }
  ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R)
    (ComplexShape.down ℕ) (d + 1)).mapIso eC).toLinearEquiv

private def reducedSimplicialHomologyLinearEquivOfLinearOrder {ι : Type u}
    (K : AbstractSimplicialComplex ι) (ord₁ ord₂ : LinearOrder ι) (R : Type v) [Ring R]
    (d : ℕ) :
    @ReducedSimplicialHomology ι ord₁ K R _ d ≃ₗ[R]
      @ReducedSimplicialHomology ι ord₂ K R _ d :=
  @reducedSimplicialHomologyLinearEquivOfInv ι ι ord₁ ord₂ K K R _
    (@PreAbstractSimplicialComplex.SimplicialMap.mk ι ι (@LinearOrder.toDecidableEq ι ord₂)
      K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex id
      fun σ hσ ↦ by
        have heq : @Finset.image ι ι (@LinearOrder.toDecidableEq ι ord₂) id σ = σ :=
          Finset.ext fun x ↦ by simp
        rwa [heq])
    (@PreAbstractSimplicialComplex.SimplicialMap.mk ι ι (@LinearOrder.toDecidableEq ι ord₁)
      K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex id
      fun σ hσ ↦ by
        have heq : @Finset.image ι ι (@LinearOrder.toDecidableEq ι ord₁) id σ = σ :=
          Finset.ext fun x ↦ by simp
        rwa [heq])
    (DFunLike.coe_injective (funext fun x ↦ by
      simp [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]))
    (DFunLike.coe_injective (funext fun x ↦ by
      simp [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply])) d

/-- Reduced Betti numbers are independent of the chosen linear order on the vertex type `ι`. -/
theorem reducedBettiNumber_eq_of_linearOrder {ι : Type u} (K : AbstractSimplicialComplex ι)
    (ord₁ ord₂ : LinearOrder ι) (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    @reducedBettiNumber ι ord₁ K 𝔽 _ d = @reducedBettiNumber ι ord₂ K 𝔽 _ d :=
  (reducedSimplicialHomologyLinearEquivOfLinearOrder K ord₁ ord₂ 𝔽 d).finrank_eq

private def uliftComplex {ι : Type u} (K : AbstractSimplicialComplex ι) :
    AbstractSimplicialComplex (ULift.{w} ι) where
  faces := {σ : Finset (ULift.{w} ι) | σ.map Equiv.ulift.toEmbedding ∈ K}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces hσ).1, fun {_} hτσ hτne ↦
      (K.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hτσ) hτne.map⟩
  singleton_mem v := by
    rw [Set.mem_ofPred_eq, Finset.map_singleton]
    exact K.singleton_mem v.down

private lemma reducedBettiNumber_eq_ulift {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    reducedBettiNumber K 𝔽 d =
      @reducedBettiNumber (ULift.{w} ι) (LinearOrder.lift' ULift.down ULift.down_injective)
        (uliftComplex.{u, w} K) 𝔽 _ d := by
  let ordL : LinearOrder (ULift.{w} ι) := LinearOrder.lift' ULift.down ULift.down_injective
  let L := uliftComplex.{u, w} K
  let eFace : (m : ℕ) → K.RealizationCell m ≃ L.RealizationCell m := fun m ↦
    { toFun := fun c ↦ ⟨⟨c.val.val.map Equiv.ulift.symm.toEmbedding, by
        have heq :
            (c.val.val.map Equiv.ulift.symm.toEmbedding).map Equiv.ulift.toEmbedding =
                c.val.val := by
          ext x; simp
        change (c.val.val.map Equiv.ulift.symm.toEmbedding).map Equiv.ulift.toEmbedding ∈ K
        rw [heq]
        exact c.val.property⟩, by simp [c.property]⟩
      invFun := fun c ↦ ⟨⟨c.val.val.map Equiv.ulift.toEmbedding, c.val.property⟩, by simp
          [c.property]⟩
      left_inv := fun c ↦ RealizationCell.ext (by ext x; simp)
      right_inv := fun c ↦ RealizationCell.ext (by ext x; simp) }
  let eCell : (m : ℕ) → AugmentedCell K m ≃ AugmentedCell L m
    | 0 => { toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ PUnit.unit,
             left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    | m + 1 => eFace m
  let eChain (m : ℕ) : AugmentedChain K 𝔽 m ≃ₗ[𝔽] @AugmentedChain _ L 𝔽 _ m :=
    { toFun := Finsupp.mapDomain (eCell m)
      invFun := Finsupp.mapDomain (eCell m).symm
      left_inv := fun _ ↦ by
        rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id]
      right_inv := fun _ ↦ by
        rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
      map_add' := fun _ _ ↦ Finsupp.mapDomain_add
      map_smul' := fun _ _ ↦ Finsupp.mapDomain_smul _ _ }
  have hve (m : ℕ) (c : K.RealizationCell m) :
      ⇑(@RealizationCell.vertexEmbedding _ ordL L m (eFace m c)) =
        Equiv.ulift.symm ∘ c.vertexEmbedding := by
    refine ((@RealizationCell.strictMono_vertexEmbedding _ ordL L m
      (eFace m c)).range_inj_of_wellFoundedLT
      (fun a b hab ↦ c.strictMono_vertexEmbedding hab)).mp (Set.ext fun y ↦ ?_)
    have h1 : y ∈ Set.range (@RealizationCell.vertexEmbedding _ ordL L m (eFace m c)) ↔
        y ∈ Set.range (Equiv.ulift.symm ∘ c.vertexEmbedding) := by
      rw [Set.mem_range, Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩
        have hmem : @RealizationCell.vertexEmbedding _ ordL L m (eFace m c) j ∈
            (eFace m c).val.val :=
          @RealizationCell.vertexEmbedding_mem _ ordL L m (eFace m c) j
        change @RealizationCell.vertexEmbedding _ ordL L m (eFace m c) j ∈
          c.val.val.map Equiv.ulift.symm.toEmbedding at hmem
        rw [Finset.mem_map] at hmem
        obtain ⟨x, hx, hxeq⟩ := hmem
        rw [← c.image_vertexEmbedding, Finset.mem_image] at hx
        obtain ⟨k, -, rfl⟩ := hx
        exact ⟨k, hxeq⟩
      · rintro ⟨k, rfl⟩
        have hmem : c.vertexEmbedding k ∈ c.val.val := c.vertexEmbedding_mem k
        have hmem' : Equiv.ulift.symm (c.vertexEmbedding k) ∈ (eFace m c).val.val :=
          Finset.mem_map.mpr ⟨c.vertexEmbedding k, hmem, rfl⟩
        rw [← @RealizationCell.image_vertexEmbedding _ ordL L m (eFace m c), Finset.mem_image]
          at hmem'
        obtain ⟨j, -, hj⟩ := hmem'
        exact ⟨j, hj⟩
    exact h1
  have hface (m : ℕ) (c : K.RealizationCell (m + 1)) (j : Fin (m + 2)) :
      @RealizationCell.face _ ordL L m (eFace (m + 1) c) j = eFace m (c.face j) := by
    apply RealizationCell.ext
    have h1 : (@RealizationCell.face _ ordL L m (eFace (m + 1) c) j).val.val =
        (c.val.val.map Equiv.ulift.symm.toEmbedding).erase
          (@RealizationCell.vertexEmbedding _ ordL L (m + 1) (eFace (m + 1) c) j) :=
      @RealizationCell.face_val _ ordL L m (eFace (m + 1) c) j
    have h2 : (eFace m (c.face j)).val.val =
        (c.val.val.erase (c.vertexEmbedding j)).map Equiv.ulift.symm.toEmbedding :=
      congrArg (·.map Equiv.ulift.symm.toEmbedding) (RealizationCell.face_val c j)
    rw [h1, h2, congrFun (hve (m + 1) c) j]
    exact Finset.ext fun y ↦ by
      simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding, Function.comp_apply]
      constructor
      · rintro ⟨hne, x, hx, rfl⟩
        exact ⟨x, ⟨fun h ↦ hne (congrArg Equiv.ulift.symm h), hx⟩, rfl⟩
      · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
        exact ⟨fun h ↦ hne (Equiv.ulift.symm.injective h), x, hx, rfl⟩
  have hbd (m : ℕ) (x : AugmentedChain K 𝔽 (m + 1)) :
      eChain m (augmentedChainBoundary K 𝔽 m x) =
        @augmentedChainBoundary _ ordL L 𝔽 _ m (eChain (m + 1) x) := by
    have hcomp :
        (eChain m).toLinearMap.comp (augmentedChainBoundary K 𝔽 m) =
          (@augmentedChainBoundary _ ordL L 𝔽 _ m).comp (eChain (m + 1)).toLinearMap := by
      refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
      cases m with
      | zero =>
        change eChain 0 (augmentedChainBoundary K 𝔽 0 (Finsupp.single c 1)) =
          @augmentedChainBoundary _ ordL L 𝔽 _ 0 (eChain 1 (Finsupp.single c 1))
        simp [eChain, eCell, augmentedChainBoundary_zero, Finsupp.mapDomain_single]
      | succ k =>
        let c' : K.RealizationCell (k + 1) := c
        change eChain (k + 1)
            (TauCeti.OrderedSimplicialChain.boundary 𝔽 k (Finsupp.single c' 1)) =
          @TauCeti.OrderedSimplicialChain.boundary _ ordL L 𝔽 _ k
            (eChain (k + 2) (Finsupp.single c' 1))
        rw [TauCeti.OrderedSimplicialChain.boundary_single]
        erw [map_sum]
        rw [show (eChain (k + 2)) (Finsupp.single c' 1) = Finsupp.single (eFace (k + 1) c') 1 from
            Finsupp.mapDomain_single,
          @TauCeti.OrderedSimplicialChain.boundary_single _ ordL L 𝔽 _ k]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, show (eChain (k + 1)) (Finsupp.single (c'.face j) 1) =
            Finsupp.single (eFace k (c'.face j)) 1 from Finsupp.mapDomain_single, hface]
    exact LinearMap.congr_fun hcomp x
  let fK : LinearMap.ker (augmentedChainBoundary K 𝔽 d) ≃ₗ[𝔽]
      LinearMap.ker (@augmentedChainBoundary _ ordL L 𝔽 _ d) :=
    { toFun := fun x ↦ ⟨eChain (d + 1) x.val, LinearMap.mem_ker.mpr (by
        rw [← hbd d x.val, LinearMap.mem_ker.mp x.property, map_zero])⟩
      invFun := fun y ↦ ⟨(eChain (d + 1)).symm y.val, LinearMap.mem_ker.mpr (by
        apply (eChain d).injective
        rw [map_zero, hbd d, (eChain (d + 1)).apply_symm_apply]
        exact LinearMap.mem_ker.mp y.property)⟩
      left_inv := fun x ↦ Subtype.ext ((eChain (d + 1)).symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext ((eChain (d + 1)).apply_symm_apply y.val)
      map_add' := fun _ _ ↦ Subtype.ext (map_add (eChain (d + 1)) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (eChain (d + 1)) _ _) }
  have eQ :
      (LinearMap.ker (augmentedChainBoundary K 𝔽 d) ⧸
        (LinearMap.range (augmentedChainBoundary K 𝔽 (d + 1))).comap
          (LinearMap.ker (augmentedChainBoundary K 𝔽 d)).subtype) ≃ₗ[𝔽]
      (LinearMap.ker (@augmentedChainBoundary _ ordL L 𝔽 _ d) ⧸
        (LinearMap.range (@augmentedChainBoundary _ ordL L 𝔽 _ (d + 1))).comap
          (LinearMap.ker (@augmentedChainBoundary _ ordL L 𝔽 _ d)).subtype) :=
    Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        refine ⟨eChain (d + 2) w, ?_⟩
        have hxy' : eChain (d + 1) x = y := congrArg Subtype.val hxy
        rw [← hbd (d + 1), hw, hxy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨(eChain (d + 1)).symm y, LinearMap.mem_ker.mpr (by
            apply (eChain d).injective
            rw [map_zero, hbd d, (eChain (d + 1)).apply_symm_apply]
            exact LinearMap.mem_ker.mp hy)⟩,
          ⟨(eChain (d + 2)).symm u, (eChain (d + 1)).injective (by
            rw [hbd (d + 1), (eChain (d + 2)).apply_symm_apply,
              (eChain (d + 1)).apply_symm_apply, hu])⟩,
          Subtype.ext ((eChain (d + 1)).apply_symm_apply y)⟩)
  let eHom := (reducedSimplicialHomologyEquivQuotient K 𝔽 d).trans
    (eQ.trans (@reducedSimplicialHomologyEquivQuotient _ ordL L 𝔽 _ d).symm)
  exact eHom.finrank_eq

/-- Isomorphic abstract simplicial complexes have the same reduced Betti numbers in every degree. -/
theorem reducedBettiNumber_eq_of_equiv {ι : Type u} {κ : Type w}
    [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (e : ι ≃ κ) (he : ∀ σ : Finset ι, σ.map e.toEmbedding ∈ L ↔ σ ∈ K)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    reducedBettiNumber K 𝔽 d = reducedBettiNumber L 𝔽 d := by
  let ordK : LinearOrder (ULift.{w} ι) := LinearOrder.lift' ULift.down ULift.down_injective
  let ordL : LinearOrder (ULift.{u} κ) := LinearOrder.lift' ULift.down ULift.down_injective
  let K' := uliftComplex.{u, w} K
  let L' := uliftComplex.{w, u} L
  let e' : ULift.{w} ι ≃ ULift.{u} κ := Equiv.ulift.trans (e.trans Equiv.ulift.symm)
  let f : @PreAbstractSimplicialComplex.SimplicialMap (ULift.{w} ι) (ULift.{u} κ)
      ordL.toDecidableEq K'.toPreAbstractSimplicialComplex L'.toPreAbstractSimplicialComplex :=
    { toFun := e'
      map_face' := fun σ hσ ↦ by
        change (σ.image e').map Equiv.ulift.toEmbedding ∈ L
        have hmem : σ.map Equiv.ulift.toEmbedding ∈ K := hσ
        have himg : (σ.image e').map Equiv.ulift.toEmbedding =
            (σ.map Equiv.ulift.toEmbedding).map e.toEmbedding := by
          ext y
          simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x.down, ⟨x, hx, rfl⟩, rfl⟩
          · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
            exact ⟨e' u, ⟨u, hu, rfl⟩, rfl⟩
        rw [himg]
        exact (he _).mpr hmem }
  let g : @PreAbstractSimplicialComplex.SimplicialMap (ULift.{u} κ) (ULift.{w} ι)
      ordK.toDecidableEq L'.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex :=
    { toFun := e'.symm
      map_face' := fun τ hτ ↦ by
        change (τ.image e'.symm).map Equiv.ulift.toEmbedding ∈ K
        have hmem : τ.map Equiv.ulift.toEmbedding ∈ L := hτ
        have himg : ((τ.image e'.symm).map Equiv.ulift.toEmbedding).map e.toEmbedding =
            τ.map Equiv.ulift.toEmbedding := by
          ext y
          simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
            exact ⟨v, hv, by simp [e']⟩
          · rintro ⟨v, hv, rfl⟩
            exact ⟨e.symm v.down, ⟨e'.symm v, ⟨v, hv, rfl⟩, rfl⟩,
              e.apply_symm_apply v.down⟩
        rw [← he, himg]
        exact hmem }
  have hgf : @PreAbstractSimplicialComplex.SimplicialMap.comp _ _ _ ordL.toDecidableEq
      ordK.toDecidableEq K'.toPreAbstractSimplicialComplex L'.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex g f =
      @PreAbstractSimplicialComplex.SimplicialMap.id _ ordK.toDecidableEq
        K'.toPreAbstractSimplicialComplex :=
    DFunLike.coe_injective (funext fun x ↦ by
      simp [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply, f, g])
  have hfg : @PreAbstractSimplicialComplex.SimplicialMap.comp _ _ _ ordK.toDecidableEq
      ordL.toDecidableEq L'.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex
      L'.toPreAbstractSimplicialComplex f g =
      @PreAbstractSimplicialComplex.SimplicialMap.id _ ordL.toDecidableEq
        L'.toPreAbstractSimplicialComplex :=
    DFunLike.coe_injective (funext fun x ↦ by
      simp [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply, f, g])
  have heq : @reducedBettiNumber (ULift.{w} ι) ordK K' 𝔽 _ d =
      @reducedBettiNumber (ULift.{u} κ) ordL L' 𝔽 _ d :=
    (@reducedSimplicialHomologyLinearEquivOfInv (ULift.{w} ι) (ULift.{u} κ) ordK ordL
      K' L' 𝔽 _ f g hgf hfg d).finrank_eq
  rw [reducedBettiNumber_eq_ulift.{u, v, w} K 𝔽 d,
    reducedBettiNumber_eq_ulift.{w, v, u} L 𝔽 d]
  exact heq

/-- Reduced simplicial Betti numbers are invariant under ring isomorphisms of the coefficient
division ring. -/
theorem reducedBettiNumber_eq_of_ringEquiv {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {𝔽 : Type v} {𝔽' : Type w}
    [DivisionRing 𝔽] [DivisionRing 𝔽'] (φ : 𝔽 ≃+* 𝔽') (d : ℕ) :
    reducedBettiNumber K 𝔽 d = reducedBettiNumber K 𝔽' d := by
  let jChain (m : ℕ) : AugmentedChain K 𝔽 m ≃+ AugmentedChain K 𝔽' m :=
    Finsupp.mapRange.addEquiv φ.toAddEquiv
  have hj_smul (m : ℕ) (r : 𝔽) (x : AugmentedChain K 𝔽 m) :
      jChain m (r • x) = φ r • jChain m x := by
    ext c
    simp [jChain, map_mul]
  have hj_single (m : ℕ) (x : AugmentedCell K m) (r : 𝔽) :
      jChain m (Finsupp.single x r) = Finsupp.single x (φ r) := by
    simp [jChain]
  have hbd (m : ℕ) (x : AugmentedChain K 𝔽 (m + 1)) :
      jChain m (augmentedChainBoundary K 𝔽 m x) =
        augmentedChainBoundary K 𝔽' m (jChain (m + 1) x) := by
    induction x using Finsupp.induction with
    | zero => simp
    | @single_add c a x _ _ ihx =>
      rw [map_add, map_add, map_add, map_add, ihx]
      congr 1
      cases m with
      | zero =>
        let c' : K.RealizationCell 0 := c
        change jChain 0 (augmentedChainBoundary K 𝔽 0 (Finsupp.single c' a)) =
          augmentedChainBoundary K 𝔽' 0 (jChain 1 (Finsupp.single c' a))
        rw [hj_single 1 c' a, augmentedChainBoundary_zero, augmentedChainBoundary_zero,
          Finsupp.linearCombination_single, Finsupp.linearCombination_single,
          Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
          hj_single 0 PUnit.unit a]
      | succ k =>
        let c' : K.RealizationCell (k + 1) := c
        change jChain (k + 1)
            (TauCeti.OrderedSimplicialChain.boundary 𝔽 k (Finsupp.single c' a)) =
          TauCeti.OrderedSimplicialChain.boundary 𝔽' k (jChain (k + 2) (Finsupp.single c' a))
        rw [TauCeti.OrderedSimplicialChain.boundary_single, hj_single (k + 2) c' a,
          TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [hj_smul, map_pow, map_neg, map_one, hj_single (k + 1)]
  let jKer : LinearMap.ker (augmentedChainBoundary K 𝔽 d) ≃+
      LinearMap.ker (augmentedChainBoundary K 𝔽' d) :=
    { toFun := fun x ↦ ⟨jChain (d + 1) x.val, LinearMap.mem_ker.mpr (by
        rw [← hbd d x.val, LinearMap.mem_ker.mp x.property, map_zero])⟩
      invFun := fun y ↦ ⟨(jChain (d + 1)).symm y.val, LinearMap.mem_ker.mpr (by
        apply (jChain d).injective
        rw [map_zero, hbd d, (jChain (d + 1)).apply_symm_apply]
        exact LinearMap.mem_ker.mp y.property)⟩
      left_inv := fun x ↦ Subtype.ext ((jChain (d + 1)).symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext ((jChain (d + 1)).apply_symm_apply y.val)
      map_add' := fun _ _ ↦ Subtype.ext (map_add (jChain (d + 1)) _ _) }
  let B : AddSubgroup (LinearMap.ker (augmentedChainBoundary K 𝔽 d)) :=
    ((LinearMap.range (augmentedChainBoundary K 𝔽 (d + 1))).comap
      (LinearMap.ker (augmentedChainBoundary K 𝔽 d)).subtype).toAddSubgroup
  let B' : AddSubgroup (LinearMap.ker (augmentedChainBoundary K 𝔽' d)) :=
    ((LinearMap.range (augmentedChainBoundary K 𝔽' (d + 1))).comap
      (LinearMap.ker (augmentedChainBoundary K 𝔽' d)).subtype).toAddSubgroup
  have hB : B.map jKer.toAddMonoidHom = B' := by
    ext ⟨y, hy⟩
    simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, B, B', Submodule.mem_toAddSubgroup,
      Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    constructor
    · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
      refine ⟨jChain (d + 2) w, ?_⟩
      have hxy' : jChain (d + 1) x = y := congrArg Subtype.val hxy
      rw [← hbd (d + 1), hw, hxy']
    · rintro ⟨u, hu⟩
      refine ⟨⟨(jChain (d + 1)).symm y, LinearMap.mem_ker.mpr (by
          apply (jChain d).injective
          rw [map_zero, hbd d, (jChain (d + 1)).apply_symm_apply]
          exact LinearMap.mem_ker.mp hy)⟩,
        ⟨(jChain (d + 2)).symm u, (jChain (d + 1)).injective (by
          rw [hbd (d + 1), (jChain (d + 2)).apply_symm_apply,
            (jChain (d + 1)).apply_symm_apply, hu])⟩,
        Subtype.ext ((jChain (d + 1)).apply_symm_apply y)⟩
  let jQuot :
      (LinearMap.ker (augmentedChainBoundary K 𝔽 d) ⧸
        (LinearMap.range (augmentedChainBoundary K 𝔽 (d + 1))).comap
          (LinearMap.ker (augmentedChainBoundary K 𝔽 d)).subtype) ≃+
      (LinearMap.ker (augmentedChainBoundary K 𝔽' d) ⧸
        (LinearMap.range (augmentedChainBoundary K 𝔽' (d + 1))).comap
          (LinearMap.ker (augmentedChainBoundary K 𝔽' d)).subtype) :=
    QuotientAddGroup.congr B B' jKer hB
  let jHom : ReducedSimplicialHomology K 𝔽 d ≃+ ReducedSimplicialHomology K 𝔽' d :=
    (reducedSimplicialHomologyEquivQuotient K 𝔽 d).toAddEquiv.trans
      (jQuot.trans (reducedSimplicialHomologyEquivQuotient K 𝔽' d).symm.toAddEquiv)
  have hjHom_smul (r : 𝔽) (x : ReducedSimplicialHomology K 𝔽 d) :
      jHom (r • x) = φ r • jHom x := by
    obtain ⟨q, rfl⟩ := (reducedSimplicialHomologyEquivQuotient K 𝔽 d).symm.surjective x
    induction q using Submodule.Quotient.induction_on with
    | H z =>
      have h1 : (reducedSimplicialHomologyEquivQuotient K 𝔽 d)
          (r • (reducedSimplicialHomologyEquivQuotient K 𝔽 d).symm (Submodule.Quotient.mk z)) =
          Submodule.Quotient.mk (r • z) := by
        rw [map_smul, LinearEquiv.apply_symm_apply, Submodule.Quotient.mk_smul]
      have h2 : jQuot (Submodule.Quotient.mk (r • z)) =
          Submodule.Quotient.mk (φ r • jKer z) := by
        change QuotientAddGroup.mk' B' (jKer (r • z)) = QuotientAddGroup.mk' B' (φ r • jKer z)
        refine congrArg (QuotientAddGroup.mk' B') (Subtype.ext ?_)
        exact hj_smul (d + 1) r z.val
      have h3 : (reducedSimplicialHomologyEquivQuotient K 𝔽' d).symm
          (Submodule.Quotient.mk (φ r • jKer z)) =
          φ r • (reducedSimplicialHomologyEquivQuotient K 𝔽' d).symm
            (Submodule.Quotient.mk (jKer z)) := by
        rw [Submodule.Quotient.mk_smul, map_smul]
      change (reducedSimplicialHomologyEquivQuotient K 𝔽' d).symm
          (jQuot ((reducedSimplicialHomologyEquivQuotient K 𝔽 d)
            (r • (reducedSimplicialHomologyEquivQuotient K 𝔽 d).symm
              (Submodule.Quotient.mk z)))) =
        φ r • (reducedSimplicialHomologyEquivQuotient K 𝔽' d).symm
          (jQuot ((reducedSimplicialHomologyEquivQuotient K 𝔽 d)
            ((reducedSimplicialHomologyEquivQuotient K 𝔽 d).symm (Submodule.Quotient.mk z))))
      rw [h1, h2, h3, LinearEquiv.apply_symm_apply]
      rfl
  have hrank := lift_rank_eq_of_equiv_equiv (R := 𝔽) (R' := 𝔽')
    (M := ReducedSimplicialHomology K 𝔽 d) (M' := ReducedSimplicialHomology K 𝔽' d)
    φ jHom φ.bijective hjHom_smul
  have hnat := congrArg Cardinal.toNat hrank
  rw [Cardinal.toNat_lift, Cardinal.toNat_lift] at hnat
  exact hnat

/-- Order-free `d`-th reduced simplicial Betti number `\tilde{β}_d(K; 𝔽)`, defined via a
canonical well-order on the vertex type `ι` and independent of that choice. -/
@[expose] def orderFreeReducedBetti {ι : Type u} (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) : ℕ :=
  @reducedBettiNumber ι (IsWellOrder.linearOrder WellOrderingRel) K 𝔽 _ d

/-- Definitional equation for `AbstractSimplicialComplex.orderFreeReducedBetti`. -/
theorem orderFreeReducedBetti_def {ι : Type u} (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    orderFreeReducedBetti K 𝔽 d =
      @reducedBettiNumber ι (IsWellOrder.linearOrder WellOrderingRel) K 𝔽 _ d :=
  rfl

/-- Under any `[LinearOrder ι]`, `K.orderFreeReducedBetti 𝔽 d` equals
`K.reducedBettiNumber 𝔽 d`. -/
@[simp, grind =]
theorem orderFreeReducedBetti_eq_reducedBettiNumber {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    orderFreeReducedBetti K 𝔽 d = reducedBettiNumber K 𝔽 d := by
  rw [orderFreeReducedBetti_def]
  exact reducedBettiNumber_eq_of_linearOrder K (IsWellOrder.linearOrder WellOrderingRel) _ 𝔽 d

/-- Isomorphic abstract simplicial complexes have the same order-free reduced Betti numbers. -/
theorem orderFreeReducedBetti_eq_of_equiv {ι : Type u} {κ : Type w}
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (e : ι ≃ κ) (he : ∀ σ : Finset ι, σ.map e.toEmbedding ∈ L ↔ σ ∈ K)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    orderFreeReducedBetti K 𝔽 d = orderFreeReducedBetti L 𝔽 d := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let : LinearOrder κ := IsWellOrder.linearOrder WellOrderingRel
  rw [orderFreeReducedBetti_eq_reducedBettiNumber, orderFreeReducedBetti_eq_reducedBettiNumber]
  exact reducedBettiNumber_eq_of_equiv e he 𝔽 d

/-- Order-free reduced Betti numbers are invariant under ring isomorphisms of the coefficient
division ring. -/
theorem orderFreeReducedBetti_eq_of_ringEquiv {ι : Type u} (K : AbstractSimplicialComplex ι)
    {𝔽 : Type v} {𝔽' : Type w} [DivisionRing 𝔽] [DivisionRing 𝔽']
    (φ : 𝔽 ≃+* 𝔽') (d : ℕ) :
    orderFreeReducedBetti K 𝔽 d = orderFreeReducedBetti K 𝔽' d := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [orderFreeReducedBetti_eq_reducedBettiNumber, orderFreeReducedBetti_eq_reducedBettiNumber]
  exact reducedBettiNumber_eq_of_ringEquiv K φ d

end FunctorialityAndInvariance

/-! ### 3. Cone acyclicity, degree-zero connectedness, and reduced Euler–Poincaré -/

section ConeAcyclicity

/-- Every reduced simplicial homology module of a simplicial cone vanishes over any ring `R`. -/
theorem subsingleton_reducedSimplicialHomology_of_cone {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] {v₀ : ι}
    (hv₀ : ∀ σ ∈ K, insert v₀ σ ∈ K) (d : ℕ) :
    Subsingleton (ReducedSimplicialHomology K R d) := by
  classical
  let eTop : ι ≃ WithTop {x : ι // x ≠ v₀} :=
    { toFun := fun x ↦ if hx : x = v₀ then ⊤ else ↑(⟨x, hx⟩ : {x : ι // x ≠ v₀})
      invFun := fun y ↦ match y with | ⊤ => v₀ | some x => x.val
      left_inv := fun x ↦ by
        by_cases hx : x = v₀
        · simp [hx]
        · simp [hx]
      right_inv := fun y ↦ by
        cases y with
        | top => simp
        | coe x => simp [x.property] }
  let ord₀ : LinearOrder ι := ‹LinearOrder ι›
  let instSub : LinearOrder {x : ι // x ≠ v₀} := @Subtype.instLinearOrder ι ord₀ _
  let instTop : LinearOrder (WithTop {x : ι // x ≠ v₀}) := @WithTop.linearOrder _ instSub
  let ordTop : LinearOrder ι := @LinearOrder.lift' ι _ instTop eTop eTop.injective
  have hv₀top : ∀ w : ι, ordTop.le w v₀ := fun w ↦ by
    change @LE.le (WithTop {x : ι // x ≠ v₀}) instTop.toLE (eTop w) (eTop v₀)
    have htop : eTop v₀ = ⊤ := by simp [eTop]
    rw [htop]
    exact @le_top (WithTop {x : ι // x ≠ v₀}) instTop.toLE inferInstance (eTop w)
  have hv₀' : ∀ σ ∈ K,
      @insert ι (Finset ι) (@Finset.instInsert ι ordTop.toDecidableEq) v₀ σ ∈ K := by
    intro σ hσ
    convert hv₀ σ hσ
  let eEquiv :=
    @reducedSimplicialHomologyLinearEquivOfLinearOrder ι K ord₀ ordTop R _ d
  suffices hsub : Subsingleton (@ReducedSimplicialHomology ι ordTop K R _ d) from
    eEquiv.toEquiv.subsingleton
  suffices hex : ∀ z : @AugmentedChain ι K R _ (d + 1),
      @augmentedChainBoundary ι ordTop K R _ d z = 0 →
      ∃ y : @AugmentedChain ι K R _ (d + 2),
        @augmentedChainBoundary ι ordTop K R _ (d + 1) y = z by
    have hquot : Subsingleton
        (LinearMap.ker (@augmentedChainBoundary ι ordTop K R _ d) ⧸
          (LinearMap.range (@augmentedChainBoundary ι ordTop K R _ (d + 1))).comap
            (LinearMap.ker (@augmentedChainBoundary ι ordTop K R _ d)).subtype) := by
      refine ⟨fun a b ↦ ?_⟩
      induction a using Submodule.Quotient.induction_on with
      | H za =>
        induction b using Submodule.Quotient.induction_on with
        | H zb =>
          rw [Submodule.Quotient.eq]
          exact hex (za.val - zb.val) (by
            rw [map_sub, LinearMap.mem_ker.mp za.property, LinearMap.mem_ker.mp zb.property,
                sub_self])
    exact (@reducedSimplicialHomologyEquivQuotient ι ordTop K R _ d).toEquiv.subsingleton
  intro z hz
  cases d with
  | zero =>
    let evalUnit : (PUnit.{u + 1} →₀ R) →ₗ[R] R :=
      Finsupp.linearCombination R fun _ ↦ (1 : R)
    have hsum_lin :
        evalUnit.comp (@augmentedChainBoundary ι ordTop K R _ 0) =
          Finsupp.linearCombination R (fun _ : K.RealizationCell 0 ↦ (1 : R)) := by
      refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
      simp [evalUnit, augmentedChainBoundary_zero]
    have haug : Finsupp.linearCombination R (fun _ : K.RealizationCell 0 ↦ (1 : R)) z = 0 := by
      rw [← hsum_lin, LinearMap.comp_apply, hz, map_zero]
    let z' : @TauCeti.OrderedSimplicialChain ι K R _ 0 := z
    refine ⟨-@TauCeti.OrderedSimplicialChain.cone ι ordTop K R _ v₀ 0 z', ?_⟩
    change (@TauCeti.OrderedSimplicialChain.boundary ι ordTop K R _ 0)
        (-@TauCeti.OrderedSimplicialChain.cone ι ordTop K R _ v₀ 0 z') = z'
    rw [map_neg, @TauCeti.OrderedSimplicialChain.boundary_cone_zero ι ordTop K R _ v₀ z'
        (fun c _ ↦ ⟨fun w _ ↦ hv₀top w, hv₀' _ c.val.property⟩), haug,
      Finsupp.single_zero, zero_sub, neg_neg]
  | succ n =>
    let z' : @TauCeti.OrderedSimplicialChain ι K R _ (n + 1) := z
    refine ⟨(-1 : R) ^ (n + 2) •
        @TauCeti.OrderedSimplicialChain.cone ι ordTop K R _ v₀ (n + 1) z', ?_⟩
    change (@TauCeti.OrderedSimplicialChain.boundary ι ordTop K R _ (n + 1))
        ((-1 : R) ^ (n + 2) •
          @TauCeti.OrderedSimplicialChain.cone ι ordTop K R _ v₀ (n + 1) z') = z'
    rw [map_smul, @TauCeti.OrderedSimplicialChain.boundary_cone_succ ι ordTop K R _ v₀ n z'
        (fun c _ ↦ ⟨fun w _ ↦ hv₀top w, hv₀' _ c.val.property⟩)]
    have hz' : @TauCeti.OrderedSimplicialChain.boundary ι ordTop K R _ n z' = 0 := hz
    rw [hz', map_zero, zero_add, smul_smul, ← pow_add]
    have heven : Even (n + 2 + (n + 2)) := ⟨n + 2, by ring⟩
    rw [heven.neg_one_pow, one_smul]

/-- Every reduced simplicial Betti number of a simplicial cone vanishes. -/
theorem reducedBettiNumber_eq_zero_of_cone {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] {v₀ : ι}
    (hv₀ : ∀ σ ∈ K, insert v₀ σ ∈ K) (d : ℕ) :
    reducedBettiNumber K 𝔽 d = 0 := by
  have : Subsingleton (ReducedSimplicialHomology K 𝔽 d) :=
    subsingleton_reducedSimplicialHomology_of_cone K 𝔽 hv₀ d
  rw [reducedBettiNumber_def]
  exact Module.finrank_zero_of_subsingleton

/-- Every order-free reduced simplicial Betti number of a simplicial cone vanishes. -/
theorem orderFreeReducedBetti_eq_zero_of_cone {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] {v₀ : ι}
    (hv₀ : ∀ σ ∈ K, insert v₀ σ ∈ K) (d : ℕ) :
    orderFreeReducedBetti K 𝔽 d = 0 := by
  classical
  let ord : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hv₀' : ∀ σ ∈ K,
      @insert ι (Finset ι) (@Finset.instInsert ι ord.toDecidableEq) v₀ σ ∈ K := by
    intro σ hσ
    convert hv₀ σ hσ
  rw [orderFreeReducedBetti_def]
  exact @reducedBettiNumber_eq_zero_of_cone ι ord K 𝔽 _ v₀ hv₀' d

end ConeAcyclicity

section ConnectednessAndEulerPoincare

private lemma sub_vertex_mem_range_boundary_zero_of_adj {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (R : Type v) [Ring R] {u v : ι}
    (hadj : K.oneSkeleton.Adj u v) :
    Finsupp.single (RealizationCell.vertex K u) (1 : R) -
        Finsupp.single (RealizationCell.vertex K v) (1 : R) ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0) := by
  obtain ⟨hne, huv⟩ := oneSkeleton_adj.mp hadj
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hlt' : ∀ w ∈ (RealizationCell.vertex K u).val.val, w < v := fun w hw ↦ by
      rw [RealizationCell.vertex_val, Finset.mem_singleton] at hw
      exact hw ▸ hlt
    have hmem : insert v (RealizationCell.vertex K u).val.val ∈ K := by
      simpa [Finset.pair_comm] using huv
    let e : RealizationCell K 1 := (RealizationCell.vertex K u).cone v hlt' hmem
    refine ⟨-Finsupp.single e 1, ?_⟩
    rw [map_neg, TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two,
      RealizationCell.face_cone_zero, show (1 : Fin 2) = Fin.last 1 from rfl,
      RealizationCell.face_cone_last]
    simp [sub_eq_add_neg]
  · exact absurd rfl hne
  · have hlt' : ∀ w ∈ (RealizationCell.vertex K v).val.val, w < u := fun w hw ↦ by
      rw [RealizationCell.vertex_val, Finset.mem_singleton] at hw
      exact hw ▸ hgt
    have hmem : insert u (RealizationCell.vertex K v).val.val ∈ K := by
      simpa [Finset.pair_comm] using huv
    let e : RealizationCell K 1 := (RealizationCell.vertex K v).cone u hlt' hmem
    refine ⟨Finsupp.single e 1, ?_⟩
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two,
      RealizationCell.face_cone_zero, show (1 : Fin 2) = Fin.last 1 from rfl,
      RealizationCell.face_cone_last]
    simp [sub_eq_add_neg]

private lemma sub_vertex_mem_range_boundary_zero_of_reachable {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (R : Type v) [Ring R] {u v : ι}
    (hreach : K.oneSkeleton.Reachable u v) :
    Finsupp.single (RealizationCell.vertex K u) (1 : R) -
        Finsupp.single (RealizationCell.vertex K v) (1 : R) ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0) := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => simp
  | @cons a b c hadj _ ih =>
    have h1 := sub_vertex_mem_range_boundary_zero_of_adj (K := K) R hadj
    have hsum := Submodule.add_mem _ h1 ih
    simpa [sub_add_sub_cancel] using hsum

private def componentMap {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] :
    TauCeti.OrderedSimplicialChain K R 0 →ₗ[R] (K.oneSkeleton.ConnectedComponent →₀ R) :=
  Finsupp.linearCombination R fun c : K.RealizationCell 0 ↦
    Finsupp.single (K.oneSkeleton.connectedComponentMk (c.vertexEmbedding 0)) (1 : R)

private lemma componentMap_surjective {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    Function.Surjective (componentMap K R) := by
  intro y
  induction y using Finsupp.induction with
  | zero => exact ⟨0, map_zero _⟩
  | @single_add C a y _ _ ihy =>
    obtain ⟨z, hz⟩ := ihy
    obtain ⟨v, hv⟩ := C.exists_rep
    have hv' : K.oneSkeleton.connectedComponentMk v = C := hv
    refine ⟨Finsupp.single (RealizationCell.vertex K v) a + z, ?_⟩
    rw [map_add, componentMap, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
      mul_one, ← componentMap, hz, RealizationCell.vertexEmbedding_vertex, hv']

private lemma ker_componentMap_eq_range_boundary {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    LinearMap.ker (componentMap K R) =
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0) := by
  classical
  apply le_antisymm
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    let g : K.RealizationCell 0 → K.oneSkeleton.ConnectedComponent := fun c ↦
      K.oneSkeleton.connectedComponentMk (c.vertexEmbedding 0)
    have hz_fiber : ∀ C : K.oneSkeleton.ConnectedComponent,
        (∑ c ∈ z.support with g c = C, z c) = 0 := fun C ↦ by
      have h0 := congrArg (fun f : K.oneSkeleton.ConnectedComponent →₀ R ↦ f C) hz
      rw [componentMap, Finsupp.linearCombination_apply, Finsupp.sum, sum_apply]
        at h0
      simp only [FunLike.coe_zero, Pi.zero_apply, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_apply] at h0
      simpa [g, Finsupp.sum, Finset.sum_filter, eq_comm] using h0
    have hdecomp : z = ∑ C ∈ z.support.image g,
        ∑ c ∈ z.support with g c = C,
          z c • (Finsupp.single c 1 -
            Finsupp.single (RealizationCell.vertex K C.out) (1 : R)) := by
      have hsub : ∀ C ∈ z.support.image g,
          ∑ c ∈ z.support with g c = C,
            z c • (Finsupp.single c 1 -
              Finsupp.single (RealizationCell.vertex K C.out) (1 : R)) =
            ∑ c ∈ z.support with g c = C, z c • Finsupp.single c (1 : R) := fun C _ ↦ by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        rw [hz_fiber C, zero_smul, sub_zero]
      have hzsum : ∑ c ∈ z.support, z c • Finsupp.single c (1 : R) = z := by
        conv_rhs => rw [← Finsupp.sum_single z]
        exact Finset.sum_congr rfl fun c _ ↦ by simp [Finsupp.smul_single]
      rw [Finset.sum_congr rfl hsub,
        Finset.sum_fiberwise_of_maps_to (fun c hc ↦ Finset.mem_image_of_mem g hc), hzsum]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun C _ ↦ Submodule.sum_mem _ fun c hc ↦ ?_
    refine Submodule.smul_mem _ _ ?_
    have hc_eq : g c = C := (Finset.mem_filter.mp hc).2
    have hreach : K.oneSkeleton.Reachable (c.vertexEmbedding 0) C.out :=
      SimpleGraph.ConnectedComponent.exact (hc_eq.trans C.out_eq.symm)
    simpa only [← c.eq_vertex] using sub_vertex_mem_range_boundary_zero_of_reachable R hreach
  · rw [LinearMap.range_le_ker_iff]
    refine Finsupp.lhom_ext' fun e ↦ LinearMap.ext_ring ?_
    have hadj : K.oneSkeleton.Adj (e.vertexEmbedding 1) (e.vertexEmbedding 0) := by
      rw [oneSkeleton_adj]
      refine ⟨(e.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)).ne', ?_⟩
      have hsub : ({e.vertexEmbedding 1, e.vertexEmbedding 0} : Finset ι) ⊆ e.val.val := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact e.vertexEmbedding_mem 1
        · rw [Finset.mem_singleton.mp hx]
          exact e.vertexEmbedding_mem 0
      exact K.isRelLowerSet_faces.mem_of_le e.val.property hsub (Finset.insert_nonempty _ _)
    have hcomp :
        ((componentMap K R).comp (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0))
            (Finsupp.single e (1 : R)) =
          Finsupp.single (K.oneSkeleton.connectedComponentMk (e.vertexEmbedding 1)) (1 : R) -
            Finsupp.single (K.oneSkeleton.connectedComponentMk (e.vertexEmbedding 0)) (1 : R) := by
      simp [LinearMap.comp_apply, componentMap, Fin.sum_univ_two, sub_eq_add_neg]
    rw [LinearMap.comp_apply, Finsupp.lsingle_apply, hcomp,
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable, sub_self]
    simp

/-- Canonical `R`-linear isomorphism between `K.SimplicialHomology R 0` and the free `R`-module on
the connected components of `K.oneSkeleton`. -/
def simplicialHomologyZeroLinearEquiv {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    K.SimplicialHomology R 0 ≃ₗ[R] (K.oneSkeleton.ConnectedComponent →₀ R) :=
  let eTop : (LinearMap.ker (K.orderedOutBoundary R 0) : Type (max u v)) ≃ₗ[R]
      TauCeti.OrderedSimplicialChain K R 0 :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, LinearMap.mem_ker.mpr rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (Submodule.Quotient.equiv _ (LinearMap.ker (componentMap K R)) eTop (by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eTop,
      LinearMap.coe_mk, AddHom.coe_mk, ker_componentMap_eq_range_boundary]
    exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy,
      fun hx ↦ ⟨⟨x, LinearMap.mem_ker.mpr rfl⟩, hx, rfl⟩⟩)).trans
    ((componentMap K R).quotKerEquivOfSurjective (componentMap_surjective K R))

/-- For a complex on a finite vertex type `ι`, the `0`-th Betti number equals the number of
connected components of its `1`-skeleton `K.oneSkeleton`. -/
theorem bettiNumber_zero_eq_natCard_connectedComponent {ι : Type u} [LinearOrder ι] [Finite ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] :
    K.bettiNumber 𝔽 0 = Nat.card K.oneSkeleton.ConnectedComponent := by
  have : Finite K.oneSkeleton.ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  let := Fintype.ofFinite K.oneSkeleton.ConnectedComponent
  rw [bettiNumber_def, (simplicialHomologyZeroLinearEquiv K 𝔽).finrank_eq,
    Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

/-- On a nonempty finite vertex type `ι`, the `0`-th ordinary and reduced Betti numbers are
related by `\tilde{β}_0(K; 𝔽) + 1 = β_0(K; 𝔽)`. -/
theorem reducedBettiNumber_zero_add_one {ι : Type u} [LinearOrder ι] [Nonempty ι] [Finite ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] :
    reducedBettiNumber K 𝔽 0 + 1 = K.bettiNumber 𝔽 0 := by
  let ε : (K.oneSkeleton.ConnectedComponent →₀ 𝔽) →ₗ[𝔽] 𝔽 :=
    Finsupp.linearCombination 𝔽 fun _ ↦ (1 : 𝔽)
  let evalUnit : (PUnit.{u + 1} →₀ 𝔽) →ₗ[𝔽] 𝔽 :=
    Finsupp.linearCombination 𝔽 fun _ ↦ (1 : 𝔽)
  have heval (f : PUnit.{u + 1} →₀ 𝔽) : evalUnit f = f PUnit.unit := by
    simp [evalUnit, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hε : ε.comp (componentMap K 𝔽) = evalUnit.comp (augmentedChainBoundary K 𝔽 0) := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp [ε, evalUnit, componentMap, augmentedChainBoundary_zero]
  have hcomp_ker : LinearMap.ker (augmentedChainBoundary K 𝔽 0) =
      (LinearMap.ker ε).comap (componentMap K 𝔽) := by
    ext (z : TauCeti.OrderedSimplicialChain K 𝔽 0)
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_ker]
    have hval := congrArg
      (fun φ : TauCeti.OrderedSimplicialChain K 𝔽 0 →ₗ[𝔽] 𝔽 ↦ φ z) hε
    simp only [LinearMap.comp_apply] at hval
    constructor
    · intro hz
      rw [hval, hz, map_zero]
    · intro hz
      refine Finsupp.ext fun u ↦ ?_
      rw [PUnit.eq_punit u, ← heval, ← hval, hz, zero_apply]
  let πker : LinearMap.ker (augmentedChainBoundary K 𝔽 0) →ₗ[𝔽] LinearMap.ker ε :=
    { toFun := fun z ↦ ⟨componentMap K 𝔽 z.val, by
        have hz : z.val ∈ (LinearMap.ker ε).comap (componentMap K 𝔽) := hcomp_ker ▸ z.property
        exact hz⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hπ_surj : Function.Surjective πker := by
    rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := componentMap_surjective K 𝔽 y
    have hz : z ∈ LinearMap.ker (augmentedChainBoundary K 𝔽 0) := by
      rw [hcomp_ker]
      exact hy
    exact ⟨⟨z, hz⟩, rfl⟩
  have hπ_ker : LinearMap.ker πker =
      (LinearMap.range (augmentedChainBoundary K 𝔽 1)).comap
        (LinearMap.ker (augmentedChainBoundary K 𝔽 0)).subtype := by
    ext ⟨z, hz⟩
    simp only [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero, LinearMap.coe_mk,
      AddHom.coe_mk, Submodule.mem_comap, Submodule.coe_subtype, augmentedChainBoundary_succ, πker]
    rw [← ker_componentMap_eq_range_boundary, LinearMap.mem_ker]
  let eRed : ReducedSimplicialHomology K 𝔽 0 ≃ₗ[𝔽] LinearMap.ker ε :=
    (reducedSimplicialHomologyEquivQuotient K 𝔽 0).trans
      ((Submodule.Quotient.equiv _ (LinearMap.ker πker) (LinearEquiv.refl 𝔽 _) (by
        rw [hπ_ker, LinearEquiv.refl_toLinearMap, Submodule.map_id])).trans
        (πker.quotKerEquivOfSurjective hπ_surj))
  have hsurj_ε : Function.Surjective ε := fun a ↦ by
    obtain ⟨v⟩ := ‹Nonempty ι›
    exact ⟨Finsupp.single (K.oneSkeleton.connectedComponentMk v) a, by simp [ε]⟩
  have hrange_ε : LinearMap.range ε = ⊤ := LinearMap.range_eq_top.mpr hsurj_ε
  have : Finite K.oneSkeleton.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  let := Fintype.ofFinite K.oneSkeleton.ConnectedComponent
  have hrank := LinearMap.finrank_range_add_finrank_ker ε
  rw [hrange_ε, finrank_top, Module.finrank_self, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, ← bettiNumber_zero_eq_natCard_connectedComponent K 𝔽,
    ← eRed.finrank_eq, ← reducedBettiNumber_def] at hrank
  omega

/-- On a nonempty finite vertex type `ι`, the number of connected components of `K.oneSkeleton`
equals `\tilde{β}_0(K; 𝔽) + 1`. -/
theorem natCard_connectedComponent_oneSkeleton_eq {ι : Type u} [Nonempty ι] [Finite ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] :
    Nat.card K.oneSkeleton.ConnectedComponent = orderFreeReducedBetti K 𝔽 0 + 1 := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [orderFreeReducedBetti_eq_reducedBettiNumber, reducedBettiNumber_zero_add_one,
    bettiNumber_zero_eq_natCard_connectedComponent]

end ConnectednessAndEulerPoincare

end PaperLib.AbstractSimplicialComplex

namespace PaperLib.SimpleGraph

/-- For a simple graph `G` on a nonempty finite vertex type `V`, the number of connected components
of the complement graph `Gᶜ` equals `\tilde{β}_0(G.\mathrm{indepComplex}; 𝔽) + 1`. -/
theorem natCard_connectedComponent_compl_eq {V : Type u} [Nonempty V] [Finite V]
    (G : _root_.SimpleGraph V) (𝔽 : Type v) [DivisionRing 𝔽] :
    Nat.card Gᶜ.ConnectedComponent =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti G.indepComplex 𝔽 0 + 1 := by
  rw [← G.oneSkeleton_indepComplex]
  exact PaperLib.AbstractSimplicialComplex.natCard_connectedComponent_oneSkeleton_eq
    G.indepComplex 𝔽

end PaperLib.SimpleGraph

namespace PaperLib.AbstractSimplicialComplex

section ReducedEulerPoincare

/-- Reduced simplicial Euler–Poincaré formula (bounded sum): for any finite abstract simplicial
complex `K` on a nonempty vertex type `ι` whose faces all have cardinality at most `d`,
`\tilde{χ}(K) = ∑_{n = 0}^{d - 1} (-1)^n \tilde{β}_n(K; 𝔽)`. -/
theorem reducedEulerChar_eq_sum_orderFreeReducedBetti {ι : Type u}
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] [Nonempty ι]
    (𝔽 : Type v) [DivisionRing 𝔽] {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.reducedEulerChar =
      ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (orderFreeReducedBetti K 𝔽 n : ℤ) := by
  have h1d : 1 ≤ d := by
    obtain ⟨v⟩ := ‹Nonempty ι›
    simpa using hd {v} (K.singleton_mem v)
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hfin : Finite ι := Finite.of_injective
    (fun v : ι ↦ (⟨{v}, K.singleton_mem v⟩ : TauCeti.SetLike.Face K))
    fun _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h)
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [K.reducedEulerChar_eq_sub_one, K.eulerChar_eq_sum_bettiNumber 𝔽 hd,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [orderFreeReducedBetti_eq_reducedBettiNumber, reducedBettiNumber_succ, pow_zero,
    one_mul, ← reducedBettiNumber_zero_add_one (K := K) 𝔽, Nat.cast_add, Nat.cast_one]
  ring

end ReducedEulerPoincare

/-! ### 4. Concrete witnesses on `Fin 3` and `Fin 2` -/

section Witnesses

/-- The hollow triangle `S¹₃ = standardSuccSimplexBoundary 1` on `Fin 3` has vanishing `0`-th
order-free reduced Betti number over any division ring `𝔽`. -/
theorem orderFreeReducedBetti_standardSuccSimplexBoundary_one_zero
    (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeReducedBetti (_root_.AbstractSimplicialComplex.standardSuccSimplexBoundary 1) 𝔽 0 =
      0 := by
  rw [orderFreeReducedBetti_eq_reducedBettiNumber]
  have h := reducedBettiNumber_zero_add_one
    (_root_.AbstractSimplicialComplex.standardSuccSimplexBoundary 1) 𝔽
  rw [_root_.AbstractSimplicialComplex.bettiNumber_standardSuccSimplexBoundary_one_zero] at h
  omega

/-- The hollow triangle `S¹₃ = standardSuccSimplexBoundary 1` on `Fin 3` has `1`-st order-free
reduced Betti number `1` over any division ring `𝔽`. -/
theorem orderFreeReducedBetti_standardSuccSimplexBoundary_one_one
    (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeReducedBetti (_root_.AbstractSimplicialComplex.standardSuccSimplexBoundary 1) 𝔽 1 =
      1 := by
  rw [orderFreeReducedBetti_eq_reducedBettiNumber, reducedBettiNumber_succ,
    _root_.AbstractSimplicialComplex.bettiNumber_standardSuccSimplexBoundary_one_one]

/-- The filled triangle `Δ²₃ = ⊤` on `Fin 3` has vanishing `1`-st order-free reduced Betti
number over any division ring `𝔽`. -/
theorem orderFreeReducedBetti_top_fin_three_one (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeReducedBetti (⊤ : _root_.AbstractSimplicialComplex (Fin 3)) 𝔽 1 = 0 :=
  orderFreeReducedBetti_eq_zero_of_cone (⊤ : _root_.AbstractSimplicialComplex (Fin 3)) 𝔽
    (v₀ := (0 : Fin 3))
    (fun _ _ ↦ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _)) 1

/-- The independence complex of the empty graph `⊥` on `Fin 2` has vanishing `0`-th order-free
reduced Betti number (its complement `⊤` is connected). -/
theorem orderFreeReducedBetti_indepComplex_bot_fin_two_zero (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeReducedBetti (⊥ : _root_.SimpleGraph (Fin 2)).indepComplex 𝔽 0 = 0 := by
  have h := PaperLib.SimpleGraph.natCard_connectedComponent_compl_eq
    (⊥ : _root_.SimpleGraph (Fin 2)) 𝔽
  have htop : (⊥ : _root_.SimpleGraph (Fin 2))ᶜ = ⊤ := compl_bot
  have hcard : Nat.card (⊤ : _root_.SimpleGraph (Fin 2)).ConnectedComponent = 1 :=
    _root_.SimpleGraph.card_connectedComponent_eq_one_iff.mpr _root_.SimpleGraph.connected_top
  rw [htop, hcard] at h
  omega

/-- The independence complex of the complete graph `⊤` on `Fin 2` has `0`-th order-free reduced
Betti number `1` (its complement `⊥` has two connected components). -/
theorem orderFreeReducedBetti_indepComplex_top_fin_two_zero (𝔽 : Type v) [DivisionRing 𝔽] :
    orderFreeReducedBetti (⊤ : _root_.SimpleGraph (Fin 2)).indepComplex 𝔽 0 = 1 := by
  have h := PaperLib.SimpleGraph.natCard_connectedComponent_compl_eq
    (⊤ : _root_.SimpleGraph (Fin 2)) 𝔽
  have hbot : (⊤ : _root_.SimpleGraph (Fin 2))ᶜ = ⊥ := compl_top
  have heq : (⊥ : _root_.SimpleGraph (Fin 2)).ConnectedComponent ≃ Fin 2 :=
    { toFun := Quot.lift id fun _ _ hr ↦ by
        obtain ⟨p⟩ := hr
        cases p with
        | nil => rfl
        | cons hadj _ => exact False.elim hadj
      invFun := (⊥ : _root_.SimpleGraph (Fin 2)).connectedComponentMk
      left_inv := fun c ↦ c.ind fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [hbot, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

end Witnesses

end PaperLib.AbstractSimplicialComplex

end
