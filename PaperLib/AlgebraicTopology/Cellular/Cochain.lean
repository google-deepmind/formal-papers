module

public import TauCeti.AlgebraicTopology.Cellular.Naturality
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field

/-!
# Cellular Cochains, Transpose Coboundary, Universal Coefficients, and Real Projective Cohomology

Dualizing `TauCeti.cellularChainComplex` of a relative CW complex `(C, D)` yields
`TauCeti.cellularCochainComplex` and `TauCeti.cellularCohomology`. Finite support of
`TauCeti.cellularBoundaryColumn` makes `TauCeti.cellularCoboundary` square-zero on `cell C n → M`,
identifying cellular cochains with `TauCeti.cellularCoordCochainComplex` and comparing cellular and
singular cohomology via Kronecker evaluation and universal coefficients, including `ℝPᴺ`.

## Main declarations

* `TauCeti.cellularCochainComplex`, `TauCeti.cellularCohomology`, `TauCeti.cellularCoboundary`,
  `TauCeti.cellularCochainComplexMap`, `TauCeti.cellularCohomologyMap`,
  `TauCeti.cellularCoordCochainComplex`, `TauCeti.cellularCochainComplexIsoCoord`,
  `TauCeti.cellularCohomologyCoordEquiv`.
* `TauCeti.projective_cellularChainGroup`, `TauCeti.projective_cellularChainComplex_X`,
  `TauCeti.cellularKronecker`, `TauCeti.cellularKroneckerEquivOfInjective`,
  `TauCeti.cellularKroneckerEquivOfProjectiveLT`, `TauCeti.cellularExtToCohomology`,
  `TauCeti.cellularKroneckerSection`, `TauCeti.cellularUniversalCoefficientEquiv`.
* `TauCeti.cellularSingularCohomologyZeroEquiv`, `TauCeti.cellularSingularCohomologyFieldEquiv`,
  `TauCeti.cellularSingularCohomologyEquivOfInjective`, `TauCeti.cellularSingularCohomologyEquiv`,
  `TauCeti.cellularSingularCohomologyEquivOfProjectiveLT`,
  `TauCeti.cellularSingularCohomologyEquivOfCWComplex`,
  `TauCeti.cellularSingularCohomologyEquivUniv`.
* `TauCeti.RealProjectiveSpace.cellularCochainComplex_d_eq_zero_of_two_eq_zero`,
  `TauCeti.RealProjectiveSpace.singularCohomologyEquivOfTwoEqZero`,
  `TauCeti.RealProjectiveSpace.isZero_singularCohomology_of_two_eq_zero_of_lt`,
  `TauCeti.RealProjectiveSpace.singularCohomologyIntZeroLinearEquiv`,
  `TauCeti.RealProjectiveSpace.singularCohomologyIntLinearEquivOfEven`,
  `TauCeti.RealProjectiveSpace.isZero_singularCohomology_int_of_odd`,
  `TauCeti.RealProjectiveSpace.singularCohomologyIntTopLinearEquivOfOdd`,
  `TauCeti.RealProjectiveSpace.isZero_singularCohomology_int_of_lt`,
  `TauCeti.RealProjectiveSpace.torsion_shift_realProjectiveSpace_two`.
-/

public section
noncomputable section

open CategoryTheory Limits Opposite Topology Topology.RelCWComplex HomologicalComplex Abelian

universe w v u

namespace TauCeti

section CochainComplex
variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  (R : A) (k : Type*) [Ring k] [Linear k A] (M : A)

/-- The cellular cochain complex `Hom_A(C_*^cell(C, D; R), M)` of `(C, D)` over `k`. -/
abbrev cellularCochainComplex : CochainComplex (ModuleCat.{v} k) ℕ :=
  (cellularChainComplex C R).linearYonedaObj k M

/-- Definitional unfolding of `TauCeti.cellularCochainComplex`. -/
lemma cellularCochainComplex_def :
    cellularCochainComplex C R k M = (cellularChainComplex C R).linearYonedaObj k M := (rfl)

/-- The coboundary of `TauCeti.cellularCochainComplex` acts by precomposition with the cellular
differential. -/
lemma cellularCochainComplex_d_apply (n m : ℕ) (g : (cellularCochainComplex C R k M).X n) :
    (cellularCochainComplex C R k M).d n m g = (cellularChainComplex C R).d m n ≫ g :=
  TauCeti.ChainComplex.linearYonedaObj_d_apply n m g

/-- The cellular cohomology `H_cell^n(C, D; R, M)` in degree `n` as a `k`-module. -/
abbrev cellularCohomology (n : ℕ) : ModuleCat.{v} k := (cellularCochainComplex C R k M).homology n

/-- Definitional unfolding of `TauCeti.cellularCohomology`. -/
lemma cellularCohomology_def (n : ℕ) :
    cellularCohomology C R k M n = (cellularCochainComplex C R k M).homology n := (rfl)

/-- In a degree `n` with no `n`-cells, the `n`-th cellular cochain module vanishes. -/
theorem isZero_cellularCochainComplex_X (n : ℕ) [IsEmpty (cell C n)] :
    IsZero ((cellularCochainComplex C R k M).X n) := by
  have hZ : IsZero ((cellularChainComplex C R).X n) :=
    cellularChainComplex_X C R n ▸ isZero_cellularChainGroup C n R
  exact @ModuleCat.isZero_of_subsingleton k _ ((cellularCochainComplex C R k M).X n) ⟨hZ.eq_of_src⟩

/-- In a degree `n` with no `n`-cells, the `n`-th cellular cohomology module vanishes. -/
theorem isZero_cellularCohomology_of_isEmpty_cell (n : ℕ) [IsEmpty (cell C n)] :
    IsZero (cellularCohomology C R k M n) :=
  IsZero.of_epi ((cellularCochainComplex C R k M).homologyπ n)
    (IsZero.of_mono ((cellularCochainComplex C R k M).iCycles n)
      (isZero_cellularCochainComplex_X C R k M n))

/-- For a finite-dimensional relative CW complex, cellular cohomology vanishes eventually. -/
theorem eventually_isZero_cellularCohomology [FiniteDimensional C] :
    ∀ᶠ n in Filter.atTop, IsZero (cellularCohomology C R k M n) :=
  FiniteDimensional.eventually_isEmpty_cell.mono fun n hn ↦
    have : IsEmpty (cell C n) := hn
    isZero_cellularCohomology_of_isEmpty_cell C R k M n

/-- When every `(n + 1)`-cell frontier lies in `skeletonLT C n`, coboundaries out of `n` vanish. -/
theorem cellularCochainComplex_d_eq_zero_of_cellFrontier_subset (n m : ℕ)
    [HasExactColimitsOfShape (Discrete (cell C (n + 1))) A]
    (h : ∀ j : cell C (n + 1), cellFrontier (n + 1) j ⊆ skeletonLT C n) :
    (cellularCochainComplex C R k M).d n m = 0 := by
  by_cases hnm : m = n + 1
  · subst hnm
    have hd : (cellularChainComplex C R).d (n + 1) n = 0 := by
      rw [cellularChainComplex_d, cellularDifferential_eq_zero_of_cellFrontier_subset C R n h,
        zero_comp, comp_zero]
    ext (φ : (cellularChainComplex C R).X n ⟶ M)
    exact (cellularCochainComplex_d_apply C R k M n (n + 1) φ).trans (by rw [hd, zero_comp]; rfl)
  · exact (cellularCochainComplex C R k M).shape n m (by simp [ComplexShape.up_Rel, Ne.symm hnm])
end CochainComplex

section CellularMap
variable {X Y Z : Type w} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Z] [T2Space Z] {D : Set X} {E : Set Y} {F : Set Z}
  (C : Set X) [RelCWComplex C D] (C' : Set Y) [RelCWComplex C' E] (C'' : Set Z) [RelCWComplex C'' F]
  {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)
  {g : TopCat.of C' ⟶ TopCat.of C''} (hg : IsCellular C' C'' g)
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  (R : A) (k : Type*) [Ring k] [Linear k A] (M : A)

/-- Contravariant cochain map induced by a cellular map `f : C ⟶ C'`. -/
def cellularCochainComplexMap : cellularCochainComplex C' R k M ⟶ cellularCochainComplex C R k M :=
  (TauCeti.ChainComplex.linearYonedaFunctor k M).map (cellularChainComplexMap C C' hf R).op

/-- Definitional unfolding of `TauCeti.cellularCochainComplexMap`. -/
lemma cellularCochainComplexMap_def : cellularCochainComplexMap C C' hf R k M =
    (TauCeti.ChainComplex.linearYonedaFunctor k M).map (cellularChainComplexMap C C' hf R).op :=
  (rfl)

/-- Pointwise evaluation of `TauCeti.cellularCochainComplexMap` in degree `n`. -/
@[simp]
lemma cellularCochainComplexMap_f_apply (n : ℕ)
    (φ : (cellularCochainComplex C' R k M).X n) :
    (cellularCochainComplexMap C C' hf R k M).f n φ =
      (cellularChainComplexMap C C' hf R).f n ≫ φ := (rfl)

/-- The identity cellular map induces the identity on `TauCeti.cellularCochainComplex`. -/
@[simp]
lemma cellularCochainComplexMap_id :
    cellularCochainComplexMap C C (isCellular_id C) R k M = 𝟙 _ := by
  rw [cellularCochainComplexMap_def, cellularChainComplexMap_id, op_id,
    CategoryTheory.Functor.map_id]; rfl

/-- Contravariant functoriality of `TauCeti.cellularCochainComplexMap` under composition of
cellular maps. -/
@[reassoc]
lemma cellularCochainComplexMap_comp :
    cellularCochainComplexMap C C'' (IsCellular.comp C C' hf hg) R k M =
      cellularCochainComplexMap C' C'' hg R k M ≫ cellularCochainComplexMap C C' hf R k M := by
  rw [cellularCochainComplexMap_def, cellularCochainComplexMap_def, cellularCochainComplexMap_def,
    cellularChainComplexMap_comp C C' hf C'' hg R, op_comp, CategoryTheory.Functor.map_comp]; rfl

/-- Contravariant cellular cohomology map induced by a cellular map `f : C ⟶ C'`. -/
def cellularCohomologyMap (n : ℕ) : cellularCohomology C' R k M n ⟶ cellularCohomology C R k M n :=
  homologyMap (cellularCochainComplexMap C C' hf R k M) n

/-- Definitional unfolding of `TauCeti.cellularCohomologyMap`. -/
lemma cellularCohomologyMap_def (n : ℕ) : cellularCohomologyMap C C' hf R k M n =
    homologyMap (cellularCochainComplexMap C C' hf R k M) n := (rfl)

/-- The identity cellular map induces the identity on `TauCeti.cellularCohomology`. -/
@[simp]
lemma cellularCohomologyMap_id (n : ℕ) :
    cellularCohomologyMap C C (isCellular_id C) R k M n = 𝟙 _ := by
  rw [cellularCohomologyMap_def, cellularCochainComplexMap_id, homologyMap_id]

/-- Contravariant functoriality of `TauCeti.cellularCohomologyMap` under composition of cellular
maps. -/
@[reassoc]
lemma cellularCohomologyMap_comp (n : ℕ) :
    cellularCohomologyMap C C'' (IsCellular.comp C C' hf hg) R k M n =
      cellularCohomologyMap C' C'' hg R k M n ≫ cellularCohomologyMap C C' hf R k M n := by
  rw [cellularCohomologyMap_def, cellularCohomologyMap_def, cellularCohomologyMap_def,
    cellularCochainComplexMap_comp C C' C'' hf hg R k M, homologyMap_comp]
end CellularMap

section CoordinateComplex
variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  (R : Type w) [Ring R] (k : Type*) [Ring k]
  (M : Type*) [AddCommGroup M] [Module R M] [Module k M] [SMulCommClass R k M]

/-- Coordinate cellular coboundary `(cell C n → M) →ₗ[k] (cell C (n + 1) → M)` given by
`∑ i ∈ (cellularBoundaryColumn C R n j).support, cellularIncidence C R n i j • φ i`. -/
def cellularCoboundary (n : ℕ) : (cell C n → M) →ₗ[k] (cell C (n + 1) → M) where
  toFun φ j := ∑ i ∈ (cellularBoundaryColumn C R n j).support, cellularIncidence C R n i j • φ i
  map_add' φ ψ := by ext j; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    ext j; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm (cellularIncidence C R n i j) c (φ i)

/-- Definitional unfolding of `TauCeti.cellularCoboundary`. -/
lemma cellularCoboundary_def (n : ℕ) (φ : cell C n → M) : cellularCoboundary C R k M n φ =
    fun j ↦ ∑ i ∈ (cellularBoundaryColumn C R n j).support, cellularIncidence C R n i j • φ i :=
  (rfl)

/-- Pointwise evaluation of `TauCeti.cellularCoboundary` on an `(n + 1)`-cell `j`. -/
@[simp, grind =]
lemma cellularCoboundary_apply (n : ℕ) (φ : cell C n → M) (j : cell C (n + 1)) :
    cellularCoboundary C R k M n φ j =
      ∑ i ∈ (cellularBoundaryColumn C R n j).support, cellularIncidence C R n i j • φ i := (rfl)

/-- On `Pi.single i m`, `cellularCoboundary` evaluates to `cellularIncidence C R n i j • m`. -/
lemma cellularCoboundary_single (n : ℕ) [DecidableEq (cell C n)] (i : cell C n) (m : M)
    (j : cell C (n + 1)) :
    cellularCoboundary C R k M n (Pi.single i m) j = cellularIncidence C R n i j • m := by
  rw [cellularCoboundary_apply]
  refine (Finset.sum_eq_single i (fun i' _ hi' ↦ ?_) (fun hi ↦ ?_)).trans
    (by rw [Pi.single_eq_same])
  · rw [Pi.single_eq_of_ne hi', smul_zero]
  · have h0 : cellularIncidence C R n i j = 0 := by
      rw [← cellularBoundaryColumn_apply]; exact Finsupp.notMem_support_iff.mp hi
    rw [Pi.single_eq_same, h0, zero_smul]

/-- Consecutive coordinate cellular coboundaries compose to zero without finiteness assumptions. -/
@[simp] theorem cellularCoboundary_comp_cellularCoboundary (n : ℕ) :
    (cellularCoboundary C R k M (n + 1)).comp (cellularCoboundary C R k M n) = 0 := by
  classical
  ext φ j
  simp only [LinearMap.comp_apply, cellularCoboundary_apply, LinearMap.zero_apply, Pi.zero_apply]
  set S₁ := (cellularBoundaryColumn C R (n + 1) j).support
  set S₀ := S₁.biUnion fun i ↦ (cellularBoundaryColumn C R n i).support
  have hinner (i : cell C (n + 1)) (hi : i ∈ S₁) :
      ∑ l ∈ (cellularBoundaryColumn C R n i).support, cellularIncidence C R n l i • φ l =
        ∑ l ∈ S₀, cellularIncidence C R n l i • φ l :=
    Finset.sum_subset
      (Finset.subset_biUnion_of_mem (fun i' ↦ (cellularBoundaryColumn C R n i').support) hi)
      fun l _ hl ↦ by
        have h0 : cellularIncidence C R n l i = 0 := by
          rw [← cellularBoundaryColumn_apply]; exact Finsupp.notMem_support_iff.mp hl
        rw [h0, zero_smul]
  calc
    ∑ i ∈ S₁, cellularIncidence C R (n + 1) i j •
        ∑ l ∈ (cellularBoundaryColumn C R n i).support, cellularIncidence C R n l i • φ l
      = ∑ i ∈ S₁, ∑ l ∈ S₀,
          (cellularIncidence C R (n + 1) i j * cellularIncidence C R n l i) • φ l :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hinner i hi, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
    _ = ∑ l ∈ S₀,
          (∑ i ∈ S₁, cellularIncidence C R (n + 1) i j * cellularIncidence C R n l i) • φ l := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_smul).symm
    _ = 0 := Finset.sum_eq_zero fun l _ ↦ by rw [sum_cellularIncidence_mul C R n l j, zero_smul]

/-- Applying two consecutive coordinate cellular coboundaries to any cochain `φ` gives zero. -/
@[simp]
lemma cellularCoboundary_cellularCoboundary_apply (n : ℕ) (φ : cell C n → M) :
    cellularCoboundary C R k M (n + 1) (cellularCoboundary C R k M n φ) = 0 :=
  LinearMap.congr_fun (cellularCoboundary_comp_cellularCoboundary C R k M n) φ

/-- When `M = R`, `cellularCoboundary` vanishes iff all degree-`n` incidence coefficients vanish. -/
@[simp] theorem cellularCoboundary_self_eq_zero_iff [Module k R] [SMulCommClass R k R] (n : ℕ) :
    cellularCoboundary C R k R n = 0 ↔
      ∀ (i : cell C n) (j : cell C (n + 1)), cellularIncidence C R n i j = 0 := by
  classical
  refine ⟨fun h i j ↦ ?_, fun h ↦ by ext φ j; simp [cellularCoboundary_apply, h]⟩
  have hij := congrFun (LinearMap.congr_fun h (Pi.single i (1 : R))) j
  rwa [cellularCoboundary_single, smul_eq_mul, mul_one, LinearMap.zero_apply, Pi.zero_apply] at hij

/-- The `ℕ`-graded coordinate cochain complex `C_coord^*(C, D; R, k, M)` on `cell C n → M`. -/
def cellularCoordCochainComplex : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k (cell C n → M))
    (fun n ↦ ModuleCat.ofHom (cellularCoboundary C R k M n)) fun n ↦ by
      ext φ j; exact congrFun (cellularCoboundary_cellularCoboundary_apply C R k M n φ) j

/-- The degree-`n` module of `TauCeti.cellularCoordCochainComplex` is `cell C n → M`. -/
@[simp]
lemma cellularCoordCochainComplex_X (n : ℕ) :
    (cellularCoordCochainComplex C R k M).X n = ModuleCat.of k (cell C n → M) := (rfl)

/-- The coboundary of `TauCeti.cellularCoordCochainComplex` from degree `n` to `n + 1` is
`TauCeti.cellularCoboundary`. -/
@[simp]
lemma cellularCoordCochainComplex_d (n : ℕ) :
    (cellularCoordCochainComplex C R k M).d n (n + 1) =
      eqToHom (cellularCoordCochainComplex_X C R k M n) ≫
        ModuleCat.ofHom (cellularCoboundary C R k M n) ≫
          eqToHom (cellularCoordCochainComplex_X C R k M (n + 1)).symm := by
  exact (CochainComplex.of_d (fun m ↦ ModuleCat.of k (cell C m → M))
    (fun m ↦ ModuleCat.ofHom (cellularCoboundary C R k M m)) n).trans <| by
    change ModuleCat.ofHom _ = 𝟙 _ ≫ ModuleCat.ofHom _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
end CoordinateComplex

section CoordIso
variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  (k : Type w) [CommRing k] (M : ModuleCat.{w} k)
private def cellularCochainTermCoordEquiv (n : ℕ) :
    ((cellularCochainComplex C (ModuleCat.of k k) k M).X n) ≃ₗ[k] (cell C n → M) :=
  Linear.homCongr k (eqToIso (cellularChainComplex_X C (ModuleCat.of k k) n)) (Iso.refl M) ≪≫ₗ
    ModuleCat.homLinearEquiv ≪≫ₗ ((cellularChainBasis C k n).constr k).symm

private lemma cellularCochainTermCoordEquiv_comm_d (n : ℕ)
    (f : (cellularCochainComplex C (ModuleCat.of k k) k M).X n) :
    cellularCochainTermCoordEquiv C k M (n + 1)
        ((cellularCochainComplex C (ModuleCat.of k k) k M).d n (n + 1) f) =
      cellularCoboundary C k k M n (cellularCochainTermCoordEquiv C k M n f) := by
  ext j
  obtain ⟨g, rfl⟩ : ∃ g : (cellularChainComplex C (ModuleCat.of k k)).X n ⟶ M, g = f := ⟨f, rfl⟩
  have hcomp : eqToHom (cellularChainComplex_X C (ModuleCat.of k k) (n + 1)).symm ≫
      ((eqToHom (cellularChainComplex_X C (ModuleCat.of k k) (n + 1)) ≫
        cellularDifferential C (ModuleCat.of k k) n ≫
          eqToHom (cellularChainComplex_X C (ModuleCat.of k k) n).symm) ≫ g) =
      cellularDifferential C (ModuleCat.of k k) n ≫
        (eqToHom (cellularChainComplex_X C (ModuleCat.of k k) n).symm ≫ g) := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  change (eqToHom (cellularChainComplex_X C (ModuleCat.of k k) (n + 1)).symm ≫
    ((cellularChainComplex C (ModuleCat.of k k)).d (n + 1) n ≫ g))
      (cellularChainBasis C k (n + 1) j) = _
  rw [cellularChainComplex_d]
  refine (ConcreteCategory.congr_hom hcomp (cellularChainBasis C k (n + 1) j)).trans ?_
  rw [ConcreteCategory.comp_apply, cellularDifferential_basis, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, cellularBoundaryColumn_apply]; rfl

/-- Evaluation on `cellularChainBasis` identifies `cellularCochainComplex` with
`cellularCoordCochainComplex` over any commutative ring `k`. -/
def cellularCochainComplexIsoCoord :
    cellularCochainComplex C (ModuleCat.of k k) k M ≅ cellularCoordCochainComplex C k k M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (cellularCochainTermCoordEquiv C k M n).toModuleIso ≪≫
      eqToIso (cellularCoordCochainComplex_X C k k M n).symm)
    fun n m hnm ↦ by
      simp only [ComplexShape.up_Rel] at hnm; subst hnm; rw [cellularCoordCochainComplex_d]
      simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      ext f; exact congrArg (eqToHom (cellularCoordCochainComplex_X C k k M (n + 1)).symm)
        (cellularCochainTermCoordEquiv_comm_d C k M n f).symm

/-- The forward component of `TauCeti.cellularCochainComplexIsoCoord` evaluates a cellular cochain
on each cellular basis vector `cellularChainBasis C k n i`. -/
@[simp]
lemma cellularCochainComplexIsoCoord_hom_f_apply (n : ℕ)
    (f : (cellularCochainComplex C (ModuleCat.of k k) k M).X n) (i : cell C n) :
    eqToHom (cellularCoordCochainComplex_X C k k M n)
        ((cellularCochainComplexIsoCoord C k M).hom.f n f) i =
      (eqToHom (cellularChainComplex_X C (ModuleCat.of k k) n).symm ≫ f)
        (cellularChainBasis C k n i) := by
  have hcomp : (cellularCochainComplexIsoCoord C k M).hom.f n ≫
      eqToHom (cellularCoordCochainComplex_X C k k M n) =
      (cellularCochainTermCoordEquiv C k M n).toModuleIso.hom := by
    simp [cellularCochainComplexIsoCoord]
  exact congrFun ((ConcreteCategory.comp_apply _ _ f).symm.trans
    (ConcreteCategory.congr_hom hcomp f)) i

/-- The inverse component of `TauCeti.cellularCochainComplexIsoCoord` extends a coordinate cochain
by `k`-linearity on `cellularChainBasis C k n`. -/
@[simp]
lemma cellularCochainComplexIsoCoord_inv_f_apply (n : ℕ)
    (φ : (cellularCoordCochainComplex C k k M).X n) :
    ((cellularCochainComplexIsoCoord C k M).inv.f n φ :
      (cellularChainComplex C (ModuleCat.of k k)).X n ⟶ M) =
      eqToHom (cellularChainComplex_X C (ModuleCat.of k k) n) ≫
        ModuleCat.ofHom (X := cellularChainGroup (A := ModuleCat.{w} k) C (ModuleCat.of k k) n)
          (Y := M) ((cellularChainBasis C k n).constr k
            (eqToHom (cellularCoordCochainComplex_X C k k M n) φ)) := by
  have hcomp : (cellularCochainComplexIsoCoord C k M).inv.f n =
      eqToHom (cellularCoordCochainComplex_X C k k M n) ≫
        (cellularCochainTermCoordEquiv C k M n).toModuleIso.inv := by
    simp [cellularCochainComplexIsoCoord]
  exact (ConcreteCategory.congr_hom hcomp φ).trans (Category.comp_id _).symm

/-- `k`-linear equivalence between cellular cohomology and coordinate cohomology. -/
def cellularCohomologyCoordEquiv (n : ℕ) :
    cellularCohomology C (ModuleCat.of k k) k M n ≃ₗ[k]
      (cellularCoordCochainComplex C k k M).homology n :=
  ((homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℕ) n).mapIso
    (cellularCochainComplexIsoCoord C k M)).toLinearEquiv

/-- Definitional unfolding of `TauCeti.cellularCohomologyCoordEquiv`. -/
lemma cellularCohomologyCoordEquiv_def (n : ℕ) : cellularCohomologyCoordEquiv C k M n =
    ((homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℕ) n).mapIso
      (cellularCochainComplexIsoCoord C k M)).toLinearEquiv := (rfl)
end CoordIso

section CellularKronecker
variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  (R : A) (k : Type*) [Ring k] [Linear k A] (M : A)

/-- Cellular Kronecker evaluation `H_cell^n(C, D; R, M) →ₗ[k] (H_n(C_*^cell(C, D; R)) ⟶ M)`. -/
def cellularKronecker (n : ℕ) :
    cellularCohomology C R k M n →ₗ[k] ((cellularChainComplex C R).homology n ⟶ M) :=
  TauCeti.ChainComplex.kronecker k (cellularChainComplex C R) M n

/-- Definitional unfolding of `TauCeti.cellularKronecker`. -/
lemma cellularKronecker_def (n : ℕ) :
    cellularKronecker C R k M n = TauCeti.ChainComplex.kronecker k (cellularChainComplex C R) M n :=
  (rfl)

/-- Evaluation of `TauCeti.cellularKronecker` on a cellular cocycle class factors through the cycle
inclusions of the cellular chain and cochain complexes. -/
@[simp, reassoc]
lemma cellularKronecker_homologyπ (n : ℕ)
    (φ : (cellularCochainComplex C R k M).cycles n) :
    (cellularChainComplex C R).homologyπ n ≫
        cellularKronecker C R k M n ((cellularCochainComplex C R k M).homologyπ n φ) =
      (cellularChainComplex C R).iCycles n ≫ (cellularCochainComplex C R k M).iCycles n φ :=
  TauCeti.ChainComplex.kronecker_homologyπ n φ

/-- Naturality of `TauCeti.cellularKronecker` under cellular maps `f : C ⟶ C'`. -/
lemma cellularKronecker_naturality {Y : Type w} [TopologicalSpace Y] [T2Space Y] {E : Set Y}
    (C' : Set Y) [RelCWComplex C' E] {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)
    (n : ℕ) (α : cellularCohomology C' R k M n) :
    cellularKronecker C R k M n (cellularCohomologyMap C C' hf R k M n α) =
      homologyMap (cellularChainComplexMap C C' hf R) n ≫ cellularKronecker C' R k M n α :=
  TauCeti.ChainComplex.kronecker_naturality (cellularChainComplexMap C C' hf R) n α

/-- Naturality of `TauCeti.cellularKronecker` under coefficient morphisms `g : M ⟶ M'`. -/
lemma cellularKronecker_coefficient_naturality {M' : A} (g : M ⟶ M') (n : ℕ)
    (α : cellularCohomology C R k M n) :
    cellularKronecker C R k M' n
        (homologyMap ((cellularChainComplex C R).linearYonedaObjMap k g) n α) =
      cellularKronecker C R k M n α ≫ g :=
  TauCeti.ChainComplex.kronecker_coefficient_naturality g n α

/-- In degree `0`, `TauCeti.cellularKronecker` is unconditionally bijective. -/
theorem cellularKronecker_bijective_zero : Function.Bijective (cellularKronecker C R k M 0) :=
  TauCeti.ChainComplex.kronecker_bijective_of_isIso 0

/-- For an injective target `M`, `TauCeti.cellularKronecker` is a `k`-linear equivalence. -/
def cellularKroneckerEquivOfInjective [Injective M] (n : ℕ) :
    cellularCohomology C R k M n ≃ₗ[k] ((cellularChainComplex C R).homology n ⟶ M) :=
  TauCeti.ChainComplex.kroneckerEquiv k (cellularChainComplex C R) M n

/-- Applying `TauCeti.cellularKroneckerEquivOfInjective` agrees with `TauCeti.cellularKronecker`. -/
@[simp]
lemma cellularKroneckerEquivOfInjective_apply [Injective M] (n : ℕ)
    (α : cellularCohomology C R k M n) :
    cellularKroneckerEquivOfInjective C R k M n α = cellularKronecker C R k M n α :=
  TauCeti.ChainComplex.kroneckerEquiv_apply n α
end CellularKronecker

section CellularProjectiveLT
variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {k : Type w} [CommRing k] (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- Bijectivity of `cellularKronecker` when cellular homology is projective below `n`. -/
theorem cellularKronecker_bijective_of_projective_lt (n : ℕ)
    (h : ∀ j < n, Projective ((cellularChainComplex C R).homology j)) :
    Function.Bijective (cellularKronecker C R k M n) :=
  have : ∀ m, Projective ((cellularChainComplex C R).X m) :=
    fun m ↦ projective_cellularChainComplex_X C R m
  TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt n h

/-- `k`-linear Kronecker equivalence when cellular homology is projective below `n`. -/
def cellularKroneckerEquivOfProjectiveLT (n : ℕ)
    (h : ∀ j < n, Projective ((cellularChainComplex C R).homology j)) :
    cellularCohomology C R k M n ≃ₗ[k] ((cellularChainComplex C R).homology n ⟶ M) :=
  LinearEquiv.ofBijective (cellularKronecker C R k M n)
    (cellularKronecker_bijective_of_projective_lt C R M n h)

/-- Applying `TauCeti.cellularKroneckerEquivOfProjectiveLT` agrees with
`TauCeti.cellularKronecker`. -/
@[simp]
lemma cellularKroneckerEquivOfProjectiveLT_apply (n : ℕ)
    (h : ∀ j < n, Projective ((cellularChainComplex C R).homology j))
    (α : cellularCohomology C R k M n) :
    cellularKroneckerEquivOfProjectiveLT C R M n h α = cellularKronecker C R k M n α := (rfl)
end CellularProjectiveLT

section CellularUniversalCoefficient
variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {k : Type w} [CommRing k] [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
  (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- Universal coefficient inclusion into `H_cell^{n+1}(C, D; R, M)` over a hereditary ring `k`. -/
def cellularExtToCohomology (n : ℕ) :
    Ext.{w} ((cellularChainComplex C R).homology n) M 1 →ₗ[k] cellularCohomology C R k M (n + 1) :=
  TauCeti.ChainComplex.extToHomology k (cellularChainComplex C R) M (n + 1) n

/-- Definitional unfolding of `TauCeti.cellularExtToCohomology`. -/
lemma cellularExtToCohomology_def (n : ℕ) : cellularExtToCohomology C R M n =
    TauCeti.ChainComplex.extToHomology k (cellularChainComplex C R) M (n + 1) n := (rfl)

/-- Injectivity of `TauCeti.cellularExtToCohomology` over a hereditary commutative ring `k`. -/
theorem cellularExtToCohomology_injective (n : ℕ) :
    Function.Injective (cellularExtToCohomology C R M n) :=
  TauCeti.ChainComplex.extToHomology_injective rfl

/-- Exactness at `H_cell^{n+1}(C, D; R, M)` of the cellular universal coefficient sequence. -/
theorem exact_cellularExtToCohomology_cellularKronecker (n : ℕ) :
    Function.Exact (cellularExtToCohomology C R M n) (cellularKronecker C R k M (n + 1)) :=
  TauCeti.ChainComplex.exact_extToHomology_kronecker rfl

/-- `k`-linear section splitting `TauCeti.cellularKronecker` over a hereditary ring `k`. -/
def cellularKroneckerSection (n : ℕ) :
    ((cellularChainComplex C R).homology n ⟶ M) →ₗ[k] cellularCohomology C R k M n :=
  TauCeti.ChainComplex.kroneckerSection k (cellularChainComplex C R) M n

/-- Definitional unfolding of `TauCeti.cellularKroneckerSection`. -/
lemma cellularKroneckerSection_def (n : ℕ) : cellularKroneckerSection C R M n =
    TauCeti.ChainComplex.kroneckerSection k (cellularChainComplex C R) M n := (rfl)

/-- `TauCeti.cellularKroneckerSection` is a right inverse to `TauCeti.cellularKronecker`. -/
@[simp]
lemma cellularKronecker_cellularKroneckerSection (n : ℕ)
    (g : (cellularChainComplex C R).homology n ⟶ M) :
    cellularKronecker C R k M n (cellularKroneckerSection C R M n g) = g :=
  TauCeti.ChainComplex.kronecker_kroneckerSection (X := cellularChainComplex C R) n g

/-- Surjectivity of `TauCeti.cellularKronecker` over a hereditary commutative ring `k`. -/
theorem cellularKronecker_surjective (n : ℕ) : Function.Surjective (cellularKronecker C R k M n) :=
  fun g ↦ ⟨cellularKroneckerSection C R M n g, cellularKronecker_cellularKroneckerSection C R M n g⟩

/-- Split universal coefficient decomposition of `H_cell^{n+1}(C, D; R, M)` over hereditary `k`. -/
def cellularUniversalCoefficientEquiv (n : ℕ) :
    cellularCohomology C R k M (n + 1) ≃ₗ[k]
      Ext.{w} ((cellularChainComplex C R).homology n) M 1 ×
        ((cellularChainComplex C R).homology (n + 1) ⟶ M) :=
  ((exact_cellularExtToCohomology_cellularKronecker C R M n).splitSurjectiveEquiv
    (cellularExtToCohomology_injective C R M n)
    ⟨cellularKroneckerSection C R M (n + 1),
      LinearMap.ext (cellularKronecker_cellularKroneckerSection C R M (n + 1))⟩).val

/-- On the first summand `(e, 0)`, the inverse of `TauCeti.cellularUniversalCoefficientEquiv` is
`TauCeti.cellularExtToCohomology`. -/
@[simp]
lemma cellularUniversalCoefficientEquiv_symm_inl (n : ℕ)
    (e : Ext.{w} ((cellularChainComplex C R).homology n) M 1) :
    (cellularUniversalCoefficientEquiv C R M n).symm (e, 0) = cellularExtToCohomology C R M n e :=
  (LinearMap.congr_fun
    ((exact_cellularExtToCohomology_cellularKronecker C R M n).splitSurjectiveEquiv
      (cellularExtToCohomology_injective C R M n) _).property.left e).symm

/-- The second coordinate of `TauCeti.cellularUniversalCoefficientEquiv` is
`TauCeti.cellularKronecker`. -/
@[simp]
lemma cellularUniversalCoefficientEquiv_apply_snd (n : ℕ)
    (x : cellularCohomology C R k M (n + 1)) :
    (cellularUniversalCoefficientEquiv C R M n x).2 = cellularKronecker C R k M (n + 1) x :=
  (LinearMap.congr_fun
    ((exact_cellularExtToCohomology_cellularKronecker C R M n).splitSurjectiveEquiv
      (cellularExtToCohomology_injective C R M n) _).property.right x).symm

/-- Naturality of `TauCeti.cellularExtToCohomology` under cellular maps `f : C ⟶ C'`. -/
lemma cellularExtToCohomology_naturality {Y : Type w} [TopologicalSpace Y] [T2Space Y] {E : Set Y}
    (C' : Set Y) [RelCWComplex C' E] {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)
    (n : ℕ) (e : Ext.{w} ((cellularChainComplex C' R).homology n) M 1) :
    cellularExtToCohomology C R M n
        ((Ext.mk₀ (homologyMap (cellularChainComplexMap C C' hf R) n)).comp e (zero_add 1)) =
      cellularCohomologyMap C C' hf R k M (n + 1) (cellularExtToCohomology C' R M n e) :=
  TauCeti.ChainComplex.extToHomology_naturality (cellularChainComplexMap C C' hf R) (n + 1) n e

/-- Naturality of `TauCeti.cellularExtToCohomology` under coefficient morphisms `g : M ⟶ M'`. -/
lemma cellularExtToCohomology_coefficient_naturality {M' : ModuleCat.{w} k} (g : M ⟶ M') (n : ℕ)
    (e : Ext.{w} ((cellularChainComplex C R).homology n) M 1) :
    cellularExtToCohomology C R M' n (e.comp (Ext.mk₀ g) (add_zero 1)) =
      homologyMap ((cellularChainComplex C R).linearYonedaObjMap k g) (n + 1)
        (cellularExtToCohomology C R M n e) :=
  TauCeti.ChainComplex.extToHomology_coefficient_naturality g (n + 1) n e
end CellularUniversalCoefficient

section CellularSingularComparison
variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
private def cellularSingularEquivAux {k : Type w} [CommRing k] (R M : ModuleCat.{w} k) (n : ℕ)
    (hC : Function.Bijective (cellularKronecker C R k M n))
    (hS : Function.Bijective ((complexBasePair C).singularKronecker (R := R) (M := M) k n)) :
    cellularCohomology C R k M n ≃ₗ[k] (complexBasePair C).singularCohomology R k M n :=
  LinearEquiv.ofBijective (cellularKronecker C R k M n) hC ≪≫ₗ
    Linear.homCongr k (cellularSingularHomologyIso C R n) (Iso.refl M) ≪≫ₗ
    (LinearEquiv.ofBijective ((complexBasePair C).singularKronecker k n) hS).symm

private lemma singularKronecker_cellularSingularEquivAux {k : Type w} [CommRing k]
    (R M : ModuleCat.{w} k) (n : ℕ) (hC : Function.Bijective (cellularKronecker C R k M n))
    (hS : Function.Bijective ((complexBasePair C).singularKronecker (R := R) (M := M) k n))
    (α : cellularCohomology C R k M n) :
    (complexBasePair C).singularKronecker k n (cellularSingularEquivAux C R M n hC hS α) =
      (cellularSingularHomologyIso C R n).inv ≫ cellularKronecker C R k M n α := by
  simp only [cellularSingularEquivAux, LinearEquiv.trans_apply]
  have hsymm := LinearEquiv.apply_symm_apply
    (LinearEquiv.ofBijective ((complexBasePair C).singularKronecker k n) hS)
    ((Linear.homCongr k (cellularSingularHomologyIso C R n) (Iso.refl M))
      (LinearEquiv.ofBijective (cellularKronecker C R k M n) hC α))
  exact hsymm.trans (by rw [Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]; rfl)

private lemma cellularSingularEquivAux_naturality {Y : Type w} [TopologicalSpace Y] [T2Space Y]
    {E : Set Y} (C' : Set Y) [RelCWComplex C' E] {f : TopCat.of C ⟶ TopCat.of C'}
    (hf : IsCellular C C' f) {k : Type w} [CommRing k] (R M : ModuleCat.{w} k) (n : ℕ)
    (hC : Function.Bijective (cellularKronecker C R k M n))
    (hS : Function.Bijective ((complexBasePair C).singularKronecker (R := R) (M := M) k n))
    (hC' : Function.Bijective (cellularKronecker C' R k M n))
    (hS' : Function.Bijective ((complexBasePair C').singularKronecker (R := R) (M := M) k n))
    (α : cellularCohomology C' R k M n) :
    cellularSingularEquivAux C R M n hC hS (cellularCohomologyMap C C' hf R k M n α) =
      TopPair.singularCohomologyMap (complexBasePairMap C C' hf) n
        (cellularSingularEquivAux C' R M n hC' hS' α) :=
  hS.1 <| by
    rw [singularKronecker_cellularSingularEquivAux, TopPair.singularKronecker_naturality,
      singularKronecker_cellularSingularEquivAux, cellularKronecker_naturality,
      cellularSingularHomologyIso_inv_naturality_assoc]

/-- **Degree-zero cellular–singular cohomology comparison**: `H_cell^0 ≃ₗ[k] H^0` over any `k`. -/
def cellularSingularCohomologyZeroEquiv {k : Type w} [CommRing k] (R M : ModuleCat.{w} k) :
    cellularCohomology C R k M 0 ≃ₗ[k] (complexBasePair C).singularCohomology R k M 0 :=
  cellularSingularEquivAux C R M 0 (cellularKronecker_bijective_zero C R k M) (by
    rw [TopPair.singularKronecker_def (complexBasePair C) (R := R) (M := M) k 0]
    exact TauCeti.ChainComplex.kronecker_bijective_of_isIso 0)

/-- Compatibility of `TauCeti.cellularSingularCohomologyZeroEquiv` with the singular and cellular
Kronecker pairings in degree `0`. -/
@[simp]
lemma singularKronecker_cellularSingularCohomologyZeroEquiv {k : Type w} [CommRing k]
    (R M : ModuleCat.{w} k) (α : cellularCohomology C R k M 0) :
    (complexBasePair C).singularKronecker k 0 (cellularSingularCohomologyZeroEquiv C R M α) =
      (cellularSingularHomologyIso C R 0).inv ≫ cellularKronecker C R k M 0 α :=
  singularKronecker_cellularSingularEquivAux C R M 0 _ _ α

/-- Naturality of `TauCeti.cellularSingularCohomologyZeroEquiv` under cellular maps. -/
theorem cellularSingularCohomologyZeroEquiv_naturality {Y : Type w} [TopologicalSpace Y] [T2Space Y]
    {E : Set Y} (C' : Set Y) [RelCWComplex C' E] {f : TopCat.of C ⟶ TopCat.of C'}
    (hf : IsCellular C C' f) {k : Type w} [CommRing k] (R M : ModuleCat.{w} k)
    (α : cellularCohomology C' R k M 0) :
    cellularSingularCohomologyZeroEquiv C R M (cellularCohomologyMap C C' hf R k M 0 α) =
      TopPair.singularCohomologyMap (complexBasePairMap C C' hf) 0
        (cellularSingularCohomologyZeroEquiv C' R M α) :=
  cellularSingularEquivAux_naturality C C' hf R M 0 _ _ _ _ α

/-- **Cellular–singular cohomology comparison for injective targets**: `H_cell^n ≃ₗ[k] H^n`. -/
def cellularSingularCohomologyEquivOfInjective {k : Type w} [CommRing k]
    (R M : ModuleCat.{w} k) [Injective M] (n : ℕ) :
    cellularCohomology C R k M n ≃ₗ[k] (complexBasePair C).singularCohomology R k M n :=
  cellularSingularEquivAux C R M n (TauCeti.ChainComplex.kronecker_bijective n) (by
    rw [TopPair.singularKronecker_def (complexBasePair C) (R := R) (M := M) k n]
    exact TauCeti.ChainComplex.kronecker_bijective n)

/-- Compatibility of `TauCeti.cellularSingularCohomologyEquivOfInjective` with the singular and
cellular Kronecker pairings. -/
@[simp]
lemma singularKronecker_cellularSingularCohomologyEquivOfInjective {k : Type w} [CommRing k]
    (R M : ModuleCat.{w} k) [Injective M] (n : ℕ) (α : cellularCohomology C R k M n) :
    (complexBasePair C).singularKronecker k n
        (cellularSingularCohomologyEquivOfInjective C R M n α) =
      (cellularSingularHomologyIso C R n).inv ≫ cellularKronecker C R k M n α :=
  singularKronecker_cellularSingularEquivAux C R M n _ _ α

/-- Naturality of `TauCeti.cellularSingularCohomologyEquivOfInjective` under cellular maps. -/
theorem cellularSingularCohomologyEquivOfInjective_naturality {Y : Type w} [TopologicalSpace Y]
    [T2Space Y] {E : Set Y} (C' : Set Y) [RelCWComplex C' E] {f : TopCat.of C ⟶ TopCat.of C'}
    (hf : IsCellular C C' f) {k : Type w} [CommRing k] (R M : ModuleCat.{w} k) [Injective M] (n : ℕ)
    (α : cellularCohomology C' R k M n) :
    cellularSingularCohomologyEquivOfInjective C R M n (cellularCohomologyMap C C' hf R k M n α) =
      TopPair.singularCohomologyMap (complexBasePairMap C C' hf) n
        (cellularSingularCohomologyEquivOfInjective C' R M n α) :=
  cellularSingularEquivAux_naturality C C' hf R M n _ _ _ _ α

/-- **Cellular–singular cohomology comparison** when `H_j(C, D; R)` is projective for `j < n`. -/
def cellularSingularCohomologyEquivOfProjectiveLT {k : Type w} [CommRing k]
    (R M : ModuleCat.{w} k) [Module.Projective k R] (n : ℕ)
    (h : ∀ j < n, Projective ((complexBasePair C).singularHomology R j)) :
    cellularCohomology C R k M n ≃ₗ[k] (complexBasePair C).singularCohomology R k M n :=
  cellularSingularEquivAux C R M n
    (cellularKronecker_bijective_of_projective_lt C R M n fun j hj ↦
      Projective.of_iso (cellularSingularHomologyIso C R j).symm (h j hj))
    ((complexBasePair C).singularKronecker_bijective_of_projective_homology_lt R M n h)

/-- Compatibility of `TauCeti.cellularSingularCohomologyEquivOfProjectiveLT` with the singular and
cellular Kronecker pairings. -/
@[simp]
lemma singularKronecker_cellularSingularCohomologyEquivOfProjectiveLT {k : Type w}
    [CommRing k] (R M : ModuleCat.{w} k) [Module.Projective k R] (n : ℕ)
    (h : ∀ j < n, Projective ((complexBasePair C).singularHomology R j))
    (α : cellularCohomology C R k M n) :
    (complexBasePair C).singularKronecker k n
        (cellularSingularCohomologyEquivOfProjectiveLT C R M n h α) =
      (cellularSingularHomologyIso C R n).inv ≫ cellularKronecker C R k M n α :=
  singularKronecker_cellularSingularEquivAux C R M n _ _ α

/-- Naturality of `TauCeti.cellularSingularCohomologyEquivOfProjectiveLT` under cellular maps. -/
theorem cellularSingularCohomologyEquivOfProjectiveLT_naturality {Y : Type w} [TopologicalSpace Y]
    [T2Space Y] {E : Set Y} (C' : Set Y) [RelCWComplex C' E] {f : TopCat.of C ⟶ TopCat.of C'}
    (hf : IsCellular C C' f) {k : Type w} [CommRing k] (R M : ModuleCat.{w} k)
    [Module.Projective k R] (n : ℕ)
    (h : ∀ j < n, Projective ((complexBasePair C).singularHomology R j))
    (h' : ∀ j < n, Projective ((complexBasePair C').singularHomology R j))
    (α : cellularCohomology C' R k M n) :
    cellularSingularCohomologyEquivOfProjectiveLT C R M n h
        (cellularCohomologyMap C C' hf R k M n α) =
      TopPair.singularCohomologyMap (complexBasePairMap C C' hf) n
        (cellularSingularCohomologyEquivOfProjectiveLT C' R M n h' α) :=
  cellularSingularEquivAux_naturality C C' hf R M n _ _ _ _ α

private lemma moduleProjective_of_field {k : Type w} [Field k] (V : ModuleCat.{w} k) :
    Module.Projective k V :=
  have : Module.Free k V := Module.Free.of_divisionRing k V
  Module.Projective.of_free

private lemma projective_of_field {k : Type w} [Field k] (V : ModuleCat.{w} k) : Projective V :=
  have := moduleProjective_of_field V
  ModuleCat.projective_of_categoryTheory_projective V

/-- **Cellular–singular cohomology comparison over a field**: `H_cell^n ≃ₗ[k] H^n` for all `n`. -/
def cellularSingularCohomologyFieldEquiv {k : Type w} [Field k] (R M : ModuleCat.{w} k) (n : ℕ) :
    cellularCohomology C R k M n ≃ₗ[k] (complexBasePair C).singularCohomology R k M n :=
  have := moduleProjective_of_field R
  cellularSingularCohomologyEquivOfProjectiveLT C R M n fun j _ ↦
    projective_of_field ((complexBasePair C).singularHomology (C := ModuleCat.{w} k) R j)

/-- Compatibility of `TauCeti.cellularSingularCohomologyFieldEquiv` with the singular and cellular
Kronecker pairings. -/
@[simp]
lemma singularKronecker_cellularSingularCohomologyFieldEquiv {k : Type w} [Field k]
    (R M : ModuleCat.{w} k) (n : ℕ) (α : cellularCohomology C R k M n) :
    (complexBasePair C).singularKronecker k n (cellularSingularCohomologyFieldEquiv C R M n α) =
      (cellularSingularHomologyIso C R n).inv ≫ cellularKronecker C R k M n α :=
  have := moduleProjective_of_field R
  singularKronecker_cellularSingularCohomologyEquivOfProjectiveLT C R M n
    (fun j _ ↦ projective_of_field ((complexBasePair C).singularHomology R j)) α

/-- Naturality of `TauCeti.cellularSingularCohomologyFieldEquiv` under cellular maps. -/
theorem cellularSingularCohomologyFieldEquiv_naturality {Y : Type w} [TopologicalSpace Y]
    [T2Space Y] {E : Set Y} (C' : Set Y) [RelCWComplex C' E] {f : TopCat.of C ⟶ TopCat.of C'}
    (hf : IsCellular C C' f) {k : Type w} [Field k] (R M : ModuleCat.{w} k) (n : ℕ)
    (α : cellularCohomology C' R k M n) :
    cellularSingularCohomologyFieldEquiv C R M n (cellularCohomologyMap C C' hf R k M n α) =
      TopPair.singularCohomologyMap (complexBasePairMap C C' hf) n
        (cellularSingularCohomologyFieldEquiv C' R M n α) :=
  have := moduleProjective_of_field R
  cellularSingularCohomologyEquivOfProjectiveLT_naturality C C' hf R M n
    (fun j _ ↦ projective_of_field ((complexBasePair C).singularHomology R j))
    (fun j _ ↦ projective_of_field ((complexBasePair C').singularHomology R j)) α

private def pairSingularUniversalCoefficientEquiv {k : Type w} [CommRing k]
    [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1] (P : TopPair.{w})
    (R M : ModuleCat.{w} k) [Module.Projective k R] (m : ℕ) :
    P.singularCohomology R k M (m + 1) ≃ₗ[k]
      Ext.{w} (P.singularHomology R m) M 1 × (P.singularHomology R (m + 1) ⟶ M) :=
  ((TauCeti.ChainComplex.exact_extToHomology_kronecker (k := k) (X := P.singularChainComplex R)
      (Y := M) (i := m + 1) (j := m) rfl).splitSurjectiveEquiv
    (TauCeti.ChainComplex.extToHomology_injective (k := k) (X := P.singularChainComplex R)
      (Y := M) (i := m + 1) (j := m) rfl)
    ⟨TauCeti.ChainComplex.kroneckerSection k (P.singularChainComplex R) M (m + 1),
      LinearMap.ext (TauCeti.ChainComplex.kronecker_kroneckerSection
        (X := P.singularChainComplex R) (m + 1))⟩).val

/-- **Cellular–singular cohomology comparison over a hereditary ring**: `H_cell^n ≃ₗ[k] H^n`. -/
def cellularSingularCohomologyEquiv {k : Type w} [CommRing k]
    [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
    (R M : ModuleCat.{w} k) [Module.Projective k R] :
    ∀ n : ℕ, cellularCohomology C R k M n ≃ₗ[k] (complexBasePair C).singularCohomology R k M n
  | 0 => cellularSingularCohomologyZeroEquiv C R M
  | m + 1 =>
    cellularUniversalCoefficientEquiv C R M m ≪≫ₗ
      LinearEquiv.prodCongr
        (extLinearEquivOfIso k (cellularSingularHomologyIso C R m) (Iso.refl M) 1)
        (Linear.homCongr k (cellularSingularHomologyIso C R (m + 1)) (Iso.refl M)) ≪≫ₗ
      (pairSingularUniversalCoefficientEquiv (complexBasePair C) R M m).symm
end CellularSingularComparison
section AbsoluteCWComparison
private def complexBasePairUnivSingularCohomologyEquiv {X : Type w} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] {k : Type*} [Ring k]
    {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] [Linear k A] (R M : A) (n : ℕ) :
    (complexBasePair (Set.univ : Set X)).singularCohomology R k M n ≃ₗ[k]
      (TopCat.of X).singularCohomology R k M n :=
  (asIso ((complexBasePair (Set.univ : Set X)).singularCohomologyπ R k M n) ≪≫
    (singularCohomologyFunctor R k M n).mapIso
      (TopCat.isoOfHomeo (Homeomorph.Set.univ X)).symm.op).toLinearEquiv

/-- **Absolute cellular–singular cohomology comparison** for a CW complex `C ⊆ X`. -/
def cellularSingularCohomologyEquivOfCWComplex {X : Type w} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] {k : Type w} [CommRing k]
    [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
    (R M : ModuleCat.{w} k) [Module.Projective k R] (n : ℕ) :
    cellularCohomology C R k M n ≃ₗ[k] (TopCat.of C).singularCohomology R k M n :=
  cellularSingularCohomologyEquiv C R M n ≪≫ₗ
    (asIso ((complexBasePair C).singularCohomologyπ R k M n)).toLinearEquiv

/-- **Absolute cellular–singular cohomology comparison** for a CW structure on `Set.univ : Set X`.
-/
def cellularSingularCohomologyEquivUniv {X : Type w} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] {k : Type w} [CommRing k]
    [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
    (R M : ModuleCat.{w} k) [Module.Projective k R] (n : ℕ) :
    cellularCohomology (Set.univ : Set X) R k M n ≃ₗ[k] (TopCat.of X).singularCohomology R k M n :=
  cellularSingularCohomologyEquiv (Set.univ : Set X) R M n ≪≫ₗ
    complexBasePairUnivSingularCohomologyEquiv R M n
end AbsoluteCWComparison

end TauCeti

namespace TauCeti.RealProjectiveSpace

attribute [local instance] cwComplex
private abbrev univSet (N : ℕ) : Set (RealProjectiveSpace N) := Set.univ

private abbrev coordComplex (N : ℕ) (R : Type) [CommRing R] : CochainComplex (ModuleCat R) ℕ :=
  cellularCoordCochainComplex (univSet N) R R R

private abbrev singCohomology (N : ℕ) (R : Type) [CommRing R] (k : ℕ) : ModuleCat R :=
  (TopCat.of (RealProjectiveSpace N)).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k

section Helpers
variable {N : ℕ}
private def theCell {k : ℕ} (hk : k ≤ N) : cell (univSet N) k :=
  Classical.choice (nonempty_cell_cwComplex hk)

@[instance_reducible] private def uniqueCell {k : ℕ} (hk : k ≤ N) : Unique (cell (univSet N) k) :=
  { default := theCell hk, uniq _ := Subsingleton.elim _ _ }

private def coordTermEquiv (R : Type) [CommRing R] {k : ℕ} (hk : k ≤ N) :
    (coordComplex N R).X k ≃ₗ[R] R :=
  let _ : Unique (cell (univSet N) k) := uniqueCell hk
  (eqToIso (cellularCoordCochainComplex_X (univSet N) R R R k)).toLinearEquiv ≪≫ₗ
    LinearEquiv.funUnique (cell (univSet N) k) R R

private lemma coordTermEquiv_apply (R : Type) [CommRing R] {k : ℕ} (hk : k ≤ N)
    (φ : (coordComplex N R).X k) :
    coordTermEquiv R hk φ =
      eqToHom (cellularCoordCochainComplex_X (univSet N) R R R k) φ (theCell hk) := (rfl)

private lemma coordTermEquiv_d (R : Type) [CommRing R] {k : ℕ} (hk : k + 1 ≤ N)
    (φ : (coordComplex N R).X k) :
    coordTermEquiv R hk ((coordComplex N R).d k (k + 1) φ) =
      cellularIncidence (univSet N) R k (theCell (Nat.le_of_succ_le hk)) (theCell hk) *
        coordTermEquiv R (Nat.le_of_succ_le hk) φ := by
  rw [coordTermEquiv_apply, cellularCoordCochainComplex_d, ModuleCat.comp_apply,
    ModuleCat.comp_apply, ← ModuleCat.comp_apply (eqToHom _), eqToHom_trans, eqToHom_refl,
    ModuleCat.id_apply, ModuleCat.ofHom_apply, cellularCoboundary_apply]
  refine (Finset.sum_eq_single (theCell (Nat.le_of_succ_le hk))
    (fun b _ hb ↦ absurd (Subsingleton.elim b _) hb) (fun h ↦ ?_)).trans rfl
  have h0 : cellularIncidence (univSet N) R k (theCell (Nat.le_of_succ_le hk)) (theCell hk) = 0 :=
    by rw [← cellularBoundaryColumn_apply]; exact Finsupp.notMem_support_iff.mp h
  rw [h0, zero_smul]

private def coordCohomologyEquivOfZero (R : Type) [CommRing R] {k : ℕ} (hk : k ≤ N)
    (hin : (coordComplex N R).d (k - 1) k = 0) (hout : (coordComplex N R).d k (k + 1) = 0) :
    (coordComplex N R).homology k ≃ₗ[R] R :=
  ((coordComplex N R).homologyIsoSc' (k - 1) k (k + 1) (by cases k <;> simp)
      (CochainComplex.next ℕ k) ≪≫
    ((coordComplex N R).sc' (k - 1) k (k + 1)).asIsoHomologyι hout ≪≫
    ((coordComplex N R).sc' (k - 1) k (k + 1)).moduleCatOpcyclesIso).toLinearEquiv ≪≫ₗ
    Submodule.quotEquivOfEqBot _ (LinearMap.range_eq_bot.2 (congrArg ModuleCat.Hom.hom hin)) ≪≫ₗ
    coordTermEquiv R hk

private lemma coord_d_eq_zero_of_even (R : Type) [CommRing R] {k : ℕ} (hk : Even k) :
    (coordComplex N R).d k (k + 1) = 0 := by
  rw [cellularCoordCochainComplex_d, (cellularCoboundary_self_eq_zero_iff (univSet N) R R k).2
    fun c c' ↦ cellularIncidence_cwComplex_eq_zero_of_even R hk c c']; simp
end Helpers
section CharacteristicTwo
variable {N : ℕ} (R : Type) [CommRing R]

/-- When `(2 : R) = 0`, every differential of the cellular cochain complex of `RPᴺ` vanishes. -/
theorem cellularCochainComplex_d_eq_zero_of_two_eq_zero (h2 : (2 : R) = 0) (i j : ℕ) :
    (cellularCochainComplex (Set.univ : Set (RealProjectiveSpace N))
      (ModuleCat.of R R) R (ModuleCat.of R R)).d i j = 0 := by
  by_cases hij : j = i + 1
  · subst hij
    have hd : (cellularChainComplex (univSet N) (ModuleCat.of R R)).d (i + 1) i = 0 :=
      cellularChainComplex_d_eq_zero_of_two_eq_zero R h2
    ext (φ : (cellularChainComplex (univSet N) (ModuleCat.of R R)).X i ⟶ ModuleCat.of R R)
    exact (cellularCochainComplex_d_apply (univSet N) (ModuleCat.of R R) R
      (ModuleCat.of R R) i (i + 1) φ).trans (by rw [hd, zero_comp]; rfl)
  · exact (cellularCochainComplex (univSet N) (ModuleCat.of R R) R (ModuleCat.of R R)).shape i j
      (by simp [ComplexShape.up_Rel, Ne.symm hij])

private lemma projective_complexBasePair_singularHomology_of_two_eq_zero
    (h2 : (2 : R) = 0) (j : ℕ) :
    Projective ((complexBasePair (univSet N)).singularHomology (ModuleCat.of R R) j) := by
  have := finite_cwComplex (n := N)
  have hProj : Projective (ModuleCat.of R R) := ModuleCat.projective_of_categoryTheory_projective _
  have hAbs : Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) j).obj
      (ModuleCat.of R R)).obj (TopCat.of (RealProjectiveSpace N))) := by
    by_cases hjN : j ≤ N
    · rcases Nat.even_or_odd j with hj | hj
      · rcases eq_or_ne j 0 with rfl | hj0
        · exact Projective.of_iso (singularHomologyZeroLinearEquiv R).toModuleIso.symm hProj
        · have hker : LinearMap.ker (LinearMap.toSpanSingleton R R 2) = ⊤ := by
            rw [h2, LinearMap.toSpanSingleton_zero, LinearMap.ker_zero]
          exact Projective.of_iso ((singularHomologyLinearEquivOfEven R hj hj0 hjN).trans
            (LinearEquiv.ofTop _ hker)).toModuleIso.symm hProj
      · rcases hjN.lt_or_eq with hjN' | rfl
        · have hspan : R ∙ (2 : R) = ⊥ := by rw [h2, Submodule.span_singleton_eq_bot]
          exact Projective.of_iso ((singularHomologyLinearEquivOfOdd R hj hjN').trans
            (Submodule.quotEquivOfEqBot _ hspan)).toModuleIso.symm hProj
        · exact Projective.of_iso (singularHomologyTopLinearEquivOfOdd R hj).toModuleIso.symm hProj
    · exact (isZero_singularHomology_of_lt R (Nat.lt_of_not_le hjN)).projective
  exact Projective.of_iso ((cellularSingularHomologyIso (univSet N) (ModuleCat.of R R) j).symm ≪≫
    cellularSingularHomologyIsoUniv (X := RealProjectiveSpace N) (ModuleCat.of R R) j).symm hAbs

private lemma coord_d_eq_zero_of_two_eq_zero (h2 : (2 : R) = 0) (i j : ℕ) :
    (coordComplex N R).d i j = 0 := by
  by_cases hij : j = i + 1
  · subst hij
    rw [cellularCoordCochainComplex_d, (cellularCoboundary_self_eq_zero_iff (univSet N) R R i).2
      fun c c' ↦ ?_]
    · simp
    · rcases Nat.even_or_odd i with hi | hi
      · exact cellularIncidence_cwComplex_eq_zero_of_even R hi c c'
      · obtain ⟨u, hu⟩ := exists_cellularIncidence_cwComplex_eq_two_mul_of_odd R hi c c'
        rw [hu, h2, zero_mul]
  · exact (coordComplex N R).shape i j (by simp [ComplexShape.up_Rel, Ne.symm hij])

/-- Over any commutative ring `R` in which `(2 : R) = 0`, `H^k(RPᴺ; R) ≃ₗ[R] R` for `k ≤ N`. -/
def singularCohomologyEquivOfTwoEqZero (h2 : (2 : R) = 0) {k : ℕ} (hk : k ≤ N) :
    (TopCat.of (RealProjectiveSpace N)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) k ≃ₗ[R] R :=
  (complexBasePairUnivSingularCohomologyEquiv (ModuleCat.of R R) (ModuleCat.of R R) k).symm ≪≫ₗ
    (cellularSingularCohomologyEquivOfProjectiveLT (univSet N) (ModuleCat.of R R) (ModuleCat.of R R)
      k fun j _ ↦ projective_complexBasePair_singularHomology_of_two_eq_zero R h2 j).symm ≪≫ₗ
    cellularCohomologyCoordEquiv (univSet N) R (ModuleCat.of R R) k ≪≫ₗ
    coordCohomologyEquivOfZero R hk (coord_d_eq_zero_of_two_eq_zero R h2 (k - 1) k)
      (coord_d_eq_zero_of_two_eq_zero R h2 k (k + 1))

/-- Over any commutative ring `R` in which `(2 : R) = 0`, `H^k(RPᴺ; R) = 0` for `k > N`. -/
theorem isZero_singularCohomology_of_two_eq_zero_of_lt (h2 : (2 : R) = 0) {k : ℕ} (hk : N < k) :
    IsZero ((TopCat.of (RealProjectiveSpace N)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) k) := by
  have : IsEmpty (cell (univSet N) k) := ⟨fun c ↦ absurd (le_of_cell_cwComplex c) (by omega)⟩
  let e := cellularSingularCohomologyEquivOfProjectiveLT (univSet N) (ModuleCat.of R R)
      (ModuleCat.of R R) k
      (fun j _ ↦ projective_complexBasePair_singularHomology_of_two_eq_zero R h2 j) ≪≫ₗ
    complexBasePairUnivSingularCohomologyEquiv (ModuleCat.of R R) (ModuleCat.of R R) k
  exact (isZero_cellularCohomology_of_isEmpty_cell (univSet N)
    (ModuleCat.of R R) R (ModuleCat.of R R) k).of_iso e.symm.toModuleIso
end CharacteristicTwo
section Integral
variable {N k : ℕ}
private def singularCohomologyIntEquivCoord (m : ℕ) :
    singCohomology N ℤ m ≃ₗ[ℤ] (coordComplex N ℤ).homology m :=
  (cellularSingularCohomologyEquivUniv (X := RealProjectiveSpace N)
    (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) m).symm ≪≫ₗ
    cellularCohomologyCoordEquiv (univSet N) ℤ (ModuleCat.of ℤ ℤ) m

/-- **Zeroth integral cohomology of real projective space**: `H^0(RPᴺ; ℤ) ≃ₗ[ℤ] ℤ`. -/
def singularCohomologyIntZeroLinearEquiv :
    (TopCat.of (RealProjectiveSpace N)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0 ≃ₗ[ℤ] ℤ :=
  singularCohomologyIntEquivCoord 0 ≪≫ₗ
    coordCohomologyEquivOfZero ℤ (Nat.zero_le N) ((coordComplex N ℤ).shape 0 0 (by simp))
      (coord_d_eq_zero_of_even ℤ .zero)

/-- **Even positive-degree integral cohomology of `RPᴺ`**: `H^k(RPᴺ; ℤ) ≃ₗ[ℤ] ZMod 2`. -/
def singularCohomologyIntLinearEquivOfEven (hk : Even k) (hk0 : k ≠ 0) (hkN : k ≤ N) :
    (TopCat.of (RealProjectiveSpace N)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k ≃ₗ[ℤ] ZMod 2 := by
  let L := coordComplex N ℤ
  have hmap : (LinearMap.range (L.d (k - 1) k).hom).map (coordTermEquiv ℤ hkN : _ →ₗ[ℤ] ℤ) =
      ℤ ∙ (2 : ℤ) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : Odd m := by simpa [Nat.even_add_one] using hk
    have hinc := cellularIncidence_cwComplex_eq_two_or_eq_neg_two_of_odd hm
      (theCell (Nat.le_of_succ_le hkN)) (theCell hkN)
    ext y; simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_span_singleton,
      smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩; have hd := coordTermEquiv_d ℤ hkN φ
      rcases hinc with h2 | h2
      · exact ⟨coordTermEquiv ℤ (Nat.le_of_succ_le hkN) φ, (mul_comm _ _).trans (h2 ▸ hd.symm)⟩
      · exact ⟨-coordTermEquiv ℤ (Nat.le_of_succ_le hkN) φ,
          (by ring : -coordTermEquiv ℤ (Nat.le_of_succ_le hkN) φ * 2 =
            -2 * coordTermEquiv ℤ (Nat.le_of_succ_le hkN) φ).trans (h2 ▸ hd.symm)⟩
    · rintro ⟨a, rfl⟩; rcases hinc with h2 | h2
      · exact ⟨_, ⟨(coordTermEquiv ℤ (Nat.le_of_succ_le hkN)).symm a, rfl⟩,
          (coordTermEquiv_d ℤ hkN _).trans (by rw [h2, LinearEquiv.apply_symm_apply, mul_comm])⟩
      · exact ⟨_, ⟨(coordTermEquiv ℤ (Nat.le_of_succ_le hkN)).symm (-a), rfl⟩,
          (coordTermEquiv_d ℤ hkN _).trans (by rw [h2, LinearEquiv.apply_symm_apply]; ring)⟩
  exact singularCohomologyIntEquivCoord k ≪≫ₗ
    (L.homologyIsoSc' (k - 1) k (k + 1) (by cases k <;> simp) (CochainComplex.next ℕ k) ≪≫
      (L.sc' (k - 1) k (k + 1)).asIsoHomologyι (coord_d_eq_zero_of_even ℤ hk) ≪≫
      (L.sc' (k - 1) k (k + 1)).moduleCatOpcyclesIso).toLinearEquiv ≪≫ₗ
    Submodule.Quotient.equiv _ _ (coordTermEquiv ℤ hkN) hmap ≪≫ₗ
    (Int.quotientSpanNatEquivZMod 2).toAddEquiv.toIntLinearEquiv

/-- **Odd-degree integral cohomology of `RPᴺ` below top dimension**: `H^k(RPᴺ; ℤ) = 0`. -/
theorem isZero_singularCohomology_int_of_odd (hk : Odd k) (hkN : k < N) :
    IsZero ((TopCat.of (RealProjectiveSpace N)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) := by
  let L := coordComplex N ℤ
  have hin : L.d (k - 1) k = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := hk.pos; omega⟩
    exact coord_d_eq_zero_of_even ℤ (by simpa [Nat.odd_add_one] using hk)
  have hinc := cellularIncidence_cwComplex_eq_two_or_eq_neg_two_of_odd hk
    (theCell hkN.le) (theCell hkN)
  have : Subsingleton (LinearMap.ker (L.d k (k + 1)).hom) := by
    refine ⟨fun a b ↦ Subtype.ext <| (coordTermEquiv ℤ hkN.le).injective ?_⟩
    have ha : coordTermEquiv ℤ hkN (L.d k (k + 1) a.val) = 0 := by rw [a.property, map_zero]
    have hb : coordTermEquiv ℤ hkN (L.d k (k + 1) b.val) = 0 := by rw [b.property, map_zero]
    rw [coordTermEquiv_d ℤ hkN] at ha hb
    rcases hinc with h2 | h2 <;> rw [h2] at ha hb <;> omega
  let eEq : singCohomology N ℤ k ≃ₗ[ℤ] LinearMap.ker (L.d k (k + 1)).hom :=
    singularCohomologyIntEquivCoord k ≪≫ₗ
      (L.homologyIsoSc' (k - 1) k (k + 1) (by cases k <;> simp) (CochainComplex.next ℕ k) ≪≫
        ((L.sc' (k - 1) k (k + 1)).asIsoHomologyπ hin).symm ≪≫
        (L.sc' (k - 1) k (k + 1)).moduleCatCyclesIso).toLinearEquiv
  exact ModuleCat.isZero_iff_subsingleton.2 eEq.toEquiv.subsingleton

/-- **Top integral cohomology of odd-dimensional `RPᴺ`**: `H^N(RPᴺ; ℤ) ≃ₗ[ℤ] ℤ`. -/
def singularCohomologyIntTopLinearEquivOfOdd (hN : Odd N) :
    (TopCat.of (RealProjectiveSpace N)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) N ≃ₗ[ℤ] ℤ := by
  have hin : (coordComplex N ℤ).d (N - 1) N = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by have := hN.pos; omega⟩
    exact coord_d_eq_zero_of_even ℤ (by simpa [Nat.odd_add_one] using hN)
  have hout : (coordComplex N ℤ).d N (N + 1) = 0 := by
    rw [cellularCoordCochainComplex_d, (cellularCoboundary_self_eq_zero_iff (univSet N) ℤ ℤ N).2
      fun _ c' ↦ absurd (le_of_cell_cwComplex c') (by omega)]; simp
  exact singularCohomologyIntEquivCoord N ≪≫ₗ coordCohomologyEquivOfZero ℤ le_rfl hin hout

/-- **Integral cohomology of `RPᴺ` above top dimension**: for `N < k`, `H^k(RPᴺ; ℤ) = 0`. -/
theorem isZero_singularCohomology_int_of_lt (hk : N < k) :
    IsZero ((TopCat.of (RealProjectiveSpace N)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) := by
  have : IsEmpty (cell (univSet N) k) := ⟨fun c ↦ absurd (le_of_cell_cwComplex c) (by omega)⟩
  exact (isZero_cellularCohomology_of_isEmpty_cell (univSet N)
    (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k).of_iso
      (cellularSingularCohomologyEquivUniv (X := RealProjectiveSpace N)
        (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) k).symm.toModuleIso
end Integral
section RealProjectivePlaneWitnesses
/-- Positive coboundary-vanishing witness on `ℝP²`: `δ^0 = 0` over `ℤ`. -/
theorem cellularCoboundary_int_zero_eq_zero :
    cellularCoboundary (Set.univ : Set (RealProjectiveSpace 2)) ℤ ℤ ℤ 0 = 0 :=
  (cellularCoboundary_self_eq_zero_iff (univSet 2) ℤ ℤ 0).2
    fun c c' ↦ cellularIncidence_cwComplex_eq_zero_of_even ℤ .zero c c'

/-- Negative coboundary-vanishing witness on `ℝP²`: `δ^1 ≠ 0` over `ℤ`. -/
theorem cellularCoboundary_int_one_ne_zero :
    cellularCoboundary (Set.univ : Set (RealProjectiveSpace 2)) ℤ ℤ ℤ 1 ≠ 0 := by
  rw [ne_eq, cellularCoboundary_self_eq_zero_iff]; push Not
  refine ⟨theCell (N := 2) (k := 1) (by decide), theCell (N := 2) (k := 2) (by decide), ?_⟩
  rcases cellularIncidence_cwComplex_eq_two_or_eq_neg_two_of_odd (N := 2) (i := 1) (by decide)
      (theCell (N := 2) (k := 1) (by decide)) (theCell (N := 2) (k := 2) (by decide)) with h | h <;>
    omega

/-- `H^2(ℝP²; ℤ) ≃ₗ[ℤ] ZMod 2` is nontrivial. -/
theorem nontrivial_singularCohomology_int_two :
    Nontrivial ((TopCat.of (RealProjectiveSpace 2)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) :=
  @Equiv.nontrivial _ (ZMod 2) (singularCohomologyIntLinearEquivOfEven (N := 2) (k := 2)
    (by decide) (by decide) (by decide)).toEquiv inferInstance

/-- `H^1(ℝP²; ℤ) = 0`. -/
theorem isZero_singularCohomology_int_one :
    IsZero ((TopCat.of (RealProjectiveSpace 2)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) :=
  isZero_singularCohomology_int_of_odd (N := 2) (k := 1) (by decide) (by decide)

/-- **Universal Coefficient torsion-shift witness on `ℝP²`**: `H^2(ℝP²; ℤ)` is nontrivial and
`H^1(ℝP²; ℤ) = 0`, whereas `H_2(ℝP²; ℤ) = 0` and `H_1(ℝP²; ℤ)` is nontrivial. -/
theorem torsion_shift_realProjectiveSpace_two :
    Nontrivial ((TopCat.of (RealProjectiveSpace 2)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) ∧
    IsZero ((TopCat.of (RealProjectiveSpace 2)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) ∧
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (RealProjectiveSpace 2))) ∧
    Nontrivial (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (RealProjectiveSpace 2))) :=
  ⟨nontrivial_singularCohomology_int_two, isZero_singularCohomology_int_one,
    isZero_singularHomology_int_of_even (N := 2) (k := 2) (by decide) (by decide),
    @Equiv.nontrivial _ (ZMod 2)
      (singularHomologyIntLinearEquivOfOdd (N := 2) (k := 1) (by decide) (by decide)).toEquiv
      inferInstance⟩
end RealProjectivePlaneWitnesses

end TauCeti.RealProjectiveSpace
