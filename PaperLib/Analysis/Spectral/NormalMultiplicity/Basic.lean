module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# Scalar Spectral Measures, Coordinate Multiplication, and Star-Cyclic Borel Subspaces

For bounded normal operators on complex Hilbert spaces, this module develops:
1. **Unitary equivalence (`ContinuousLinearMap.IsUnitarilyEquiv`)**, equivalence-relation and
   conjugation properties, norm/adjoint/normality/spectrum invariance, and `lp` congruence.
2. **Coordinate multiplication operators** `MeasureTheory.spectralMulCLM`,
   `MeasureTheory.restrictSpectralMulCLM`, and `ContinuousLinearMap.spectralMul` (`N_ν`).
3. **Scalar-valued spectral measures (`ContinuousLinearMap.IsScalarSpectralMeasure`)**, diagonal
   characterization, and existence on separable Hilbert spaces (`exists_isScalarSpectralMeasure`).
4. **Star-cyclic Borel subspaces (`ContinuousLinearMap.borelCyclicSubspace`)**, reducing properties,
   the unitary model `borelCyclicEquiv`, and **Radon–Nikodym `L²` transfer (`rnDerivL2Equiv`)**.

## Main declarations

- Unitary equivalence (`ContinuousLinearMap`, `LinearIsometryEquiv`): `IsUnitarilyEquiv`,
  `isUnitarilyEquiv_def`, `isUnitarilyEquiv_iff`, `IsUnitarilyEquiv.refl`, `IsUnitarilyEquiv.symm`,
  `IsUnitarilyEquiv.trans`, `IsUnitarilyEquiv.norm_eq`, `IsUnitarilyEquiv.spectrum_eq`,
  `IsUnitarilyEquiv.isSelfAdjoint_iff`, `IsUnitarilyEquiv.isStarNormal`,
  `IsUnitarilyEquiv.isStarNormal_iff`, `isUnitarilyEquiv_iff_exists_mem_unitary`, `lpCongrRight`,
  `isUnitarilyEquiv_mapCLM`.
- Coordinate multiplication (`MeasureTheory`, `ContinuousLinearMap`): `spectralMulCLM`,
  `coeFn_spectralMulCLM`, `norm_spectralMulCLM_le_of_bound`, `coeFn_adjoint_spectralMulCLM`,
  `isStarNormal_spectralMulCLM`, `restrictSpectralMulCLM`, `coeFn_restrictSpectralMulCLM`,
  `isStarNormal_restrictSpectralMulCLM`, `spectralMul`, `coeFn_spectralMul`, `norm_spectralMul_le`,
  `coeFn_adjoint_spectralMul`, `isStarNormal_spectralMul`.
- Scalar-valued spectral measures (`ContinuousLinearMap`): `IsScalarSpectralMeasure`,
  `isScalarSpectralMeasure_def`, `isScalarSpectralMeasure_iff`,
  `isScalarSpectralMeasure_iff_diagMeasure`, `IsScalarSpectralMeasure.of_absolutelyContinuous`,
  `exists_isScalarSpectralMeasure`.
- Star-cyclic Borel subspaces & Radon–Nikodym `L²` transfer: `borelCyclicSubspace`,
  `isClosed_borelCyclicSubspace`, `self_mem_borelCyclicSubspace`,
  `isReducing_borelCyclicSubspace_borelCalculus`, `isReducing_borelCyclicSubspace`,
  `borelCyclicEquiv`, `borelCyclicEquiv_intertwine`, `rnDerivL2Equiv`, `coeFn_rnDerivL2Equiv`,
  `rnDerivL2Equiv_spectralMul`, `isUnitarilyEquiv_spectralMul_restrict_rnDeriv_pos`.

## References

* Mukund Madhav Mishra, Rachna Aggarwal, *Group of isometries of the Hilbert ball equipped with
  the Caratheodory metric*, arXiv:2108.05703 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### Unitary equivalence of bounded operators and `lp` isometric congruence
-/

namespace LinearIsometryEquiv

section LpCongr

variable {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Coordinatewise linear isometric equivalence between `lp E p` and `lp F p` induced by a family of
linear isometric equivalences `e : ∀ i, E i ≃ₗᵢ[𝕜] F i`. -/
def lpCongrRight (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) : lp E p ≃ₗᵢ[𝕜] lp F p where
  toFun := lp.mapCLM p (fun i ↦ (e i).toLinearIsometry.toContinuousLinearMap) zero_le_one
    fun i ↦ LinearIsometry.norm_toContinuousLinearMap_le (e i).toLinearIsometry
  invFun := lp.mapCLM p (fun i ↦ (e i).symm.toLinearIsometry.toContinuousLinearMap) zero_le_one
    fun i ↦ LinearIsometry.norm_toContinuousLinearMap_le (e i).symm.toLinearIsometry
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp
  norm_map' x := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    change ‖lp.mapCLM p (fun i ↦ (e i).toLinearIsometry.toContinuousLinearMap) zero_le_one
      (fun i ↦ LinearIsometry.norm_toContinuousLinearMap_le (e i).toLinearIsometry) x‖ = ‖x‖
    refine le_antisymm ?_ ?_
    · exact lp.norm_mono hp0 fun i ↦ by simp
    · exact lp.norm_mono hp0 fun i ↦ by simp

@[simp]
theorem lpCongrRight_apply (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) (x : lp E p) (i : ι) :
    lpCongrRight (p := p) e x i = e i (x i) := by
  simp [lpCongrRight]

@[simp]
theorem lpCongrRight_symm (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) :
    (lpCongrRight (p := p) e).symm = lpCongrRight (p := p) (fun i ↦ (e i).symm) := by
  ext y i
  rw [lpCongrRight_apply]
  change (lp.mapCLM p (fun j ↦ (e j).symm.toLinearIsometry.toContinuousLinearMap) zero_le_one
    (fun j ↦ LinearIsometry.norm_toContinuousLinearMap_le (e j).symm.toLinearIsometry) y) i = _
  simp

@[simp]
theorem lpCongrRight_single [DecidableEq ι] (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) (i : ι) (x : E i) :
    lpCongrRight (p := p) e (lp.single p i x) = lp.single p i (e i x) := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [lp.single_apply, Pi.single_eq_of_ne h]

end LpCongr

end LinearIsometryEquiv

namespace ContinuousLinearMap

section UnitaryEquivInner

variable {E₁ E₂ E₃ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃]

/-- Two bounded linear operators `T : E₁ →L[ℂ] E₁` and `S : E₂ →L[ℂ] E₂` on complex inner-product
spaces are **unitarily equivalent** if there exists a complex linear isometric equivalence
`U : E₁ ≃ₗᵢ[ℂ] E₂` intertwining `T` and `S`, i.e., `U (T x) = S (U x)` for every `x : E₁`. -/
def IsUnitarilyEquiv (T : E₁ →L[ℂ] E₁) (S : E₂ →L[ℂ] E₂) : Prop :=
  ∃ U : E₁ ≃ₗᵢ[ℂ] E₂, ∀ x, U (T x) = S (U x)

/-- Definitional equality for `ContinuousLinearMap.IsUnitarilyEquiv`. -/
theorem isUnitarilyEquiv_def (T : E₁ →L[ℂ] E₁) (S : E₂ →L[ℂ] E₂) :
    T.IsUnitarilyEquiv S = ∃ U : E₁ ≃ₗᵢ[ℂ] E₂, ∀ x, U (T x) = S (U x) := (rfl)

@[simp, grind =] theorem isUnitarilyEquiv_iff (T : E₁ →L[ℂ] E₁) (S : E₂ →L[ℂ] E₂) :
    T.IsUnitarilyEquiv S ↔ ∃ U : E₁ ≃ₗᵢ[ℂ] E₂, ∀ x, U (T x) = S (U x) := Iff.rfl

/-- Every bounded operator is unitarily equivalent to itself via the identity isometry. -/
@[refl] theorem IsUnitarilyEquiv.refl (T : E₁ →L[ℂ] E₁) : T.IsUnitarilyEquiv T :=
  ⟨LinearIsometryEquiv.refl ℂ E₁, fun _ ↦ rfl⟩

/-- Unitary equivalence of bounded operators is symmetric. -/
@[symm] theorem IsUnitarilyEquiv.symm {T : E₁ →L[ℂ] E₁} {S : E₂ →L[ℂ] E₂}
    (h : T.IsUnitarilyEquiv S) : S.IsUnitarilyEquiv T := by
  obtain ⟨U, hU⟩ := h
  exact ⟨U.symm, fun y ↦ by simpa using congrArg U.symm (hU (U.symm y)).symm⟩

/-- Symmetry equivalence for `ContinuousLinearMap.IsUnitarilyEquiv`. -/
theorem isUnitarilyEquiv_comm {T : E₁ →L[ℂ] E₁} {S : E₂ →L[ℂ] E₂} :
    T.IsUnitarilyEquiv S ↔ S.IsUnitarilyEquiv T :=
  ⟨IsUnitarilyEquiv.symm, IsUnitarilyEquiv.symm⟩

/-- Unitary equivalence of bounded operators is transitive. -/
@[trans] theorem IsUnitarilyEquiv.trans {T : E₁ →L[ℂ] E₁} {S : E₂ →L[ℂ] E₂} {R : E₃ →L[ℂ] E₃}
    (hTS : T.IsUnitarilyEquiv S) (hSR : S.IsUnitarilyEquiv R) : T.IsUnitarilyEquiv R := by
  obtain ⟨U, hU⟩ := hTS; obtain ⟨V, hV⟩ := hSR
  exact ⟨U.trans V, fun x ↦ by simp [hU, hV]⟩

/-- Unitarily equivalent bounded operators have the same operator norm. -/
theorem IsUnitarilyEquiv.norm_eq {T : E₁ →L[ℂ] E₁} {S : E₂ →L[ℂ] E₂}
    (h : T.IsUnitarilyEquiv S) : ‖T‖ = ‖S‖ := by
  obtain ⟨U, hU⟩ := h
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (norm_nonneg S) fun x ↦ ?_
    rw [← U.norm_map (T x), hU x, ← U.norm_map x]
    exact S.le_opNorm (U x)
  · refine S.opNorm_le_bound (norm_nonneg T) fun y ↦ ?_
    have hy := hU (U.symm y)
    rw [U.apply_symm_apply] at hy
    rw [← hy, U.norm_map]
    simpa [U.norm_map] using T.le_opNorm (U.symm y)

/-- Unitarily equivalent bounded operators have identical complex spectra. -/
theorem IsUnitarilyEquiv.spectrum_eq {T : E₁ →L[ℂ] E₁} {S : E₂ →L[ℂ] E₂}
    (h : T.IsUnitarilyEquiv S) : spectrum ℂ T = spectrum ℂ S := by
  obtain ⟨U, hU⟩ := h
  have hconj : U.toContinuousLinearEquiv.conjContinuousAlgEquiv T = S := by
    ext y
    simpa [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply] using hU (U.symm y)
  rw [← hconj]
  exact (AlgEquiv.spectrum_eq U.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv T).symm

/-- Coordinatewise unitary equivalences between uniformly bounded operator families assemble to a
unitary equivalence of their `ℓ²`-Hilbert direct sums `lp.mapCLM 2`. -/
theorem isUnitarilyEquiv_mapCLM {ι : Type*} {G₁ G₂ : ι → Type*}
    [∀ i, NormedAddCommGroup (G₁ i)] [∀ i, InnerProductSpace ℂ (G₁ i)]
    [∀ i, NormedAddCommGroup (G₂ i)] [∀ i, InnerProductSpace ℂ (G₂ i)]
    (T₁ : ∀ i, G₁ i →L[ℂ] G₁ i) (T₂ : ∀ i, G₂ i →L[ℂ] G₂ i)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hT₁ : ∀ i, ‖T₁ i‖ ≤ K₁)
    (hK₂ : 0 ≤ K₂) (hT₂ : ∀ i, ‖T₂ i‖ ≤ K₂)
    (h : ∀ i, (T₁ i).IsUnitarilyEquiv (T₂ i)) :
    (lp.mapCLM 2 T₁ hK₁ hT₁).IsUnitarilyEquiv (lp.mapCLM 2 T₂ hK₂ hT₂) := by
  choose U hU using h
  refine ⟨LinearIsometryEquiv.lpCongrRight (p := 2) U, fun x ↦ ?_⟩
  ext i
  simpa using hU i (x i)

end UnitaryEquivInner

section UnitaryEquivHilbert

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]

/-- On complex Hilbert spaces, `T` and `S` are unitarily equivalent if and only if some linear
isometric equivalence `U : E₁ ≃ₗᵢ[ℂ] E₂` conjugates `T` to `S` via `U.conjStarAlgEquiv`. -/
theorem isUnitarilyEquiv_iff_exists_conjStarAlgEquiv (T : E₁ →L[ℂ] E₁) (S : E₂ →L[ℂ] E₂) :
    T.IsUnitarilyEquiv S ↔ ∃ U : E₁ ≃ₗᵢ[ℂ] E₂, U.conjStarAlgEquiv T = S := by
  refine ⟨fun ⟨U, hU⟩ ↦ ⟨U, ?_⟩, fun ⟨U, hU⟩ ↦ ⟨U, fun x ↦ ?_⟩⟩
  · ext y
    simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using hU (U.symm y)
  · rw [← hU, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply]

/-- Unitary equivalence preserves self-adjointness in both directions. -/
theorem IsUnitarilyEquiv.isSelfAdjoint_iff {T : E₁ →L[ℂ] E₁} {S : E₂ →L[ℂ] E₂}
    (h : T.IsUnitarilyEquiv S) : IsSelfAdjoint T ↔ IsSelfAdjoint S := by
  obtain ⟨U, rfl⟩ := (isUnitarilyEquiv_iff_exists_conjStarAlgEquiv T S).1 h
  simp [_root_.isSelfAdjoint_iff, ← map_star]

/-- Unitary equivalence transports normality from `T` to `S`. -/
theorem IsUnitarilyEquiv.isStarNormal {T : E₁ →L[ℂ] E₁} {S : E₂ →L[ℂ] E₂}
    (h : T.IsUnitarilyEquiv S) [IsStarNormal T] : IsStarNormal S := by
  obtain ⟨U, rfl⟩ := (isUnitarilyEquiv_iff_exists_conjStarAlgEquiv T S).1 h
  refine ⟨?_⟩
  rw [commute_iff_eq, ← map_star, ← map_mul, ← map_mul, (IsStarNormal.star_comm_self (x := T)).eq]

/-- Unitary equivalence preserves normality in both directions. -/
theorem IsUnitarilyEquiv.isStarNormal_iff {T : E₁ →L[ℂ] E₁} {S : E₂ →L[ℂ] E₂}
    (h : T.IsUnitarilyEquiv S) : IsStarNormal T ↔ IsStarNormal S :=
  ⟨fun _ ↦ h.isStarNormal, fun _ ↦ h.symm.isStarNormal⟩

/-- On a single complex Hilbert space `E`, two bounded operators `T` and `S` are unitarily
equivalent if and only if there exists a unitary operator `U ∈ unitary (E →L[ℂ] E)` satisfying
`(star U) * S * U = T`. -/
theorem isUnitarilyEquiv_iff_exists_mem_unitary {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (T S : E →L[ℂ] E) :
    T.IsUnitarilyEquiv S ↔
      ∃ U ∈ unitary (E →L[ℂ] E), (star U : E →L[ℂ] E) * S * (U : E →L[ℂ] E) = T := by
  refine ⟨fun ⟨V, hV⟩ ↦ ?_, fun ⟨U, hU, hUST⟩ ↦ ?_⟩
  · let u : unitary (E →L[ℂ] E) := Unitary.linearIsometryEquiv.symm V
    refine ⟨(u : E →L[ℂ] E), u.property, ?_⟩
    ext x
    have hu : (u : E →L[ℂ] E) x = V x := rfl
    have hsu : (star (u : E →L[ℂ] E)) * (u : E →L[ℂ] E) = 1 :=
      Unitary.star_mul_self_of_mem u.property
    calc
      ((star (u : E →L[ℂ] E)) * S * (u : E →L[ℂ] E)) x
          = (star (u : E →L[ℂ] E)) (S (V x)) := by simp [mul_apply_eq_comp, hu]
      _ = (star (u : E →L[ℂ] E)) (V (T x)) := by rw [← hV x]
      _ = ((star (u : E →L[ℂ] E)) * (u : E →L[ℂ] E)) (T x) := rfl
      _ = T x := by rw [hsu, one_apply_eq_self]
  · let V : E ≃ₗᵢ[ℂ] E := Unitary.linearIsometryEquiv ⟨U, hU⟩
    refine ⟨V, fun x ↦ ?_⟩
    have hV_apply (y : E) : V y = U y := rfl
    have huu : U * star U = 1 := Unitary.mul_star_self_of_mem hU
    rw [hV_apply, hV_apply, ← hUST]
    calc
      U (((star U) * S * U) x) = ((U * star U) * S * U) x := by simp [mul_apply_eq_comp]
      _ = S (U x) := by rw [huu, one_mul]; rfl

end UnitaryEquivHilbert

end ContinuousLinearMap

/-! ### Coordinate multiplication operators on bounded planar sets and spectra
-/

namespace MeasureTheory

section SpectralMulCLM

/-- The coordinate inclusion `(z : S) ↦ (z : ℂ)` on a bounded subset `S : Set ℂ` belongs to
`ℒ∞(ν)` for every Borel measure `ν : Measure S`. -/
theorem memLp_subtype_coe_top {S : Set ℂ} (hS : Bornology.IsBounded S) (ν : Measure S) :
    MemLp (fun z : S ↦ (z : ℂ)) ∞ ν := by
  obtain ⟨C, hSC⟩ := hS.subset_closedBall (0 : ℂ)
  refine memLp_top_of_bound measurable_subtypeVal.aestronglyMeasurable (max C 0)
    (Eventually.of_forall fun z ↦ ?_)
  exact (by simpa [dist_zero_right] using hSC z.property : ‖(z : ℂ)‖ ≤ C).trans (le_max_left _ _)

/-- Coordinate multiplication operator `f ↦ (z ↦ z * f z)` on `Lp ℂ 2 ν` for a bounded subset
`S : Set ℂ` and a Borel measure `ν : Measure S`. -/
def spectralMulCLM {S : Set ℂ} (hS : Bornology.IsBounded S) (ν : Measure S) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  Lp.multiplicationOperator ((memLp_subtype_coe_top hS ν).toLp (fun z : S ↦ (z : ℂ)))

/-- Definitional equality for `MeasureTheory.spectralMulCLM`. -/
theorem spectralMulCLM_def {S : Set ℂ} (hS : Bornology.IsBounded S) (ν : Measure S) :
    spectralMulCLM hS ν =
      Lp.multiplicationOperator ((memLp_subtype_coe_top hS ν).toLp (fun z : S ↦ (z : ℂ))) :=
  (rfl)

/-- `spectralMulCLM` acts `ν`-almost everywhere by pointwise multiplication with `(z : ℂ)`. -/
theorem coeFn_spectralMulCLM {S : Set ℂ} (hS : Bornology.IsBounded S) (ν : Measure S)
    (f : Lp ℂ 2 ν) :
    (spectralMulCLM hS ν f : S → ℂ) =ᵐ[ν] fun z : S ↦ (z : ℂ) * f z := by
  filter_upwards [Lp.multiplicationOperator_ae
      ((memLp_subtype_coe_top hS ν).toLp (fun z : S ↦ (z : ℂ))) f,
    MemLp.coeFn_toLp (memLp_subtype_coe_top hS ν)] with z hmul hz
  simpa [spectralMulCLM_def, hz] using hmul

/-- If `‖(z : ℂ)‖ ≤ C` for every `z : S` with `0 ≤ C`, then `‖spectralMulCLM hS ν‖ ≤ C`. -/
theorem norm_spectralMulCLM_le_of_bound {S : Set ℂ} (hS : Bornology.IsBounded S) (ν : Measure S)
    {C : ℝ} (hC : 0 ≤ C) (hSC : ∀ z : S, ‖(z : ℂ)‖ ≤ C) :
    ‖spectralMulCLM hS ν‖ ≤ C := by
  refine (Lp.norm_multiplicationOperator_le _).trans (Lp.norm_le_of_ae_bound_top hC ?_)
  filter_upwards [MemLp.coeFn_toLp (memLp_subtype_coe_top hS ν)] with z hz
  rw [hz]
  exact hSC z

/-- The Hilbert-space adjoint of `spectralMulCLM` acts `ν`-almost everywhere by multiplication with
`starRingEnd ℂ (z : ℂ)`. -/
theorem coeFn_adjoint_spectralMulCLM {S : Set ℂ} (hS : Bornology.IsBounded S) (ν : Measure S)
    (f : Lp ℂ 2 ν) :
    (ContinuousLinearMap.adjoint (spectralMulCLM hS ν) f : S → ℂ) =ᵐ[ν]
      fun z : S ↦ (starRingEnd ℂ (z : ℂ)) * f z := by
  rw [spectralMulCLM_def, Lp.adjoint_multiplicationOperator]
  filter_upwards [Lp.multiplicationOperator_ae
      (star ((memLp_subtype_coe_top hS ν).toLp (fun z : S ↦ (z : ℂ)))) f,
    Lp.coeFn_star ((memLp_subtype_coe_top hS ν).toLp (fun z : S ↦ (z : ℂ))),
    MemLp.coeFn_toLp (memLp_subtype_coe_top hS ν)] with z hmul hstar hz
  simpa [hstar, hz] using hmul

/-- Coordinate multiplication `spectralMulCLM hS ν` on `Lp ℂ 2 ν` is a normal bounded operator. -/
instance isStarNormal_spectralMulCLM {S : Set ℂ} (hS : Bornology.IsBounded S) (ν : Measure S) :
    IsStarNormal (spectralMulCLM hS ν) := by
  refine ⟨?_⟩
  rw [commute_iff_eq, ContinuousLinearMap.star_eq_adjoint, spectralMulCLM_def,
    Lp.adjoint_multiplicationOperator]
  exact (Lp.commute_multiplicationOperator _ _).eq.symm

/-- The truncated identity `(closure S).indicator id` on `ℂ` belongs to `ℒ∞(μ)` for every bounded
`S : Set ℂ` and Borel measure `μ : Measure ℂ`. -/
theorem memLp_closure_indicator_id_top {S : Set ℂ} (hS : Bornology.IsBounded S)
    (μ : Measure ℂ) :
    MemLp ((closure S).indicator id) ∞ μ := by
  obtain ⟨C, hSC⟩ := hS.closure.subset_closedBall (0 : ℂ)
  have hmeas : AEStronglyMeasurable ((closure S).indicator (id : ℂ → ℂ)) μ :=
    (measurable_id.indicator (isClosed_closure (s := S)).measurableSet).aestronglyMeasurable
  refine memLp_top_of_bound hmeas (max C 0) (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ closure S
  · simp only [indicator_of_mem hz, id_eq]
    exact (by simpa [dist_zero_right] using hSC hz : ‖z‖ ≤ C).trans (le_max_left _ _)
  · simp [hz]

/-- Restricted planar coordinate multiplication operator on `Lp ℂ 2 (ν.restrict S)` for a bounded
subset `S : Set ℂ` and an ambient Borel measure `ν : Measure ℂ`. -/
def restrictSpectralMulCLM {S : Set ℂ} (hS : Bornology.IsBounded S) (ν : Measure ℂ) :
    Lp ℂ 2 (ν.restrict S) →L[ℂ] Lp ℂ 2 (ν.restrict S) :=
  Lp.multiplicationOperator
    ((memLp_closure_indicator_id_top hS (ν.restrict S)).toLp ((closure S).indicator id))

/-- Definitional equality for `MeasureTheory.restrictSpectralMulCLM`. -/
theorem restrictSpectralMulCLM_def {S : Set ℂ} (hS : Bornology.IsBounded S) (ν : Measure ℂ) :
    restrictSpectralMulCLM hS ν =
      Lp.multiplicationOperator
        ((memLp_closure_indicator_id_top hS (ν.restrict S)).toLp ((closure S).indicator id)) :=
  (rfl)

/-- For Borel measurable `S : Set ℂ`, `restrictSpectralMulCLM hS ν` acts `(ν.restrict S)`-almost
everywhere by `(z ↦ z * f z)`. -/
theorem coeFn_restrictSpectralMulCLM {S : Set ℂ} (hS : Bornology.IsBounded S)
    (hSm : MeasurableSet S) (ν : Measure ℂ) (f : Lp ℂ 2 (ν.restrict S)) :
    (restrictSpectralMulCLM hS ν f : ℂ → ℂ) =ᵐ[ν.restrict S] fun z : ℂ ↦ z * f z := by
  filter_upwards [Lp.multiplicationOperator_ae
      ((memLp_closure_indicator_id_top hS (ν.restrict S)).toLp ((closure S).indicator id)) f,
    MemLp.coeFn_toLp (memLp_closure_indicator_id_top hS (ν.restrict S)),
    ae_restrict_mem hSm] with z hmul hz hzS
  simpa [restrictSpectralMulCLM_def, hz, indicator_of_mem (subset_closure hzS)] using hmul

/-- If `‖z‖ ≤ C` on `S` with `0 ≤ C`, then `‖restrictSpectralMulCLM hS ν‖ ≤ C`. -/
theorem norm_restrictSpectralMulCLM_le_of_bound {S : Set ℂ} (hS : Bornology.IsBounded S)
    (ν : Measure ℂ) {C : ℝ} (hC : 0 ≤ C) (hSC : ∀ z ∈ S, ‖z‖ ≤ C) :
    ‖restrictSpectralMulCLM hS ν‖ ≤ C := by
  have hcl : closure S ⊆ Metric.closedBall (0 : ℂ) C :=
    closure_minimal (fun z hz ↦ by simpa [dist_zero_right] using hSC z hz)
      Metric.isClosed_closedBall
  refine (Lp.norm_multiplicationOperator_le _).trans (Lp.norm_le_of_ae_bound_top hC ?_)
  filter_upwards [MemLp.coeFn_toLp (memLp_closure_indicator_id_top hS (ν.restrict S))] with z hz
  rw [hz]
  by_cases hzc : z ∈ closure S
  · simpa [indicator_of_mem hzc, dist_zero_right] using hcl hzc
  · simp [hzc, hC]

/-- `restrictSpectralMulCLM hS ν` is a normal bounded operator on `Lp ℂ 2 (ν.restrict S)`. -/
instance isStarNormal_restrictSpectralMulCLM {S : Set ℂ} (hS : Bornology.IsBounded S)
    (ν : Measure ℂ) : IsStarNormal (restrictSpectralMulCLM hS ν) := by
  refine ⟨?_⟩
  rw [commute_iff_eq, ContinuousLinearMap.star_eq_adjoint, restrictSpectralMulCLM_def,
    Lp.adjoint_multiplicationOperator]
  exact (Lp.commute_multiplicationOperator _ _).eq.symm

private lemma memLp_boundedBorel_two {X : Type*} [MeasurableSpace X]
    (f : TauCeti.BoundedBorelFunction X) (ν : Measure X) [IsFiniteMeasure ν] :
    MemLp f 2 ν :=
  MemLp.of_bound f.measurable.aestronglyMeasurable ‖f‖ (Eventually.of_forall f.norm_coe_le_norm)

/-- Linear map sending a bounded Borel symbol on `X` to its `L²(ν)` equivalence class for a finite
measure `ν`. -/
def boundedBorelToL2 {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] :
    TauCeti.BoundedBorelFunction X →ₗ[ℂ] Lp ℂ 2 ν where
  toFun f := (memLp_boundedBorel_two f ν).toLp f
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ EventuallyEq.rfl
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ EventuallyEq.rfl

/-- `boundedBorelToL2 ν f` agrees `ν`-almost everywhere with `f`. -/
theorem coeFn_boundedBorelToL2 {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] (f : TauCeti.BoundedBorelFunction X) :
    (boundedBorelToL2 ν f : X → ℂ) =ᵐ[ν] f :=
  MemLp.coeFn_toLp (memLp_boundedBorel_two f ν)

/-- Bounded Borel symbols have dense image in `Lp ℂ 2 ν` for every finite measure `ν`. -/
theorem denseRange_boundedBorelToL2 {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] : DenseRange (boundedBorelToL2 ν) := by
  intro u
  let M : Submodule ℂ (Lp ℂ 2 ν) := (LinearMap.range (boundedBorelToL2 ν)).topologicalClosure
  have hM_eq : (M : Set (Lp ℂ 2 ν)) = closure (Set.range (boundedBorelToL2 ν)) := rfl
  rw [← hM_eq]
  refine Lp.induction ENNReal.ofNat_ne_top (motive := fun g ↦ g ∈ M) ?_ ?_
    (Submodule.isClosed_topologicalClosure _) u
  · intro c s hs hνs
    refine Submodule.le_topologicalClosure _
      ⟨c • TauCeti.BoundedBorelFunction.indicator s hs 1, ?_⟩
    rw [Lp.simpleFunc.coe_indicatorConst]
    refine Lp.ext ?_
    filter_upwards [coeFn_boundedBorelToL2 ν
        (c • TauCeti.BoundedBorelFunction.indicator s hs 1),
      indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hνs.ne) (c := c)] with z hz1 hz2
    rw [hz1, hz2]
    by_cases hzs : z ∈ s <;> simp [hzs]
  · intro f g _ _ _ hfM hgM
    exact M.add_mem hfM hgM

end SpectralMulCLM

end MeasureTheory

namespace ContinuousLinearMap

section SpectralMul

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_coe_le_norm_of_mem_spectrum (N : H →L[ℂ] H) (z : spectrum ℂ N) :
    ‖(z : ℂ)‖ ≤ ‖N‖ := by
  by_cases hH : Nontrivial H
  · exact spectrum.norm_le_norm_of_mem z.property
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.1 hH
    exact False.elim (by simpa [spectrum.of_subsingleton] using z.property)

/-- Coordinate multiplication operator `N_ν` on `Lp ℂ 2 ν` associated with `N : H →L[ℂ] H` and a
Borel measure `ν` on `spectrum ℂ N`, acting `ν`-almost everywhere by `(N_ν f)(z) = z * f(z)`. -/
def spectralMul (N : H →L[ℂ] H) (ν : Measure (spectrum ℂ N)) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  MeasureTheory.spectralMulCLM (spectrum.isBounded ℂ N) ν

/-- Definitional equality for `ContinuousLinearMap.spectralMul`. -/
theorem spectralMul_def (N : H →L[ℂ] H) (ν : Measure (spectrum ℂ N)) :
    N.spectralMul ν = MeasureTheory.spectralMulCLM (spectrum.isBounded ℂ N) ν :=
  (rfl)

/-- `N.spectralMul ν` acts `ν`-almost everywhere by `(z ↦ (z : ℂ) * f z)`. -/
theorem coeFn_spectralMul (N : H →L[ℂ] H) (ν : Measure (spectrum ℂ N)) (f : Lp ℂ 2 ν) :
    (N.spectralMul ν f : spectrum ℂ N → ℂ) =ᵐ[ν] fun z : spectrum ℂ N ↦ (z : ℂ) * f z :=
  MeasureTheory.coeFn_spectralMulCLM (spectrum.isBounded ℂ N) ν f

/-- Characterization of `N.spectralMul ν f = g` by `ν`-almost-everywhere equality. -/
theorem spectralMul_eq_iff (N : H →L[ℂ] H) (ν : Measure (spectrum ℂ N))
    {f g : Lp ℂ 2 ν} :
    N.spectralMul ν f = g ↔ (fun z : spectrum ℂ N ↦ (z : ℂ) * f z) =ᵐ[ν] g :=
  ⟨fun h ↦ h ▸ (N.coeFn_spectralMul ν f).symm,
    fun h ↦ Lp.ext ((N.coeFn_spectralMul ν f).trans h)⟩

/-- The operator norm of `N.spectralMul ν` is bounded above by `‖N‖`. -/
theorem norm_spectralMul_le (N : H →L[ℂ] H) (ν : Measure (spectrum ℂ N)) :
    ‖N.spectralMul ν‖ ≤ ‖N‖ :=
  MeasureTheory.norm_spectralMulCLM_le_of_bound (spectrum.isBounded ℂ N) ν (norm_nonneg N)
    (norm_coe_le_norm_of_mem_spectrum N)

/-- Applying `N.spectralMul ν` scales `L²` norms by at most `‖N‖`. -/
theorem norm_spectralMul_apply_le (N : H →L[ℂ] H) (ν : Measure (spectrum ℂ N))
    (f : Lp ℂ 2 ν) : ‖N.spectralMul ν f‖ ≤ ‖N‖ * ‖f‖ :=
  (N.spectralMul ν).le_of_opNorm_le (N.norm_spectralMul_le ν) f

/-- The Hilbert-space adjoint of `N.spectralMul ν` acts `ν`-almost everywhere by multiplication with
`starRingEnd ℂ (z : ℂ)`. -/
theorem coeFn_adjoint_spectralMul (N : H →L[ℂ] H) (ν : Measure (spectrum ℂ N))
    (f : Lp ℂ 2 ν) :
    (ContinuousLinearMap.adjoint (N.spectralMul ν) f : spectrum ℂ N → ℂ) =ᵐ[ν]
      fun z : spectrum ℂ N ↦ (starRingEnd ℂ (z : ℂ)) * f z :=
  MeasureTheory.coeFn_adjoint_spectralMulCLM (spectrum.isBounded ℂ N) ν f

/-- `star (N.spectralMul ν)` acts `ν`-almost everywhere by multiplication with
`starRingEnd ℂ (z : ℂ)`. -/
theorem coeFn_star_spectralMul (N : H →L[ℂ] H) (ν : Measure (spectrum ℂ N))
    (f : Lp ℂ 2 ν) :
    (star (N.spectralMul ν) f : spectrum ℂ N → ℂ) =ᵐ[ν]
      fun z : spectrum ℂ N ↦ (starRingEnd ℂ (z : ℂ)) * f z := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact N.coeFn_adjoint_spectralMul ν f

/-- Coordinate multiplication `N.spectralMul ν` is a normal bounded operator on `Lp ℂ 2 ν`. -/
instance isStarNormal_spectralMul (N : H →L[ℂ] H) (ν : Measure (spectrum ℂ N)) :
    IsStarNormal (N.spectralMul ν) := by
  rw [spectralMul_def]
  infer_instance

end SpectralMul

/-! ### Scalar-valued spectral measures (
 ) -/

section ScalarSpectralMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : H →L[ℂ] H) [IsStarNormal N]

/-- A Borel measure `μ` on `spectrum ℂ N` is a **scalar-valued spectral measure** for a normal
operator `N` if `μ` and `N.spectralPVM` have the exact same Borel null sets, i.e.,
`μ B = 0 ↔ N.spectralPVM.proj B hB = 0` for every Borel set `B ⊆ spectrum ℂ N`. -/
def IsScalarSpectralMeasure (μ : Measure (spectrum ℂ N)) : Prop :=
  ∀ (B : Set (spectrum ℂ N)) (hB : MeasurableSet B), μ B = 0 ↔ N.spectralPVM.proj B hB = 0

/-- Definitional equality for `ContinuousLinearMap.IsScalarSpectralMeasure`. -/
theorem isScalarSpectralMeasure_def (μ : Measure (spectrum ℂ N)) :
    N.IsScalarSpectralMeasure μ =
      ∀ (B : Set (spectrum ℂ N)) (hB : MeasurableSet B),
        μ B = 0 ↔ N.spectralPVM.proj B hB = 0 := (rfl)

@[simp, grind =] theorem isScalarSpectralMeasure_iff (μ : Measure (spectrum ℂ N)) :
    N.IsScalarSpectralMeasure μ ↔
      ∀ (B : Set (spectrum ℂ N)) (hB : MeasurableSet B),
        μ B = 0 ↔ N.spectralPVM.proj B hB = 0 := Iff.rfl

/-- Diagonal-measure characterization of scalar-valued spectral measures: `μ` is a scalar-valued
spectral measure for `N` if and only if every diagonal measure `N.diagMeasure ξ` is absolutely
continuous with respect to `μ` and `μ` vanishes on every Borel set on which all diagonal measures
vanish. -/
theorem isScalarSpectralMeasure_iff_diagMeasure (μ : Measure (spectrum ℂ N)) :
    N.IsScalarSpectralMeasure μ ↔
      (∀ ξ : H, N.diagMeasure ξ ≪ μ) ∧
        (∀ B, MeasurableSet B → (∀ ξ : H, N.diagMeasure ξ B = 0) → μ B = 0) := by
  have hproj (B : Set (spectrum ℂ N)) (hB : MeasurableSet B) :
      N.spectralPVM.proj B hB = 0 ↔ ∀ ξ : H, N.diagMeasure ξ B = 0 := by
    simpa only [N.spectralPVM_diag] using
      N.spectralPVM.proj_eq_zero_iff_forall_diag_apply_eq_zero B hB
  refine ⟨fun h ↦ ⟨fun ξ ↦ Measure.AbsolutelyContinuous.mk fun B hB hμB ↦ ?_,
      fun B hB hdiag ↦ (h B hB).2 ((hproj B hB).2 hdiag)⟩,
    fun ⟨hac, hnull⟩ B hB ↦ ⟨fun hμB ↦ (hproj B hB).2 fun ξ ↦ hac ξ hμB,
      fun hp ↦ hnull B hB ((hproj B hB).1 hp)⟩⟩
  exact (hproj B hB).1 ((h B hB).1 hμB) ξ

variable {N} in
/-- Every diagonal measure `N.diagMeasure ξ` is absolutely continuous with respect to any
scalar-valued spectral measure `μ` of `N`. -/
theorem IsScalarSpectralMeasure.diagMeasure_absolutelyContinuous
    {μ : Measure (spectrum ℂ N)} (hμ : N.IsScalarSpectralMeasure μ) (ξ : H) :
    N.diagMeasure ξ ≪ μ :=
  ((N.isScalarSpectralMeasure_iff_diagMeasure μ).1 hμ).1 ξ

variable {N} in
/-- Scalar-valued spectral measures are invariant under mutual absolute continuity of measures. -/
theorem IsScalarSpectralMeasure.of_absolutelyContinuous
    {μ ν : Measure (spectrum ℂ N)} (hμ : N.IsScalarSpectralMeasure μ) (hμν : μ ≪ ν)
    (hνμ : ν ≪ μ) : N.IsScalarSpectralMeasure ν := by
  intro B hB
  rw [← hμ B hB]
  exact ⟨fun hνB ↦ hμν hνB, fun hμB ↦ hνμ hμB⟩

variable {N} in
/-- Two Borel measures with `hμ : N.IsScalarSpectralMeasure μ` satisfy
`N.IsScalarSpectralMeasure ν` if and only if they are mutually absolutely continuous. -/
theorem IsScalarSpectralMeasure.iff_absolutelyContinuous
    {μ ν : Measure (spectrum ℂ N)} (hμ : N.IsScalarSpectralMeasure μ) :
    N.IsScalarSpectralMeasure ν ↔ μ ≪ ν ∧ ν ≪ μ := by
  refine ⟨fun hν ↦ ⟨Measure.AbsolutelyContinuous.mk fun B hB hνB ↦
      (hμ B hB).2 ((hν B hB).1 hνB),
    Measure.AbsolutelyContinuous.mk fun B hB hμB ↦
      (hν B hB).2 ((hμ B hB).1 hμB)⟩,
    fun ⟨hμν, hνμ⟩ ↦ hμ.of_absolutelyContinuous hμν hνμ⟩

/-- On any separable complex Hilbert space `H`, every normal bounded operator `N : H →L[ℂ] H`
admits a finite scalar-valued spectral measure on `spectrum ℂ N`. -/
theorem exists_isScalarSpectralMeasure [SeparableSpace H] :
    ∃ μ : Measure (spectrum ℂ N), IsFiniteMeasure μ ∧ N.IsScalarSpectralMeasure μ := by
  have : Nonempty H := ⟨0⟩
  let d : ℕ → H := TopologicalSpace.denseSeq H
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq H
  let c : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ (k + 1) * (‖d k‖ + 1))⁻¹
  have hc_pos (k : ℕ) : 0 < c k := by
    dsimp only [c]
    positivity
  let v : ℕ → H := fun k ↦ (c k : ℂ) • d k
  have hv_norm (k : ℕ) : ‖v k‖ ≤ (2⁻¹ : ℝ) ^ (k + 1) := by
    have hden : 0 < ‖d k‖ + 1 := by positivity
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc_pos k).le]
    dsimp only [c]
    rw [mul_inv, inv_pow, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ hden, mul_one]
    linarith
  let μ : Measure (spectrum ℂ N) := Measure.sum fun k : ℕ ↦ N.diagMeasure (v k)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hbound (k : ℕ) : N.diagMeasure (v k) Set.univ ≤ ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) := by
      rw [N.diagMeasure_univ]
      have h1 : ‖v k‖ₑ ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (hv_norm k)).trans_eq ?_
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]
      calc
        ‖v k‖ₑ ^ 2 ≤ ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) ^ 2 := pow_le_pow_left h1 2
        _ = ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) * ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) := sq _
        _ ≤ ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) * 1 := by
          gcongr
          exact pow_le_one₀ zero_le (ENNReal.inv_le_one.2 (by norm_num))
        _ = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := mul_one _
    refine (_root_.tsum_le_tsum hbound).trans_lt ?_
    simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by norm_num)) (by simp)
  refine ⟨μ, hfin, fun B hB ↦ ?_⟩
  rw [Measure.sum_apply _ hB, _root_.tsum_eq_zero_iff]
  simp_rw [← N.spectralPVM_diag, ← N.spectralPVM.enorm_sq_proj_apply B hB,
    pow_eq_zero_iff two_ne_zero, eNorm_eq_zero]
  refine ⟨fun h ↦ ?_, fun h k ↦ by rw [h, zero_apply]⟩
  have hd0 (k : ℕ) : N.spectralPVM.proj B hB (d k) = 0 := by
    have hvk := h k
    dsimp only [v] at hvk
    rw [map_smul, smul_eq_zero] at hvk
    exact hvk.resolve_left (Complex.ofReal_ne_zero.2 (hc_pos k).ne')
  ext x
  exact congrFun (Continuous.ext_on hd (N.spectralPVM.proj B hB).continuous continuous_const
    (Set.forall_mem_range.2 hd0)) x

end ScalarSpectralMeasure

/-! ### Star-cyclic Borel subspaces and unitary model on `Lp ℂ 2 (N.diagMeasure ξ)`
-/

section BorelCyclicSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : H →L[ℂ] H) [IsStarNormal N]

private def borelEvalLinearMap (ξ : H) :
    TauCeti.BoundedBorelFunction (spectrum ℂ N) →ₗ[ℂ] H where
  toFun f := N.borelCalculus f ξ
  map_add' f g := by simp
  map_smul' c f := by simp

/-- The **star-cyclic Borel subspace** generated by `ξ : H` under a normal operator `N`: the
closed linear subspace spanned by
`{N.borelCalculus f ξ | f : BoundedBorelFunction (spectrum ℂ N)}`. -/
def borelCyclicSubspace (ξ : H) : Submodule ℂ H :=
  (Submodule.span ℂ
    {w : H | ∃ f : TauCeti.BoundedBorelFunction (spectrum ℂ N),
      N.borelCalculus f ξ = w}).topologicalClosure

/-- Definitional equality for `ContinuousLinearMap.borelCyclicSubspace`. -/
theorem borelCyclicSubspace_def (ξ : H) :
    N.borelCyclicSubspace ξ =
      (Submodule.span ℂ
        {w : H | ∃ f : TauCeti.BoundedBorelFunction (spectrum ℂ N),
          N.borelCalculus f ξ = w}).topologicalClosure :=
  (rfl)

private lemma span_borelCalculus_eq_range (ξ : H) :
    Submodule.span ℂ
      {w : H | ∃ f : TauCeti.BoundedBorelFunction (spectrum ℂ N), N.borelCalculus f ξ = w} =
      LinearMap.range (N.borelEvalLinearMap ξ) := by
  refine le_antisymm (Submodule.span_le.2 fun w ⟨f, hf⟩ ↦ ⟨f, hf⟩) ?_
  rintro _ ⟨f, rfl⟩
  exact Submodule.subset_span ⟨f, rfl⟩

/-- `N.borelCyclicSubspace ξ` is a closed subspace of `H`. -/
instance isClosed_borelCyclicSubspace (ξ : H) :
    IsClosed (N.borelCyclicSubspace ξ : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Every vector `N.borelCalculus f ξ` belongs to `N.borelCyclicSubspace ξ`. -/
theorem borelCalculus_apply_mem_borelCyclicSubspace
    (f : TauCeti.BoundedBorelFunction (spectrum ℂ N)) (ξ : H) :
    N.borelCalculus f ξ ∈ N.borelCyclicSubspace ξ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, rfl⟩)

/-- The generating vector `ξ` belongs to `N.borelCyclicSubspace ξ`. -/
theorem self_mem_borelCyclicSubspace (ξ : H) : ξ ∈ N.borelCyclicSubspace ξ := by
  simpa using N.borelCalculus_apply_mem_borelCyclicSubspace 1 ξ

@[simp]
theorem borelCyclicSubspace_zero : N.borelCyclicSubspace 0 = ⊥ := by
  have hle : Submodule.span ℂ
      {w : H | ∃ f : TauCeti.BoundedBorelFunction (spectrum ℂ N), N.borelCalculus f 0 = w} ≤ ⊥ := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨f, rfl⟩
    simp
  have hbot_closed : IsClosed ((⊥ : Submodule ℂ H) : Set H) := by
    simpa only [Submodule.bot_coe] using (isClosed_singleton : IsClosed ({(0 : H)} : Set H))
  exact le_antisymm
    (Submodule.topologicalClosure_minimal _ hle hbot_closed) bot_le

/-- `N.borelCyclicSubspace ξ` is invariant under `N.borelCalculus g` for every bounded Borel symbol
`g` on `spectrum ℂ N`. -/
theorem borelCalculus_mem_borelCyclicSubspace
    (g : TauCeti.BoundedBorelFunction (spectrum ℂ N)) (ξ : H) {y : H}
    (hy : y ∈ N.borelCyclicSubspace ξ) :
    N.borelCalculus g y ∈ N.borelCyclicSubspace ξ := by
  have hclosed : IsClosed ((N.borelCyclicSubspace ξ).comap
      (N.borelCalculus g).toLinearMap : Set H) :=
    (N.isClosed_borelCyclicSubspace ξ).preimage (N.borelCalculus g).continuous
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hclosed hy
  rintro w ⟨f, rfl⟩
  change N.borelCalculus g (N.borelCalculus f ξ) ∈ N.borelCyclicSubspace ξ
  rw [← mul_apply_eq_comp, ← map_mul]
  exact N.borelCalculus_apply_mem_borelCyclicSubspace (g * f) ξ

/-- `N.borelCyclicSubspace ξ` is a reducing subspace for `N.borelCalculus g` for every bounded
Borel symbol `g`. -/
theorem isReducing_borelCyclicSubspace_borelCalculus
    (g : TauCeti.BoundedBorelFunction (spectrum ℂ N)) (ξ : H) :
    (N.borelCyclicSubspace ξ).IsReducing (N.borelCalculus g : Module.End ℂ H) := by
  rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
  refine ⟨fun y hy ↦ N.borelCalculus_mem_borelCyclicSubspace g ξ hy, fun y hy ↦ ?_⟩
  change (ContinuousLinearMap.adjoint (N.borelCalculus g)) y ∈ N.borelCyclicSubspace ξ
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  exact N.borelCalculus_mem_borelCyclicSubspace (star g) ξ hy

/-- `(N.borelCyclicSubspace ξ)ᗮ` is invariant under `N.borelCalculus g` for every bounded Borel
symbol `g`. -/
theorem borelCalculus_mem_orthogonal_borelCyclicSubspace
    (g : TauCeti.BoundedBorelFunction (spectrum ℂ N)) (ξ : H) {y : H}
    (hy : y ∈ (N.borelCyclicSubspace ξ)ᗮ) :
    N.borelCalculus g y ∈ (N.borelCyclicSubspace ξ)ᗮ :=
  (N.isReducing_borelCyclicSubspace_borelCalculus g ξ).orthogonal_mem_invtSubmodule hy

/-- `N.borelCyclicSubspace ξ` is invariant under `N`. -/
theorem apply_mem_borelCyclicSubspace (ξ : H) {y : H} (hy : y ∈ N.borelCyclicSubspace ξ) :
    N y ∈ N.borelCyclicSubspace ξ := by
  have h := N.borelCalculus_mem_borelCyclicSubspace N.spectrumId ξ hy
  rwa [N.borelCalculus_spectrumId] at h

/-- `N.borelCyclicSubspace ξ` is invariant under `star N`. -/
theorem star_apply_mem_borelCyclicSubspace (ξ : H) {y : H} (hy : y ∈ N.borelCyclicSubspace ξ) :
    (star N) y ∈ N.borelCyclicSubspace ξ := by
  have h := N.borelCalculus_mem_borelCyclicSubspace (star N.spectrumId) ξ hy
  rwa [map_star, N.borelCalculus_spectrumId] at h

/-- `N.borelCyclicSubspace ξ` reduces `N` (`N` and `star N` preserve both `N.borelCyclicSubspace ξ`
and `(N.borelCyclicSubspace ξ)ᗮ`). -/
theorem isReducing_borelCyclicSubspace (ξ : H) :
    (N.borelCyclicSubspace ξ).IsReducing (N : Module.End ℂ H) := by
  have h := N.isReducing_borelCyclicSubspace_borelCalculus N.spectrumId ξ
  rwa [N.borelCalculus_spectrumId] at h

/-- `(N.borelCyclicSubspace ξ)ᗮ` is invariant under `N`. -/
theorem apply_mem_orthogonal_borelCyclicSubspace (ξ : H) {y : H}
    (hy : y ∈ (N.borelCyclicSubspace ξ)ᗮ) : N y ∈ (N.borelCyclicSubspace ξ)ᗮ :=
  (N.isReducing_borelCyclicSubspace ξ).orthogonal_mem_invtSubmodule hy

/-- `(N.borelCyclicSubspace ξ)ᗮ` is invariant under `star N`. -/
theorem star_apply_mem_orthogonal_borelCyclicSubspace (ξ : H) {y : H}
    (hy : y ∈ (N.borelCyclicSubspace ξ)ᗮ) : (star N) y ∈ (N.borelCyclicSubspace ξ)ᗮ := by
  have h := N.borelCalculus_mem_orthogonal_borelCyclicSubspace (star N.spectrumId) ξ hy
  rwa [map_star, N.borelCalculus_spectrumId] at h

/-- The restriction of a normal operator `N` to `N.borelCyclicSubspace ξ` is normal. -/
instance isStarNormal_restrict_borelCyclicSubspace (ξ : H) :
    IsStarNormal (N.restrict (fun _ hy ↦ N.apply_mem_borelCyclicSubspace ξ hy)) :=
  IsStarNormal.restrict inferInstance (fun _ hy ↦ N.apply_mem_borelCyclicSubspace ξ hy)
    (fun _ hy ↦ by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact N.star_apply_mem_borelCyclicSubspace ξ hy)

private def borelCyclicMap (ξ : H) :
    TauCeti.BoundedBorelFunction (spectrum ℂ N) →ₗ[ℂ] N.borelCyclicSubspace ξ where
  toFun f := ⟨N.borelCalculus f ξ, N.borelCalculus_apply_mem_borelCyclicSubspace f ξ⟩
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

private lemma denseRange_borelCyclicMap (ξ : H) :
    DenseRange (N.borelCyclicMap ξ) := by
  rintro ⟨y, hy⟩
  rw [borelCyclicSubspace_def, N.span_borelCalculus_eq_range ξ] at hy
  have hy_cl : y ∈ closure (Set.range (N.borelEvalLinearMap ξ)) := hy
  rw [Metric.mem_closure_iff] at hy_cl ⊢
  intro ε hε
  obtain ⟨w, ⟨f, rfl⟩, hw⟩ := hy_cl ε hε
  exact ⟨N.borelCyclicMap ξ f, ⟨f, rfl⟩, hw⟩

private lemma norm_borelCyclicMap_eq_norm_boundedBorelToL2 (ξ : H)
    (f : TauCeti.BoundedBorelFunction (spectrum ℂ N)) :
    ‖N.borelCyclicMap ξ f‖ = ‖MeasureTheory.boundedBorelToL2 (N.diagMeasure ξ) f‖ := by
  have hsq : ‖N.borelCyclicMap ξ f‖ ^ 2 =
      ‖MeasureTheory.boundedBorelToL2 (N.diagMeasure ξ) f‖ ^ 2 := by
    rw [← Submodule.norm_coe]
    change ‖N.borelCalculus f ξ‖ ^ 2 = _
    rw [N.norm_sq_borelCalculus_apply f ξ]
    symm
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    have hae : (fun z ↦ ⟪MeasureTheory.boundedBorelToL2 (N.diagMeasure ξ) f z,
        MeasureTheory.boundedBorelToL2 (N.diagMeasure ξ) f z⟫_ℂ) =ᵐ[N.diagMeasure ξ]
        fun z ↦ ((‖f z‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [MeasureTheory.coeFn_boundedBorelToL2 (N.diagMeasure ξ) f] with z hz
      rw [hz, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    rw [integral_congr_ae hae, integral_complex_ofReal]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Canonical complex linear isometric equivalence
`Lp ℂ 2 (N.diagMeasure ξ) ≃ₗᵢ[ℂ] N.borelCyclicSubspace ξ` sending the `L²`-class of every bounded
Borel function `f` to `N.borelCalculus f ξ`. -/
def borelCyclicEquiv (ξ : H) :
    Lp ℂ 2 (N.diagMeasure ξ) ≃ₗᵢ[ℂ] N.borelCyclicSubspace ξ :=
  (LinearEquiv.refl ℂ (TauCeti.BoundedBorelFunction (spectrum ℂ N))).extendOfIsometry
    (MeasureTheory.boundedBorelToL2 (N.diagMeasure ξ)) (N.borelCyclicMap ξ)
    (MeasureTheory.denseRange_boundedBorelToL2 (N.diagMeasure ξ))
    (N.denseRange_borelCyclicMap ξ)
    (N.norm_borelCyclicMap_eq_norm_boundedBorelToL2 ξ)

/-- On `MeasureTheory.boundedBorelToL2 (N.diagMeasure ξ) f`, `N.borelCyclicEquiv ξ` evaluates to
`N.borelCalculus f ξ`. -/
@[simp]
theorem coe_borelCyclicEquiv_boundedBorelToL2 (ξ : H)
    (f : TauCeti.BoundedBorelFunction (spectrum ℂ N)) :
    (N.borelCyclicEquiv ξ (MeasureTheory.boundedBorelToL2 (N.diagMeasure ξ) f) : H) =
      N.borelCalculus f ξ := by
  have h := LinearEquiv.extendOfIsometry_eq
    (LinearEquiv.refl ℂ (TauCeti.BoundedBorelFunction (spectrum ℂ N)))
    (MeasureTheory.boundedBorelToL2 (N.diagMeasure ξ)) (N.borelCyclicMap ξ)
    (MeasureTheory.denseRange_boundedBorelToL2 (N.diagMeasure ξ))
    (N.denseRange_borelCyclicMap ξ)
    (N.norm_borelCyclicMap_eq_norm_boundedBorelToL2 ξ) f
  exact congrArg Subtype.val h

/-- On any `L²`-class `hf.toLp f` of a bounded Borel symbol `f`, `N.borelCyclicEquiv ξ` evaluates
to `N.borelCalculus f ξ`. -/
theorem coe_borelCyclicEquiv_toLp (ξ : H)
    (f : TauCeti.BoundedBorelFunction (spectrum ℂ N)) (hf : MemLp f 2 (N.diagMeasure ξ)) :
    (N.borelCyclicEquiv ξ (hf.toLp f) : H) = N.borelCalculus f ξ := by
  have heq : hf.toLp f = MeasureTheory.boundedBorelToL2 (N.diagMeasure ξ) f :=
    Lp.ext (hf.coeFn_toLp.trans (MeasureTheory.coeFn_boundedBorelToL2 _ f).symm)
  rw [heq, N.coe_borelCyclicEquiv_boundedBorelToL2]

/-- `N.borelCyclicEquiv ξ` intertwines coordinate multiplication `N.spectralMul (N.diagMeasure ξ)`
with the restriction of `N` to `N.borelCyclicSubspace ξ`. -/
theorem borelCyclicEquiv_intertwine (ξ : H) (u : Lp ℂ 2 (N.diagMeasure ξ)) :
    N.borelCyclicEquiv ξ (N.spectralMul (N.diagMeasure ξ) u) =
      N.restrict (fun _ hy ↦ N.apply_mem_borelCyclicSubspace ξ hy) (N.borelCyclicEquiv ξ u) := by
  have hcont₁ : Continuous (fun v : Lp ℂ 2 (N.diagMeasure ξ) ↦
      N.borelCyclicEquiv ξ (N.spectralMul (N.diagMeasure ξ) v)) :=
    (N.borelCyclicEquiv ξ).continuous.comp (N.spectralMul (N.diagMeasure ξ)).continuous
  have hcont₂ : Continuous (fun v : Lp ℂ 2 (N.diagMeasure ξ) ↦
      N.restrict (fun _ hy ↦ N.apply_mem_borelCyclicSubspace ξ hy) (N.borelCyclicEquiv ξ v)) :=
    (N.restrict (fun _ hy ↦ N.apply_mem_borelCyclicSubspace ξ hy)).continuous.comp
      (N.borelCyclicEquiv ξ).continuous
  refine (MeasureTheory.denseRange_boundedBorelToL2 (N.diagMeasure ξ)).induction_on u
    (isClosed_eq hcont₁ hcont₂) fun f ↦ ?_
  have hmul : N.spectralMul (N.diagMeasure ξ)
      (MeasureTheory.boundedBorelToL2 (N.diagMeasure ξ) f) =
      MeasureTheory.boundedBorelToL2 (N.diagMeasure ξ) (N.spectrumId * f) := by
    rw [N.spectralMul_eq_iff]
    filter_upwards [MeasureTheory.coeFn_boundedBorelToL2 (N.diagMeasure ξ) f,
      MeasureTheory.coeFn_boundedBorelToL2 (N.diagMeasure ξ) (N.spectrumId * f)] with z hzf hzprod
    rw [hzf, hzprod]
    simp [N.spectrumId_apply]
  rw [hmul]
  apply Subtype.ext
  change (N.borelCyclicEquiv ξ (MeasureTheory.boundedBorelToL2 (N.diagMeasure ξ)
      (N.spectrumId * f)) : H) =
    N (N.borelCyclicEquiv ξ (MeasureTheory.boundedBorelToL2 (N.diagMeasure ξ) f) : H)
  rw [N.coe_borelCyclicEquiv_boundedBorelToL2 ξ (N.spectrumId * f),
    N.coe_borelCyclicEquiv_boundedBorelToL2 ξ f,
    map_mul, mul_apply_eq_comp, N.borelCalculus_spectrumId]

/-- The restriction of `N` to `N.borelCyclicSubspace ξ` is unitarily equivalent to
`N.spectralMul (N.diagMeasure ξ)`. -/
theorem isUnitarilyEquiv_restrict_borelCyclicSubspace (ξ : H) :
    (N.restrict (fun _ hy ↦ N.apply_mem_borelCyclicSubspace ξ hy)).IsUnitarilyEquiv
      (N.spectralMul (N.diagMeasure ξ)) :=
  (IsUnitarilyEquiv.symm ⟨N.borelCyclicEquiv ξ, N.borelCyclicEquiv_intertwine ξ⟩)

end BorelCyclicSubspace

end ContinuousLinearMap

/-! ### Radon–Nikodym weighted `L²` transfer -/

namespace MeasureTheory

section RnDerivTransfer

variable {X : Type*} [MeasurableSpace X]

private lemma measurableSet_rnDeriv_pos (ν μ : Measure X) :
    MeasurableSet {x : X | 0 < ν.rnDeriv μ x} :=
  measurableSet_lt measurable_const (Measure.measurable_rnDeriv ν μ)

private lemma ae_rnDeriv_toReal_pos_restrict (ν μ : Measure X) [SigmaFinite ν] :
    ∀ᵐ x ∂μ.restrict {x : X | 0 < ν.rnDeriv μ x}, 0 < (ν.rnDeriv μ x).toReal := by
  filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top ν μ),
    ae_restrict_mem (measurableSet_rnDeriv_pos ν μ)] with x hlt hpos
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

private lemma eq_restrict_rnDeriv_pos_withDensity {ν μ : Measure X} [SigmaFinite ν]
    [SigmaFinite μ] (hνμ : ν ≪ μ) :
    ν = (μ.restrict {x : X | 0 < ν.rnDeriv μ x}).withDensity
      (fun x ↦ ENNReal.ofReal (ν.rnDeriv μ x).toReal) := by
  let B : Set X := {x : X | 0 < ν.rnDeriv μ x}
  have hBm : MeasurableSet B := measurableSet_rnDeriv_pos ν μ
  ext S hS
  rw [withDensity_apply _ hS, Measure.restrict_restrict hS]
  have hcongr : ∫⁻ x in S ∩ B, ENNReal.ofReal (ν.rnDeriv μ x).toReal ∂μ =
      ∫⁻ x in S ∩ B, ν.rnDeriv μ x ∂μ := by
    refine setLIntegral_congr_fun_ae (hS.inter hBm) ?_
    filter_upwards [Measure.rnDeriv_lt_top ν μ] with x hlt _
    exact ENNReal.ofReal_toReal hlt.ne
  have hcompl : ∫⁻ x in S \ B, ν.rnDeriv μ x ∂μ = 0 := by
    rw [setLIntegral_eq_zero_iff (hS.diff hBm) (Measure.measurable_rnDeriv ν μ)]
    refine Eventually.of_forall fun x hx ↦ ?_
    exact nonpos_iff_eq_zero.1 (not_lt.1 hx.2)
  have hsplit : ∫⁻ x in S, ν.rnDeriv μ x ∂μ =
      ∫⁻ x in S ∩ B, ν.rnDeriv μ x ∂μ + ∫⁻ x in S \ B, ν.rnDeriv μ x ∂μ := by
    conv_lhs => rw [← inter_union_sdiff S B]
    exact lintegral_union (hS.diff hBm) disjoint_inf_sdiff
  rw [hcongr, ← add_zero (∫⁻ x in S ∩ B, ν.rnDeriv μ x ∂μ), ← hcompl, ← hsplit,
    ← withDensity_apply _ hS, Measure.withDensity_rnDeriv_eq ν μ hνμ]

/-- Restricting `μ` to `{x | 0 < ν.rnDeriv μ x}` is absolutely continuous with respect to `ν`
whenever `ν ≪ μ` for `σ`-finite measures `ν` and `μ`. -/
theorem restrict_rnDeriv_pos_absolutelyContinuous {ν μ : Measure X} [SigmaFinite ν]
    [SigmaFinite μ] (hνμ : ν ≪ μ) :
    μ.restrict {x : X | 0 < ν.rnDeriv μ x} ≪ ν := by
  let B : Set X := {x : X | 0 < ν.rnDeriv μ x}
  have hBm : MeasurableSet B := measurableSet_rnDeriv_pos ν μ
  refine Measure.AbsolutelyContinuous.mk fun S hS hνS ↦ ?_
  rw [Measure.restrict_apply hS]
  have h0 : ∫⁻ x in S ∩ B, ν.rnDeriv μ x ∂μ = 0 := by
    rw [← withDensity_apply _ (hS.inter hBm), Measure.withDensity_rnDeriv_eq ν μ hνμ]
    exact measure_mono_null inter_subset_left hνS
  rw [setLIntegral_eq_zero_iff (hS.inter hBm) (Measure.measurable_rnDeriv ν μ)] at h0
  exact measure_mono_null
    (fun x (hx : x ∈ S ∩ B) ↦ fun h0x : x ∈ S ∩ B → ν.rnDeriv μ x = 0 ↦ hx.2.ne' (h0x hx))
    (ae_iff.1 h0)

/-- **Radon–Nikodym weighted `L²` transfer.** For `σ`-finite measures `ν ≪ μ` on `X`,
multiplication by `x ↦ √((ν.rnDeriv μ x).toReal)` defines a complex linear isometric equivalence
`Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict {x | 0 < ν.rnDeriv μ x})`. -/
def rnDerivL2Equiv {ν μ : Measure X} [SigmaFinite ν] [SigmaFinite μ] (hνμ : ν ≪ μ) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict {x : X | 0 < ν.rnDeriv μ x}) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℂ) (eq_restrict_rnDeriv_pos_withDensity hνμ)).trans
    (TauCeti.weightL2Isometry ℂ (μ.restrict {x : X | 0 < ν.rnDeriv μ x})
      (fun x ↦ (ν.rnDeriv μ x).toReal)
      (ae_rnDeriv_toReal_pos_restrict ν μ)
      (Measure.measurable_rnDeriv ν μ).ennreal_toReal.aemeasurable)

/-- `rnDerivL2Equiv hνμ` acts `(μ.restrict {x | 0 < ν.rnDeriv μ x})`-almost everywhere by
`f ↦ fun x ↦ √((ν.rnDeriv μ x).toReal) • f x`. -/
theorem coeFn_rnDerivL2Equiv {ν μ : Measure X} [SigmaFinite ν] [SigmaFinite μ]
    (hνμ : ν ≪ μ) (f : Lp ℂ 2 ν) :
    (rnDerivL2Equiv hνμ f : X → ℂ) =ᵐ[μ.restrict {x : X | 0 < ν.rnDeriv μ x}]
      fun x ↦ √((ν.rnDeriv μ x).toReal) • (f : X → ℂ) x := by
  dsimp only [rnDerivL2Equiv, LinearIsometryEquiv.trans_apply]
  filter_upwards [TauCeti.coeFn_weightL2Isometry ℂ (μ.restrict {x : X | 0 < ν.rnDeriv μ x})
    (fun x ↦ (ν.rnDeriv μ x).toReal) (ae_rnDeriv_toReal_pos_restrict ν μ)
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal.aemeasurable
    (TauCeti.castLpₗᵢ (𝕜 := ℂ) (eq_restrict_rnDeriv_pos_withDensity hνμ) f)] with x hx
  rwa [TauCeti.coeFn_castLpₗᵢ] at hx

/-- The inverse `(rnDerivL2Equiv hνμ).symm` acts `(μ.restrict {x | 0 < ν.rnDeriv μ x})`-almost
everywhere by `g ↦ fun x ↦ (√((ν.rnDeriv μ x).toReal))⁻¹ • g x`. -/
theorem coeFn_rnDerivL2Equiv_symm {ν μ : Measure X} [SigmaFinite ν] [SigmaFinite μ]
    (hνμ : ν ≪ μ) (g : Lp ℂ 2 (μ.restrict {x : X | 0 < ν.rnDeriv μ x})) :
    ((rnDerivL2Equiv hνμ).symm g : X → ℂ) =ᵐ[μ.restrict {x : X | 0 < ν.rnDeriv μ x}]
      fun x ↦ (√((ν.rnDeriv μ x).toReal))⁻¹ • (g : X → ℂ) x := by
  dsimp only [rnDerivL2Equiv, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
  filter_upwards [TauCeti.coeFn_weightL2Isometry_symm ℂ (μ.restrict {x : X | 0 < ν.rnDeriv μ x})
    (fun x ↦ (ν.rnDeriv μ x).toReal) (ae_rnDeriv_toReal_pos_restrict ν μ)
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal.aemeasurable g] with x hx
  rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ]
  exact hx

end RnDerivTransfer

end MeasureTheory

namespace ContinuousLinearMap

section RnDerivIntertwine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For `σ`-finite measures `ν ≪ μ` on `spectrum ℂ N`, `MeasureTheory.rnDerivL2Equiv hνμ`
intertwines `N.spectralMul ν` with `N.spectralMul (μ.restrict {z | 0 < ν.rnDeriv μ z})`. -/
theorem rnDerivL2Equiv_spectralMul (N : H →L[ℂ] H)
    {ν μ : Measure (spectrum ℂ N)} [SigmaFinite ν] [SigmaFinite μ] (hνμ : ν ≪ μ)
    (f : Lp ℂ 2 ν) :
    MeasureTheory.rnDerivL2Equiv hνμ (N.spectralMul ν f) =
      N.spectralMul (μ.restrict {z : spectrum ℂ N | 0 < ν.rnDeriv μ z})
        (MeasureTheory.rnDerivL2Equiv hνμ f) := by
  symm
  rw [N.spectralMul_eq_iff]
  have hac := MeasureTheory.restrict_rnDeriv_pos_absolutelyContinuous hνμ
  filter_upwards [MeasureTheory.coeFn_rnDerivL2Equiv hνμ f,
    MeasureTheory.coeFn_rnDerivL2Equiv hνμ (N.spectralMul ν f),
    (N.coeFn_spectralMul ν f).filter_mono hac.ae_le] with z hzf hzNf hmul
  rw [hzf, hzNf, hmul, Complex.real_smul, Complex.real_smul]
  ring

/-- Whenever `ν ≪ μ` for `σ`-finite (in particular finite) Borel measures on `spectrum ℂ N`,
`N.spectralMul ν` is unitarily equivalent to
`N.spectralMul (μ.restrict {z | 0 < ν.rnDeriv μ z})`. -/
theorem isUnitarilyEquiv_spectralMul_restrict_rnDeriv_pos (N : H →L[ℂ] H)
    {ν μ : Measure (spectrum ℂ N)} [SigmaFinite ν] [SigmaFinite μ] (hνμ : ν ≪ μ) :
    (N.spectralMul ν).IsUnitarilyEquiv
      (N.spectralMul (μ.restrict {z : spectrum ℂ N | 0 < ν.rnDeriv μ z})) :=
  ⟨MeasureTheory.rnDerivL2Equiv hνμ, N.rnDerivL2Equiv_spectralMul hνμ⟩

end RnDerivIntertwine

end ContinuousLinearMap
