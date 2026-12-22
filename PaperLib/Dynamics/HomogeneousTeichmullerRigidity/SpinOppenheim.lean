module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
public import TauCeti.Geometry.Lie.Subgroup.SpecialLinear
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
public import TauCeti.LinearAlgebra.QuadraticForm.Matrix

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Image

/-! # Special Linear Lie Structure, Spin Homomorphism, and Oppenheim Foundations
standard Lean axioms Lie-theoretic, quadratic-form, exterior-power, and ergodic-averaging
foundations for
: `SL(n, ℝ)` Lie structure, `SL(2, ℝ)` subgroup classification, split
ternary form `Q₀`, spin map `SL(2, ℝ) →* SL(3, ℝ)`, `so(Q₀)` maximality, Poincaré-recurrence Borel
invariance, `ℚ`-rationality descent, primitive frames, polynomial maps, and empirical measures.

## Main declarations
- `Dynamics.slToGLRange`, `Dynamics.slLieModel`, `Dynamics.instLieGroupSpecialLinearGroup`,
  `Dynamics.pathConnectedSpace_specialLinearGroup`, `Dynamics.eq_of_lieSubalgebraOfSubgroup_eq`,
  `Dynamics.isAdUnipotent_sl_of_isNilpotent_sub_one`, `Dynamics.sl2_lieSubalgebra_classification`,
  `Dynamics.eq_sl2UpperHorocycle_or_upperParabolic_or_top_of_le`.
- `Dynamics.splitFormQ0`, `Dynamics.exists_sl3_scale_splitFormQ0`, `Dynamics.sl2SpinHom`,
  `Dynamics.soSplitConnectedSubgroup`, `Dynamics.soSplitLieSubalgebra`,
  `Dynamics.soSplit_lieSubalgebra_maximal`, `Dynamics.eq_soSplitConnectedSubgroup_or_top_of_le`,
  `Dynamics.eq_smul_splitFormQ0Matrix_of_soSplit_invariant`,
  `Dynamics.eq_smul_splitFormQ0Matrix_of_isMeasureLattice`,
  `Dynamics.exists_rat_symm_of_real_invariant`, `Dynamics.IsIrrationalQuadraticForm`.
- `Dynamics.IsPrimitiveIntFrame`, `Dynamics.one_le_norm_intFrameWedge`,
  `Dynamics.IsPolynomialSLMap`, `Dynamics.isPolynomialSLMap_exp_nilpotent`,
  `Dynamics.empiricalOrbitMeasure`, `Dynamics.abs_integral_shift_empiricalOrbitMeasure_le`. -/

public section
open Filter MeasureTheory Set Topology BoundedContinuousFunction
open scoped ContDiff ENNReal Manifold Matrix MatrixGroups Matrix.Norms.Operator Pointwise
namespace Dynamics

/-! ### 1. Canonical $\mathrm{SL}(n, \mathbb{R})$ Lie group, connectedness, and uniqueness -/
section SpecialLinearLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace ContMDiffMul.boundarylessManifold
  LieGroup.minSmoothness_of_isRCLikeNormedField
/-- The embedded image of `SL(n, ℝ)` inside `GL (Fin n) ℝ`. -/
def slToGLRange (n : ℕ) : Subgroup (GL (Fin n) ℝ) :=
  (Matrix.SpecialLinearGroup.toGL : SL(n, ℝ) →* GL (Fin n) ℝ).range
/-- Definitional unfolding of `Dynamics.slToGLRange`. -/
theorem slToGLRange_def (n : ℕ) :
    slToGLRange n = (Matrix.SpecialLinearGroup.toGL : SL(n, ℝ) →* GL (Fin n) ℝ).range := by rfl
/-- Model vector space of `SL(n, ℝ)`, given by the Lie algebra of its image in `GL (Fin n) ℝ`. -/
noncomputable abbrev slLieModel (n : ℕ) :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (slToGLRange n)).toSubmodule
/-- Embedded Lie subgroup data for `Dynamics.slToGLRange n` inside `GL (Fin n) ℝ`. -/
noncomputable def slEmbeddedData (n : ℕ) : TauCeti.Lie.EmbeddedLieSubgroupData
    𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (slToGLRange n) (slLieModel n) :=
  TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (TauCeti.Lie.isClosed_range_toGL (n := Fin n) (𝕂 := ℝ))
/-- Canonical homeomorphism from `SL(n, ℝ)` onto its closed image `Dynamics.slToGLRange n`. -/
noncomputable def slToGLRangeHomeomorph (n : ℕ) : SL(n, ℝ) ≃ₜ slToGLRange n where
  toFun g := ⟨g.toGL, ⟨g, rfl⟩⟩
  invFun u := ⟨u.val.val, by obtain ⟨g, hg⟩ := u.property; simp [← hg]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  continuous_toFun := Matrix.SpecialLinearGroup.continuous_toGL.subtype_mk _
  continuous_invFun := (Units.continuous_val.comp continuous_subtypeVal).subtype_mk _
/-- Embedded charts on `Dynamics.slToGLRange n` inherited from `GL (Fin n) ℝ`. -/
noncomputable instance instChartedSpaceSlToGLRange (n : ℕ) :
    ChartedSpace (slLieModel n) (slToGLRange n) := (slEmbeddedData n).chartedSpace
/-- Embedded $C^\infty$ real Lie group structure on `Dynamics.slToGLRange n`. -/
noncomputable instance instLieGroupSlToGLRange (n : ℕ) :
    LieGroup 𝓘(ℝ, slLieModel n) ∞ (slToGLRange n) := (slEmbeddedData n).lieGroup
/-- Canonical smooth manifold charts on `SL(n, ℝ)` pulled back from `Dynamics.slToGLRange n`. -/
noncomputable instance instChartedSpaceSpecialLinearGroup (n : ℕ) :
    ChartedSpace (slLieModel n) SL(n, ℝ) :=
  (slToGLRangeHomeomorph n).isLocalHomeomorph.chartedSpaceComap
/-- Canonical $C^\infty$ real Lie group structure on `SL(n, ℝ)` inherited from `GL (Fin n) ℝ`. -/
noncomputable instance instLieGroupSpecialLinearGroup (n : ℕ) :
    LieGroup 𝓘(ℝ, slLieModel n) ∞ SL(n, ℝ) :=
  (slToGLRangeHomeomorph n).isLocalHomeomorph.lieGroup_chartedSpaceComap
    fun _ _ ↦ Subtype.ext (Units.ext rfl)
/-- `SL(n, ℝ)` is path-connected for every `n : ℕ`, proved via transvection generation. -/
theorem pathConnectedSpace_specialLinearGroup (n : ℕ) : PathConnectedSpace SL(n, ℝ) := by
  let J : Subgroup SL(n, ℝ) :=
    { carrier := {g : SL(n, ℝ) | Joined 1 g}, one_mem' := Joined.refl 1
      mul_mem' := fun ⟨γa⟩ ⟨γb⟩ ↦
        ⟨⟨⟨fun s ↦ γa s * γb s, γa.continuous.mul γb.continuous⟩, by simp, by simp⟩⟩
      inv_mem' := fun ⟨γ⟩ ↦ ⟨⟨⟨fun s ↦ (γ s)⁻¹, γ.continuous.inv⟩, by simp, by simp⟩⟩ }
  have hJ_top : J = ⊤ := by
    rw [eq_top_iff, ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field,
      Subgroup.closure_le]
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨⟨fun s ↦ Matrix.SpecialLinearGroup.transvection t.hij ((s : ℝ) * t.c),
      Continuous.subtype_mk (continuous_matrix fun a b ↦ by
        simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
        refine continuous_const.add ?_; split_ifs <;> fun_prop) _⟩, by ext a b; simp,
      by ext a b; simp [Matrix.SpecialLinearGroup.transvection_coe,
        Matrix.TransvectionStruct.toSpecialLinearGroup]⟩⟩
  exact PathConnectedSpace.mk ⟨1⟩ fun g₁ g₂ ↦
    Joined.trans (show g₁ ∈ J from hJ_top ▸ Subgroup.mem_top g₁).symm
      (show g₂ ∈ J from hJ_top ▸ Subgroup.mem_top g₂)
/-- The real special linear group `SL(n, ℝ)` is connected for every `n : ℕ`. -/
theorem connectedSpace_specialLinearGroup (n : ℕ) : ConnectedSpace SL(n, ℝ) :=
  @PathConnectedSpace.connectedSpace _ _ (pathConnectedSpace_specialLinearGroup n)
/-- **Cartan closed-connected subgroup uniqueness**: equal Lie subalgebras imply equal subgroups. -/
theorem eq_of_lieSubalgebraOfSubgroup_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    {L₁ L₂ : Subgroup G} (hL₁_cl : IsClosed (L₁ : Set G)) (hL₁_conn : IsConnected (L₁ : Set G))
    (hL₂_cl : IsClosed (L₂ : Set G)) (hL₂_conn : IsConnected (L₂ : Set G))
    (hlie : TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) L₁ =
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) L₂) : L₁ = L₂ := by
  have hle {A B : Subgroup G} (hAcl : IsClosed (A : Set G)) (hAconn : IsConnected (A : Set G))
      (hBcl : IsClosed (B : Set G)) (hAB : TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) A ≤
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) B) : A ≤ B := by
    obtain ⟨dA⟩ :=
      TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := I) hAcl
    let _ := dA.chartedSpace; let _ := dA.lieGroup
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation
        (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
    let _ : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hAconn.isPreconnected
    have hrange : MonoidHom.range dA.subtypeVal.toMonoidHom ≤ B :=
      (dA.subtypeVal.range_le_iff_forall_lieExp_mem B).mpr fun X ↦
        TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hBcl (hAB (by
          simpa only [dA.lieMapSubtypeVal_apply] using
            dA.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup X))
    exact fun a ha ↦ hrange ⟨⟨a, ha⟩, dA.subtypeVal_apply _⟩
  exact le_antisymm (hle hL₁_cl hL₁_conn hL₂_cl hlie.le) (hle hL₂_cl hL₂_conn hL₁_cl hlie.ge)
private lemma clm_pow_intertwine {E F : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F] (f : E → F) (A : E →L[ℝ] E) (B : F →L[ℝ] F)
    (h : ∀ x, f (A x) = B (f x)) (m : ℕ) (x : E) : f ((A ^ m) x) = (B ^ m) (f x) := by
  induction m with | zero => rfl | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, h, ih, pow_succ', mul_apply_eq_comp]
private lemma isAdUnipotent_of_injective_groupLieAlgebraMap
    {E₁ E₂ H₁ H₂ G₁ G₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₁] [TopologicalSpace H₂]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace G₁] [ChartedSpace H₁ G₁] [Group G₁] [LieGroup I₁ ∞ G₁]
    [TopologicalSpace G₂] [ChartedSpace H₂ G₂] [Group G₂] [LieGroup I₂ ∞ G₂]
    (φ : G₁ →* G₂) (hinj : Function.Injective (φ.groupLieAlgebraMap I₁ I₂))
    {u : G₁} (hu : IsAdUnipotent I₂ (φ u)) : IsAdUnipotent I₁ u := by
  rw [isAdUnipotent_iff] at hu ⊢; obtain ⟨k, hk⟩ := hu; let dφ := φ.groupLieAlgebraMap I₁ I₂
  let TK := TauCeti.Lie.adjointContinuousLinearMap (I := I₁) u -
    ContinuousLinearMap.id ℝ (GroupLieAlgebra I₁ G₁)
  let TG := TauCeti.Lie.adjointContinuousLinearMap (I := I₂) (φ u) -
    ContinuousLinearMap.id ℝ (GroupLieAlgebra I₂ G₂)
  have hinter (Y) : dφ (TK Y) = TG (dφ Y) := by
    change dφ (TauCeti.Lie.adjointContinuousLinearMap (I := I₁) u Y - Y) =
      TauCeti.Lie.adjointContinuousLinearMap (I := I₂) (φ u) (dφ Y) - dφ Y
    rw [map_sub, φ.groupLieAlgebraMap_adjointContinuousLinearMap (J := I₁) (I := I₂) u Y]
  refine ⟨k, ContinuousLinearMap.ext fun X ↦ hinj (show dφ ((TK ^ k) X) = dφ 0 by
    rw [clm_pow_intertwine dφ TK TG hinter k X, hk, zero_apply, map_zero])⟩
private lemma isAdUnipotent_toGL_of_isNilpotent_sub_one {n : ℕ} {u : SL(n, ℝ)}
    (hu : IsNilpotent ((u : Matrix (Fin n) (Fin n) ℝ) - 1)) :
    IsAdUnipotent 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) u.toGL := by
  rw [isAdUnipotent_iff]
  let M := Matrix (Fin n) (Fin n) ℝ; let IGL := 𝓘(ℝ, M); let L := GroupLieAlgebra IGL (GL (Fin n) ℝ)
  let N : M := (u : M) - 1; let P : M := ((u⁻¹ : SL(n, ℝ)) : M) - 1
  have hu1 : ((u⁻¹ : SL(n, ℝ)) : M) * (u : M) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hu2 : (u : M) * ((u⁻¹ : SL(n, ℝ)) : M) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hP_nil : IsNilpotent P :=
    (show P = -((u⁻¹ : SL(n, ℝ)) : M) * N by simp only [P, N, mul_sub, mul_one, neg_mul, hu1]; abel)
      ▸ (show Commute (-((u⁻¹ : SL(n, ℝ)) : M)) N by
        simp only [Commute, SemiconjBy, N, neg_mul, mul_neg, mul_sub, sub_mul, mul_one, one_mul,
          hu1, hu2]; abel).isNilpotent_mul_left hu
  let LN : M →L[ℝ] M := (LinearMap.mulLeft ℝ N).toContinuousLinearMap
  let RP : M →L[ℝ] M := (LinearMap.mulRight ℝ P).toContinuousLinearMap
  have hcommLR : Commute LN RP := ContinuousLinearMap.ext fun X ↦ (Matrix.mul_assoc N X P).symm
  have hLN_nil : IsNilpotent LN := by
    obtain ⟨k, hk⟩ := hu; refine ⟨k, ContinuousLinearMap.ext fun X ↦ ?_⟩
    have hp (m : ℕ) : (LN ^ m) X = N ^ m * X := by induction m with | zero => simp | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']; exact (Matrix.mul_assoc N (N ^ m) X).symm
    rw [hp k, hk, Matrix.zero_mul]; rfl
  have hRP_nil : IsNilpotent RP := by
    obtain ⟨k, hk⟩ := hP_nil; refine ⟨k, ContinuousLinearMap.ext fun X ↦ ?_⟩
    have hp (m : ℕ) : (RP ^ m) X = X * P ^ m := by induction m with | zero => simp | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ]; exact Matrix.mul_assoc X (P ^ m) P
    rw [hp k, hk, Matrix.mul_zero]; rfl
  let TGL : L →L[ℝ] L :=
    TauCeti.Lie.adjointContinuousLinearMap (I := IGL) u.toGL - ContinuousLinearMap.id ℝ L
  let S : M →L[ℝ] M := LN + RP + LN * RP
  have hT_apply (X : M) : TGL (X : L) = ((S X : M) : L) := by
    let XL : L := X; let A : M := TauCeti.Lie.tangentAd (I := IGL) u.toGL XL
    have hsub : TGL XL = TauCeti.Lie.tangentAd (I := IGL) u.toGL XL - XL := by
      change (TauCeti.Lie.adjointContinuousLinearMap (I := IGL) u.toGL -
        ContinuousLinearMap.id ℝ L) XL = _
      rw [sub_apply, ContinuousLinearMap.id_apply, ← TauCeti.Lie.tangentAd_apply]
    have hadj : A = (u : M) * X * ((u⁻¹ : SL(n, ℝ)) : M) := by
      change (TauCeti.Lie.tangentAd (I := IGL) u.toGL XL : M) = _
      rw [TauCeti.Lie.tangentAd_units (R := M) u.toGL X,
        show ((u.toGL⁻¹ : GL (Fin n) ℝ) : M) = ((u⁻¹ : SL(n, ℝ)) : M) by rw [← map_inv]; rfl]; rfl
    change (TGL XL : M) = S X; rw [show (TGL XL : M) = A - X from hsub, hadj]
    change (u : M) * X * ((u⁻¹ : SL(n, ℝ)) : M) - X = N * X + X * P + N * (X * P)
    simp only [N, P, sub_mul, mul_sub, one_mul, mul_one, mul_assoc]; abel
  obtain ⟨k, hk⟩ := (((Commute.refl LN).mul_right hcommLR).add_left
      (hcommLR.symm.mul_right (Commute.refl RP))).isNilpotent_add
    (hcommLR.isNilpotent_add hLN_nil hRP_nil) (hcommLR.isNilpotent_mul_right hLN_nil)
  let toL : M → L := id; let toM : L → M := id
  have hp (m : ℕ) (Y : L) : (TGL ^ m) Y = toL ((S ^ m) (toM Y)) := by
    induction m with | zero => rfl | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, show TGL (toL ((S ^ m) (toM Y))) =
        toL (S ((S ^ m) (toM Y))) from hT_apply _, pow_succ', mul_apply_eq_comp]
  exact ⟨k, ContinuousLinearMap.ext fun X ↦ (hp k X).trans (by rw [hk]; rfl)⟩
/-- Any `u : SL(n, ℝ)` with nilpotent `u - 1` is $\mathrm{Ad}$-unipotent in `SL(n, ℝ)`. -/
theorem isAdUnipotent_sl_of_isNilpotent_sub_one {n : ℕ} {u : SL(n, ℝ)}
    (hu : IsNilpotent ((u : Matrix (Fin n) (Fin n) ℝ) - 1)) :
    IsAdUnipotent 𝓘(ℝ, slLieModel n) u := by
  let IGL := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ); let ISL := 𝓘(ℝ, slLieModel n)
  let d := slEmbeddedData n; let e := slToGLRangeHomeomorph n
  have he_ld : IsLocalDiffeomorph ISL ISL ∞ e :=
    e.isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceComap (n := ∞)
  refine isAdUnipotent_of_injective_groupLieAlgebraMap (I₁ := ISL) (I₂ := IGL)
    (Matrix.SpecialLinearGroup.toGL : SL(n, ℝ) →* GL (Fin n) ℝ) (fun X Y hXY ↦ ?_)
    (isAdUnipotent_toGL_of_isNilpotent_sub_one hu)
  rw [MonoidHom.groupLieAlgebraMap_apply, MonoidHom.groupLieAlgebraMap_apply] at hXY
  change mfderiv ISL IGL ((Subtype.val : slToGLRange n → GL (Fin n) ℝ) ∘ e) 1 X =
    mfderiv ISL IGL ((Subtype.val : slToGLRange n → GL (Fin n) ℝ) ∘ e) 1 Y at hXY
  rw [mfderiv_comp (1 : SL(n, ℝ)) ((d.contMDiff_subtypeVal (e 1)).mdifferentiableAt (by simp))
    ((he_ld.contMDiff 1).mdifferentiableAt (by simp))] at hXY
  have h1 := d.injective_mfderiv_subtypeVal (e 1) hXY
  rw [← (he_ld 1).mfderivToContinuousLinearEquiv_coe (by simp)] at h1
  exact ((he_ld 1).mfderivToContinuousLinearEquiv (by simp)).injective h1
private noncomputable def slSubgroupLieSubalgebra {n : ℕ} (L : Subgroup SL(n, ℝ)) :
    LieSubalgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
    (L.map Matrix.SpecialLinearGroup.toGL)).comap
    (((TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm :
      _ →ₗ⁅ℝ⁆ _).comp (LieAlgebra.SpecialLinear.sl (Fin n) ℝ).incl)
private lemma isClosed_map_toGL {n : ℕ} {L : Subgroup SL(n, ℝ)} (hL : IsClosed (L : Set SL(n, ℝ))) :
    IsClosed ((L.map Matrix.SpecialLinearGroup.toGL : Subgroup (GL (Fin n) ℝ)) :
      Set (GL (Fin n) ℝ)) := Matrix.SpecialLinearGroup.isClosedEmbedding_toGL.isClosedMap _ hL
private lemma mem_slSubgroupLieSubalgebra_iff {n : ℕ} {L : Subgroup SL(n, ℝ)}
    (hL : IsClosed (L : Set SL(n, ℝ))) (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :
    X ∈ slSubgroupLieSubalgebra L ↔ ∀ t : ℝ, (⟨NormedSpace.exp (t • X.val),
      Matrix.det_exp_eq_one_of_mem_sl (t • X.val)
        ((LieAlgebra.SpecialLinear.sl (Fin n) ℝ).smul_mem t X.property)⟩ : SL(n, ℝ)) ∈ L := by
  change (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm X.val ∈
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
      (L.map Matrix.SpecialLinearGroup.toGL) ↔ _
  rw [TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
    (isClosed_map_toGL hL)]
  refine forall_congr' fun t ↦ ⟨fun ⟨g, hg, hge⟩ ↦ ?_,
    fun ht ↦ ⟨⟨NormedSpace.exp (t • X.val), Matrix.det_exp_eq_one_of_mem_sl _
      ((LieAlgebra.SpecialLinear.sl (Fin n) ℝ).smul_mem t X.property)⟩, ht,
      Units.ext (by rw [TauCeti.expUnit_coe]; rfl)⟩⟩
  exact (Subtype.ext (by simpa [TauCeti.expUnit_coe] using (congrArg Units.val hge).symm) :
    (⟨NormedSpace.exp (t • X.val), Matrix.det_exp_eq_one_of_mem_sl (t • X.val)
      ((LieAlgebra.SpecialLinear.sl (Fin n) ℝ).smul_mem t X.property)⟩ : SL(n, ℝ)) = g).symm ▸ hg
private lemma eq_of_slSubgroupLieSubalgebra_eq {n : ℕ} {L₁ L₂ : Subgroup SL(n, ℝ)}
    (hL₁_cl : IsClosed (L₁ : Set SL(n, ℝ))) (hL₁_conn : IsConnected (L₁ : Set SL(n, ℝ)))
    (hL₂_cl : IsClosed (L₂ : Set SL(n, ℝ))) (hL₂_conn : IsConnected (L₂ : Set SL(n, ℝ)))
    (hlie : slSubgroupLieSubalgebra L₁ = slSubgroupLieSubalgebra L₂) : L₁ = L₂ := by
  let IGL := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
  let e := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)
  have hK_le {A B : Subgroup SL(n, ℝ)} (hAB : slSubgroupLieSubalgebra A = slSubgroupLieSubalgebra B)
      : TauCeti.Lie.lieSubalgebraOfSubgroup (I := IGL) (A.map Matrix.SpecialLinearGroup.toGL) ≤
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := IGL) (B.map Matrix.SpecialLinearGroup.toGL) := by
    intro Z hZ
    have hsub := TauCeti.Lie.lieSubalgebraOfSubgroup_mono (I := IGL)
      (K := A.map Matrix.SpecialLinearGroup.toGL) (K' := slToGLRange n)
      (by rintro _ ⟨g, _, rfl⟩; exact ⟨g, rfl⟩)
    have hZeq : Z = e.symm (e Z) := (e.symm_apply_apply Z).symm
    have hsl : e Z ∈ LieAlgebra.SpecialLinear.sl (Fin n) ℝ :=
      (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sl _).mp
        (hZeq ▸ hsub hZ)
    have hZ' : e.symm (e Z) ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := IGL)
        (A.map Matrix.SpecialLinearGroup.toGL) := hZeq ▸ hZ
    have hmemA : (⟨e Z, hsl⟩ : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) ∈
        slSubgroupLieSubalgebra A := hZ'
    rw [hAB] at hmemA
    exact hZeq.symm ▸ (hmemA : e.symm (e Z) ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := IGL)
      (B.map Matrix.SpecialLinearGroup.toGL))
  exact Subgroup.map_injective Matrix.SpecialLinearGroup.toGL_injective
    (eq_of_lieSubalgebraOfSubgroup_eq (isClosed_map_toGL hL₁_cl)
      (hL₁_conn.image _ Matrix.SpecialLinearGroup.continuous_toGL.continuousOn)
      (isClosed_map_toGL hL₂_cl)
      (hL₂_conn.image _ Matrix.SpecialLinearGroup.continuous_toGL.continuousOn)
      (le_antisymm (hK_le hlie) (hK_le hlie.symm)))
private lemma slSubgroupLieSubalgebra_top (n : ℕ) :
    slSubgroupLieSubalgebra (⊤ : Subgroup SL(n, ℝ)) = ⊤ :=
  eq_top_iff.mpr fun X _ ↦ (mem_slSubgroupLieSubalgebra_iff isClosed_univ X).mpr fun _ ↦ trivial
private lemma eq_top_of_slSubgroupLieSubalgebra_eq_top {n : ℕ} {L : Subgroup SL(n, ℝ)}
    (hL_cl : IsClosed (L : Set SL(n, ℝ))) (hL_conn : IsConnected (L : Set SL(n, ℝ)))
    (htop : slSubgroupLieSubalgebra L = ⊤) : L = ⊤ := by
  have _ : ConnectedSpace SL(n, ℝ) := connectedSpace_specialLinearGroup n
  exact eq_of_slSubgroupLieSubalgebra_eq hL_cl hL_conn
    (Subgroup.coe_top (G := SL(n, ℝ)) ▸ isClosed_univ)
    (Subgroup.coe_top (G := SL(n, ℝ)) ▸ isConnected_univ)
    (htop.trans (slSubgroupLieSubalgebra_top n).symm)
end SpecialLinearLieGroup

/-! ### 2. Upper horocycle subgroup and $\mathrm{SL}(2, \mathbb{R})$ subgroup classification -/
section SL2SubgroupClassification
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace
/-- `sl2UpperHorocycleSubgroup` is closed in `SL(2, ℝ)`. -/
theorem isClosed_sl2UpperHorocycleSubgroup :
    IsClosed (sl2UpperHorocycleSubgroup : Set SL(2, ℝ)) := by
  rw [show (sl2UpperHorocycleSubgroup : Set SL(2, ℝ)) =
      {g | g.val 0 0 = 1} ∩ ({g | g.val 1 0 = 0} ∩ {g | g.val 1 1 = 1}) by
    ext g; simp only [SetLike.mem_coe, mem_sl2UpperHorocycleSubgroup_iff, mem_inter_iff,
      mem_ofPred_eq]
    refine ⟨by rintro ⟨s, rfl⟩; simp, fun ⟨h00, h10, h11⟩ ↦ ⟨g.val 0 1, ?_⟩⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]]
  have hc (i j : Fin 2) : Continuous fun g : SL(2, ℝ) ↦ g.val i j :=
    (continuous_apply_apply i j).comp continuous_subtypeVal
  exact (isClosed_eq (hc 0 0) continuous_const).inter
    ((isClosed_eq (hc 1 0) continuous_const).inter (isClosed_eq (hc 1 1) continuous_const))
/-- `sl2UpperHorocycleSubgroup` is connected in `SL(2, ℝ)`. -/
theorem isConnected_sl2UpperHorocycleSubgroup :
    IsConnected (sl2UpperHorocycleSubgroup : Set SL(2, ℝ)) := by
  rw [show (sl2UpperHorocycleSubgroup : Set SL(2, ℝ)) = sl2UpperHorocycle '' univ by ext g; simp]
  exact isConnected_univ.image sl2UpperHorocycle continuous_sl2UpperHorocycle.continuousOn
private lemma continuous_sl2UpperHorocycleHom : Continuous sl2UpperHorocycleHom :=
  (show (sl2UpperHorocycleHom : Multiplicative ℝ → SL(2, ℝ)) =
    sl2UpperHorocycle ∘ Multiplicative.toAdd from funext sl2UpperHorocycleHom_def) ▸
    continuous_sl2UpperHorocycle.comp (continuous_id : Continuous (Multiplicative.toAdd : _ → ℝ))
/-- `sl2UpperHorocycleSubgroup` is generated by continuous $\mathrm{Ad}$-unipotent flows. -/
theorem isAdUnipotentOneParamGenerated_sl2UpperHorocycleSubgroup :
    IsAdUnipotentOneParamGenerated 𝓘(ℝ, slLieModel 2) sl2UpperHorocycleSubgroup := by
  rw [sl2UpperHorocycleSubgroup_def]
  refine isAdUnipotentOneParamGenerated_range _ sl2UpperHorocycleHom
    continuous_sl2UpperHorocycleHom fun t ↦ isAdUnipotent_sl_of_isNilpotent_sub_one ⟨2, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2UpperHorocycleHom_def, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
private lemma sl2_eq_linear_comb (Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    Y = Y.val 0 1 • LieAlgebra.SpecialLinear.single (n := Fin 2) (R := ℝ) 0 1 zero_ne_one 1 +
        Y.val 0 0 • LieAlgebra.SpecialLinear.singleSubSingle (n := Fin 2) (R := ℝ) 0 1 1 +
        Y.val 1 0 • LieAlgebra.SpecialLinear.single (n := Fin 2) (R := ℝ) 1 0 one_ne_zero 1 := by
  have htr : Y.val 0 0 + Y.val 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp Y.property
  ext i j; fin_cases i <;> fin_cases j <;> simp; linarith
/-- **Lie subalgebra classification in $\mathfrak{sl}_2$** above $E_{01}$. -/
theorem sl2_lieSubalgebra_classification
    (𝔨 : LieSubalgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))
    (hE : LieAlgebra.SpecialLinear.single (n := Fin 2) (R := ℝ) 0 1 zero_ne_one 1 ∈ 𝔨) :
    𝔨.toSubmodule = Submodule.span ℝ {LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1} ∨
      𝔨.toSubmodule = Submodule.span ℝ
        {LieAlgebra.SpecialLinear.singleSubSingle 0 1 1,
          LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1} ∨ 𝔨 = ⊤ := by
  let E : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
    LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1
  let H : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := LieAlgebra.SpecialLinear.singleSubSingle 0 1 1
  let F : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
    LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1
  have hsc (c : ℝ) (x : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) (hc : c ≠ 0) (hx : c • x ∈ 𝔨) :
      x ∈ 𝔨 := by have h := 𝔨.smul_mem c⁻¹ hx; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  have hEY (Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
      ⁅E, Y⁆ = (-2 * Y.val 0 0) • E + Y.val 1 0 • H := by
    have htr : Y.val 0 0 + Y.val 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp Y.property
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, E, H, Matrix.single_apply, Matrix.mul_apply]
    linarith
  have hHY (Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
      ⁅H, Y⁆ = (2 * Y.val 0 1) • E + (-2 * Y.val 1 0) • F := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, H, E, F, Matrix.single_apply, Matrix.mul_apply] <;> ring
  by_cases h10 : ∃ Y ∈ 𝔨, Y.val 1 0 ≠ 0
  · right; right; obtain ⟨Y, hY, hY10⟩ := h10
    have hH : H ∈ 𝔨 := hsc (Y.val 1 0) _ hY10 (by
      convert 𝔨.sub_mem (hEY Y ▸ 𝔨.lie_mem hE hY) (𝔨.smul_mem (-2 * Y.val 0 0) hE) using 1; abel)
    have hF : F ∈ 𝔨 := hsc (-2 * Y.val 1 0) _ (mul_ne_zero (by norm_num) hY10) (by
      convert 𝔨.sub_mem (hHY Y ▸ 𝔨.lie_mem hH hY) (𝔨.smul_mem (2 * Y.val 0 1) hE) using 1; abel)
    refine eq_top_iff.mpr fun Z _ ↦ ?_; rw [sl2_eq_linear_comb Z]
    exact 𝔨.add_mem (𝔨.add_mem (𝔨.smul_mem _ hE) (𝔨.smul_mem _ hH)) (𝔨.smul_mem _ hF)
  · push Not at h10; by_cases h00 : ∃ Y ∈ 𝔨, Y.val 0 0 ≠ 0
    · right; left; obtain ⟨Y, hY, hY00⟩ := h00
      have hY_eq := sl2_eq_linear_comb Y; rw [h10 Y hY, zero_smul, add_zero] at hY_eq
      have hH : H ∈ 𝔨 := hsc (Y.val 0 0) _ hY00 (by
        convert 𝔨.sub_mem (hY_eq ▸ hY) (𝔨.smul_mem (Y.val 0 1) hE) using 1; abel)
      refine le_antisymm (fun Z hZ ↦ ?_)
        (Submodule.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption))
      rw [sl2_eq_linear_comb Z, h10 Z hZ, zero_smul, add_zero]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · left; push Not at h00
      refine le_antisymm (fun Z hZ ↦ ?_) (Submodule.span_le.mpr (singleton_subset_iff.mpr hE))
      rw [sl2_eq_linear_comb Z, h10 Z hZ, h00 Z hZ, zero_smul, zero_smul, add_zero, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
private lemma exp_smul_sl2_upper (t : ℝ) :
    NormedSpace.exp
        (t • (LieAlgebra.SpecialLinear.single (n := Fin 2) (R := ℝ) 0 1 zero_ne_one 1).val) =
      (sl2UpperHorocycle t : Matrix (Fin 2) (Fin 2) ℝ) := by
  let E := (LieAlgebra.SpecialLinear.single (n := Fin 2) (R := ℝ) 0 1 zero_ne_one 1).val
  have hsq : E ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, pow_two, Matrix.mul_apply, Matrix.single_apply]
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ ?_]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
    rw [smul_pow, pow_add E, hsq, zero_mul, smul_zero, smul_zero]
private lemma exp_smul_sl2_cartan (t : ℝ) :
    NormedSpace.exp
        (t • (LieAlgebra.SpecialLinear.singleSubSingle (n := Fin 2) (R := ℝ) 0 1 1).val) =
      (sl2Geodesic t : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hdiag :
      t • (LieAlgebra.SpecialLinear.singleSubSingle (n := Fin 2) (R := ℝ) 0 1 1).val =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then t else -t) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine (congrArg NormedSpace.exp hdiag).trans ((Matrix.exp_diagonal _).trans ?_)
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pi.exp_def, Real.exp_eq_exp_ℝ]
private lemma hasDerivAt_exp_smul_entry {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X) i j) (X i j) 0 :=
  ({ toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (by
      simpa [one_mul, zero_smul, NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0)
private lemma slSubgroupLieSubalgebra_sl2UpperHorocycle :
    (slSubgroupLieSubalgebra sl2UpperHorocycleSubgroup).toSubmodule =
      Submodule.span ℝ {LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1} := by
  refine le_antisymm (fun Y hY ↦ ?_) (Submodule.span_le.mpr (singleton_subset_iff.mpr
    ((mem_slSubgroupLieSubalgebra_iff isClosed_sl2UpperHorocycleSubgroup _).mpr fun t ↦
      mem_sl2UpperHorocycleSubgroup_iff.mpr ⟨t, Subtype.ext (exp_smul_sl2_upper t).symm⟩)))
  have hmem := (mem_slSubgroupLieSubalgebra_iff isClosed_sl2UpperHorocycleSubgroup Y).mp hY
  have h00 : Y.val 0 0 = 0 := (hasDerivAt_exp_smul_entry Y.val 0 0).unique
    ((hasDerivAt_const 0 (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      obtain ⟨s, hs⟩ := mem_sl2UpperHorocycleSubgroup_iff.mp (hmem t)
      simpa using (congrFun (congrFun (congrArg Subtype.val hs) 0) 0).symm))
  have h10 : Y.val 1 0 = 0 := (hasDerivAt_exp_smul_entry Y.val 1 0).unique
    ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      obtain ⟨s, hs⟩ := mem_sl2UpperHorocycleSubgroup_iff.mp (hmem t)
      simpa using (congrFun (congrFun (congrArg Subtype.val hs) 1) 0).symm))
  rw [sl2_eq_linear_comb Y, h00, h10, zero_smul, zero_smul, add_zero, add_zero]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
private lemma slSubgroupLieSubalgebra_upperParabolic :
    (slSubgroupLieSubalgebra upperParabolicSubgroup).toSubmodule =
      Submodule.span ℝ
        {LieAlgebra.SpecialLinear.singleSubSingle 0 1 1,
          LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1} := by
  refine le_antisymm (fun Y hY ↦ ?_) (Submodule.span_le.mpr ?_)
  · have h10 : Y.val 1 0 = 0 := (hasDerivAt_exp_smul_entry Y.val 1 0).unique
      ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
        (mem_upperParabolicSubgroup_iff.mp
          ((mem_slSubgroupLieSubalgebra_iff isClosed_upperParabolicSubgroup Y).mp hY t)).1))
    rw [sl2_eq_linear_comb Y, h10, zero_smul, add_zero]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro _ (rfl | rfl)
    · exact (mem_slSubgroupLieSubalgebra_iff isClosed_upperParabolicSubgroup _).mpr fun t ↦ by
        refine (congrArg (· ∈ _) ?_).mpr (sl2Geodesic_mem_upperParabolicSubgroup t)
        apply Subtype.ext; exact exp_smul_sl2_cartan t
    · exact (mem_slSubgroupLieSubalgebra_iff isClosed_upperParabolicSubgroup _).mpr fun t ↦ by
        refine (congrArg (· ∈ _) ?_).mpr (sl2UpperHorocycle_mem_upperParabolicSubgroup t)
        apply Subtype.ext; exact exp_smul_sl2_upper t
/-- **Closed connected subgroup classification in `SL(2, ℝ)`** above `sl2UpperHorocycleSubgroup`. -/
theorem eq_sl2UpperHorocycle_or_upperParabolic_or_top_of_le {L : Subgroup SL(2, ℝ)}
    (hL_cl : IsClosed (L : Set SL(2, ℝ))) (hL_conn : IsConnected (L : Set SL(2, ℝ)))
    (hU : sl2UpperHorocycleSubgroup ≤ L) :
    L = sl2UpperHorocycleSubgroup ∨ L = upperParabolicSubgroup ∨ L = ⊤ := by
  have hE : LieAlgebra.SpecialLinear.single (n := Fin 2) (R := ℝ) 0 1 zero_ne_one 1 ∈
      slSubgroupLieSubalgebra L :=
    (mem_slSubgroupLieSubalgebra_iff hL_cl _).mpr fun t ↦ hU (mem_sl2UpperHorocycleSubgroup_iff.mpr
      ⟨t, Subtype.ext (exp_smul_sl2_upper t).symm⟩)
  rcases sl2_lieSubalgebra_classification (slSubgroupLieSubalgebra L) hE with h1 | h2 | h3
  · exact Or.inl (eq_of_slSubgroupLieSubalgebra_eq hL_cl hL_conn isClosed_sl2UpperHorocycleSubgroup
      isConnected_sl2UpperHorocycleSubgroup (LieSubalgebra.toSubmodule_injective
        (h1.trans slSubgroupLieSubalgebra_sl2UpperHorocycle.symm)))
  · exact Or.inr (Or.inl (eq_of_slSubgroupLieSubalgebra_eq hL_cl hL_conn
      isClosed_upperParabolicSubgroup isConnected_upperParabolicSubgroup
      (LieSubalgebra.toSubmodule_injective (h2.trans slSubgroupLieSubalgebra_upperParabolic.symm))))
  · exact Or.inr (Or.inr (eq_top_of_slSubgroupLieSubalgebra_eq_top hL_cl hL_conn h3))
end SL2SubgroupClassification

/-! ### 3. Split ternary form $Q_0$, Sylvester reduction, spin map, and $\mathfrak{so}(Q_0)$ -/
section SplitFormAndSpin
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace
/-- Symmetric Gram matrix $S_0$ of the split ternary quadratic form $Q_0(y) = y^\top S_0 y$. -/
def splitFormQ0Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun | 0, 2 => 1 | 1, 1 => 1 | 2, 0 => 1 | _, _ => 0
/-- Definitional unfolding of `Dynamics.splitFormQ0Matrix`. -/
theorem splitFormQ0Matrix_def :
    splitFormQ0Matrix = Matrix.of fun | 0, 2 => 1 | 1, 1 => 1 | 2, 0 => 1 | _, _ => 0 := by rfl
@[simp] theorem transpose_splitFormQ0Matrix : splitFormQ0Matrixᵀ = splitFormQ0Matrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [splitFormQ0Matrix]
@[simp] theorem det_splitFormQ0Matrix : splitFormQ0Matrix.det = -1 := by
  simp [splitFormQ0Matrix, Matrix.det_fin_three]
/-- Standard split ternary signature-$(2, 1)$ quadratic form $Q_0(y) = 2 y_0 y_2 + y_1^2$. -/
noncomputable def splitFormQ0 : QuadraticForm ℝ (Fin 3 → ℝ) :=
  (Matrix.toBilin' splitFormQ0Matrix).toQuadraticMap
/-- Matrix representation $Q_0(y) = y^\top S_0 y$. -/
theorem splitFormQ0_eq_dotProduct_mulVec (y : Fin 3 → ℝ) :
    splitFormQ0 y = dotProduct y (splitFormQ0Matrix.mulVec y) :=
  Matrix.toBilin'_apply' splitFormQ0Matrix y y
/-- Definitional unfolding of `Dynamics.splitFormQ0`. -/
theorem splitFormQ0_def (y : Fin 3 → ℝ) : splitFormQ0 y = 2 * y 0 * y 2 + y 1 ^ 2 := by
  rw [splitFormQ0_eq_dotProduct_mulVec]
  simp only [splitFormQ0Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
    Matrix.of_apply]; ring
@[simp, grind =] theorem splitFormQ0_apply (y : Fin 3 → ℝ) :
    splitFormQ0 y = 2 * y 0 * y 2 + y 1 ^ 2 := splitFormQ0_def y
/-- **Sylvester split reduction** for nondegenerate indefinite ternary quadratic forms. -/
theorem exists_sl3_scale_splitFormQ0 (Q : QuadraticForm ℝ (Fin 3 → ℝ))
    (hnondeg : (QuadraticMap.associated (R := ℝ) Q).SeparatingLeft)
    (hpos : ∃ u : Fin 3 → ℝ, 0 < Q u) (hneg : ∃ v : Fin 3 → ℝ, Q v < 0) :
    ∃ (c : ℝ) (g : SL(3, ℝ)), c ≠ 0 ∧ ∀ v : Fin 3 → ℝ, Q v = c * splitFormQ0 (g.val.mulVec v) := by
  obtain ⟨w, hw_pm, ⟨e⟩⟩ := Q.equivalent_one_neg_one_weighted_sum_squared hnondeg
  let f3 : Fin 3 ≃ Fin (Module.finrank ℝ (Fin 3 → ℝ)) := finCongr (Module.finrank_fin_fun ℝ).symm
  let w3 : Fin 3 → ℝ := fun i ↦ w (f3 i)
  have hQ_w3 (v : Fin 3 → ℝ) : Q v = ∑ i : Fin 3, w3 i * (e v (f3 i)) ^ 2 := by
    rw [← e.map_app]; simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    exact (Equiv.sum_comp f3 fun j ↦ w j * (e v j * e v j)).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by ring)
  obtain ⟨sgn, σ, hsgn_ne, hsgn2, hσ⟩ : ∃ (sgn : ℝ) (σ : Equiv.Perm (Fin 3)), sgn ≠ 0 ∧
      sgn * sgn = 1 ∧ sgn * w3 (σ 0) = 1 ∧ sgn * w3 (σ 1) = 1 ∧ sgn * w3 (σ 2) = -1 := by
    have hkill {s : ℝ} (h0 : w (f3 0) = s) (h1 : w (f3 1) = s) (h2 : w (f3 2) = s)
        (v : Fin 3 → ℝ) : Q v = s * (e v (f3 0) ^ 2 + e v (f3 1) ^ 2 + e v (f3 2) ^ 2) := by
      rw [hQ_w3 v, Fin.sum_univ_three]; dsimp only [w3]; rw [h0, h1, h2]; ring
    rcases hw_pm (f3 0) with h0 | h0 <;> rcases hw_pm (f3 1) with h1 | h1 <;>
      rcases hw_pm (f3 2) with h2 | h2
    · obtain ⟨u, hu⟩ := hpos; rw [hkill h0 h1 h2] at hu
      nlinarith [sq_nonneg (e u (f3 0)), sq_nonneg (e u (f3 1)), sq_nonneg (e u (f3 2))]
    · exact ⟨-1, 1, by simp [w3, h0, h1, h2]⟩
    · exact ⟨-1, Equiv.swap 1 2, by simp [w3, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2]⟩
    · exact ⟨1, Equiv.swap 0 2, by simp [w3, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2]⟩
    · exact ⟨-1, Equiv.swap 0 2, by simp [w3, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2]⟩
    · exact ⟨1, Equiv.swap 1 2, by simp [w3, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2]⟩
    · exact ⟨1, 1, by simp [w3, h0, h1, h2]⟩
    · obtain ⟨v, hv⟩ := hneg; rw [hkill h0 h1 h2] at hv
      nlinarith [sq_nonneg (e v (f3 0)), sq_nonneg (e v (f3 1)), sq_nonneg (e v (f3 2))]
  let L₁ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    e.toLinearEquiv.trans ((LinearEquiv.funCongrLeft ℝ ℝ f3).trans (LinearEquiv.funCongrLeft ℝ ℝ σ))
  let Cmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun
    | 0, 0 => (Real.sqrt 2)⁻¹ | 0, 2 => (Real.sqrt 2)⁻¹ | 1, 1 => 1
    | 2, 0 => (Real.sqrt 2)⁻¹ | 2, 2 => -(Real.sqrt 2)⁻¹ | _, _ => 0
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  let M₁ : Matrix (Fin 3) (Fin 3) ℝ := Cmat * LinearMap.toMatrix' L₁.toLinearMap
  have hM₁_det : M₁.det ≠ 0 := by
    rw [Matrix.det_mul, show Cmat.det = -1 by
      rw [Matrix.det_fin_three]; simp only [Cmat, Matrix.of_apply, Fin.isValue]
      linear_combination -2 * hsq2]
    refine mul_ne_zero (by norm_num) fun h0 ↦ zero_ne_one <| by
      have h1 := congrArg Matrix.det (show LinearMap.toMatrix' L₁.toLinearMap *
        LinearMap.toMatrix' L₁.symm.toLinearMap = 1 by
          rw [← LinearMap.toMatrix'_comp, L₁.comp_symm, LinearMap.toMatrix'_id])
      rwa [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  have hQ_M₁ (v : Fin 3 → ℝ) : Q v = sgn * splitFormQ0 (M₁.mulVec v) := by
    have hQ_L₁ : Q v = sgn * ((L₁ v 0) ^ 2 + (L₁ v 1) ^ 2 - (L₁ v 2) ^ 2) := by
      rw [hQ_w3 v, ← Equiv.sum_comp σ, Fin.sum_univ_three]
      change w3 (σ 0) * L₁ v 0 ^ 2 + w3 (σ 1) * L₁ v 1 ^ 2 + w3 (σ 2) * L₁ v 2 ^ 2 = _
      linear_combination (w3 (σ 0) * L₁ v 0 ^ 2 + w3 (σ 1) * L₁ v 1 ^ 2 +
        w3 (σ 2) * L₁ v 2 ^ 2) * (-hsgn2) + sgn * L₁ v 0 ^ 2 * hσ.1 +
        sgn * L₁ v 1 ^ 2 * hσ.2.1 + sgn * L₁ v 2 ^ 2 * hσ.2.2
    dsimp only [M₁]; rw [hQ_L₁, ← Matrix.mulVec_mulVec,
      show (LinearMap.toMatrix' L₁.toLinearMap).mulVec v = L₁ v by
        rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']; rfl, splitFormQ0_apply]
    simp only [Cmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply]
    linear_combination sgn * (2 * ((L₁ v 0) ^ 2 - (L₁ v 2) ^ 2)) * (-hsq2)
  let M₂ : Matrix (Fin 3) (Fin 3) ℝ := if 0 < M₁.det then M₁ else -M₁
  have hM₂_pos : 0 < M₂.det := by
    dsimp only [M₂]; split_ifs with hp; · exact hp
    · rw [Matrix.det_neg, Fintype.card_fin]; linarith [lt_of_le_of_ne (not_lt.mp hp) hM₁_det]
  let r : ℝ := M₂.det ^ ((3 : ℝ)⁻¹); have hr_pos : 0 < r := Real.rpow_pos_of_pos hM₂_pos _
  have hr3 : r ^ 3 = M₂.det := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM₂_pos.le]; norm_num
  refine ⟨sgn * r ^ 2, ⟨r⁻¹ • M₂, by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hr3, inv_mul_cancel₀ hM₂_pos.ne']⟩,
    mul_ne_zero hsgn_ne (pow_ne_zero 2 hr_pos.ne'), fun v ↦ ?_⟩
  rw [hQ_M₁ v, ← show splitFormQ0 (M₂.mulVec v) = splitFormQ0 (M₁.mulVec v) by
    dsimp only [M₂]; split_ifs; · rfl
    · simp only [Matrix.neg_mulVec, splitFormQ0_apply, Pi.neg_apply]; ring]
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, splitFormQ0_apply]
  have hr2 : r ^ 2 * r⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow]
  linear_combination -sgn * (2 * M₂.mulVec v 0 * M₂.mulVec v 2 + M₂.mulVec v 1 ^ 2) * hr2
/-- Explicit $3 \times 3$ symmetric-square spin matrix representation on $M_2(\mathbb{R})$. -/
noncomputable def sl2SpinMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun
    | 0, 0 => A 0 0 ^ 2 | 0, 1 => -A 0 0 * A 0 1 | 0, 2 => -(A 0 1 ^ 2) / 2
    | 1, 0 => -2 * A 0 0 * A 1 0 | 1, 1 => A 0 0 * A 1 1 + A 0 1 * A 1 0 | 1, 2 => A 0 1 * A 1 1
    | 2, 0 => -2 * A 1 0 ^ 2 | 2, 1 => 2 * A 1 0 * A 1 1 | 2, 2 => A 1 1 ^ 2
/-- Definitional unfolding of `Dynamics.sl2SpinMatrix`. -/
theorem sl2SpinMatrix_def (A : Matrix (Fin 2) (Fin 2) ℝ) : sl2SpinMatrix A = Matrix.of fun
    | 0, 0 => A 0 0 ^ 2 | 0, 1 => -A 0 0 * A 0 1 | 0, 2 => -(A 0 1 ^ 2) / 2
    | 1, 0 => -2 * A 0 0 * A 1 0 | 1, 1 => A 0 0 * A 1 1 + A 0 1 * A 1 0 | 1, 2 => A 0 1 * A 1 1
    | 2, 0 => -2 * A 1 0 ^ 2 | 2, 1 => 2 * A 1 0 * A 1 1 | 2, 2 => A 1 1 ^ 2 := by rfl
@[simp] theorem sl2SpinMatrix_one : sl2SpinMatrix 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2SpinMatrix]
/-- Multiplicativity of `Dynamics.sl2SpinMatrix`. -/
theorem sl2SpinMatrix_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2SpinMatrix (A * B) = sl2SpinMatrix A * sl2SpinMatrix B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [sl2SpinMatrix, Matrix.of_apply, Fin.isValue, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
/-- Determinant identity $\det(\rho_{\mathrm{spin}}(A)) = (\det A)^3$. -/
theorem det_sl2SpinMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) : (sl2SpinMatrix A).det = A.det ^ 3 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [sl2SpinMatrix, Matrix.of_apply, Fin.isValue]; ring
/-- Symmetric-square spin homomorphism $\mathrm{SL}_2(\mathbb{R}) \to \mathrm{SL}_3(\mathbb{R})$. -/
noncomputable def sl2SpinHom : SL(2, ℝ) →* SL(3, ℝ) where
  toFun g := ⟨sl2SpinMatrix g.val, by rw [det_sl2SpinMatrix, g.property, one_pow]⟩
  map_one' := Subtype.ext sl2SpinMatrix_one
  map_mul' g₁ g₂ := Subtype.ext (sl2SpinMatrix_mul g₁.val g₂.val)
/-- Definitional unfolding of `Dynamics.sl2SpinHom`. -/
theorem sl2SpinHom_def (g : SL(2, ℝ)) :
    (sl2SpinHom g : Matrix (Fin 3) (Fin 3) ℝ) = sl2SpinMatrix g.val := by rfl
/-- Continuity of `Dynamics.sl2SpinHom`. -/
theorem continuous_sl2SpinHom : Continuous sl2SpinHom := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  have hc (a b : Fin 2) : Continuous fun g : SL(2, ℝ) ↦ g.val a b :=
    (continuous_apply_apply a b).comp continuous_subtypeVal
  fin_cases i <;> fin_cases j <;> dsimp [sl2SpinHom, sl2SpinMatrix] <;> fun_prop
/-- The kernel of `Dynamics.sl2SpinHom` is $\{\pm I_2\}$. -/
theorem mem_ker_sl2SpinHom_iff {A : SL(2, ℝ)} : A ∈ sl2SpinHom.ker ↔ A = 1 ∨ A = -1 := by
  rw [MonoidHom.mem_ker]; refine ⟨fun h ↦ ?_, ?_⟩
  · have hm : sl2SpinMatrix A.val = 1 := congrArg Subtype.val h
    have h00 : A.val 0 0 ^ 2 = 1 := by simpa [sl2SpinMatrix] using congrFun (congrFun hm 0) 0
    have h01 : A.val 0 1 = 0 := by simpa [sl2SpinMatrix] using congrFun (congrFun hm 0) 2
    have h10 : A.val 1 0 = 0 := by simpa [sl2SpinMatrix] using congrFun (congrFun hm 2) 0
    have hdet : A.val 0 0 * A.val 1 1 = 1 := by
      have hd := A.property; rw [Matrix.det_fin_two, h01, h10] at hd; linarith
    rcases sq_eq_one_iff.mp h00 with ha | ha <;> [left; right] <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [ha, h01, h10]; nlinarith)
  · rintro (rfl | rfl); · exact map_one sl2SpinHom
    · apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_one, sl2SpinHom_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl2SpinMatrix]
/-- `Dynamics.sl2SpinHom` preserves the Gram matrix `Dynamics.splitFormQ0Matrix`. -/
theorem transpose_sl2SpinHom_mul_splitFormQ0Matrix (A : SL(2, ℝ)) :
    (sl2SpinHom A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * splitFormQ0Matrix *
      (sl2SpinHom A : Matrix (Fin 3) (Fin 3) ℝ) = splitFormQ0Matrix := by
  let M := A.val; have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := Matrix.det_fin_two M ▸ A.property
  change (sl2SpinMatrix M)ᵀ * splitFormQ0Matrix * sl2SpinMatrix M = splitFormQ0Matrix
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [sl2SpinMatrix, splitFormQ0Matrix, Matrix.transpose_apply, Matrix.mul_apply,
       Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Fin.reduceFinMk]
     first | ring1 | linear_combination (M 0 0 * M 1 1 - M 0 1 * M 1 0 + 1) * hdet)
/-- `Dynamics.sl2SpinHom` preserves the split ternary quadratic form `Dynamics.splitFormQ0`. -/
theorem splitFormQ0_mulVec_sl2SpinHom (A : SL(2, ℝ)) (v : Fin 3 → ℝ) :
    splitFormQ0 ((sl2SpinHom A : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) = splitFormQ0 v := by
  rw [splitFormQ0_eq_dotProduct_mulVec, splitFormQ0_eq_dotProduct_mulVec, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    transpose_sl2SpinHom_mul_splitFormQ0Matrix A, dotProduct_comm]
/-- Identity component $\mathrm{SO}(Q_0)^\circ \le \mathrm{SL}(3, \mathbb{R})$. -/
noncomputable def soSplitConnectedSubgroup : Subgroup SL(3, ℝ) := sl2SpinHom.range
/-- Definitional unfolding of `Dynamics.soSplitConnectedSubgroup`. -/
theorem soSplitConnectedSubgroup_def : soSplitConnectedSubgroup = sl2SpinHom.range := by rfl
@[simp, grind =] theorem mem_soSplitConnectedSubgroup_iff {h : SL(3, ℝ)} :
    h ∈ soSplitConnectedSubgroup ↔ ∃ A : SL(2, ℝ), sl2SpinHom A = h := Iff.rfl
/-- Every element of `Dynamics.soSplitConnectedSubgroup` preserves `Dynamics.splitFormQ0`. -/
theorem splitFormQ0_mulVec_of_mem_soSplitConnectedSubgroup {h : SL(3, ℝ)}
    (hh : h ∈ soSplitConnectedSubgroup) (v : Fin 3 → ℝ) :
    splitFormQ0 (h.val.mulVec v) = splitFormQ0 v := by
  obtain ⟨A, rfl⟩ := hh; exact splitFormQ0_mulVec_sl2SpinHom A v
/-- `Dynamics.soSplitConnectedSubgroup` is connected in `SL(3, ℝ)`. -/
theorem isConnected_soSplitConnectedSubgroup :
    IsConnected (soSplitConnectedSubgroup : Set SL(3, ℝ)) := by
  have _ : ConnectedSpace SL(2, ℝ) := connectedSpace_specialLinearGroup 2
  exact (show (soSplitConnectedSubgroup : Set SL(3, ℝ)) = sl2SpinHom '' univ by
    ext h; simp [soSplitConnectedSubgroup]) ▸
    isConnected_univ.image sl2SpinHom continuous_sl2SpinHom.continuousOn
/-- `Dynamics.soSplitConnectedSubgroup` is closed in `SL(3, ℝ)`. -/
theorem isClosed_soSplitConnectedSubgroup : IsClosed (soSplitConnectedSubgroup : Set SL(3, ℝ)) := by
  have hind3 : Topology.IsInducing (fun g : SL(3, ℝ) ↦ (g : Matrix (Fin 3) (Fin 3) ℝ)) := ⟨rfl⟩
  have hind2 : Topology.IsInducing (fun g : SL(2, ℝ) ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) := ⟨rfl⟩
  have _ : FirstCountableTopology SL(3, ℝ) := hind3.firstCountableTopology
  refine IsSeqClosed.isClosed fun seq hlim hseq hconv ↦ ?_; choose A hA using hseq
  have hentry (i j : Fin 3) : Tendsto (fun n ↦ (seq n : Matrix (Fin 3) (Fin 3) ℝ) i j) atTop
      (𝓝 ((hlim : Matrix (Fin 3) (Fin 3) ℝ) i j)) :=
    ((continuous_apply_apply i j).comp hind3.continuous).tendsto hlim |>.comp hconv
  let trS (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := M 0 0 - 2 * M 0 2 - M 2 0 / 2 + M 2 2
  let B : ℝ := |trS hlim.val| + 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    ((((hentry 0 0).sub ((hentry 0 2).const_mul 2)).sub ((hentry 2 0).div_const 2)).add
      (hentry 2 2)).eventually <| gt_mem_nhds (by
        have := le_abs_self (trS hlim.val); dsimp only [B, trS] at this ⊢; linarith : _ < B)
  have hmemB (k : ℕ) : (fun i j ↦ (A (k + N)).val i j) ∈
      Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) (Real.sqrt B) := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg B)]
    intro i; rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg B)]; intro j
    have htot : trS (seq (k + N)).val ≤ B := (hN (k + N) (Nat.le_add_left N k)).le
    rw [← show (A (k + N)).val 0 0 ^ 2 + (A (k + N)).val 0 1 ^ 2 + (A (k + N)).val 1 0 ^ 2 +
      (A (k + N)).val 1 1 ^ 2 = trS (seq (k + N)).val by
        rw [← hA (k + N)]; simp only [trS, sl2SpinHom_def, sl2SpinMatrix, Fin.isValue,
          Matrix.of_apply]; ring] at htot
    refine (Real.norm_eq_abs _).symm ▸ Real.abs_le_sqrt ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      nlinarith [sq_nonneg ((A (k + N)).val 0 0), sq_nonneg ((A (k + N)).val 0 1),
        sq_nonneg ((A (k + N)).val 1 0), sq_nonneg ((A (k + N)).val 1 1)]
  obtain ⟨F₀, _, φ, hφ_mono, hφ_fn⟩ :=
    (ProperSpace.isCompact_closedBall (0 : Fin 2 → Fin 2 → ℝ) (Real.sqrt B)).isSeqCompact hmemB
  have hφ_lim : Tendsto (fun k ↦ (A (φ k + N) : Matrix (Fin 2) (Fin 2) ℝ)) atTop
      (𝓝 (Matrix.of F₀)) := tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hφ_fn i) j
  let A₀ : SL(2, ℝ) := ⟨Matrix.of F₀, tendsto_nhds_unique
    ((Continuous.matrix_det continuous_id).tendsto _ |>.comp hφ_lim)
    (tendsto_const_nhds.congr fun k ↦ ((A (φ k + N)).property).symm)⟩
  exact ⟨A₀, tendsto_nhds_unique (((continuous_sl2SpinHom.tendsto A₀).comp
    (hind2.tendsto_nhds_iff.mpr hφ_lim)).congr fun k ↦ hA (φ k + N))
    (hconv.comp (hφ_mono.add_const N).tendsto_atTop)⟩
/-- `soSplitConnectedSubgroup` is generated by two $\mathrm{Ad}$-unipotent one-parameter flows. -/
theorem isAdUnipotentOneParamGenerated_soSplitConnectedSubgroup :
    IsAdUnipotentOneParamGenerated 𝓘(ℝ, slLieModel 3) soSplitConnectedSubgroup := by
  let φUp : Multiplicative ℝ →* SL(3, ℝ) := sl2SpinHom.comp sl2UpperHorocycleHom
  let sl2LowHom : Multiplicative ℝ →* SL(2, ℝ) :=
    { toFun := fun s ↦ sl2LowerHorocycle (Multiplicative.toAdd s)
      map_one' := sl2LowerHorocycle_zero
      map_mul' := fun s₁ s₂ ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, add_comm] }
  let φLow : Multiplicative ℝ →* SL(3, ℝ) := sl2SpinHom.comp sl2LowHom
  have hLow_cont : Continuous sl2LowHom := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      sl2LowerHorocycle_apply, zero_ne_one, one_ne_zero, and_self, ↓reduceIte]; fun_prop)) _
  rw [isAdUnipotentOneParamGenerated_iff]
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr fun _ ⟨_, _, _, hle, hu⟩ ↦ hle hu)
  rintro _ ⟨g, rfl⟩
  refine Subgroup.closure_induction ?_ (by rw [map_one]; exact one_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact mul_mem hx hy)
    (fun _ _ hx ↦ by rw [map_inv]; exact inv_mem hx)
    (show g ∈ Subgroup.closure (range sl2UpperHorocycle ∪ range sl2LowerHorocycle) by
      rw [closure_range_sl2Horocycles_eq_top]; trivial)
  rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
  · exact Subgroup.subset_closure ⟨φUp, continuous_sl2SpinHom.comp continuous_sl2UpperHorocycleHom,
      fun _ ↦ isAdUnipotent_sl_of_isNilpotent_sub_one ⟨3, by ext i j; fin_cases i <;> fin_cases j
        <;> simp [φUp, sl2SpinHom_def, sl2SpinMatrix, sl2UpperHorocycleHom_def, pow_succ,
          Matrix.mul_apply, Fin.sum_univ_three]⟩,
      by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩, ⟨Multiplicative.ofAdd s, by simp [φUp]⟩⟩
  · exact Subgroup.subset_closure ⟨φLow, continuous_sl2SpinHom.comp hLow_cont,
      fun _ ↦ isAdUnipotent_sl_of_isNilpotent_sub_one ⟨3, by ext i j; fin_cases i <;> fin_cases j
        <;> simp [φLow, sl2LowHom, sl2SpinHom_def, sl2SpinMatrix, pow_succ,
          Matrix.mul_apply, Fin.sum_univ_three]⟩,
      by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩, ⟨Multiplicative.ofAdd s, by simp [φLow, sl2LowHom]⟩⟩
/-- Upper nilpotent generator $E_+ = e_{01} - e_{12} \in \mathfrak{so}(Q_0)$. -/
@[expose] def soSplitUpper : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ :=
  ⟨Matrix.of fun | 0, 1 => 1 | 1, 2 => -1 | _, _ => 0,
    LieAlgebra.SpecialLinear.mem_sl_iff.mpr (by simp [Matrix.trace])⟩
/-- Lower nilpotent generator $E_- = e_{10} - e_{21} \in \mathfrak{so}(Q_0)$. -/
@[expose] def soSplitLower : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ :=
  ⟨Matrix.of fun | 1, 0 => 1 | 2, 1 => -1 | _, _ => 0,
    LieAlgebra.SpecialLinear.mem_sl_iff.mpr (by simp [Matrix.trace])⟩
/-- The orthogonal Lie subalgebra $\mathfrak{so}(Q_0) \le \mathfrak{sl}(3, \mathbb{R})$. -/
def soSplitLieSubalgebra : LieSubalgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :=
  (skewAdjointMatricesLieSubalgebra splitFormQ0Matrix).comap
    (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ).incl
@[simp, grind =] theorem mem_soSplitLieSubalgebra_iff {X : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ} :
    X ∈ soSplitLieSubalgebra ↔ X.valᵀ * splitFormQ0Matrix + splitFormQ0Matrix * X.val = 0 := by
  rw [soSplitLieSubalgebra, LieSubalgebra.mem_comap, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  change X.valᵀ * splitFormQ0Matrix = splitFormQ0Matrix * -X.val ↔ _
  rw [mul_neg, eq_neg_iff_add_eq_zero]
private def soSplitSymBasis : Fin 5 → LieAlgebra.SpecialLinear.sl (Fin 3) ℝ
  | 0 => ⟨Matrix.of fun | 0, 2 => 1 | _, _ => 0,
      LieAlgebra.SpecialLinear.mem_sl_iff.mpr (by simp [Matrix.trace])⟩
  | 1 => ⟨Matrix.of fun | 0, 1 => 1 | 1, 2 => 1 | _, _ => 0,
      LieAlgebra.SpecialLinear.mem_sl_iff.mpr (by simp [Matrix.trace])⟩
  | 2 => ⟨Matrix.of fun | 0, 0 => 1 | 1, 1 => -2 | 2, 2 => 1 | _, _ => 0,
      LieAlgebra.SpecialLinear.mem_sl_iff.mpr (by
        simp [Matrix.trace, Fin.sum_univ_three]; norm_num)⟩
  | 3 => ⟨Matrix.of fun | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0,
      LieAlgebra.SpecialLinear.mem_sl_iff.mpr (by simp [Matrix.trace])⟩
  | 4 => ⟨Matrix.of fun | 2, 0 => 1 | _, _ => 0,
      LieAlgebra.SpecialLinear.mem_sl_iff.mpr (by simp [Matrix.trace])⟩
private lemma sl3_eq_linear_comb (Z : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    Z = ((Z.val 0 0 - Z.val 2 2) / 2) •
          LieAlgebra.SpecialLinear.singleSubSingle (n := Fin 3) (R := ℝ) 0 2 1 +
        ((Z.val 0 1 - Z.val 1 2) / 2) • soSplitUpper +
        ((Z.val 1 0 - Z.val 2 1) / 2) • soSplitLower +
        (Z.val 0 2 • soSplitSymBasis 0 + ((Z.val 0 1 + Z.val 1 2) / 2) • soSplitSymBasis 1 +
          (-Z.val 1 1 / 2) • soSplitSymBasis 2 +
          ((Z.val 1 0 + Z.val 2 1) / 2) • soSplitSymBasis 3 + Z.val 2 0 • soSplitSymBasis 4) := by
  have htr : Z.val 0 0 + Z.val 1 1 + Z.val 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three] using LieAlgebra.SpecialLinear.mem_sl_iff.mp Z.property
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [soSplitUpper, soSplitLower, soSplitSymBasis] <;> linarith
private lemma soSplitLieSubalgebra_toSubmodule_eq_span :
    soSplitLieSubalgebra.toSubmodule =
      Submodule.span ℝ
        {LieAlgebra.SpecialLinear.singleSubSingle 0 2 1, soSplitUpper, soSplitLower} := by
  refine le_antisymm (fun Z hZ ↦ ?_) (Submodule.span_le.mpr ?_)
  · have he (i j : Fin 3) := congrFun (congrFun (mem_soSplitLieSubalgebra_iff.mp hZ) i) j
    have h22 := he 2 2; have h00 := he 0 0; have h11 := he 1 1
    have h12 := he 1 2; have h01 := he 0 1
    simp [splitFormQ0Matrix, Matrix.mul_apply, Fin.sum_univ_three] at h22 h00 h11 h12 h01
    have h02 : Z.val 0 2 = 0 := (by linarith); have h20 : Z.val 2 0 = 0 := (by linarith)
    have h11' : Z.val 1 1 = 0 := (by linarith); have h01' : Z.val 0 1 + Z.val 1 2 = 0 :=
        (by linarith)
    have h10' : Z.val 1 0 + Z.val 2 1 = 0 := by linarith
    rw [sl3_eq_linear_comb Z, h02, h01', h11', h10', h20]
    simp only [zero_div, neg_zero, zero_smul, add_zero]
    have hs (x) (hx : x ∈ ({LieAlgebra.SpecialLinear.singleSubSingle 0 2 1,
        soSplitUpper, soSplitLower} : Set _)) (c : ℝ) :=
      Submodule.smul_mem _ c (Submodule.subset_span hx)
    exact add_mem (add_mem (hs _ (by simp) _) (hs _ (by simp) _)) (hs _ (by simp) _)
  · rintro _ (rfl | rfl | rfl) <;>
      (change _ ∈ soSplitLieSubalgebra; rw [mem_soSplitLieSubalgebra_iff]
       ext i j; fin_cases i <;> fin_cases j <;>
         simp [Matrix.single_apply, soSplitUpper, soSplitLower, splitFormQ0Matrix, Function.swap,
           Matrix.mul_apply, Fin.sum_univ_three])
/-- **Lie maximality of $\mathfrak{so}(Q_0)$ in $\mathfrak{sl}(3, \mathbb{R})$** via the 5D
irreducible spin-2 weight-space decomposition. -/
theorem soSplit_lieSubalgebra_maximal
    (𝔨 : LieSubalgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ))
    (hle : soSplitLieSubalgebra ≤ 𝔨) : 𝔨 = soSplitLieSubalgebra ∨ 𝔨 = ⊤ := by
  let K0 : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ :=
    LieAlgebra.SpecialLinear.singleSubSingle 0 2 1
  have hsc (c : ℝ) (x : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) (hc : c ≠ 0) (hx : c • x ∈ 𝔨) :
      x ∈ 𝔨 := by have h := 𝔨.smul_mem c⁻¹ hx; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  have hmem_so {x} (hx : x ∈ ({K0, soSplitUpper, soSplitLower} : Set _)) :
      x ∈ soSplitLieSubalgebra :=
    (LieSubalgebra.mem_toSubmodule _).mp (soSplitLieSubalgebra_toSubmodule_eq_span ▸
      Submodule.subset_span hx)
  have hK : K0 ∈ 𝔨 := hle (hmem_so (by simp))
  have hUp : soSplitUpper ∈ 𝔨 := hle (hmem_so (by simp))
  have hLow : soSplitLower ∈ 𝔨 := hle (hmem_so (by simp))
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ : ⁅soSplitUpper, soSplitSymBasis 0⁆ = 0 ∧
      ⁅soSplitUpper, soSplitSymBasis 1⁆ = (2 : ℝ) • soSplitSymBasis 0 ∧
      ⁅soSplitUpper, soSplitSymBasis 2⁆ = (-3 : ℝ) • soSplitSymBasis 1 ∧
      ⁅soSplitUpper, soSplitSymBasis 3⁆ = soSplitSymBasis 2 ∧
      ⁅soSplitUpper, soSplitSymBasis 4⁆ = (-1 : ℝ) • soSplitSymBasis 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, soSplitUpper, soSplitSymBasis, Matrix.mul_apply,
        Fin.sum_univ_three] <;> norm_num)
  obtain ⟨hl0, hl1, hl2, hl3⟩ : ⁅soSplitLower, soSplitSymBasis 0⁆ = soSplitSymBasis 1 ∧
      ⁅soSplitLower, soSplitSymBasis 1⁆ = -soSplitSymBasis 2 ∧
      ⁅soSplitLower, soSplitSymBasis 2⁆ = (3 : ℝ) • soSplitSymBasis 3 ∧
      ⁅soSplitLower, soSplitSymBasis 3⁆ = (-2 : ℝ) • soSplitSymBasis 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, soSplitLower, soSplitSymBasis, Matrix.mul_apply,
        Fin.sum_univ_three] <;> norm_num)
  by_cases hsub : 𝔨 ≤ soSplitLieSubalgebra
  · exact Or.inl (le_antisymm hsub hle)
  · right; obtain ⟨Z, hZ, hZnot⟩ := not_le_iff_exists_mem_notMem.mp hsub
    have hH_so : ((Z.val 0 0 - Z.val 2 2) / 2) • K0 +
        ((Z.val 0 1 - Z.val 1 2) / 2) • soSplitUpper +
        ((Z.val 1 0 - Z.val 2 1) / 2) • soSplitLower ∈ soSplitLieSubalgebra :=
      soSplitLieSubalgebra.add_mem (soSplitLieSubalgebra.add_mem
        (soSplitLieSubalgebra.smul_mem _ (hmem_so (by simp)))
        (soSplitLieSubalgebra.smul_mem _ (hmem_so (by simp))))
        (soSplitLieSubalgebra.smul_mem _ (hmem_so (by simp)))
    set c2 := Z.val 0 2; set c1 := (Z.val 0 1 + Z.val 1 2) / 2; set c0 := -Z.val 1 1 / 2
    set cm1 := (Z.val 1 0 + Z.val 2 1) / 2; set cm2 := Z.val 2 0
    have hW : c2 • soSplitSymBasis 0 + c1 • soSplitSymBasis 1 + c0 • soSplitSymBasis 2 +
        cm1 • soSplitSymBasis 3 + cm2 • soSplitSymBasis 4 ∈ 𝔨 := by
      rw [sl3_eq_linear_comb Z] at hZ
      simpa only [K0, add_sub_cancel_left] using 𝔨.sub_mem hZ (hle hH_so)
    have hP0 : soSplitSymBasis 0 ∈ 𝔨 := by
      have hm1 := 𝔨.lie_mem hUp hW; have hm2 := 𝔨.lie_mem hUp hm1
      have hm3 := 𝔨.lie_mem hUp hm2; have hm4 := 𝔨.lie_mem hUp hm3
      simp only [lie_add, lie_smul, hb0, hb1, hb2, hb3, hb4, smul_zero, zero_add,
        smul_smul] at hm1 hm2 hm3 hm4
      by_cases h4 : cm2 ≠ 0; · exact hsc _ _ (by simp [h4]) hm4
      push Not at h4; by_cases h3 : cm1 ≠ 0
      · rw [h4] at hm3; simp only [zero_mul, zero_smul, add_zero] at hm3
        exact hsc _ _ (by simp [h3]) hm3
      push Not at h3; by_cases h2 : c0 ≠ 0
      · rw [h3, h4] at hm2; simp only [zero_mul, zero_smul, add_zero] at hm2
        exact hsc _ _ (by simp [h2]) hm2
      push Not at h2; by_cases h1 : c1 ≠ 0
      · rw [h2, h3, h4] at hm1; simp only [zero_mul, zero_smul, add_zero] at hm1
        exact hsc _ _ (by simp [h1]) hm1
      push Not at h1; rw [h1, h2, h3, h4] at hW; simp only [zero_smul, add_zero] at hW
      refine hsc _ _ (fun h0 ↦ hZnot ?_) hW
      dsimp only [c2, c1, c0, cm1, cm2] at h0 h1 h2 h3 h4; rw [sl3_eq_linear_comb Z]
      simpa only [h0, h1, h2, h3, h4, zero_smul, add_zero] using hH_so
    have hP1 : soSplitSymBasis 1 ∈ 𝔨 := hl0 ▸ 𝔨.lie_mem hLow hP0
    have hP2 : soSplitSymBasis 2 ∈ 𝔨 := by
      have h := 𝔨.neg_mem (𝔨.lie_mem hLow hP1); rwa [hl1, neg_neg] at h
    have hP3 : soSplitSymBasis 3 ∈ 𝔨 := hsc 3 _ (by norm_num) (hl2 ▸ 𝔨.lie_mem hLow hP2)
    have hP4 : soSplitSymBasis 4 ∈ 𝔨 := hsc (-2) _ (by norm_num) (hl3 ▸ 𝔨.lie_mem hLow hP3)
    refine eq_top_iff.mpr fun Y _ ↦ ?_; rw [sl3_eq_linear_comb Y]
    exact 𝔨.add_mem (𝔨.add_mem (𝔨.add_mem (𝔨.smul_mem _ hK) (𝔨.smul_mem _ hUp))
      (𝔨.smul_mem _ hLow)) (𝔨.add_mem (𝔨.add_mem (𝔨.add_mem (𝔨.add_mem (𝔨.smul_mem _ hP0)
      (𝔨.smul_mem _ hP1)) (𝔨.smul_mem _ hP2)) (𝔨.smul_mem _ hP3)) (𝔨.smul_mem _ hP4))
private lemma exp_smul_of_cube_eq_zero {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX3 : X ^ 3 = 0)
    (t : ℝ) : NormedSpace.exp (t • X) = 1 + t • X + (t ^ 2 / 2) • (X * X) := by
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (s := Finset.range 3) fun k hk ↦ ?_]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, one_smul, pow_two,
      inv_one, smul_mul_smul_comm, smul_smul]; congr 1; · congr 1; simp
    · congr 1; norm_num; ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
    rw [smul_pow, pow_add X, hX3, zero_mul, smul_zero, smul_zero]
private lemma slSubgroupLieSubalgebra_soSplit :
    slSubgroupLieSubalgebra soSplitConnectedSubgroup = soSplitLieSubalgebra := by
  have hUp : soSplitUpper ∈ slSubgroupLieSubalgebra soSplitConnectedSubgroup :=
    (mem_slSubgroupLieSubalgebra_iff isClosed_soSplitConnectedSubgroup _).mpr fun t ↦
      ⟨sl2UpperHorocycle (-t), Subtype.ext <| by
        change (sl2SpinHom (sl2UpperHorocycle (-t))).val = NormedSpace.exp (t • soSplitUpper.val)
        rw [exp_smul_of_cube_eq_zero (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [soSplitUpper, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]) t]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sl2SpinHom_def, sl2SpinMatrix, soSplitUpper, Matrix.mul_apply, Fin.sum_univ_three]
        ring⟩
  have hLow : soSplitLower ∈ slSubgroupLieSubalgebra soSplitConnectedSubgroup :=
    (mem_slSubgroupLieSubalgebra_iff isClosed_soSplitConnectedSubgroup _).mpr fun t ↦
      ⟨sl2LowerHorocycle (-t / 2), Subtype.ext <| by
        change (sl2SpinHom (sl2LowerHorocycle (-t / 2))).val =
            NormedSpace.exp (t • soSplitLower.val)
        rw [exp_smul_of_cube_eq_zero (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [soSplitLower, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]) t]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sl2SpinHom_def, sl2SpinMatrix, soSplitLower, Matrix.mul_apply,
            Fin.sum_univ_three] <;> ring⟩
  have hK : LieAlgebra.SpecialLinear.singleSubSingle (n := Fin 3) (R := ℝ) 0 2 1 ∈
      slSubgroupLieSubalgebra soSplitConnectedSubgroup :=
    (show ⁅soSplitUpper, soSplitLower⁆ =
        LieAlgebra.SpecialLinear.singleSubSingle (n := Fin 3) (R := ℝ) 0 2 1 by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Ring.lie_def, soSplitUpper, soSplitLower, Matrix.mul_apply,
          Fin.sum_univ_three]) ▸ LieSubalgebra.lie_mem _ hUp hLow
  refine (soSplit_lieSubalgebra_maximal _ fun X hX ↦ ?_).resolve_right fun htop ↦ ?_
  · rw [← LieSubalgebra.mem_toSubmodule, soSplitLieSubalgebra_toSubmodule_eq_span] at hX
    exact (Submodule.span_le.mpr (by rintro _ (rfl | rfl | rfl) <;> assumption)) hX
  · have hso_top : soSplitConnectedSubgroup = ⊤ := eq_top_of_slSubgroupLieSubalgebra_eq_top
      isClosed_soSplitConnectedSubgroup isConnected_soSplitConnectedSubgroup htop
    let d2 : SL(3, ℝ) := ⟨Matrix.of fun | 0, 0 => 2 | 1, 1 => (2 : ℝ)⁻¹ | 2, 2 => 1 | _, _ => 0, by
      rw [Matrix.det_fin_three]; simp⟩
    have hinv := splitFormQ0_mulVec_of_mem_soSplitConnectedSubgroup
      (hso_top ▸ Subgroup.mem_top d2) (fun | 1 => 1 | _ => 0)
    simp [d2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hinv; norm_num at hinv
/-- **Maximality of `soSplitConnectedSubgroup`** among closed connected subgroups of `SL(3, ℝ)`. -/
theorem eq_soSplitConnectedSubgroup_or_top_of_le {L : Subgroup SL(3, ℝ)}
    (hL_cl : IsClosed (L : Set SL(3, ℝ))) (hL_conn : IsConnected (L : Set SL(3, ℝ)))
    (hle : soSplitConnectedSubgroup ≤ L) : L = soSplitConnectedSubgroup ∨ L = ⊤ := by
  have hlie_le : soSplitLieSubalgebra ≤ slSubgroupLieSubalgebra L := slSubgroupLieSubalgebra_soSplit
    ▸ fun X hX ↦ (mem_slSubgroupLieSubalgebra_iff hL_cl X).mpr fun t ↦
      hle ((mem_slSubgroupLieSubalgebra_iff isClosed_soSplitConnectedSubgroup X).mp hX t)
  rcases soSplit_lieSubalgebra_maximal (slSubgroupLieSubalgebra L) hlie_le with h1 | h2
  · exact Or.inl (eq_of_slSubgroupLieSubalgebra_eq hL_cl hL_conn isClosed_soSplitConnectedSubgroup
      isConnected_soSplitConnectedSubgroup (h1.trans slSubgroupLieSubalgebra_soSplit.symm))
  · exact Or.inr (eq_top_of_slSubgroupLieSubalgebra_eq_top hL_cl hL_conn h2)
end SplitFormAndSpin

/-! ### 4. Invariant symmetric matrices, lattice Borel invariance, rationality descent, and forms -/
section InvariantSymmetricAndRationalDescent
private lemma sl2SpinMatrix_geodesic_mul_apply (t : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) : ((sl2SpinHom (sl2Geodesic t)).valᵀ * C * (sl2SpinHom (sl2Geodesic t)).val) i j =
      Real.exp (2 * (2 - (i : ℝ) - (j : ℝ)) * t) * C i j := by
  have hdiag (k : Fin 3) :
      (sl2SpinHom (sl2Geodesic t)).val k k = Real.exp (2 * (1 - (k : ℝ)) * t) := by
    fin_cases k <;>
      simp [sl2SpinHom_def, sl2SpinMatrix, ← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
  have hoff (k l : Fin 3) (hkl : k ≠ l) : (sl2SpinHom (sl2Geodesic t)).val k l = 0 := by
    fin_cases k <;> fin_cases l <;> simp_all [sl2SpinHom_def, sl2SpinMatrix]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hoff k j hkj, mul_zero]) (by simp),
    Finset.sum_eq_single i (fun k _ hki ↦ by rw [hoff k i hki, zero_mul]) (by simp),
    hdiag i, hdiag j, mul_right_comm, ← Real.exp_add]; congr 2; ring
/-- **1D uniqueness**: `soSplitConnectedSubgroup`-invariant symmetric matrices lie in `ℝ • S₀`. -/
theorem eq_smul_splitFormQ0Matrix_of_soSplit_invariant {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : B.IsSymm) (hinv : ∀ h ∈ soSplitConnectedSubgroup, h.valᵀ * B * h.val = B) :
    B = B 1 1 • splitFormQ0Matrix := by
  have h0 (i j : Fin 3) (hij : (i : ℕ) + (j : ℕ) ≠ 2) : B i j = 0 := by
    have h := (sl2SpinMatrix_geodesic_mul_apply 1 B i j).symm.trans
      (congrFun (congrFun (hinv (sl2SpinHom (sl2Geodesic 1)) ⟨sl2Geodesic 1, rfl⟩) i) j)
    have hne : Real.exp (2 * (2 - (i : ℝ) - (j : ℝ)) * 1) ≠ 1 := fun h0 ↦
      (by exact_mod_cast hij : ((i : ℕ) : ℝ) + ((j : ℕ) : ℝ) ≠ 2)
        (by linarith [Real.exp_injective (h0.trans Real.exp_zero.symm)])
    by_contra hB; exact hne (mul_right_cancel₀ hB (by simpa using h))
  have h20 : B 2 0 = B 0 2 := congrFun (congrFun hsymm 0) 2
  have h02 : B 0 2 = B 1 1 := by
    have hu := congrFun (congrFun (hinv (sl2SpinHom (sl2UpperHorocycle 1))
      ⟨sl2UpperHorocycle 1, rfl⟩) 2) 2
    simp [sl2SpinHom_def, sl2SpinMatrix, Function.swap, Matrix.mul_apply, Fin.sum_univ_three,
      h0 0 0 (by decide), h0 0 1 (by decide), h0 1 0 (by decide), h0 1 2 (by decide),
      h0 2 1 (by decide), h0 2 2 (by decide), h20] at hu; linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [splitFormQ0Matrix, h0 0 0 (by decide), h0 0 1 (by decide), h0 1 0 (by decide),
      h0 1 2 (by decide), h0 2 1 (by decide), h0 2 2 (by decide), h20, h02]
/-- **Poincaré-recurrence Borel invariance**: `Γ`-invariant symmetric matrices lie in `ℝ • S₀`. -/
theorem eq_smul_splitFormQ0Matrix_of_smulInvariantMeasure {Γ : Subgroup SL(2, ℝ)}
    [MeasurableSpace (SL(2, ℝ) ⧸ Γ)] [OpensMeasurableSpace (SL(2, ℝ) ⧸ Γ)]
    [MeasurableConstSMul SL(2, ℝ) (SL(2, ℝ) ⧸ Γ)]
    {ν : Measure (SL(2, ℝ) ⧸ Γ)} [IsProbabilityMeasure ν]
    [hinvν : SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) ν]
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : B.IsSymm)
    (hB : ∀ γ ∈ Γ, (sl2SpinHom γ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * B *
      (sl2SpinHom γ : Matrix (Fin 3) (Fin 3) ℝ) = B) : B = B 1 1 • splitFormQ0Matrix := by
  let toFn (g : SL(2, ℝ)) : Fin 2 → Fin 2 → ℝ := fun i j ↦ g.val i j
  have hind : Topology.IsInducing toFn := ⟨rfl⟩
  have _ : SecondCountableTopology SL(2, ℝ) := hind.secondCountableTopology
  let act (g : SL(2, ℝ)) (X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
    (sl2SpinHom g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * X * (sl2SpinHom g : Matrix (Fin 3) (Fin 3) ℝ)
  have hact_mul (g₁ g₂ : SL(2, ℝ)) (X) : act (g₁ * g₂) X = act g₂ (act g₁ X) := by
    simp only [act, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul,
      Matrix.mul_assoc]
  have hopen_pos (U : Set (SL(2, ℝ) ⧸ Γ)) (hUo : IsOpen U) (hne : U.Nonempty) : 0 < ν U := by
    obtain ⟨x₀, hx₀⟩ := hne; by_contra hle; push Not at hle
    have hU0 : ν U = 0 := le_antisymm hle bot_le
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective x₀
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense SL(2, ℝ)
    have hcov : (⋃ d ∈ D, (d⁻¹ • · : SL(2, ℝ) ⧸ Γ → _) ⁻¹' U) = univ :=
      eq_univ_of_forall fun q ↦ by
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨d, hdW, hdD⟩ := hD_dense.inter_open_nonempty _
          ((hUo.preimage QuotientGroup.continuous_mk).preimage (continuous_inv.mul
            continuous_const)) ⟨h * g₀⁻¹, show QuotientGroup.mk ((h * g₀⁻¹)⁻¹ * h) ∈ U by
              simpa [mul_inv_rev, mul_assoc] using hx₀⟩
        exact mem_iUnion₂.mpr ⟨d, hdD, hdW⟩
    exact one_ne_zero (measure_univ (μ := ν) ▸ hcov ▸ (measure_biUnion_null_iff hD_count).mpr
      fun d _ ↦ by rw [hinvν.measure_preimage_smul d⁻¹ hUo.measurableSet, hU0])
  let a : SL(2, ℝ) := sl2Geodesic 1
  have hcons : Conservative (a • · : SL(2, ℝ) ⧸ Γ → _) ν :=
    (⟨measurable_const_smul a, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (measurable_const_smul a) hs]
      exact hinvν.measure_preimage_smul a hs⟩ : MeasurePreserving _ ν ν).conservative
  have hkill_conj (h : SL(2, ℝ)) (i j : Fin 3) (hij : (i : ℕ) + (j : ℕ) ≠ 2) :
      act h⁻¹ B i j = 0 := by
    let M := act h⁻¹ B; let W (m : ℕ) := toFn ⁻¹' Metric.ball (toFn 1) (1 / ((m : ℝ) + 1))
    have hex_ret (m : ℕ) : ∃ (k : ℕ) (w₁ w₂ : SL(2, ℝ)) (γ : Γ),
        m < k ∧ w₁ ∈ W m ∧ w₂ ∈ W m ∧ w₂⁻¹ * a ^ k * w₁ = h * (γ : SL(2, ℝ)) * h⁻¹ := by
      let U : Set (SL(2, ℝ) ⧸ Γ) := QuotientGroup.mk '' ((· * h) '' W m)
      have hUo : IsOpen U := QuotientGroup.isOpenQuotientMap_mk.isOpenMap _
        ((Homeomorph.mulRight h).isOpenMap _ (Metric.isOpen_ball.preimage hind.continuous))
      have hUpos : ν U ≠ 0 := (hopen_pos U hUo ⟨QuotientGroup.mk (1 * h), ⟨1 * h,
        ⟨1, by change dist (toFn 1) (toFn 1) < _; rw [dist_self]; positivity, rfl⟩, rfl⟩⟩).ne'
      obtain ⟨k, hkne, hkm⟩ := ((hcons.frequently_measure_inter_ne_zero
        hUo.measurableSet.nullMeasurableSet hUpos).and_eventually (eventually_gt_atTop m)).exists
      obtain ⟨y, ⟨_, ⟨w₁, hw₁, rfl⟩, rfl⟩, hykU⟩ := nonempty_of_measure_ne_zero hkne
      have hak (n : ℕ) : ((a • · : SL(2, ℝ) ⧸ Γ → _)^[n]) (QuotientGroup.mk (w₁ * h)) =
          QuotientGroup.mk (a ^ n * (w₁ * h)) := by induction n with | zero => simp | succ n ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ']; exact congrArg _ (mul_assoc ..).symm
      rw [mem_preimage, hak k] at hykU; obtain ⟨_, ⟨w₂, hw₂, rfl⟩, hqeq⟩ := hykU
      exact ⟨k, w₁, w₂, ⟨(w₂ * h)⁻¹ * (a ^ k * (w₁ * h)), QuotientGroup.eq.mp hqeq⟩,
        hkm, hw₁, hw₂, by group⟩
    choose k w₁ w₂ γ hk hw₁ hw₂ heq using hex_ret
    have hw_lim (w : ℕ → SL(2, ℝ)) (hw : ∀ m, w m ∈ W m) : Tendsto w atTop (𝓝 (1 : SL(2, ℝ))) := by
      rw [hind.tendsto_nhds_iff, Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun m hm ↦ (Metric.mem_ball.mp (hw m)).trans ?_⟩
      rw [div_lt_iff₀ (by positivity), mul_comm]
      exact (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hm))
    have hlim_of (w : ℕ → SL(2, ℝ)) (hw : ∀ m, w m ∈ W m) :
        Tendsto (fun m ↦ act (w m)⁻¹ M i j) atTop (𝓝 (M i j)) := by
      have hcont : Continuous fun g : SL(2, ℝ) ↦ act g⁻¹ M i j :=
        (continuous_apply_apply i j).comp (((continuous_subtypeVal.comp
          (continuous_sl2SpinHom.comp continuous_inv)).matrix_transpose.mul continuous_const).mul
          (continuous_subtypeVal.comp (continuous_sl2SpinHom.comp continuous_inv)))
      exact (by simp [act] : act (1 : SL(2, ℝ))⁻¹ M i j = M i j) ▸
        (hcont.tendsto 1).comp (hw_lim w hw)
    have hentry (m : ℕ) : Real.exp (2 * (2 - (i : ℝ) - (j : ℝ)) * (k m : ℝ)) *
        act (w₂ m)⁻¹ M i j = act (w₁ m)⁻¹ M i j := by
      have hmat : act (a ^ k m) (act (w₂ m)⁻¹ M) = act (w₁ m)⁻¹ M := by
        have hM_conj : act (h * (γ m : SL(2, ℝ)) * h⁻¹) M = M := by
          dsimp only [M]; rw [← hact_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
            hact_mul, show act (γ m : SL(2, ℝ)) B = B from hB _ (γ m).property]
        rw [← hact_mul, show (w₂ m)⁻¹ * a ^ k m =
          (h * (γ m : SL(2, ℝ)) * h⁻¹) * (w₁ m)⁻¹ by rw [← heq m]; group, hact_mul, hM_conj]
      have h1 := congrFun (congrFun hmat i) j
      rw [show a ^ k m = sl2Geodesic (k m : ℝ) by simp [a, sl2Geodesic_pow]] at h1
      exact (sl2SpinMatrix_geodesic_mul_apply _ _ i j).symm.trans h1
    have hk_top : Tendsto (fun m ↦ (k m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun m ↦ (hk m).le) tendsto_id)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpos : (0 : ℝ) < 2 * (2 - (i : ℝ) - (j : ℝ)) := by
        fin_cases i <;> fin_cases j <;> simp at hlt ⊢
      have hmul := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (hk_top.const_mul_atTop hpos))).mul (hlim_of w₁ hw₁)
      rw [zero_mul] at hmul; exact tendsto_nhds_unique (hlim_of w₂ hw₂) (hmul.congr fun m ↦ by
        dsimp only [Function.comp_apply]
        rw [← hentry m, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
    · have hneg : 2 * (2 - (i : ℝ) - (j : ℝ)) < 0 := by
        fin_cases i <;> fin_cases j <;> simp at hgt ⊢
      have hmul := (Real.tendsto_exp_atBot.comp
        (hk_top.const_mul_atTop_of_neg hneg)).mul (hlim_of w₂ hw₂)
      rw [zero_mul] at hmul; exact tendsto_nhds_unique (hlim_of w₁ hw₁) (hmul.congr hentry)
  have hB0 (i j : Fin 3) (h : (i : ℕ) + (j : ℕ) ≠ 2) : B i j = 0 := by
    simpa [act] using hkill_conj 1 i j h
  have hB20 : B 2 0 = B 0 2 := congrFun (congrFun hsymm 0) 2
  have hB02 : B 0 2 = B 1 1 := by
    have hu := hkill_conj (sl2UpperHorocycle (-1)) 2 2 (by decide)
    rw [sl2UpperHorocycle_inv, neg_neg] at hu
    simp [act, sl2SpinHom_def, sl2SpinMatrix, Function.swap, Matrix.mul_apply, Fin.sum_univ_three,
      hB0 0 0 (by decide), hB0 0 1 (by decide), hB0 1 0 (by decide), hB0 1 2 (by decide),
      hB0 2 1 (by decide), hB0 2 2 (by decide), hB20] at hu; linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [splitFormQ0Matrix, hB0 0 0 (by decide), hB0 0 1 (by decide), hB0 1 0 (by decide),
      hB0 1 2 (by decide), hB0 2 1 (by decide), hB0 2 2 (by decide), hB20, hB02]
/-- **Under standard Lean axioms, lattice Borel invariance** in `SL(2, ℝ)` on
$\mathrm{Sym}_3(\mathbb{R})$. -/
theorem eq_smul_splitFormQ0Matrix_of_isMeasureLattice {m : MeasurableSpace SL(2, ℝ)}
    [BorelSpace SL(2, ℝ)] {μ : Measure SL(2, ℝ)} [μ.IsHaarMeasure] [μ.Regular]
    {Γ : Subgroup SL(2, ℝ)} (hΓ : Γ.IsMeasureLattice μ) {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : B.IsSymm) (hB : ∀ γ ∈ Γ, (sl2SpinHom γ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * B *
      (sl2SpinHom γ : Matrix (Fin 3) (Fin 3) ℝ) = B) : B = B 1 1 • splitFormQ0Matrix := by
  have _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  have _ : LocallyCompactSpace SL(2, ℝ) := (isClosed_eq (Continuous.matrix_det continuous_id)
    continuous_const).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_isMeasureLattice hΓ
  have _ : μ.IsInvInvariant := ⟨by
    let c : ℝ≥0∞ := Measure.haarScalarFactor μ.inv μ
    have hc : μ.inv = c • μ := Measure.isMulLeftInvariant_eq_smul_of_regular μ.inv μ
    have μeq : μ = c ^ 2 • μ := by
      have hmap2 : Measure.map Inv.inv (Measure.map Inv.inv μ) = c ^ 2 • μ := by
        rw [← Measure.inv_def μ, hc, Measure.map_smul _ (by fun_prop), ← Measure.inv_def μ, hc,
          smul_smul, pow_two]
      rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable] at hmap2
      simpa only [inv_involutive, Function.Involutive.comp_self, Measure.map_id] using hmap2
    have K : TopologicalSpace.PositiveCompacts SL(2, ℝ) := Classical.arbitrary _
    have hc2 : c ^ 2 = 1 ^ 2 := (ENNReal.mul_left_inj
      ((isOpen_interior.measure_pos μ K.interior_nonempty).trans_le
        (measure_mono interior_subset)).ne' K.isCompact.measure_lt_top.ne).mp
      (by conv_rhs => rw [μeq]; simp)
    rw [hc, (ENNReal.pow_right_strictMono two_ne_zero).injective hc2, one_smul]⟩
  have _ : Countable Γ := hΓ.countable; obtain ⟨𝓕, h𝓕⟩ := hΓ.hasFundamentalDomain
  have h𝓕_inv : IsFundamentalDomain Γ.op (Inv.inv ⁻¹' 𝓕) μ :=
    h𝓕.preimage_of_equiv ((Measure.measurePreserving_inv μ).quasiMeasurePreserving)
      ((Subgroup.equivOp Γ).bijective.comp inv_involutive.bijective) fun γ x ↦ by
      change (x * (γ : SL(2, ℝ))⁻¹)⁻¹ = (γ : SL(2, ℝ)) * x⁻¹; rw [mul_inv_rev, inv_inv]
  have hμ_inv_eq : μ (Inv.inv ⁻¹' 𝓕) = μ 𝓕 :=
    (Measure.measurePreserving_inv μ).measure_preimage h𝓕.nullMeasurableSet
  let _ : MeasurableSpace (SL(2, ℝ) ⧸ Γ) := Quotient.instMeasurableSpace
  have _ : OpensMeasurableSpace (SL(2, ℝ) ⧸ Γ) := ⟨MeasurableSpace.generateFrom_le fun s hs ↦
    measurableSet_quotient.mpr (hs.preimage QuotientGroup.continuous_mk).measurableSet⟩
  have _ : MeasurableConstSMul SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) :=
    QuotientGroup.instMeasurableConstSMulQuotient
  let ν := QuotientGroup.quotientProbMeasure Γ μ (Inv.inv ⁻¹' 𝓕)
  have _ : IsProbabilityMeasure ν := QuotientGroup.isProbabilityMeasure_quotientProbMeasure
    (hμ_inv_eq ▸ h𝓕.covolume_eq_volume μ ▸ hΓ.covolume_ne_zero)
    (hμ_inv_eq ▸ h𝓕.covolume_eq_volume μ ▸ hΓ.covolume_ne_top)
  have _ : SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ Γ) ν :=
    QuotientGroup.smulInvariantMeasure_quotientProbMeasure h𝓕_inv
  exact eq_smul_splitFormQ0Matrix_of_smulInvariantMeasure (ν := ν) hsymm hB
/-- Full `sl2SpinHom`-invariance corollary of `eq_smul_splitFormQ0Matrix_of_isMeasureLattice`. -/
theorem spin_invariant_of_isMeasureLattice {m : MeasurableSpace SL(2, ℝ)}
    [BorelSpace SL(2, ℝ)] {μ : Measure SL(2, ℝ)} [μ.IsHaarMeasure] [μ.Regular]
    {Γ : Subgroup SL(2, ℝ)} (hΓ : Γ.IsMeasureLattice μ) {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : B.IsSymm) (hB : ∀ γ ∈ Γ, (sl2SpinHom γ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * B *
      (sl2SpinHom γ : Matrix (Fin 3) (Fin 3) ℝ) = B) (A : SL(2, ℝ)) :
    (sl2SpinHom A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * B * (sl2SpinHom A : Matrix (Fin 3) (Fin 3) ℝ) =
      B := by
  rw [eq_smul_splitFormQ0Matrix_of_isMeasureLattice hΓ hsymm hB, Matrix.mul_smul, Matrix.smul_mul,
    transpose_sl2SpinHom_mul_splitFormQ0Matrix]
/-- **$\mathbb{Q}$-rationality descent**: unique fixed real symmetric lines are rational. -/
theorem exists_rat_symm_of_real_invariant {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : M.IsSymm) (hne : M ≠ 0) (S : Set (Matrix (Fin 3) (Fin 3) ℚ))
    (hM_inv : ∀ γ ∈ S, (γ.map Rat.cast)ᵀ * M * γ.map Rat.cast = M)
    (huniq : ∀ M' : Matrix (Fin 3) (Fin 3) ℝ, M'.IsSymm →
      (∀ γ ∈ S, (γ.map Rat.cast)ᵀ * M' * γ.map Rat.cast = M') → ∃ μ : ℝ, M' = μ • M) :
    ∃ (c : ℝ) (N : Matrix (Fin 3) (Fin 3) ℚ), c ≠ 0 ∧ N.IsSymm ∧ M = c • N.map Rat.cast := by
  let symmFunc (i j : Fin 3) : Module.Dual ℚ (Matrix (Fin 3) (Fin 3) ℚ) :=
    { toFun := fun N ↦ N j i - N i j, map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  let invFunc (γ : Matrix (Fin 3) (Fin 3) ℚ) (i j : Fin 3) :
      Module.Dual ℚ (Matrix (Fin 3) (Fin 3) ℚ) :=
    { toFun := fun N ↦ (γᵀ * N * γ - N) i j
      map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  let ℒ : Set (Module.Dual ℚ (Matrix (Fin 3) (Fin 3) ℚ)) :=
    range (Function.uncurry symmFunc) ∪ {f | ∃ γ ∈ S, ∃ i j : Fin 3, f = invFunc γ i j}
  let realEval : Module.Dual ℚ (Matrix (Fin 3) (Fin 3) ℚ) →ₗ[ℚ] ℝ :=
    { toFun := fun φ ↦ ∑ p : Fin 3, ∑ q : Fin 3, (φ (Matrix.single p q 1) : ℝ) * M p q
      map_add' := fun _ _ ↦ by simp [← Finset.sum_add_distrib, add_mul]
      map_smul' := fun _ _ ↦ by simp [Rat.smul_def, Finset.mul_sum, mul_assoc] }
  have hspan_lt : Submodule.span ℚ ℒ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    obtain ⟨i₀, j₀, hij_ne⟩ : ∃ i₀ j₀ : Fin 3, M i₀ j₀ ≠ 0 := by
      by_contra! hall; exact hne (Matrix.ext hall)
    let coordFunc : Module.Dual ℚ (Matrix (Fin 3) (Fin 3) ℚ) :=
      { toFun := fun N ↦ N i₀ j₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have heval0 : realEval coordFunc = 0 :=
      Submodule.span_induction (s := ℒ) (p := fun φ _ ↦ realEval φ = 0)
        (by rintro φ (⟨⟨i, j⟩, rfl⟩ | ⟨γ, hγS, i, j, rfl⟩)
            · fin_cases i <;> fin_cases j <;> simp [realEval, symmFunc, Fin.sum_univ_three] <;>
                linarith [hsymm.apply 0 1, hsymm.apply 0 2, hsymm.apply 1 2]
            · have hlin : ∑ p, ∑ q, (invFunc γ i j (Matrix.single p q 1) : ℝ) * M p q =
                  ((γ.map (Rat.cast : ℚ → ℝ))ᵀ * M * γ.map (Rat.cast : ℚ → ℝ) - M) i j := by
                fin_cases i <;> fin_cases j <;>
                  simp only [invFunc, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply,
                    Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
                    Fin.isValue, Matrix.single_apply, Rat.cast_sub, Rat.cast_add, Rat.cast_mul] <;>
                  norm_num <;> ring
              dsimp only [realEval, LinearMap.coe_mk, AddHom.coe_mk]
              rw [hlin, Matrix.sub_apply, congrFun (congrFun (hM_inv γ hγS) i) j, sub_self])
        (map_zero realEval) (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [map_smul, hx, smul_zero]) (by rw [htop]; exact Submodule.mem_top)
    exact hij_ne ((show realEval coordFunc = M i₀ j₀ by
      fin_cases i₀ <;> fin_cases j₀ <;> simp [realEval, coordFunc, Fin.sum_univ_three]).symm.trans
      heval0)
  obtain ⟨Ψ, hΨ_ne, hΨ_bot⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hspan_lt inferInstance
  let N₀ : Matrix (Fin 3) (Fin 3) ℚ := (Module.evalEquiv ℚ (Matrix (Fin 3) (Fin 3) ℚ)).symm Ψ
  have hN₀_kill (φ : Module.Dual ℚ (Matrix (Fin 3) (Fin 3) ℚ)) (hφ : φ ∈ ℒ) : φ N₀ = 0 := by
    simpa [N₀, Module.evalEquiv_apply] using
      (Submodule.eq_bot_iff _).mp hΨ_bot (Ψ φ) ⟨φ, Submodule.subset_span hφ, rfl⟩
  have hN₀_symm : N₀.IsSymm := Matrix.ext fun i j ↦
    sub_eq_zero.mp (hN₀_kill (symmFunc i j) (Or.inl ⟨(i, j), rfl⟩))
  obtain ⟨μ, hμ_eq⟩ := huniq (N₀.map (Rat.cast : ℚ → ℝ))
    (Matrix.ext fun i j ↦ by simpa using congrArg (Rat.cast : ℚ → ℝ) (hN₀_symm.apply i j))
    (fun γ hγS ↦ Matrix.ext fun i j ↦ sub_eq_zero.mp <|
      (show (invFunc γ i j N₀ : ℝ) = ((γ.map (Rat.cast : ℚ → ℝ))ᵀ * N₀.map (Rat.cast : ℚ → ℝ) *
        γ.map (Rat.cast : ℚ → ℝ) - N₀.map (Rat.cast : ℚ → ℝ)) i j by
          simp [invFunc, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]).symm.trans
      (by rw [hN₀_kill (invFunc γ i j) (Or.inr ⟨γ, hγS, i, j, rfl⟩), Rat.cast_zero]))
  have hμ_ne : μ ≠ 0 := by
    rintro rfl; rw [zero_smul] at hμ_eq
    refine (map_ne_zero_iff _ (Module.evalEquiv ℚ _).symm.injective).mpr hΨ_ne (Matrix.ext fun i j ↦
      Rat.cast_injective (by simpa using congrFun (congrFun hμ_eq i) j : (N₀ i j : ℝ) = (0 : ℚ)))
  exact ⟨μ⁻¹, N₀, inv_ne_zero hμ_ne, hN₀_symm, by rw [hμ_eq, inv_smul_smul₀ hμ_ne]⟩
/-- A real quadratic form $Q$ is **irrational** if it is no scalar multiple of a rational form. -/
def IsIrrationalQuadraticForm {n : ℕ} (Q : QuadraticForm ℝ (Fin n → ℝ)) : Prop :=
  ∀ (c : ℝ) (Q₀ : QuadraticForm ℚ (Fin n → ℚ)), Q ≠ c • Q₀.baseChangeForm ℝ
/-- Definitional unfolding of `Dynamics.IsIrrationalQuadraticForm`. -/
theorem isIrrationalQuadraticForm_def {n : ℕ} (Q : QuadraticForm ℝ (Fin n → ℝ)) :
    IsIrrationalQuadraticForm Q =
      (∀ (c : ℝ) (Q₀ : QuadraticForm ℚ (Fin n → ℚ)), Q ≠ c • Q₀.baseChangeForm ℝ) := by rfl
@[simp, grind =] theorem isIrrationalQuadraticForm_iff {n : ℕ} {Q : QuadraticForm ℝ (Fin n → ℝ)} :
    IsIrrationalQuadraticForm Q ↔
      ∀ (c : ℝ) (Q₀ : QuadraticForm ℚ (Fin n → ℚ)), Q ≠ c • Q₀.baseChangeForm ℝ := Iff.rfl
/-- Diagonal ternary indefinite irrational quadratic form $x_0^2 + \sqrt{2} x_1^2 - x_2^2$. -/
noncomputable def sqrtTwoDiagForm : QuadraticForm ℝ (Fin 3 → ℝ) :=
  (Matrix.toBilin' (Matrix.diagonal
    fun | (0 : Fin 3) => (1 : ℝ) | 1 => Real.sqrt 2 | 2 => -1)).toQuadraticMap
@[simp] theorem sqrtTwoDiagForm_apply (x : Fin 3 → ℝ) :
    sqrtTwoDiagForm x = x 0 ^ 2 + Real.sqrt 2 * x 1 ^ 2 - x 2 ^ 2 := by
  simp only [sqrtTwoDiagForm, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply,
    Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
/-- Positive witness: $x_0^2 + \sqrt{2} x_1^2 - x_2^2$ is an irrational ternary quadratic form. -/
theorem isIrrationalQuadraticForm_sqrtTwo : IsIrrationalQuadraticForm sqrtTwoDiagForm := by
  intro c Q₀ h
  have ev (k : Fin 3) := congrArg (fun Q : QuadraticForm ℝ (Fin 3 → ℝ) ↦
    Q (algebraMap ℚ ℝ ∘ (Pi.single k 1 : Fin 3 → ℚ))) h
  have h0 := ev 0; have h1 := ev 1
  simp only [smul_apply, smul_eq_mul, QuadraticForm.baseChangeForm_algebraMap_comp,
    sqrtTwoDiagForm_apply, Function.comp_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, map_one, map_zero, one_pow, zero_pow two_ne_zero, mul_zero, mul_one, add_zero,
    zero_add, sub_zero, eq_ratCast] at h0 h1
  rw [eq_inv_of_mul_eq_one_left h0.symm] at h1
  exact irrational_sqrt_two ⟨Q₀ (Pi.single 1 1) / Q₀ (Pi.single 0 1), by
    push_cast; rw [div_eq_inv_mul, ← h1]⟩
/-- Negative witness: `Dynamics.splitFormQ0` is rational, so it fails irrationality. -/
theorem not_isIrrationalQuadraticForm_splitFormQ0 : ¬ IsIrrationalQuadraticForm splitFormQ0 := by
  let Q₀ : QuadraticForm ℚ (Fin 3 → ℚ) :=
    QuadraticMap.proj 0 2 + QuadraticMap.proj 0 2 + QuadraticMap.proj 1 1
  intro h; refine h 1 Q₀ (QuadraticMap.ext fun x ↦ ?_)
  simp only [Q₀, one_smul, QuadraticForm.baseChangeForm_add, QuadraticForm.baseChangeForm_proj,
    add_apply, QuadraticMap.proj_apply, splitFormQ0_apply]
  ring
end InvariantSymmetricAndRationalDescent

/-! ### 5. Primitive integer frames, exterior-power norm, polynomial maps, and empirical measures -/
section FramesPolynomialAndEmpirical
attribute [local instance 100] LieRing.ofAssociativeRing
/-- A **primitive integer frame**: $\mathbb{Z}$-linearly independent with saturated span. -/
def IsPrimitiveIntFrame {n ℓ : ℕ} (v : Fin ℓ → (Fin n → ℤ)) : Prop :=
  LinearIndependent ℤ v ∧ ∀ z : Fin n → ℤ, (fun i : Fin n ↦ (z i : ℝ)) ∈
    Submodule.span ℝ (range fun j : Fin ℓ ↦ (fun i : Fin n ↦ (v j i : ℝ))) →
      z ∈ Submodule.span ℤ (range v)
/-- Definitional unfolding of `Dynamics.IsPrimitiveIntFrame`. -/
theorem isPrimitiveIntFrame_def {n ℓ : ℕ} (v : Fin ℓ → (Fin n → ℤ)) :
    IsPrimitiveIntFrame v = (LinearIndependent ℤ v ∧ ∀ z : Fin n → ℤ,
      (fun i : Fin n ↦ (z i : ℝ)) ∈ Submodule.span ℝ (range fun j : Fin ℓ ↦ fun i : Fin n ↦
        (v j i : ℝ)) → z ∈ Submodule.span ℤ (range v)) := by rfl
@[simp, grind =] theorem isPrimitiveIntFrame_iff {n ℓ : ℕ} {v : Fin ℓ → (Fin n → ℤ)} :
    IsPrimitiveIntFrame v ↔ LinearIndependent ℤ v ∧ ∀ z : Fin n → ℤ,
      (fun i : Fin n ↦ (z i : ℝ)) ∈ Submodule.span ℝ (range fun j : Fin ℓ ↦ fun i : Fin n ↦
        (v j i : ℝ)) → z ∈ Submodule.span ℤ (range v) := Iff.rfl
/-- Decomposable exterior vector $v_1 \wedge \dots \wedge v_\ell$ in `⋀[ℝ]^ℓ (ℝ^n)`. -/
noncomputable def intFrameWedge {n ℓ : ℕ} (v : Fin ℓ → (Fin n → ℤ)) :
    ⋀[ℝ]^ℓ (EuclideanSpace ℝ (Fin n)) :=
  exteriorPower.ιMulti ℝ ℓ fun j ↦ WithLp.toLp 2 (fun i : Fin n ↦ (v j i : ℝ))
/-- Definitional unfolding of `Dynamics.intFrameWedge`. -/
theorem intFrameWedge_def {n ℓ : ℕ} (v : Fin ℓ → (Fin n → ℤ)) : intFrameWedge v =
    exteriorPower.ιMulti ℝ ℓ (fun j ↦ WithLp.toLp 2 (fun i : Fin n ↦ (v j i : ℝ))) := by rfl
/-- Every $\mathbb{Z}$-linearly independent integer $\ell$-tuple has exterior norm $\ge 1$. -/
theorem one_le_norm_intFrameWedge {n ℓ : ℕ} {v : Fin ℓ → (Fin n → ℤ)}
    (hv : LinearIndependent ℤ v) : 1 ≤ ‖intFrameWedge v‖ := by
  let vQ : Fin ℓ → (Fin n → ℚ) := fun j i ↦ (v j i : ℚ)
  have hvQ : LinearIndependent ℚ vQ := by
    rw [Fintype.linearIndependent_iff] at hv ⊢; intro c hc j
    let D : ℕ := ∏ k : Fin ℓ, (c k).den
    let m : Fin ℓ → ℤ := fun k ↦ (c k).num * ((D / (c k).den : ℕ) : ℤ)
    have hm_cast (k : Fin ℓ) : (m k : ℚ) = (D : ℚ) * c k := by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun k : Fin ℓ ↦ (c k).den) (Finset.mem_univ k)
      change (((c k).num * ((D / (c k).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * c k
      rw [show D / (c k).den = q by dsimp only [D]; rw [hq, Nat.mul_div_cancel_left _ (c k).pos],
        show (D : ℚ) = ((c k).den : ℚ) * (q : ℚ) by dsimp only [D]; rw [hq]; push_cast; rfl]
      push_cast; rw [← (c k).mul_den_eq_num]; ring
    have hsum_int : ∑ k : Fin ℓ, m k • v k = 0 := by
      ext i; have hci : (D : ℚ) * ∑ k : Fin ℓ, c k * (v k i : ℚ) = 0 := by
        simpa [Finset.sum_apply] using congrArg ((D : ℚ) * ·) (congrFun hc i)
      rw [Finset.mul_sum] at hci; simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul]
      exact Int.cast_eq_zero (α := ℚ).mp <| by
        push_cast; exact (Finset.sum_congr rfl fun k _ ↦ by rw [hm_cast k, mul_assoc]).trans hci
    exact (mul_eq_zero.mp (by rw [← hm_cast j, hv m hsum_int j, Int.cast_zero])).resolve_left
      (Nat.cast_ne_zero.mpr (Finset.prod_pos fun k _ ↦ (c k).pos).ne')
  let S := Submodule.span ℚ (range vQ); obtain ⟨T, hST⟩ := S.exists_isCompl
  let u0 : Set.powersetCard (Fin ℓ) ℓ := ⟨Finset.univ, Finset.card_fin ℓ⟩
  let target := Pi.basisFun ℚ (Fin ℓ) ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm u0)
  let p := ((Module.Basis.span hvQ).constr ℚ target).comp (S.projectionOnto T hST)
  have hp : p ∘ vQ = target := by
    ext j k; dsimp [p]
    rw [S.projectionOnto_apply_left hST (x := ⟨vQ j, Submodule.subset_span ⟨j, rfl⟩⟩),
      show (⟨vQ j, Submodule.subset_span ⟨j, rfl⟩⟩ : S) = Module.Basis.span hvQ j from
        (Module.Basis.span_apply hvQ j).symm, Module.Basis.constr_basis]
  have hw_ne : exteriorPower.ιMulti ℚ ℓ vQ ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have hmap := congrArg (exteriorPower.map ℓ p) h0
    rw [map_zero, exteriorPower.map_apply_ιMulti, hp] at hmap
    have hd := congrArg (exteriorPower.ιMultiDual ℚ ℓ (Pi.basisFun ℚ (Fin ℓ)) u0) hmap
    rw [map_zero, exteriorPower.ιMultiDual_apply_ιMulti] at hd
    rwa [show (Matrix.of fun i j ↦ (Pi.basisFun ℚ (Fin ℓ)).coord
        ((Set.powersetCard.ofFinEmbEquiv.symm u0) j) (target i)) = 1 by
      ext i j; simp [target, Pi.basisFun_repr, Pi.basisFun_apply, Pi.single_apply,
        Matrix.one_apply, eq_comm], Matrix.det_one] at hd
  obtain ⟨s, hs⟩ : ∃ s : Set.powersetCard (Fin n) ℓ,
      ((Pi.basisFun ℚ (Fin n)).exteriorPower ℓ).repr (exteriorPower.ιMulti ℚ ℓ vQ) s ≠ 0 := by
    by_contra! hall
    exact hw_ne (((Pi.basisFun ℚ (Fin n)).exteriorPower ℓ).repr.injective (by ext s; simp [hall s]))
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti] at hs
  let M : Matrix (Fin ℓ) (Fin ℓ) ℤ :=
    Matrix.of fun i j ↦ v i (Set.powersetCard.ofFinEmbEquiv.symm s j)
  have hM_ne : M.det ≠ 0 := fun h0 ↦ hs <| by
    rw [show (Matrix.of fun i j ↦ (Pi.basisFun ℚ (Fin n)).coord
        (Set.powersetCard.ofFinEmbEquiv.symm s j) (vQ i)) = (Int.castRingHom ℚ).mapMatrix M by
          ext i j; simp [M, vQ, Pi.basisFun_repr],
      ← RingHom.map_det (Int.castRingHom ℚ) M, h0, map_zero]
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower ℓ
  have hcoordR : b.repr (intFrameWedge v) s = (M.det : ℝ) := by
    rw [← b.coe_toBasis_repr_apply, OrthonormalBasis.toBasis_exteriorPower, intFrameWedge_def,
      exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
      show (Matrix.of fun i j ↦ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.coord
        (Set.powersetCard.ofFinEmbEquiv.symm s j) (WithLp.toLp 2 fun k ↦ (v i k : ℝ))) =
        (Int.castRingHom ℝ).mapMatrix M by ext i j; simp [M, EuclideanSpace.basisFun_repr],
      ← RingHom.map_det (Int.castRingHom ℝ) M]; rfl
  have hsq_ge : (1 : ℝ) ≤ ‖intFrameWedge v‖ ^ 2 := by
    rw [← b.repr.norm_map (intFrameWedge v), EuclideanSpace.norm_sq_eq]
    have h1 : (1 : ℝ) ≤ (M.det : ℝ) ^ 2 := by
      exact_mod_cast (by have := sq_pos_of_ne_zero hM_ne; omega : (1 : ℤ) ≤ M.det ^ 2)
    refine h1.trans <| (by simp [hcoordR, Real.norm_eq_abs] :
      (M.det : ℝ) ^ 2 = ‖b.repr (intFrameWedge v) s‖ ^ 2) ▸ Finset.single_le_sum
        (f := fun t ↦ ‖b.repr (intFrameWedge v) t‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)
  nlinarith [norm_nonneg (intFrameWedge v)]
/-- Positive witness: $e_0 = (1, 0) \in \mathbb{Z}^2$ forms a primitive rank-$1$ integer frame. -/
theorem isPrimitiveIntFrame_single_zero :
    IsPrimitiveIntFrame (fun _ : Fin 1 ↦ Pi.single (0 : Fin 2) (1 : ℤ)) := by
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc i ↦ by fin_cases i; simpa using congrFun hc 0,
    fun z hz ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  have hz1 : z 1 = 0 := by simpa using (congrFun hc 1).symm
  exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
    ⟨fun _ ↦ z 0, by ext i; fin_cases i <;> simp [hz1]⟩
/-- Negative witness: $2 e_0 = (2, 0) \in \mathbb{Z}^2$ fails `Dynamics.IsPrimitiveIntFrame`. -/
theorem not_isPrimitiveIntFrame_two_single :
    ¬ IsPrimitiveIntFrame (fun _ : Fin 1 ↦ Pi.single (0 : Fin 2) (2 : ℤ)) := fun h ↦ by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (h.2 (Pi.single 0 1)
    ((Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun _ ↦ 1 / 2, by
      ext i; fin_cases i <;> norm_num [Pi.single_apply]⟩))
  have h0 := congrFun hc 0; simp at h0; omega
/-- A **polynomial `SL(n, ℝ)` map of degree `≤ d`**: every entry is a polynomial of degree `≤ d`. -/
def IsPolynomialSLMap {n : ℕ} (d : ℕ) (h : ℝ → SL(n, ℝ)) : Prop :=
  ∀ i j : Fin n, ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ t : ℝ, (h t).val i j = P.eval t
/-- Definitional unfolding of `Dynamics.IsPolynomialSLMap`. -/
theorem isPolynomialSLMap_def {n : ℕ} (d : ℕ) (h : ℝ → SL(n, ℝ)) : IsPolynomialSLMap d h =
    (∀ i j : Fin n, ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ t : ℝ, (h t).val i j = P.eval t) := by
  rfl
@[simp, grind =] theorem isPolynomialSLMap_iff {n d : ℕ} {h : ℝ → SL(n, ℝ)} :
    IsPolynomialSLMap d h ↔ ∀ i j : Fin n, ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧
      ∀ t : ℝ, (h t).val i j = P.eval t := Iff.rfl
/-- Positive witness: `sl2UpperHorocycle` is a polynomial `SL(2, ℝ)` map of degree at most `1`. -/
theorem isPolynomialSLMap_sl2UpperHorocycle : IsPolynomialSLMap 1 sl2UpperHorocycle := fun i j ↦ by
  refine ⟨if i = j then 1 else if i = 0 then Polynomial.X else 0, ?_, fun _ ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp
/-- For nilpotent `X ∈ sl(n, ℝ)` with `X ^ n = 0`, `t ↦ exp(t • X)` has degree `≤ n`. -/
theorem isPolynomialSLMap_exp_nilpotent {n : ℕ} (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ)
    (hpow : (X : Matrix (Fin n) (Fin n) ℝ) ^ n = 0) :
    IsPolynomialSLMap n fun t : ℝ ↦ (⟨NormedSpace.exp (t • (X : Matrix (Fin n) (Fin n) ℝ)),
      Matrix.det_exp_eq_one_of_mem_sl (t • X.val)
        ((LieAlgebra.SpecialLinear.sl (Fin n) ℝ).smul_mem t X.property)⟩ : SL(n, ℝ)) := by
  intro i j; let P : Polynomial ℝ :=
    ∑ k ∈ Finset.range n, Polynomial.C (((k.factorial : ℝ)⁻¹) * (X.val ^ k) i j) * Polynomial.X ^ k
  refine ⟨P, (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ k).trans (Finset.mem_range.mp hk).le), fun t ↦ ?_⟩
  change NormedSpace.exp (t • X.val) i j = P.eval t; rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ ?_]
  · rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, smul_pow,
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
    rw [smul_pow, pow_add X.val, hpow, zero_mul, smul_zero, smul_zero]
/-- Negative witness: `sl2Geodesic` is not a polynomial `SL(2, ℝ)` map of any degree `d : ℕ`. -/
theorem not_isPolynomialSLMap_sl2Geodesic (d : ℕ) : ¬ IsPolynomialSLMap d sl2Geodesic := by
  intro h; obtain ⟨P, _, hP⟩ := (isPolynomialSLMap_iff.mp h) 0 0
  have hlim : Tendsto (fun t : ℝ ↦ P.eval t * Real.exp (-t)) atTop (𝓝 0) := by
    rw [show (fun t : ℝ ↦ P.eval t * Real.exp (-t)) = fun t ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (t ^ k * Real.exp (-t)) from funext fun t ↦ by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact Finset.induction_on (Finset.range (P.natDegree + 1)) (by simp) fun a s ha ih ↦ by
      simpa [Finset.sum_insert ha] using
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero a).const_mul (P.coeff a)).add ih
  have h1 : (fun t : ℝ ↦ P.eval t * Real.exp (-t)) = fun _ ↦ (1 : ℝ) := funext fun t ↦ by
    rw [← (by simpa using hP t : Real.exp t = P.eval t), ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
  rw [h1] at hlim; exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
/-- Empirical orbit probability measure $\mu_T = \frac{1}{T} \int_0^T \delta_{u(t) \cdot x}\,dt$. -/
noncomputable def empiricalOrbitMeasure {G X : Type*} [SMul G X] [MeasurableSpace X]
    (u : ℝ → G) (x : X) (T : ℝ) : Measure X :=
  Measure.map (fun t : ℝ ↦ u t • x) (ENNReal.ofReal T⁻¹ • volume.restrict (Icc 0 T))
/-- Definitional unfolding of `Dynamics.empiricalOrbitMeasure`. -/
theorem empiricalOrbitMeasure_def {G X : Type*} [SMul G X] [MeasurableSpace X]
    (u : ℝ → G) (x : X) (T : ℝ) : empiricalOrbitMeasure u x T =
      Measure.map (fun t : ℝ ↦ u t • x) (ENNReal.ofReal T⁻¹ • volume.restrict (Icc 0 T)) := by rfl
/-- `Dynamics.empiricalOrbitMeasure u x T` is a Borel probability measure for `T > 0`. -/
theorem isProbabilityMeasure_empiricalOrbitMeasure {G X : Type*} [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] [ContinuousSMul G X] [MeasurableSpace X] [BorelSpace X]
    {u : ℝ → G} (hu : Continuous u) (x : X) {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (empiricalOrbitMeasure u x T) := ⟨by
  have hm : Continuous (fun t : ℝ ↦ u t • x) := hu.smul continuous_const
  rw [empiricalOrbitMeasure_def, Measure.map_apply hm.measurable MeasurableSet.univ,
    preimage_univ, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le), inv_mul_cancel₀ hT.ne',
    ENNReal.ofReal_one]⟩
/-- Integration formula for `Dynamics.empiricalOrbitMeasure` against `ψ : C_b(X, ℝ)`. -/
theorem integral_empiricalOrbitMeasure {G X : Type*} [TopologicalSpace G] [TopologicalSpace X]
    [SMul G X] [ContinuousSMul G X] [MeasurableSpace X] [BorelSpace X]
    {u : ℝ → G} (hu : Continuous u) (x : X) {T : ℝ} (hT : 0 < T)
    (ψ : BoundedContinuousFunction X ℝ) :
    ∫ y, ψ y ∂empiricalOrbitMeasure u x T = T⁻¹ * ∫ t in (0 : ℝ)..T, ψ (u t • x) := by
  have hm : Continuous (fun t : ℝ ↦ u t • x) := hu.smul continuous_const
  rw [empiricalOrbitMeasure_def, integral_map hm.aemeasurable ψ.continuous.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hT.le), smul_eq_mul,
    intervalIntegral.integral_of_le hT.le, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
/-- **Asymptotic shift invariance** of `Dynamics.empiricalOrbitMeasure`: error `≤ 2 |τ| ‖ψ‖ / T`. -/
theorem abs_integral_shift_empiricalOrbitMeasure_le {G X : Type*} [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] [ContinuousSMul G X] [MeasurableSpace X] [BorelSpace X]
    {u : ℝ → G} (hu : Continuous u) (x : X) {τ : ℝ}
    (hshift : ∀ t : ℝ, u τ • (u t • x) = u (t + τ) • x) {T : ℝ} (hT : 0 < T)
    (ψ : BoundedContinuousFunction X ℝ) :
    |(∫ y, ψ (u τ • y) ∂empiricalOrbitMeasure u x T) - ∫ y, ψ y ∂empiricalOrbitMeasure u x T| ≤
      2 * |τ| * ‖ψ‖ / T := by
  let ψ' := ψ.compContinuous ⟨fun y ↦ u τ • y, continuous_const_smul (u τ)⟩
  rw [show (∫ y, ψ (u τ • y) ∂empiricalOrbitMeasure u x T) =
      ∫ y, ψ' y ∂empiricalOrbitMeasure u x T from rfl,
    integral_empiricalOrbitMeasure hu x hT ψ', integral_empiricalOrbitMeasure hu x hT ψ]
  simp_rw [show ∀ t : ℝ, ψ' (u t • x) = ψ (u (t + τ) • x) from fun t ↦ congrArg ψ (hshift t)]
  have hf_cont : Continuous (fun t ↦ ψ (u t • x)) := ψ.continuous.comp (hu.smul continuous_const)
  rw [show ∫ t in (0 : ℝ)..T, ψ (u (t + τ) • x) = ∫ s in τ..(T + τ), ψ (u s • x) by
    simpa [zero_add] using intervalIntegral.integral_comp_add_right
      (fun s ↦ ψ (u s • x)) τ (a := 0) (b := T), ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hT),
    show (∫ s in τ..(T + τ), ψ (u s • x)) - ∫ s in (0 : ℝ)..T, ψ (u s • x) =
      (∫ s in T..(T + τ), ψ (u s • x)) - ∫ s in (0 : ℝ)..τ, ψ (u s • x) by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (μ := volume) 0 τ)
          (hf_cont.intervalIntegrable (μ := volume) τ (T + τ)),
          intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (μ := volume) 0 T)
          (hf_cont.intervalIntegrable (μ := volume) T (T + τ))], div_eq_inv_mul]; gcongr
  have hb (a : ℝ) : |∫ s in a..(a + τ), ψ (u s • x)| ≤ ‖ψ‖ * |τ| := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + τ) fun _ _ ↦
        ψ.norm_coe_le_norm _
  linarith [hb T, zero_add τ ▸ hb 0,
    abs_sub (∫ s in T..(T + τ), ψ (u s • x)) (∫ s in (0 : ℝ)..τ, ψ (u s • x))]
end FramesPolynomialAndEmpirical
end Dynamics
