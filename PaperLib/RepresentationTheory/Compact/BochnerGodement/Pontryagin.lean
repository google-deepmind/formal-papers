module

public import PaperLib.RepresentationTheory.Compact.BochnerGodement.Duality

/-!
# Central Bochner–Weyl Character Duality, Commutativity Rigidity, and Pontryagin Bridge

The central Bochner–Weyl character theorem with `AddCircle` positive and negative witnesses,
commutativity dual rigidity on compact Hausdorff groups, and the canonical Pontryagin-dual bridge
`PontryaginDual G ≃ IrrepClass ℂ G` on compact commutative topological groups.

## Main declarations

* `TauCeti.characterFourierCoeff`, `TauCeti.characterFourierCoeff_def`,
  `TauCeti.characterFourierCoeff_zero`, `TauCeti.characterFourierCoeff_smul`,
  `TauCeti.fourierOp_eq_smul_id_of_isClassFunction`,
  `TauCeti.isPositiveType_iff_characterFourierCoeff_of_isClassFunction`,
  `TauCeti.summable_dim_mul_re_characterFourierCoeff`,
  `TauCeti.tsum_dim_mul_re_characterFourierCoeff`,
  `TauCeti.hasSum_characterFourierCoeff_smul_character`: central Bochner–Weyl character theorem
  and uniform character expansion.
* `TauCeti.isPositiveType_fourier_one_addCircle`,
  `TauCeti.not_isPositiveType_neg_fourier_zero_addCircle`,
  `TauCeti.not_isPositiveType_fourier_one_sub_two_fourier_zero_addCircle`: `[Nontrivial]`
  `AddCircle` positive and negative witnesses.
* `TauCeti.comm_tfae_of_compact_t2`, `TauCeti.mul_comm_iff_forall_irrepModel_dim_eq_one`,
  `TauCeti.mul_comm_iff_forall_isClassFunction`,
  `TauCeti.mul_comm_iff_classFunctionSubmodule_eq_top`,
  `TauCeti.mul_comm_iff_continuousConv_comm`: commutativity dual rigidity on compact Hausdorff
  groups.
* `TauCeti.irrepModelOfPontryaginDual`, `TauCeti.pontryaginDualOfIrrepModel`,
  `TauCeti.isIrrepSkeleton_irrepModelOfPontryaginDual`, `TauCeti.pontryaginDualEquivIrrepClass`:
  the compact abelian Pontryagin bridge `PontryaginDual G ≃ IrrepClass ℂ G`.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexOrder ENNReal InnerProductSpace

namespace TauCeti

/-! ### Central Bochner–Weyl theorem and `AddCircle` witnesses -/

section CentralBochnerWeyl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Scalar character Fourier coefficient
`c_m(φ) = ∫ x, φ x * conj (character m.rep x) ∂haarProb G` of `φ : G → ℂ` at an irreducible
unitary model `m : IrrepModel ℂ G`. -/
noncomputable def characterFourierCoeff (m : IrrepModel ℂ G) (φ : G → ℂ) : ℂ :=
  ∫ x, φ x * (starRingEnd ℂ) (ContRepresentation.character m.rep m.continuous_rep x) ∂haarProb G

/-- Definitional unfolding of `TauCeti.characterFourierCoeff`. -/
theorem characterFourierCoeff_def (m : IrrepModel ℂ G) (φ : G → ℂ) :
    characterFourierCoeff m φ =
      ∫ x, φ x * (starRingEnd ℂ) (ContRepresentation.character m.rep m.continuous_rep x)
        ∂haarProb G := by
  rw [characterFourierCoeff]

/-- The character Fourier coefficient of the zero function is `0`. -/
@[simp, grind =] theorem characterFourierCoeff_zero (m : IrrepModel ℂ G) :
    characterFourierCoeff m 0 = 0 := by simp [characterFourierCoeff_def]

/-- Homogeneity of `TauCeti.characterFourierCoeff` under complex scalar multiplication. -/
@[simp] theorem characterFourierCoeff_smul (m : IrrepModel ℂ G) (c : ℂ) (φ : G → ℂ) :
    characterFourierCoeff m (c • φ) = c * characterFourierCoeff m φ := by
  rw [characterFourierCoeff_def, characterFourierCoeff_def, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_assoc])

/-- **Schur scalar formula for `IrrepModel.fourierOp` on continuous class functions.**
For `φ : C(G, ℂ)` satisfying `IsClassFunction φ`,
`m.fourierOp φ = ((m.dim : ℂ)⁻¹ * characterFourierCoeff m φ) • id`. -/
theorem fourierOp_eq_smul_id_of_isClassFunction (m : IrrepModel ℂ G) {φ : C(G, ℂ)}
    (hφ : IsClassFunction φ) :
    m.fourierOp φ = ((m.dim : ℂ)⁻¹ * characterFourierCoeff m φ) •
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m.dim)) := by
  let φinv : C(G, ℂ) := ⟨fun y ↦ φ y⁻¹, φ.continuous.comp continuous_inv⟩
  have hφinv : ∀ g h : G, φinv (h * g * h⁻¹) = φinv g := fun g h ↦ by
    change φ (h * g * h⁻¹)⁻¹ = φ g⁻¹
    rw [show (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ by group, isClassFunction_iff.mp hφ g⁻¹ h]
  have heq : m.fourierOp φ =
      ContRepresentation.integratedOperator m.rep m.continuous_rep φinv := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [IrrepModel.fourierOp_def,
      ContinuousLinearMap.integral_apply (m.integrable_smul_adjoint (integrable_continuousMap G φ)),
      ContRepresentation.integratedOperator_apply,
      ← integral_inv_eq_self (μ := haarProb G) (fun x : G ↦ (φ x • (m.rep x).adjoint) v)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [φinv, ContinuousMap.coe_mk]; rw [smul_apply, m.isUnitary.adjoint_eq_inv, inv_inv]
  rw [heq, ContRepresentation.integratedOperator_eq_smul_id m.rep m.continuous_rep hφinv
    m.isIrreducible, finrank_euclideanSpace_fin, characterFourierCoeff_def]
  congr 2
  rw [← integral_inv_eq_self (μ := haarProb G)
    (fun x : G ↦ φ x * (starRingEnd ℂ) (ContRepresentation.character m.rep m.continuous_rep x))]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [φinv, ContinuousMap.coe_mk]
  rw [← ContRepresentation.character_apply_inv m.rep m.continuous_rep m.isUnitary, inv_inv]

private lemma isPositive_smul_id_iff {d : ℕ} (hd : 0 < d) (c : ℂ) :
    (c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))).IsPositive ↔
      c.im = 0 ∧ 0 ≤ c.re := by
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_id]
  have hid_ne : (LinearMap.id : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) ≠ 0 := by
    intro h0
    have happ := DFunLike.congr_fun h0 (EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ))
    have hne : (EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ) : EuclideanSpace ℂ (Fin d)) ≠ 0 := by
      intro hs; have h1 := congrFun (congrArg WithLp.ofLp hs) ⟨0, hd⟩; simp at h1
    rw [LinearMap.id_apply, LinearMap.zero_apply] at happ; exact hne happ
  rw [LinearMap.isPositive_id.isPositive_smul_iff hid_ne, Complex.nonneg_iff, and_comm]
  exact and_congr_left fun _ ↦ eq_comm

private lemma bochnerTerm_fourierOp_eq_character_of_isClassFunction (m : IrrepModel ℂ G)
    {φ : C(G, ℂ)} (hφ : IsClassFunction φ) :
    bochnerTerm m (m.fourierOp φ) =
      characterFourierCoeff m φ • ContRepresentation.character m.rep m.continuous_rep := by
  ext x
  have hd_ne : (m.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.dim_pos.ne'
  rw [bochnerTerm_apply, fourierOp_eq_smul_id_of_isClassFunction m hφ,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul,
    smul_apply, smul_eq_mul, ContRepresentation.character_apply,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]

/-- **Central Bochner–Weyl Theorem:** a continuous class function `φ : C(G, ℂ)` is of positive type
if and only if every character Fourier coefficient `characterFourierCoeff (models i) φ` over an
irreducible skeleton `h : IsIrrepSkeleton models` is real and nonnegative. -/
theorem isPositiveType_iff_characterFourierCoeff_of_isClassFunction {ι : Type*}
    {models : ι → IrrepModel ℂ G} (h : IsIrrepSkeleton models) {φ : C(G, ℂ)}
    (hφ : IsClassFunction φ) :
    Group.IsPositiveType φ ↔ ∀ i : ι, (characterFourierCoeff (models i) φ).im = 0 ∧
      0 ≤ (characterFourierCoeff (models i) φ).re := by
  have hpos_iff : ∀ i : ι, ((models i).fourierOp φ).IsPositive ↔
      (characterFourierCoeff (models i) φ).im = 0 ∧
        0 ≤ (characterFourierCoeff (models i) φ).re := fun i ↦ by
    rw [fourierOp_eq_smul_id_of_isClassFunction (models i) hφ,
      isPositive_smul_id_iff (models i).dim_pos]
    have hd_pos : (0 : ℝ) < (models i).dim := Nat.cast_pos.mpr (models i).dim_pos
    have hinv_eq : (((models i).dim : ℂ)⁻¹ * characterFourierCoeff (models i) φ) =
        (((models i).dim : ℝ)⁻¹ : ℝ) * characterFourierCoeff (models i) φ := by push_cast; rfl
    rw [hinv_eq, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨fun ⟨him, hre⟩ ↦ ⟨(mul_eq_zero.mp him).resolve_left (inv_ne_zero hd_pos.ne'),
        nonneg_of_mul_nonneg_right hre (inv_pos.mpr hd_pos)⟩,
      fun ⟨him, hre⟩ ↦ ⟨by rw [him, mul_zero], mul_nonneg (inv_nonneg.mpr hd_pos.le) hre⟩⟩
  exact ⟨fun hp i ↦ (hpos_iff i).mp
      ((isBochnerPositiveFamily_iff.mp
        ((isPositiveType_iff_isBochnerPositiveFamily h φ).mp hp)).1 i),
    fun hc ↦ (isPositiveType_iff_isBochnerPositiveFamily h φ).mpr
      (isBochnerPositiveFamily_fourierOp_of_forall_isPositive h fun i ↦ (hpos_iff i).mpr (hc i))⟩

private lemma dim_mul_re_trace_fourierOp_eq_characterFourierCoeff (m : IrrepModel ℂ G)
    {φ : C(G, ℂ)} (hcl : IsClassFunction φ) :
    (m.dim : ℝ) * (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim)) (m.fourierOp φ).toLinearMap).re
      = (m.dim : ℝ) * (characterFourierCoeff m φ).re := by
  rw [fourierOp_eq_smul_id_of_isClassFunction m hcl, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_id, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin,
    smul_eq_mul, mul_comm _ (m.dim : ℂ), ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr m.dim_pos.ne'), one_mul]

/-- Summability of `i ↦ d_i * (characterFourierCoeff (models i) φ).re` for a central continuous
positive-type function `φ`. -/
theorem summable_dim_mul_re_characterFourierCoeff {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {φ : C(G, ℂ)} (hcl : IsClassFunction φ)
    (hφ : Group.IsPositiveType φ) :
    Summable fun i : ι ↦ ((models i).dim : ℝ) * (characterFourierCoeff (models i) φ).re :=
  (isBochnerPositiveFamily_iff.mp
    ((isPositiveType_iff_isBochnerPositiveFamily h φ).mp hφ)).2.congr fun i ↦
      dim_mul_re_trace_fourierOp_eq_characterFourierCoeff (models i) hcl

/-- Total dimension-weighted trace identity
`∑' i, d_i * (characterFourierCoeff (models i) φ).re = (φ 1).re` for central positive-type `φ`. -/
theorem tsum_dim_mul_re_characterFourierCoeff {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {φ : C(G, ℂ)} (hcl : IsClassFunction φ)
    (hφ : Group.IsPositiveType φ) :
    (∑' i : ι, ((models i).dim : ℝ) * (characterFourierCoeff (models i) φ).re) = (φ 1).re := by
  rw [re_apply_one_eq_tsum_re_trace_fourierOp h hφ]
  exact tsum_congr fun i ↦
    (dim_mul_re_trace_fourierOp_eq_characterFourierCoeff (models i) hcl).symm

/-- **Uniform character expansion in `C(G, ℂ)`** for a continuous class function of positive type:
`HasSum (fun i ↦ characterFourierCoeff (models i) φ • character (models i).rep) φ`. -/
theorem hasSum_characterFourierCoeff_smul_character {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {φ : C(G, ℂ)} (hcl : IsClassFunction φ)
    (hφ : Group.IsPositiveType φ) :
    HasSum (fun i : ι ↦ characterFourierCoeff (models i) φ •
      ContRepresentation.character (models i).rep (models i).continuous_rep) φ := by
  simpa only [bochnerTerm_fourierOp_eq_character_of_isClassFunction _ hcl] using
    hasSum_bochnerTerm_fourierOp h hφ

section CircleWitnesses

/-- Positivity witness `(0 : ℝ) < 1` for `AddCircle (1 : ℝ)` Bochner–Weyl examples. -/
local instance instFactZeroLtOneBochner : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- **Positive `[Nontrivial]` witness on `Multiplicative (AddCircle (1 : ℝ))`:** the fundamental
Fourier character `x ↦ fourier 1 x` is a continuous class function of positive type. -/
theorem isPositiveType_fourier_one_addCircle :
    IsClassFunction (ContRepresentation.character (fourierRep (1 : ℝ) 1)
        (continuous_fourierRep (1 : ℝ) 1)) ∧
      Group.IsPositiveType (ContRepresentation.character (fourierRep (1 : ℝ) 1)
        (continuous_fourierRep (1 : ℝ) 1)) := by
  refine ⟨isClassFunction_fourier_one, ?_⟩
  have heq : (ContRepresentation.character (fourierRep (1 : ℝ) 1)
      (continuous_fourierRep (1 : ℝ) 1) : Multiplicative (AddCircle (1 : ℝ)) → ℂ) =
      fun x ↦ ⟪(1 : ℂ), fourierRep (1 : ℝ) 1 x (1 : ℂ)⟫_ℂ := by
    ext x; rw [DFunLike.congr_fun (character_fourierRep (1 : ℝ) 1) x, fourierRep_apply, mul_one,
      RCLike.inner_apply, map_one, mul_one]; rfl
  rw [heq]; exact (isUnitary_fourierRep (1 : ℝ) 1).isPositiveType_inner (1 : ℂ)

/-- **Negative `[Nontrivial]` witness on `Multiplicative (AddCircle (1 : ℝ))`:** the central
continuous function `-fourier 0` is not of positive type. -/
theorem not_isPositiveType_neg_fourier_zero_addCircle :
    ¬ Group.IsPositiveType
      ((-ContRepresentation.character (fourierRep (1 : ℝ) 0)
        (continuous_fourierRep (1 : ℝ) 0) : C(Multiplicative (AddCircle (1 : ℝ)), ℂ)) :
        Multiplicative (AddCircle (1 : ℝ)) → ℂ) := by
  intro hpos
  have h0 := hpos.zero_le_re_one
  have heval := DFunLike.congr_fun (character_fourierRep (1 : ℝ) 0)
    (1 : Multiplicative (AddCircle (1 : ℝ)))
  change 0 ≤ (-ContRepresentation.character (fourierRep (1 : ℝ) 0)
    (continuous_fourierRep (1 : ℝ) 0) 1).re at h0
  rw [heval] at h0
  have hf1 : (AddCircle.fourier (T := (1 : ℝ)) 0 (0 : AddCircle (1 : ℝ)) : ℂ) = 1 := by simp
  change 0 ≤ (-(AddCircle.fourier (T := (1 : ℝ)) 0 (0 : AddCircle (1 : ℝ)) : ℂ)).re at h0
  rw [hf1] at h0; norm_num at h0

/-- **Non-constant negative `[Nontrivial]` witness on `Multiplicative (AddCircle (1 : ℝ))`:**
`fourier 1 - 2 • fourier 0` is a non-constant continuous class function that fails
`Group.IsPositiveType`. -/
theorem not_isPositiveType_fourier_one_sub_two_fourier_zero_addCircle :
    ¬ Group.IsPositiveType
      ((ContRepresentation.character (fourierRep (1 : ℝ) 1) (continuous_fourierRep (1 : ℝ) 1) -
        (2 : ℂ) • ContRepresentation.character (fourierRep (1 : ℝ) 0)
          (continuous_fourierRep (1 : ℝ) 0) :
        C(Multiplicative (AddCircle (1 : ℝ)), ℂ)) :
        Multiplicative (AddCircle (1 : ℝ)) → ℂ) := by
  intro hpos
  have h0 := hpos.zero_le_re_one
  have he1 := DFunLike.congr_fun (character_fourierRep (1 : ℝ) 1)
    (1 : Multiplicative (AddCircle (1 : ℝ)))
  have he0 := DFunLike.congr_fun (character_fourierRep (1 : ℝ) 0)
    (1 : Multiplicative (AddCircle (1 : ℝ)))
  change 0 ≤ (ContRepresentation.character (fourierRep (1 : ℝ) 1)
    (continuous_fourierRep (1 : ℝ) 1) 1 -
    2 * ContRepresentation.character (fourierRep (1 : ℝ) 0)
      (continuous_fourierRep (1 : ℝ) 0) 1).re at h0
  rw [he1, he0] at h0
  have hf1 : (AddCircle.fourier (T := (1 : ℝ)) 1 (0 : AddCircle (1 : ℝ)) : ℂ) = 1 := by simp
  have hf0 : (AddCircle.fourier (T := (1 : ℝ)) 0 (0 : AddCircle (1 : ℝ)) : ℂ) = 1 := by simp
  change 0 ≤ ((AddCircle.fourier (T := (1 : ℝ)) 1 (0 : AddCircle (1 : ℝ)) : ℂ) -
    2 * (AddCircle.fourier (T := (1 : ℝ)) 0 (0 : AddCircle (1 : ℝ)) : ℂ)).re at h0
  rw [hf1, hf0] at h0; norm_num at h0

end CircleWitnesses

end CentralBochnerWeyl

/-! ### Commutativity dual rigidity and the compact abelian Pontryagin bridge -/

section CommutativityRigidity

private lemma mul_comm_clm_of_dim_eq_one {d : ℕ} (hd : d = 1)
    (A B : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    A * B = B * A := by
  let e1 : EuclideanSpace ℂ (Fin d) ≃ₗ[ℂ] ℂ :=
    (EuclideanSpace.basisFun _ ℂ).toBasis.equivFun.trans
      ((LinearEquiv.funCongrLeft ℂ ℂ (finCongr hd).symm).trans
        (LinearEquiv.funUnique (Fin 1) ℂ ℂ))
  have hlin : ∀ (L : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) (z),
      e1 (L z) = e1 z * e1 (L (e1.symm 1)) := fun L z ↦ by
    have hz : z = e1 z • e1.symm 1 := e1.injective (by simp)
    conv_lhs => rw [hz]
    rw [map_smul, map_smul, smul_eq_mul]
  refine ContinuousLinearMap.ext fun v ↦ e1.injective ?_
  change e1 (A.toLinearMap (B.toLinearMap v)) = e1 (B.toLinearMap (A.toLinearMap v))
  rw [hlin A.toLinearMap (B.toLinearMap v), hlin B.toLinearMap v,
    hlin B.toLinearMap (A.toLinearMap v), hlin A.toLinearMap v]
  ring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

/-- **Commutativity Dual Rigidity (`List.TFAE` form)** on compact Hausdorff groups equating group
commutativity, `m.dim = 1` for all irreducible models, `IsClassFunction` on all of `C(G, ℂ)`, and
commutativity of `continuousConv`. -/
theorem comm_tfae_of_compact_t2 [MeasurableSpace G] [BorelSpace G] :
    [∀ g h : G, g * h = h * g,
      ∀ m : IrrepModel ℂ G, m.dim = 1,
      ∀ f : C(G, ℂ), IsClassFunction f,
      ∀ f₁ f₂ : C(G, ℂ), continuousConv f₁ f₂ = continuousConv f₂ f₁].TFAE := by
  tfae_have 1 → 2 := fun hcomm m ↦ by
    have : IsMulCommutative G := ⟨⟨hcomm⟩⟩
    have := m.isIrreducible
    have hfin := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative
      (k := ℂ) m.rep.toRepresentation
    rwa [finrank_euclideanSpace_fin] at hfin
  tfae_have 2 → 4 := fun hdim f₁ f₂ ↦ by
    let g : C(G, ℂ) := continuousConv f₁ f₂ - continuousConv f₂ f₁
    have hg_four : ∀ i : IrrepClass ℂ G,
        (IrrepClass.model i).fourierOp (ContinuousMap.toLp 2 (haarProb G) ℂ g) = 0 := fun i ↦ by
      rw [(IrrepClass.model i).fourierOp_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) g),
        show (g : G → ℂ) =
          (continuousConv f₁ f₂ : G → ℂ) - (continuousConv f₂ f₁ : G → ℂ) from rfl,
        (IrrepClass.model i).fourierOp_sub (integrable_continuousMap G _)
          (integrable_continuousMap G _),
        IrrepModel.fourierOp_continuousConv, IrrepModel.fourierOp_continuousConv]
      exact sub_eq_zero.mpr (mul_comm_clm_of_dim_eq_one (hdim _) _ _)
    exact sub_eq_zero.mp <| ContinuousMap.toLp_injective (E := ℂ) (𝕜 := ℂ) (p := 2) (haarProb G)
      ((eq_zero_of_fourierOp_eq_zero_l2 (isIrrepSkeleton_model ℂ G) hg_four).trans
        (map_zero _).symm)
  tfae_have 3 ↔ 4 := ⟨fun hall f₁ f₂ ↦ (hall f₁).continuousConv_comm,
    fun hcomm k ↦ forall_continuousConv_comm_iff_isClassFunction.mp (hcomm k)⟩
  tfae_have 3 → 1 := fun hall g h ↦ by
    by_contra hne
    have hconj_ne : h * g * h⁻¹ ≠ g := fun heq ↦ hne <| by
      calc g * h = (h * g * h⁻¹) * h := by rw [heq]
        _ = h * g := by group
    obtain ⟨uR, huR0, huR1, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := g)) (isClosed_singleton (x := h * g * h⁻¹))
      (Set.disjoint_singleton.mpr hconj_ne.symm)
    let u : C(G, ℂ) := ⟨fun x ↦ (uR x : ℂ), Complex.continuous_ofReal.comp uR.continuous⟩
    have hu := isClassFunction_iff.mp (hall u) g h
    have h1 : u (h * g * h⁻¹) = 1 := by simp [u, huR1 rfl]
    have h0 : u g = 0 := by simp [u, huR0 rfl]
    rw [h1, h0] at hu; exact one_ne_zero hu
  tfae_finish

/-- A compact Hausdorff topological group is commutative iff every irreducible continuous unitary
representation model over `ℂ` has dimension `1`. -/
theorem mul_comm_iff_forall_irrepModel_dim_eq_one :
    (∀ g h : G, g * h = h * g) ↔ ∀ m : IrrepModel ℂ G, m.dim = 1 := by
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  exact (comm_tfae_of_compact_t2 (G := G)).out 1 2

/-- A compact Hausdorff topological group is commutative iff every continuous complex-valued
function is a class function. -/
theorem mul_comm_iff_forall_isClassFunction :
    (∀ g h : G, g * h = h * g) ↔ ∀ f : C(G, ℂ), IsClassFunction f := by
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  exact (comm_tfae_of_compact_t2 (G := G)).out 1 3

/-- Submodule-top formulation `classFunctionSubmodule ℂ G ℂ = ⊤` of commutativity rigidity on
compact Hausdorff groups. -/
theorem mul_comm_iff_classFunctionSubmodule_eq_top :
    (∀ g h : G, g * h = h * g) ↔ classFunctionSubmodule ℂ G ℂ = ⊤ := by
  rw [mul_comm_iff_forall_isClassFunction, Submodule.eq_top_iff']; simp

/-- A compact Hausdorff topological group is commutative iff its continuous convolution algebra
`(C(G, ℂ), continuousConv)` is commutative. -/
theorem mul_comm_iff_continuousConv_comm [MeasurableSpace G] [BorelSpace G] :
    (∀ g h : G, g * h = h * g) ↔
      ∀ f₁ f₂ : C(G, ℂ), continuousConv f₁ f₂ = continuousConv f₂ f₁ :=
  (comm_tfae_of_compact_t2 (G := G)).out 1 4

end CommutativityRigidity

section PontryaginBridge

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Standard `1`-dimensional irreducible continuous unitary model attached to a Pontryagin dual
character `χ : PontryaginDual G`, acting on `EuclideanSpace ℂ (Fin 1)` via `(χ g : ℂ) • id`. -/
noncomputable def irrepModelOfPontryaginDual (χ : PontryaginDual G) : IrrepModel ℂ G where
  dim := 1
  rep := .ofMonoidHom
    { toFun g := (χ g : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))
      map_one' := ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.one_def]
      map_mul' g h := ContinuousLinearMap.ext fun v ↦ by
        have hmul : ((χ (g * h) : Circle) : ℂ) = (χ g : ℂ) * (χ h : ℂ) := by
          rw [map_mul]; exact Circle.coe_mul (χ g) (χ h)
        change ((χ (g * h) : Circle) : ℂ) • v = (χ g : ℂ) • ((χ h : ℂ) • v)
        rw [hmul, mul_smul] }
  continuous_rep :=
    Continuous.smul (continuous_subtypeVal.comp (map_continuous χ)) continuous_const
  isUnitary := (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦ by
    change ‖(χ g : ℂ) • v‖ = ‖v‖; rw [norm_smul, Circle.norm_coe, one_mul]
  isIrreducible := Representation.isIrreducible_of_finrank_eq_one _ finrank_euclideanSpace_fin

/-- Definitional unfolding of `TauCeti.irrepModelOfPontryaginDual`. -/
theorem irrepModelOfPontryaginDual_def (χ : PontryaginDual G) :
    irrepModelOfPontryaginDual χ =
      { dim := 1
        rep := .ofMonoidHom
          { toFun g := (χ g : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))
            map_one' := ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.one_def]
            map_mul' g h := ContinuousLinearMap.ext fun v ↦ by
              have hmul : ((χ (g * h) : Circle) : ℂ) = (χ g : ℂ) * (χ h : ℂ) := by
                rw [map_mul]; exact Circle.coe_mul (χ g) (χ h)
              change ((χ (g * h) : Circle) : ℂ) • v = (χ g : ℂ) • ((χ h : ℂ) • v)
              rw [hmul, mul_smul] }
        continuous_rep :=
          Continuous.smul (continuous_subtypeVal.comp (map_continuous χ)) continuous_const
        isUnitary := (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦ by
          change ‖(χ g : ℂ) • v‖ = ‖v‖; rw [norm_smul, Circle.norm_coe, one_mul]
        isIrreducible :=
          Representation.isIrreducible_of_finrank_eq_one _ finrank_euclideanSpace_fin } := by
  rw [irrepModelOfPontryaginDual]

/-- The dimension of `irrepModelOfPontryaginDual χ` is `1`. -/
@[simp, grind =] theorem irrepModelOfPontryaginDual_dim (χ : PontryaginDual G) :
    (irrepModelOfPontryaginDual χ).dim = 1 := by rw [irrepModelOfPontryaginDual]

/-- Action of `irrepModelOfPontryaginDual χ` on a vector by scalar multiplication `(χ g : ℂ)`. -/
@[simp, grind =] theorem irrepModelOfPontryaginDual_rep_apply (χ : PontryaginDual G) (g : G)
    (v : EuclideanSpace ℂ (Fin (irrepModelOfPontryaginDual χ).dim)) :
    (irrepModelOfPontryaginDual χ).rep g v = (χ g : ℂ) • v := by
  revert v; rw [irrepModelOfPontryaginDual]; intro v; rfl

/-- The trace character of `irrepModelOfPontryaginDual χ` evaluates to `(χ g : ℂ)`. -/
theorem character_irrepModelOfPontryaginDual_apply (χ : PontryaginDual G) (g : G) :
    ContRepresentation.character (irrepModelOfPontryaginDual χ).rep
      (irrepModelOfPontryaginDual χ).continuous_rep g = (χ g : ℂ) := by
  rw [ContRepresentation.character_apply,
    LinearMap.trace_eq_sum_inner _ (irrepModelOfPontryaginDual χ).basis]
  have hd : (irrepModelOfPontryaginDual χ).dim = 1 := irrepModelOfPontryaginDual_dim χ
  let e : Fin 1 ≃ Fin (irrepModelOfPontryaginDual χ).dim := finCongr hd.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_one]
  change ⟪(irrepModelOfPontryaginDual χ).basis (e 0),
    (irrepModelOfPontryaginDual χ).rep g ((irrepModelOfPontryaginDual χ).basis (e 0))⟫_ℂ = _
  rw [irrepModelOfPontryaginDual_rep_apply, inner_smul_right,
    inner_self_eq_norm_sq_to_K, (irrepModelOfPontryaginDual χ).basis.norm_eq_one]
  norm_num

private lemma dim_eq_one_of_commGroup (m : IrrepModel ℂ G) : m.dim = 1 := by
  have := m.isIrreducible
  have hfin := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative
    (k := ℂ) m.rep.toRepresentation
  rwa [finrank_euclideanSpace_fin] at hfin

private lemma rep_apply_eq_inner_basis_smul (m : IrrepModel ℂ G) (g : G)
    (v : EuclideanSpace ℂ (Fin m.dim)) :
    m.rep g v = ⟪m.basis ⟨0, m.dim_pos⟩, m.rep g (m.basis ⟨0, m.dim_pos⟩)⟫_ℂ • v := by
  have hd := dim_eq_one_of_commGroup m
  let u₀ := m.basis ⟨0, m.dim_pos⟩
  have hspan : ∀ w : EuclideanSpace ℂ (Fin m.dim), w = ⟪u₀, w⟫_ℂ • u₀ := fun w ↦ by
    conv_lhs => rw [← m.basis.sum_repr' w]
    let e : Fin 1 ≃ Fin m.dim := finCongr hd.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_one]
    have he0 : e 0 = ⟨0, m.dim_pos⟩ :=
      (finCongr hd).injective (Subsingleton.elim (finCongr hd (e 0)) _)
    rw [he0]
  have hv := hspan v
  have hu := hspan (m.rep g u₀)
  calc m.rep g v = m.rep g (⟪u₀, v⟫_ℂ • u₀) := congrArg (m.rep g) hv
    _ = ⟪u₀, v⟫_ℂ • m.rep g u₀ := map_smul _ _ _
    _ = ⟪u₀, v⟫_ℂ • (⟪u₀, m.rep g u₀⟫_ℂ • u₀) := congrArg (⟪u₀, v⟫_ℂ • ·) hu
    _ = ⟪u₀, m.rep g u₀⟫_ℂ • (⟪u₀, v⟫_ℂ • u₀) := smul_comm _ _ _
    _ = ⟪u₀, m.rep g u₀⟫_ℂ • v := congrArg (⟪u₀, m.rep g u₀⟫_ℂ • ·) hv.symm

/-- Extraction of the continuous `Circle`-valued Pontryagin character attached to an irreducible
unitary model `m : IrrepModel ℂ G` of a commutative topological group `G`. -/
noncomputable def pontryaginDualOfIrrepModel (m : IrrepModel ℂ G) : PontryaginDual G :=
  let u₀ : EuclideanSpace ℂ (Fin m.dim) := m.basis ⟨0, m.dim_pos⟩
  have hu₀ : ‖u₀‖ = 1 := m.basis.orthonormal.1 _
  have huu : ⟪u₀, u₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu₀]; norm_num
  have hmem : ∀ g : G, ⟪u₀, m.rep g u₀⟫_ℂ ∈ Submonoid.unitSphere ℂ := fun g ↦ by
    change ⟪u₀, m.rep g u₀⟫_ℂ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    have hnorm : ‖m.rep g u₀‖ = 1 := (m.isUnitary.norm_map g u₀).trans hu₀
    have hact : m.rep g u₀ = ⟪u₀, m.rep g u₀⟫_ℂ • u₀ := rep_apply_eq_inner_basis_smul m g u₀
    rwa [hact, norm_smul, hu₀, mul_one] at hnorm
  { toFun g := ⟨⟪u₀, m.rep g u₀⟫_ℂ, hmem g⟩
    map_one' := Circle.ext <| by change ⟪u₀, m.rep 1 u₀⟫_ℂ = 1; rw [map_one]; exact huu
    map_mul' g h := Circle.ext <| by
      change ⟪u₀, m.rep (g * h) u₀⟫_ℂ = ⟪u₀, m.rep g u₀⟫_ℂ * ⟪u₀, m.rep h u₀⟫_ℂ
      have h1 : m.rep h u₀ = ⟪u₀, m.rep h u₀⟫_ℂ • u₀ := rep_apply_eq_inner_basis_smul m h u₀
      have h2 : m.rep g u₀ = ⟪u₀, m.rep g u₀⟫_ℂ • u₀ := rep_apply_eq_inner_basis_smul m g u₀
      calc ⟪u₀, m.rep (g * h) u₀⟫_ℂ
          = ⟪u₀, m.rep g (m.rep h u₀)⟫_ℂ := by
              rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        _ = ⟪u₀, ⟪u₀, m.rep h u₀⟫_ℂ • m.rep g u₀⟫_ℂ := by
              rw [congrArg (m.rep g) h1, map_smul]
        _ = ⟪u₀, (⟪u₀, m.rep h u₀⟫_ℂ * ⟪u₀, m.rep g u₀⟫_ℂ) • u₀⟫_ℂ := by
              rw [congrArg (⟪u₀, m.rep h u₀⟫_ℂ • ·) h2, smul_smul]
        _ = ⟪u₀, m.rep g u₀⟫_ℂ * ⟪u₀, m.rep h u₀⟫_ℂ := by
              rw [inner_smul_right, huu, mul_one, mul_comm]
    continuous_toFun := Continuous.subtype_mk
      (continuous_const.inner (m.continuous_rep.clm_apply continuous_const)) hmem }

/-- The complex value of `pontryaginDualOfIrrepModel m` at `g` equals the trace character of `m`. -/
@[simp, grind =] theorem coe_pontryaginDualOfIrrepModel_apply (m : IrrepModel ℂ G) (g : G) :
    (pontryaginDualOfIrrepModel m g : ℂ) =
      ContRepresentation.character m.rep m.continuous_rep g := by
  have hd := dim_eq_one_of_commGroup m
  let e : Fin 1 ≃ Fin m.dim := finCongr hd.symm
  have he0 : e 0 = ⟨0, m.dim_pos⟩ :=
    (finCongr hd).injective (Subsingleton.elim (finCongr hd (e 0)) _)
  rw [ContRepresentation.character_apply, LinearMap.trace_eq_sum_inner _ m.basis,
    ← Equiv.sum_comp e, Fin.sum_univ_one, he0, pontryaginDualOfIrrepModel]
  rfl

private lemma exists_isometry_congr_pontryaginDual (m : IrrepModel ℂ G) :
    ∃ e : EuclideanSpace ℂ (Fin m.dim) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (irrepModelOfPontryaginDual (pontryaginDualOfIrrepModel m)).dim),
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv m.rep =
        (irrepModelOfPontryaginDual (pontryaginDualOfIrrepModel m)).rep := by
  let χ := pontryaginDualOfIrrepModel m
  have hd := dim_eq_one_of_commGroup m
  have hd' : (irrepModelOfPontryaginDual χ).dim = 1 := irrepModelOfPontryaginDual_dim χ
  let e := m.basis.equiv (irrepModelOfPontryaginDual χ).basis (finCongr (hd.trans hd'.symm))
  refine ⟨e, DFunLike.ext _ _ fun g ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  rw [ContinuousLinearEquiv.congr_apply]
  change e (m.rep g (e.symm v)) = (irrepModelOfPontryaginDual χ).rep g v
  rw [rep_apply_eq_inner_basis_smul m g (e.symm v), map_smul, e.apply_symm_apply,
    irrepModelOfPontryaginDual_rep_apply]
  have hc := coe_pontryaginDualOfIrrepModel_apply m g
  rw [ContRepresentation.character_apply, LinearMap.trace_eq_sum_inner _ m.basis] at hc
  let ef : Fin 1 ≃ Fin m.dim := finCongr hd.symm
  have he0 : ef 0 = ⟨0, m.dim_pos⟩ :=
    (finCongr hd).injective (Subsingleton.elim (finCongr hd (ef 0)) _)
  rw [← Equiv.sum_comp ef, Fin.sum_univ_one, he0] at hc
  exact congrArg (· • v) hc.symm

/-- **The Pontryagin dual indexes a canonical skeleton of the unitary dual of any commutative
topological group.** -/
theorem isIrrepSkeleton_irrepModelOfPontryaginDual :
    IsIrrepSkeleton (irrepModelOfPontryaginDual (G := G)) where
  pairwise_isEmpty_equiv χ₁ χ₂ hne := ⟨fun φ ↦ hne <| by
    ext g
    have hch := congrFun (Representation.char_iso
      (ContRepresentation.nonempty_equiv_iff.mp ⟨φ⟩).some) g
    rw [← congrFun (ContRepresentation.coe_character _
        (irrepModelOfPontryaginDual χ₁).continuous_rep) g,
      ← congrFun (ContRepresentation.coe_character _
        (irrepModelOfPontryaginDual χ₂).continuous_rep) g,
      character_irrepModelOfPontryaginDual_apply,
      character_irrepModelOfPontryaginDual_apply] at hch
    exact hch⟩
  exists_congr_eq n π hπ hu hirr :=
    let m : IrrepModel ℂ G := ⟨n, π, hπ, hu, hirr⟩
    let ⟨e, he⟩ := exists_isometry_congr_pontryaginDual m
    ⟨pontryaginDualOfIrrepModel m, e, he⟩

variable (G) in
/-- **Canonical Pontryagin–Peter–Weyl equivalence `PontryaginDual G ≃ IrrepClass ℂ G`** for any
commutative topological group `G` (including all compact abelian topological groups). -/
noncomputable def pontryaginDualEquivIrrepClass :
    PontryaginDual G ≃ IrrepClass ℂ G where
  toFun χ := ((isIrrepSkeleton_model ℂ G).exists_congr_eq
    (irrepModelOfPontryaginDual χ).dim
    (irrepModelOfPontryaginDual χ).rep (irrepModelOfPontryaginDual χ).continuous_rep
    (irrepModelOfPontryaginDual χ).isUnitary (irrepModelOfPontryaginDual χ).isIrreducible).choose
  invFun c := pontryaginDualOfIrrepModel (IrrepClass.model c)
  left_inv χ := by
    set hchoose := (isIrrepSkeleton_model ℂ G).exists_congr_eq
      (irrepModelOfPontryaginDual χ).dim
      (irrepModelOfPontryaginDual χ).rep (irrepModelOfPontryaginDual χ).continuous_rep
      (irrepModelOfPontryaginDual χ).isUnitary (irrepModelOfPontryaginDual χ).isIrreducible
    obtain ⟨e, he⟩ := hchoose.choose_spec
    have heq : Nonempty ((irrepModelOfPontryaginDual χ).rep.Equiv
        (IrrepClass.model hchoose.choose).rep) := by
      rw [← he]; exact ⟨(irrepModelOfPontryaginDual χ).rep.congrEquiv e.toContinuousLinearEquiv⟩
    ext g
    rw [coe_pontryaginDualOfIrrepModel_apply, congrFun (ContRepresentation.coe_character _ _) g,
      ← congrFun (Representation.char_iso (ContRepresentation.nonempty_equiv_iff.mp heq).some) g,
      ← congrFun (ContRepresentation.coe_character _
        (irrepModelOfPontryaginDual χ).continuous_rep) g,
      character_irrepModelOfPontryaginDual_apply]
  right_inv c := by
    set χ := pontryaginDualOfIrrepModel (IrrepClass.model c)
    set hchoose := (isIrrepSkeleton_model ℂ G).exists_congr_eq
      (irrepModelOfPontryaginDual χ).dim
      (irrepModelOfPontryaginDual χ).rep (irrepModelOfPontryaginDual χ).continuous_rep
      (irrepModelOfPontryaginDual χ).isUnitary (irrepModelOfPontryaginDual χ).isIrreducible
    obtain ⟨e', he'⟩ := hchoose.choose_spec
    obtain ⟨e₀, he₀⟩ := exists_isometry_congr_pontryaginDual (IrrepClass.model c)
    by_contra hne
    have eq1 : Nonempty ((IrrepClass.model c).rep.Equiv (irrepModelOfPontryaginDual χ).rep) := by
      rw [← he₀]; exact ⟨(IrrepClass.model c).rep.congrEquiv e₀.toContinuousLinearEquiv⟩
    have eq2 : Nonempty
        ((irrepModelOfPontryaginDual χ).rep.Equiv (IrrepClass.model hchoose.choose).rep) := by
      rw [← he']; exact ⟨(irrepModelOfPontryaginDual χ).rep.congrEquiv e'.toContinuousLinearEquiv⟩
    exact ((isIrrepSkeleton_model ℂ G).pairwise_isEmpty_equiv (Ne.symm hne)).false
      (eq1.some.trans eq2.some)

/-- Forward evaluation of `TauCeti.pontryaginDualEquivIrrepClass`. -/
theorem pontryaginDualEquivIrrepClass_apply (χ : PontryaginDual G) :
    pontryaginDualEquivIrrepClass G χ =
      ((isIrrepSkeleton_model ℂ G).exists_congr_eq (irrepModelOfPontryaginDual χ).dim
        (irrepModelOfPontryaginDual χ).rep (irrepModelOfPontryaginDual χ).continuous_rep
        (irrepModelOfPontryaginDual χ).isUnitary
        (irrepModelOfPontryaginDual χ).isIrreducible).choose := by
  rw [pontryaginDualEquivIrrepClass]; rfl

/-- Inverse evaluation of `TauCeti.pontryaginDualEquivIrrepClass`. -/
@[simp, grind =] theorem pontryaginDualEquivIrrepClass_symm_apply (c : IrrepClass ℂ G) :
    (pontryaginDualEquivIrrepClass G).symm c =
      pontryaginDualOfIrrepModel (IrrepClass.model c) := by
  rw [pontryaginDualEquivIrrepClass]; rfl

/-- Under `pontryaginDualEquivIrrepClass G`, the chosen representative model of `χ` has trace
character equal to `χ`. -/
theorem character_model_pontryaginDualEquivIrrepClass_apply (χ : PontryaginDual G) (g : G) :
    ContRepresentation.character (IrrepClass.model (pontryaginDualEquivIrrepClass G χ)).rep
      (IrrepClass.model (pontryaginDualEquivIrrepClass G χ)).continuous_rep g = (χ g : ℂ) := by
  have hsymm : (pontryaginDualEquivIrrepClass G).symm (pontryaginDualEquivIrrepClass G χ) = χ :=
    (pontryaginDualEquivIrrepClass G).symm_apply_apply χ
  rw [pontryaginDualEquivIrrepClass_symm_apply] at hsymm
  have hg := congrArg (fun ψ : PontryaginDual G ↦ (ψ g : ℂ)) hsymm
  rwa [coe_pontryaginDualOfIrrepModel_apply] at hg

/-- The chosen irreducible model corresponding to `χ : PontryaginDual G` has dimension `1`. -/
@[simp] theorem dim_model_pontryaginDualEquivIrrepClass (χ : PontryaginDual G) :
    (IrrepClass.model (pontryaginDualEquivIrrepClass G χ)).dim = 1 :=
  dim_eq_one_of_commGroup _

end PontryaginBridge

end TauCeti

end
