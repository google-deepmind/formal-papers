module

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.Multiplier
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Köthe Associate Spaces and the Lorentz–Luxemburg Theorem

Over a measure space $(\Omega, \Sigma, \mu)$, this module develops the duality theory of Köthe and
Banach function spaces via pointwise multipliers into $L^1(\mu)$:
1. **Associate space `AssociateSpace μ X`**: defined as `MultiplierSpace μ X (Lp ℝ 1 μ)`, inheriting
   Banach lattice, Köthe function space, and isometric Fatou structures whenever `X` is a Banach
   function space over `(Ω, μ)`.
2. **Köthe–Hölder inequality and norm duality on `X'(μ)`**: integrability of `h.val * toAEEqFun f`,
   integral representation `‖h.mulOp f‖ = ∫ ω, |h.val ω * toAEEqFun f ω| ∂μ`, the Köthe–Hölder
   estimates, and unit-ball supremum characterizations of `‖h‖`.
3. **Second associate embedding and the Lorentz–Luxemburg theorem**: canonical contractive linear
   embedding `toDoubleAssociate μ X : X →ₗ[ℝ] AssociateSpace μ (AssociateSpace μ X)`, and over
   finite measure spaces when `X` is a Banach function space with the isometric Fatou property,
   norm equality `‖toDoubleAssociate μ X f‖ = ‖f‖` (via geometric Hahn–Banach separation on
   `Lp ℝ 2 μ`) and the surjective linear isometry
   `lorentzLuxemburgEquiv μ X : X ≃ₗᵢ[ℝ] AssociateSpace μ (AssociateSpace μ X)`.
4. **Lebesgue associate identifications and concrete witnesses**: isometric identifications
   `AssociateSpace μ (Lp ℝ ∞ μ) ≃ₗᵢ[ℝ] Lp ℝ 1 μ` over arbitrary measure spaces and
   `AssociateSpace μ (Lp ℝ p μ) ≃ₗᵢ[ℝ] Lp ℝ q μ` for `1 ≤ p < ∞` with `1 = p⁻¹ + q⁻¹` over finite
   measure spaces, together with positive and sharpness witnesses on `[0, 1]` and `ℝ`.

## Main declarations

- `AssociateSpace`
- `AssociateSpace`: `integrable_mul`, `integrable_abs_mul`, `norm_mulOp_apply_eq_integral_abs`,
  `integral_abs_mul_le`, `abs_integral_mul_le`, `integral_mul_le`,
  `norm_le_of_forall_abs_integral_mul_le`, `norm_le_of_forall_integral_abs_mul_le`,
  `norm_eq_iSup_abs_integral_mul`, `norm_eq_iSup_integral_abs_mul`,
  `isBanachFunctionSpace_iff_forall_integrable`.
- `AssociateSpace`: `toDoubleAssociate`, `val_toDoubleAssociate`, `mulOp_toDoubleAssociate_apply`,
  `toDoubleAssociate_injective`, `norm_toDoubleAssociate_le`, `toDoubleAssociateCLM`,
  `norm_eq_iSup_abs_integral_mul_associate`, `norm_eq_iSup_integral_abs_mul_associate`,
  `norm_toDoubleAssociate`, `toDoubleAssociate_surjective`, `lorentzLuxemburgEquiv`,
  `val_lorentzLuxemburgEquiv`, `toAEEqFun_lorentzLuxemburgEquiv_symm`.
- `AssociateSpace`: `lpTopEquivLpOne`, `lpEquivLp`, `nontrivial_and_lorentzLuxemburg_lp_two_Icc`,
  `not_isBanachFunctionSpace_associateSpace_lp_top_real`.

## References

* Zoltán Léka, *Rearrangements and Leibniz-type rules of mean oscillations*, arXiv:1708.09263
  (2017) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Köthe Associate Space, Köthe–Hölder Inequality, and Norm Characterization -/

/-- The *Köthe associate space* (or *Köthe dual*) `X'(μ)` of a Köthe function space `X` over
`(Ω, μ)`, defined as the pointwise multiplier space `MultiplierSpace μ X (Lp ℝ 1 μ)` into `L¹(μ)`.
-/
abbrev AssociateSpace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [KoetheFunctionSpace μ X] : Type _ :=
  MultiplierSpace μ X (Lp ℝ 1 μ)

namespace AssociateSpace

section KoetheDomain
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X]

/-- Sign-alignment helper in a Köthe function space `Y`: given `y : Y` and a measurable set `P`,
`indicator hP y - indicator hP.compl y` equals `y` on `P`, `-y` on `Pᶜ`, and has norm `‖y‖`. -/
private def signedBySet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [KoetheFunctionSpace μ Y]
    {P : Set Ω} (hP : MeasurableSet P) (y : Y) : Y :=
  KoetheFunctionSpace.indicator (μ := μ) hP y - KoetheFunctionSpace.indicator (μ := μ) hP.compl y

private lemma coeFn_toAEEqFun_signedBySet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    [KoetheFunctionSpace μ Y] {P : Set Ω} (hP : MeasurableSet P) (y : Y) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ) (signedBySet (μ := μ) hP y) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ P.indicator (KoetheFunctionSpace.toAEEqFun (μ := μ) y) ω -
        Pᶜ.indicator (KoetheFunctionSpace.toAEEqFun (μ := μ) y) ω := by
  dsimp only [signedBySet]; rw [map_sub]
  filter_upwards [
    AEEqFun.coeFn_sub
      (KoetheFunctionSpace.toAEEqFun (μ := μ) (KoetheFunctionSpace.indicator (μ := μ) hP y))
      (KoetheFunctionSpace.toAEEqFun (μ := μ) (KoetheFunctionSpace.indicator (μ := μ) hP.compl y)),
    KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ) hP y,
    KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ) hP.compl y] with ω hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2]

private lemma abs_toAEEqFun_signedBySet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    [KoetheFunctionSpace μ Y] {P : Set Ω} (hP : MeasurableSet P) (y : Y) :
    |KoetheFunctionSpace.toAEEqFun (μ := μ) (signedBySet (μ := μ) hP y)| =
      |KoetheFunctionSpace.toAEEqFun (μ := μ) y| := by
  apply AEEqFun.ext
  filter_upwards [
    AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) (signedBySet (μ := μ) hP y)),
    AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) y),
    coeFn_toAEEqFun_signedBySet (μ := μ) hP y] with ω ha1 ha2 hs
  rw [ha1, ha2, hs]
  by_cases hω : ω ∈ P <;> simp [hω]

private lemma norm_signedBySet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    [KoetheFunctionSpace μ Y] {P : Set Ω} (hP : MeasurableSet P) (y : Y) :
    ‖signedBySet (μ := μ) hP y‖ = ‖y‖ :=
  KoetheFunctionSpace.norm_eq_norm_of_abs_toAEEqFun_eq (abs_toAEEqFun_signedBySet hP y)

/-- For every `h : AssociateSpace μ X` and `f : X`, the pointwise product
`ω ↦ h.val ω * toAEEqFun f ω` is `μ`-integrable. -/
theorem integrable_mul (h : AssociateSpace μ X) (f : X) :
    Integrable (fun ω ↦ h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) μ :=
  (L1.integrable_coeFn (h.mulOp f)).congr (MultiplierSpace.coeFn_toAEEqFun_mulOp_apply h f)

/-- For every `h : AssociateSpace μ X` and `f : X`, `ω ↦ |h.val ω * toAEEqFun f ω|` is
`μ`-integrable. -/
theorem integrable_abs_mul (h : AssociateSpace μ X) (f : X) :
    Integrable (fun ω ↦ |h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω|) μ :=
  (integrable_mul h f).abs

/-- For `h : AssociateSpace μ X` and `f : X`, the `L¹(μ)` norm of `h.mulOp f` equals
`∫ ω, |h.val ω * toAEEqFun f ω| ∂μ`. -/
theorem norm_mulOp_apply_eq_integral_abs (h : AssociateSpace μ X) (f : X) :
    ‖h.mulOp f‖ = ∫ ω, |h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| ∂μ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [MultiplierSpace.coeFn_toAEEqFun_mulOp_apply h f] with ω hω
  rw [KoetheFunctionSpace.toAEEqFun_lp] at hω
  rw [Real.norm_eq_abs, hω]

/-- **Köthe–Hölder inequality** (absolute integrand form): for `h : AssociateSpace μ X` and `f : X`,
`∫ ω, |h.val ω * toAEEqFun f ω| ∂μ ≤ ‖h‖ * ‖f‖`. -/
theorem integral_abs_mul_le (h : AssociateSpace μ X) (f : X) :
    ∫ ω, |h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| ∂μ ≤ ‖h‖ * ‖f‖ :=
  (norm_mulOp_apply_eq_integral_abs h f).symm.trans_le (MultiplierSpace.norm_mulOp_apply_le h f)

/-- **Köthe–Hölder inequality** (signed integral absolute-value form): for `h : AssociateSpace μ X`
and `f : X`, `|∫ ω, h.val ω * toAEEqFun f ω ∂μ| ≤ ‖h‖ * ‖f‖`. -/
theorem abs_integral_mul_le (h : AssociateSpace μ X) (f : X) :
    |∫ ω, h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω ∂μ| ≤ ‖h‖ * ‖f‖ := by
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
  simpa only [Real.norm_eq_abs] using integral_abs_mul_le h f

/-- **Köthe–Hölder inequality** (one-sided form): for `h : AssociateSpace μ X` and `f : X`,
`∫ ω, h.val ω * toAEEqFun f ω ∂μ ≤ ‖h‖ * ‖f‖`. -/
theorem integral_mul_le (h : AssociateSpace μ X) (f : X) :
    ∫ ω, h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω ∂μ ≤ ‖h‖ * ‖f‖ :=
  (le_abs_self _).trans (abs_integral_mul_le h f)

/-- **Unit-ball dual bound for `AssociateSpace μ X`**: if `0 ≤ C` and
`|∫ ω, h.val ω * toAEEqFun f ω ∂μ| ≤ C` for every `f : X` with `‖f‖ ≤ 1`, then `‖h‖ ≤ C`. -/
theorem norm_le_of_forall_abs_integral_mul_le {h : AssociateSpace μ X} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f : X, ‖f‖ ≤ 1 →
      |∫ ω, h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω ∂μ| ≤ C) :
    ‖h‖ ≤ C := by
  have hunit : ∀ g : X, ‖g‖ ≤ 1 → ‖h.mulOp g‖ ≤ C := fun g hg ↦ by
    let P : Set Ω := {ω : Ω | 0 ≤ h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) g ω}
    have hP : MeasurableSet P := measurableSet_le measurable_const
      (h.val.measurable.mul (KoetheFunctionSpace.toAEEqFun (μ := μ) g).measurable)
    let g' : X := signedBySet (μ := μ) hP g
    have hg'_norm : ‖g'‖ ≤ 1 := (norm_signedBySet hP g).trans_le hg
    have hae : (fun ω ↦ |h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) g ω|) =ᵐ[μ]
        fun ω ↦ h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) g' ω := by
      filter_upwards [coeFn_toAEEqFun_signedBySet (μ := μ) hP g] with ω hω
      dsimp only [g']; rw [hω]
      by_cases hm : ω ∈ P
      · have hnn : 0 ≤ h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) g ω := hm
        simp [hm, abs_of_nonneg hnn]
      · have hneg : h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) g ω < 0 := not_le.mp hm
        simp [hm, abs_of_neg hneg]
    rw [norm_mulOp_apply_eq_integral_abs, integral_congr_ae hae]
    exact (le_abs_self _).trans (hb g' hg'_norm)
  refine MultiplierSpace.norm_le_of_forall_norm_mulOp_le hC fun f ↦ ?_
  by_cases hf0 : ‖f‖ = 0
  · simp [norm_eq_zero.mp hf0]
  · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    have hscaled : ‖h.mulOp (‖f‖⁻¹ • f)‖ ≤ C := hunit (‖f‖⁻¹ • f) <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf_pos),
        inv_mul_cancel₀ hf_pos.ne']
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf_pos),
      inv_mul_le_iff₀ hf_pos] at hscaled
    exact hscaled.trans_eq (mul_comm _ _)

/-- Absolute-integrand variant of `norm_le_of_forall_abs_integral_mul_le`. -/
theorem norm_le_of_forall_integral_abs_mul_le {h : AssociateSpace μ X} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f : X, ‖f‖ ≤ 1 →
      ∫ ω, |h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| ∂μ ≤ C) :
    ‖h‖ ≤ C :=
  norm_le_of_forall_abs_integral_mul_le hC fun f hf ↦ (by
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
    simpa only [Real.norm_eq_abs] using hb f hf)

private lemma bddAbove_abs_integral_unitBall (h : AssociateSpace μ X) :
    BddAbove (Set.range fun f : {f : X // ‖f‖ ≤ 1} ↦
      |∫ ω, h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f.val ω ∂μ|) :=
  ⟨‖h‖, Set.forall_mem_range.mpr fun f ↦ (abs_integral_mul_le h f.val).trans
    ((mul_le_mul_of_nonneg_left f.property (norm_nonneg h)).trans_eq (mul_one _))⟩

private lemma bddAbove_integral_abs_unitBall (h : AssociateSpace μ X) :
    BddAbove (Set.range fun f : {f : X // ‖f‖ ≤ 1} ↦
      ∫ ω, |h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f.val ω| ∂μ) :=
  ⟨‖h‖, Set.forall_mem_range.mpr fun f ↦ (integral_abs_mul_le h f.val).trans
    ((mul_le_mul_of_nonneg_left f.property (norm_nonneg h)).trans_eq (mul_one _))⟩

/-- **Norm characterization of `AssociateSpace μ X`** (signed integral form):
`‖h‖ = ⨆ f : {f : X // ‖f‖ ≤ 1}, |∫ ω, h.val ω * toAEEqFun f.val ω ∂μ|`. -/
theorem norm_eq_iSup_abs_integral_mul (h : AssociateSpace μ X) :
    ‖h‖ = ⨆ f : {f : X // ‖f‖ ≤ 1},
      |∫ ω, h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f.val ω ∂μ| := by
  let f₀ : {f : X // ‖f‖ ≤ 1} := ⟨0, by simp⟩
  have : Nonempty {f : X // ‖f‖ ≤ 1} := ⟨f₀⟩
  have hbdd := bddAbove_abs_integral_unitBall h
  refine le_antisymm ?_ (ciSup_le fun f ↦ (abs_integral_mul_le h f.val).trans
    ((mul_le_mul_of_nonneg_left f.property (norm_nonneg h)).trans_eq (mul_one _)))
  have hnn : 0 ≤ ⨆ f : {f : X // ‖f‖ ≤ 1},
      |∫ ω, h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f.val ω ∂μ| :=
    (abs_nonneg _).trans (le_ciSup hbdd f₀)
  exact norm_le_of_forall_abs_integral_mul_le hnn fun f hf ↦ le_ciSup hbdd ⟨f, hf⟩

/-- **Norm characterization of `AssociateSpace μ X`** (absolute integrand form):
`‖h‖ = ⨆ f : {f : X // ‖f‖ ≤ 1}, ∫ ω, |h.val ω * toAEEqFun f.val ω| ∂μ`. -/
theorem norm_eq_iSup_integral_abs_mul (h : AssociateSpace μ X) :
    ‖h‖ = ⨆ f : {f : X // ‖f‖ ≤ 1},
      ∫ ω, |h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f.val ω| ∂μ := by
  let f₀ : {f : X // ‖f‖ ≤ 1} := ⟨0, by simp⟩
  have : Nonempty {f : X // ‖f‖ ≤ 1} := ⟨f₀⟩
  have hbdd := bddAbove_integral_abs_unitBall h
  refine le_antisymm ?_ (ciSup_le fun f ↦ (integral_abs_mul_le h f.val).trans
    ((mul_le_mul_of_nonneg_left f.property (norm_nonneg h)).trans_eq (mul_one _)))
  rw [norm_eq_iSup_abs_integral_mul]
  refine ciSup_le fun f ↦ (le_trans ?_ (le_ciSup hbdd f))
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (fun ω ↦ h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f.val ω)

end KoetheDomain

/-! ### 2. Banach Function Space Criterion and Canonical Second Associate Embedding -/

section BanachDomain
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]

/-- When `X` is a Banach function space over `(Ω, μ)`, `AssociateSpace μ X` is itself a Banach
function space (`1 ∈ X'(μ)`) if and only if every `f : X` is `μ`-integrable. -/
theorem isBanachFunctionSpace_iff_forall_integrable :
    IsBanachFunctionSpace μ (AssociateSpace μ X) ↔
      ∀ f : X, Integrable (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ := by
  rw [MultiplierSpace.isBanachFunctionSpace_iff_range_subset]
  constructor
  · intro hsub f
    obtain ⟨g, hg⟩ := hsub (Set.mem_range_self f)
    rw [KoetheFunctionSpace.toAEEqFun_lp] at hg
    exact hg ▸ L1.integrable_coeFn g
  · rintro hint _ ⟨f, rfl⟩
    exact ⟨⟨KoetheFunctionSpace.toAEEqFun (μ := μ) f,
      Lp.mem_Lp_iff_memLp.mpr (memLp_one_iff_integrable.mpr (hint f))⟩, rfl⟩

variable (μ X) in
/-- Canonical linear embedding `X →ₗ[ℝ] AssociateSpace μ (AssociateSpace μ X)` of a Banach function
space `X` into its second Köthe associate space `X''(μ)`, sending `f` to pointwise multiplication by
`toAEEqFun f`. -/
def toDoubleAssociate : X →ₗ[ℝ] AssociateSpace μ (AssociateSpace μ X) where
  toFun f :=
    { val := KoetheFunctionSpace.toAEEqFun (μ := μ) f
      exists_toAEEqFun_eq_mul := fun h ↦
        ⟨h.mulOp f, (MultiplierSpace.toAEEqFun_mulOp_apply h f).trans (mul_comm _ _)⟩ }
  map_add' f₁ f₂ := MultiplierSpace.ext (map_add _ f₁ f₂)
  map_smul' c f := MultiplierSpace.ext (map_smul _ c f)

/-- Defining `L⁰(μ)` class identity for `AssociateSpace.toDoubleAssociate`. -/
theorem toDoubleAssociate_def (f : X) :
    (toDoubleAssociate μ X f).val = KoetheFunctionSpace.toAEEqFun (μ := μ) f := by rfl

/-- The `L⁰(μ)` class of `toDoubleAssociate μ X f` is `KoetheFunctionSpace.toAEEqFun f`. -/
@[simp, grind =] theorem val_toDoubleAssociate (f : X) :
    (toDoubleAssociate μ X f).val = KoetheFunctionSpace.toAEEqFun (μ := μ) f := by rfl

/-- Evaluating `(toDoubleAssociate μ X f).mulOp` on `h : AssociateSpace μ X` equals `h.mulOp f`. -/
@[simp, grind =] theorem mulOp_toDoubleAssociate_apply (f : X) (h : AssociateSpace μ X) :
    (toDoubleAssociate μ X f).mulOp h = h.mulOp f :=
  KoetheFunctionSpace.ext (μ := μ) <| by
    rw [MultiplierSpace.toAEEqFun_mulOp_apply, MultiplierSpace.toAEEqFun_mulOp_apply,
      val_toDoubleAssociate, MultiplierSpace.toAEEqFun_eq_val, mul_comm]

/-- `toDoubleAssociate μ X` is injective. -/
theorem toDoubleAssociate_injective : Function.Injective (toDoubleAssociate μ X) :=
  fun _ _ h ↦ KoetheFunctionSpace.ext (congrArg MultiplierSpace.val h)

/-- `toDoubleAssociate μ X` reflects and preserves the lattice order. -/
@[simp, grind =] theorem toDoubleAssociate_le_iff {f₁ f₂ : X} :
    toDoubleAssociate μ X f₁ ≤ toDoubleAssociate μ X f₂ ↔ f₁ ≤ f₂ := by
  rw [← MultiplierSpace.val_le_val, val_toDoubleAssociate, val_toDoubleAssociate,
    KoetheFunctionSpace.toAEEqFun_le_toAEEqFun]

/-- The canonical embedding into the second associate space is norm-contractive:
`‖toDoubleAssociate μ X f‖ ≤ ‖f‖`. -/
theorem norm_toDoubleAssociate_le (f : X) : ‖toDoubleAssociate μ X f‖ ≤ ‖f‖ :=
  MultiplierSpace.norm_le_of_forall_norm_mulOp_le (norm_nonneg f) fun h ↦ by
    rw [mulOp_toDoubleAssociate_apply, mul_comm]
    exact MultiplierSpace.norm_mulOp_apply_le h f

variable (μ X) in
/-- Continuous linear map bundling `toDoubleAssociate μ X`. -/
def toDoubleAssociateCLM : X →L[ℝ] AssociateSpace μ (AssociateSpace μ X) :=
  (toDoubleAssociate μ X).mkContinuous 1 fun f ↦ by
    simpa only [one_mul] using norm_toDoubleAssociate_le f

/-- Applying `toDoubleAssociateCLM μ X` equals `toDoubleAssociate μ X`. -/
@[simp, grind =] theorem toDoubleAssociateCLM_apply (f : X) :
    toDoubleAssociateCLM μ X f = toDoubleAssociate μ X f := by rfl

end BanachDomain

/-! ### 3. The Lorentz–Luxemburg Theorem ($X(\mu) \cong X''(\mu)$) -/

section LorentzLuxemburg
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X]

/-- Pointwise convergence of countable tail infima for a nonnegative convergent real sequence. -/
private lemma tendsto_ciInf_shift_of_tendsto {a : ℕ → ℝ} {L : ℝ} (ha : ∀ k, 0 ≤ a k)
    (hlim : Tendsto a atTop (nhds L)) :
    Tendsto (fun n ↦ ⨅ m : ℕ, a (n + m)) atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbdd : BddBelow (Set.range fun m : ℕ ↦ a (n + m)) :=
    ⟨0, Set.forall_mem_range.mpr fun m ↦ ha (n + m)⟩
  have hlow : L - ε / 2 ≤ ⨅ m : ℕ, a (n + m) := le_ciInf fun m ↦ by
    have hnm := hN (n + m) (by omega)
    rw [Real.dist_eq, abs_lt] at hnm; linarith
  have hhigh : (⨅ m : ℕ, a (n + m)) < L + ε / 2 := by
    have hn0 := hN n hn
    rw [Real.dist_eq, abs_lt] at hn0
    exact (ciInf_le hbdd 0).trans_lt (by rw [Nat.add_zero]; linarith [hn0.2])
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

variable (μ X) in
/-- Trace in `Lp ℝ 2 μ` of the closed unit ball of `X`:
`{v : Lp ℝ 2 μ | ∃ g : X, ‖g‖ ≤ 1 ∧ toAEEqFun g = v}`. -/
private def unitBallInL2 : Set (Lp ℝ 2 μ) :=
  {v : Lp ℝ 2 μ | ∃ g : X, ‖g‖ ≤ 1 ∧ KoetheFunctionSpace.toAEEqFun (μ := μ) g = (v : Ω →ₘ[μ] ℝ)}

private lemma zero_mem_unitBallInL2 : (0 : Lp ℝ 2 μ) ∈ unitBallInL2 μ X :=
  ⟨0, by simp, map_zero _⟩

private lemma neg_mem_unitBallInL2 {v : Lp ℝ 2 μ} (hv : v ∈ unitBallInL2 μ X) :
    -v ∈ unitBallInL2 μ X := by
  obtain ⟨g, hg, heq⟩ := hv
  exact ⟨-g, (norm_neg g).trans_le hg, by rw [map_neg, heq]; rfl⟩

private lemma convex_unitBallInL2 : Convex ℝ (unitBallInL2 μ X) := by
  rintro v₁ ⟨g₁, hg₁, heq₁⟩ v₂ ⟨g₂, hg₂, heq₂⟩ a b ha hb hab
  refine ⟨a • g₁ + b • g₂, ?_, ?_⟩
  · calc ‖a • g₁ + b • g₂‖
        ≤ ‖a • g₁‖ + ‖b • g₂‖ := norm_add_le _ _
      _ = a * ‖g₁‖ + b * ‖g₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hg₁ ha) (mul_le_mul_of_nonneg_left hg₂ hb)
      _ = 1 := by linarith
  · rw [map_add, map_smul, map_smul, heq₁, heq₂]; rfl

private lemma isClosed_unitBallInL2 [HasIsometricFatouProperty μ X] :
    IsClosed (unitBallInL2 μ X) := by
  refine IsSeqClosed.isClosed fun {v v₀} hv_mem hv_tendsto ↦ ?_
  obtain ⟨φ, -, hφ_ae⟩ :=
    KoetheFunctionSpace.exists_subseq_ae_tendsto_of_tendsto (μ := μ) hv_tendsto
  choose g hg_norm hg_eq using fun k : ℕ ↦ hv_mem (φ k)
  let w : ℕ → X := fun n ↦
    KoetheFunctionSpace.seqInfOfNonneg (μ := μ) (fun m ↦ |g (n + m)|) (fun _ ↦ abs_nonneg _)
  have hw_nn : ∀ n, 0 ≤ w n := fun n ↦
    (KoetheFunctionSpace.isGLB_range_seqInfOfNonneg (μ := μ)
      (fun m ↦ |g (n + m)|) (fun _ ↦ abs_nonneg _)).2
      (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)
  have hw_le_abs : ∀ n, w n ≤ |g n| := fun n ↦ by
    simpa only [Nat.add_zero] using
      (KoetheFunctionSpace.isGLB_range_seqInfOfNonneg (μ := μ)
        (fun m ↦ |g (n + m)|) (fun _ ↦ abs_nonneg _)).1 (Set.mem_range_self 0)
  have hw_norm : ∀ n, ‖w n‖ ≤ 1 := fun n ↦
    (HasSolidNorm.solid ((abs_of_nonneg (hw_nn n)).trans_le
      ((hw_le_abs n).trans (le_abs_self _)))).trans ((norm_abs_eq_norm (g n)).trans_le (hg_norm n))
  have hw_mono : Monotone w := fun n₁ n₂ hn ↦
    (KoetheFunctionSpace.isGLB_range_seqInfOfNonneg (μ := μ)
      (fun m ↦ |g (n₂ + m)|) (fun _ ↦ abs_nonneg _)).2 <| Set.forall_mem_range.mpr fun m ↦ by
        rw [show n₂ + m = n₁ + ((n₂ - n₁) + m) by omega]
        exact (KoetheFunctionSpace.isGLB_range_seqInfOfNonneg (μ := μ)
          (fun k ↦ |g (n₁ + k)|) (fun _ ↦ abs_nonneg _)).1 (Set.mem_range_self _)
  have hw_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (w n) ω)
      atTop (nhds (|(v₀ : Ω →ₘ[μ] ℝ)| ω)) := by
    have hg_abs_ae : ∀ k : ℕ, ∀ᵐ ω ∂μ,
        KoetheFunctionSpace.toAEEqFun (μ := μ) |g k| ω = |(v (φ k) : Ω →ₘ[μ] ℝ) ω| := fun k ↦ by
      rw [KoetheFunctionSpace.toAEEqFun_abs, hg_eq k]
      exact AEEqFun.coeFn_abs (v (φ k) : Ω →ₘ[μ] ℝ)
    filter_upwards [hφ_ae, AEEqFun.coeFn_abs (v₀ : Ω →ₘ[μ] ℝ), ae_all_iff.mpr hg_abs_ae,
      ae_all_iff.mpr fun n ↦ KoetheFunctionSpace.coeFn_toAEEqFun_seqInfOfNonneg (μ := μ)
        (fun m ↦ |g (n + m)|) (fun _ ↦ abs_nonneg _)] with ω hlim habs₀ hg_abs hw_inf
    rw [KoetheFunctionSpace.toAEEqFun_lp] at hlim
    have hlim_abs : Tendsto (fun k ↦ |(v (φ k) : Ω →ₘ[μ] ℝ) ω|)
        atTop (nhds |(v₀ : Ω →ₘ[μ] ℝ) ω|) :=
      (continuous_abs.tendsto _).comp (hlim.congr fun k ↦ by rw [KoetheFunctionSpace.toAEEqFun_lp])
    rw [habs₀]
    refine (tendsto_ciInf_shift_of_tendsto (fun _ ↦ abs_nonneg _) hlim_abs).congr fun n ↦ ?_
    rw [hw_inf n]; exact iInf_congr fun m ↦ (hg_abs (n + m)).symm
  obtain ⟨u, hu_eq, hu_le⟩ :=
    HasIsometricFatouProperty.exists_toAEEqFun_eq_and_norm_le_of_monotone
      hw_mono ⟨1, Set.forall_mem_range.mpr hw_norm⟩ hw_ae
  have hdom : |(v₀ : Ω →ₘ[μ] ℝ)| ≤ |KoetheFunctionSpace.toAEEqFun (μ := μ) u| :=
    hu_eq.symm.trans_le (le_abs_self _)
  exact ⟨KoetheFunctionSpace.ofAbsLe hdom,
    (KoetheFunctionSpace.norm_ofAbsLe_le hdom).trans (hu_le 1 hw_norm),
    KoetheFunctionSpace.toAEEqFun_ofAbsLe hdom⟩

/-- Embed `u : X` satisfying `|toAEEqFun u| ≤ M` a.e. into `Lp ℝ 2 μ` on a finite measure space. -/
private def toL2OfBound [IsFiniteMeasure μ] (u : X) {M : ℝ}
    (hM : ∀ᵐ ω ∂μ, |KoetheFunctionSpace.toAEEqFun (μ := μ) u ω| ≤ M) : Lp ℝ 2 μ :=
  ⟨KoetheFunctionSpace.toAEEqFun (μ := μ) u, Lp.mem_Lp_iff_memLp.mpr <|
    MemLp.of_bound (KoetheFunctionSpace.toAEEqFun (μ := μ) u).aestronglyMeasurable M
      (hM.mono fun _ hω ↦ by rwa [Real.norm_eq_abs])⟩

private lemma const_mono_nonneg [IsBanachFunctionSpace μ X] {a b : ℝ} (hab : a ≤ b) :
    KoetheFunctionSpace.const μ X a ≤ KoetheFunctionSpace.const μ X b := by
  rw [← sub_nonneg, KoetheFunctionSpace.const_def, KoetheFunctionSpace.const_def, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr hab) (KoetheFunctionSpace.constOne_nonneg μ X)

private lemma ae_toAEEqFun_abs_inf_const [IsBanachFunctionSpace μ X] (g : X) (n : ℕ) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ) (|g| ⊓ KoetheFunctionSpace.const μ X (n : ℝ)) :
      Ω → ℝ) =ᵐ[μ] fun ω ↦ min |KoetheFunctionSpace.toAEEqFun (μ := μ) g ω| (n : ℝ) := by
  rw [KoetheFunctionSpace.toAEEqFun_inf, KoetheFunctionSpace.toAEEqFun_abs,
    KoetheFunctionSpace.toAEEqFun_const]
  filter_upwards [AEEqFun.coeFn_inf |KoetheFunctionSpace.toAEEqFun (μ := μ) g|
      (AEEqFun.const Ω (n : ℝ)),
    AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) g),
    AEEqFun.coeFn_const Ω (n : ℝ)] with ω hinf habs hc
  rw [hinf, habs, hc, Function.const_apply]

variable [IsFiniteMeasure μ] [IsBanachFunctionSpace μ X] [HasIsometricFatouProperty μ X]

/-- Core Hahn–Banach separation lemma in `Lp ℝ 2 μ`: if `u : X` is `μ`-essentially bounded and
`1 < ‖u‖`, there exists `ψ : AssociateSpace μ X` with `‖ψ‖ ≤ 1` and
`1 < ∫ ω, ψ.val ω * toAEEqFun u ω ∂μ`. -/
private lemma exists_associate_norm_le_one_and_one_lt_integral
    {u : X} (hu_gt : 1 < ‖u‖) {M : ℝ}
    (hM : ∀ᵐ ω ∂μ, |KoetheFunctionSpace.toAEEqFun (μ := μ) u ω| ≤ M) :
    ∃ ψ : AssociateSpace μ X, ‖ψ‖ ≤ 1 ∧
      1 < ∫ ω, ψ.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) u ω ∂μ := by
  let vu : Lp ℝ 2 μ := toL2OfBound u hM
  have hvu_not_mem : vu ∉ unitBallInL2 μ X := by
    rintro ⟨g, hg_le, hg_eq⟩
    have hgu : g = u := KoetheFunctionSpace.ext hg_eq
    linarith [hgu ▸ hg_le]
  obtain ⟨ℓ, α, hℓ_lt, hα_lt⟩ := _root_.geometric_hahn_banach_closed_point
    (convex_unitBallInL2 (μ := μ) (X := X)) (isClosed_unitBallInL2 (μ := μ) (X := X)) hvu_not_mem
  have hα_pos : 0 < α := by simpa only [map_zero] using hℓ_lt 0 zero_mem_unitBallInL2
  let ℓ' : StrongDual ℝ (Lp ℝ 2 μ) := α⁻¹ • ℓ
  have hℓ'_le : ∀ b ∈ unitBallInL2 μ X, |ℓ' b| ≤ 1 := fun b hb ↦ by
    have h1 : ℓ b < α := hℓ_lt b hb
    have h2 : -ℓ b < α := by simpa only [map_neg] using hℓ_lt (-b) (neg_mem_unitBallInL2 hb)
    change |α⁻¹ * ℓ b| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hα_pos), inv_mul_le_iff₀ hα_pos, mul_one, abs_le]
    exact ⟨by linarith, h1.le⟩
  have hℓ'_vu : 1 < ℓ' vu := by
    change 1 < α⁻¹ * ℓ vu
    rwa [lt_inv_mul_iff₀ hα_pos, mul_one]
  let ψ₂ : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm ℓ'
  have hψ₂_apply : ∀ y : Lp ℝ 2 μ, ℓ' y = ∫ ω, (ψ₂ : Ω →ₘ[μ] ℝ) ω * (y : Ω →ₘ[μ] ℝ) ω ∂μ :=
    fun y ↦ by
      have h1 : (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)) ψ₂ y = ℓ' y := by simp [ψ₂]
      rw [← h1, InnerProductSpace.toDual_apply_apply, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [RCLike.inner_apply', conj_trivial]
  let S : Set Ω := {ω : Ω | 0 ≤ (ψ₂ : Ω →ₘ[μ] ℝ) ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const (ψ₂ : Ω →ₘ[μ] ℝ).measurable
  have hunit_lint : ∀ g : X, ‖g‖ ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal |(ψ₂ : Ω →ₘ[μ] ℝ) ω * KoetheFunctionSpace.toAEEqFun (μ := μ) g ω| ∂μ ≤
        1 := fun g hg ↦ by
    let F : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal
      (|(ψ₂ : Ω →ₘ[μ] ℝ) ω| * min |KoetheFunctionSpace.toAEEqFun (μ := μ) g ω| (k : ℝ))
    have hF_meas : ∀ k, Measurable (F k) := fun k ↦
      ((continuous_abs.measurable.comp (ψ₂ : Ω →ₘ[μ] ℝ).measurable).mul
        ((continuous_abs.measurable.comp
          (KoetheFunctionSpace.toAEEqFun (μ := μ) g).measurable).min
          measurable_const)).ennreal_ofReal
    have hF_mono : Monotone F := fun j k hjk ω ↦ ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left (min_le_min_left _ (Nat.cast_le.mpr hjk)) (abs_nonneg _)
    have hF_int_le : ∀ k : ℕ, ∫⁻ ω, F k ω ∂μ ≤ 1 := fun k ↦ by
      let tk : X := |g| ⊓ KoetheFunctionSpace.const μ X (k : ℝ)
      let gk : X := signedBySet (μ := μ) hS tk
      have hconst_nn : 0 ≤ KoetheFunctionSpace.const μ X (k : ℝ) := by
        simpa only [KoetheFunctionSpace.const_zero] using
          const_mono_nonneg (μ := μ) (X := X) (Nat.cast_nonneg k)
      have htk_nn : 0 ≤ tk := le_inf (abs_nonneg g) hconst_nn
      have hgk_norm : ‖gk‖ ≤ 1 := (norm_signedBySet hS tk).trans_le <|
        (HasSolidNorm.solid ((abs_of_nonneg htk_nn).trans_le
          ((inf_le_left : tk ≤ |g|).trans (le_abs_self _)))).trans
          ((norm_abs_eq_norm g).trans_le hg)
      have hgk_bdd : ∀ᵐ ω ∂μ, |KoetheFunctionSpace.toAEEqFun (μ := μ) gk ω| ≤ (k : ℝ) := by
        filter_upwards [AEEqFun.coeFn_le.mpr (abs_toAEEqFun_signedBySet (μ := μ) hS tk).le,
          AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) gk),
          AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) tk),
          ae_toAEEqFun_abs_inf_const (μ := μ) g k] with ω hle ha1 ha2 htk_ae
        have hmin_nn : 0 ≤ min |KoetheFunctionSpace.toAEEqFun (μ := μ) g ω| (k : ℝ) :=
          le_min (abs_nonneg _) (Nat.cast_nonneg k)
        dsimp only [tk] at ha2 hle
        rw [ha1, ha2, htk_ae, abs_of_nonneg hmin_nn] at hle
        exact hle.trans (min_le_right _ _)
      let bk : Lp ℝ 2 μ := toL2OfBound gk hgk_bdd
      have hbk_mem : bk ∈ unitBallInL2 μ X := ⟨gk, hgk_norm, rfl⟩
      have hprod_int : Integrable (fun ω ↦ (ψ₂ : Ω →ₘ[μ] ℝ) ω * (bk : Ω →ₘ[μ] ℝ) ω) μ := by
        simpa only [RCLike.inner_apply', conj_trivial] using L2.integrable_inner (𝕜 := ℝ) ψ₂ bk
      have hprod_ae : (fun ω ↦ (ψ₂ : Ω →ₘ[μ] ℝ) ω * (bk : Ω →ₘ[μ] ℝ) ω) =ᵐ[μ]
          fun ω ↦ |(ψ₂ : Ω →ₘ[μ] ℝ) ω| *
            min |KoetheFunctionSpace.toAEEqFun (μ := μ) g ω| (k : ℝ) := by
        filter_upwards [coeFn_toAEEqFun_signedBySet (μ := μ) hS tk,
          ae_toAEEqFun_abs_inf_const (μ := μ) g k] with ω hsg htk_ae
        change (ψ₂ : Ω →ₘ[μ] ℝ) ω * KoetheFunctionSpace.toAEEqFun (μ := μ) gk ω = _
        dsimp only [gk]; rw [hsg]
        by_cases hωS : ω ∈ S
        · have hψ_nn : 0 ≤ (ψ₂ : Ω →ₘ[μ] ℝ) ω := hωS
          rw [Set.indicator_of_mem hωS, Set.indicator_of_notMem (not_not_intro hωS), sub_zero,
            abs_of_nonneg hψ_nn]
          dsimp only [tk]; rw [htk_ae]
        · have hψ_neg : (ψ₂ : Ω →ₘ[μ] ℝ) ω < 0 := not_le.mp hωS
          rw [Set.indicator_of_notMem hωS, Set.indicator_of_mem hωS, zero_sub, mul_neg,
            abs_of_neg hψ_neg, neg_mul]
          dsimp only [tk]; rw [htk_ae]
      have hprod_nn : 0 ≤ᵐ[μ] fun ω ↦ (ψ₂ : Ω →ₘ[μ] ℝ) ω * (bk : Ω →ₘ[μ] ℝ) ω := by
        filter_upwards [hprod_ae] with ω hω
        rw [hω]
        exact mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) (Nat.cast_nonneg k))
      have hl_eq : ∫⁻ ω, F k ω ∂μ =
          ENNReal.ofReal (∫ ω, (ψ₂ : Ω →ₘ[μ] ℝ) ω * (bk : Ω →ₘ[μ] ℝ) ω ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn]
        exact lintegral_congr_ae (hprod_ae.symm.fun_comp ENNReal.ofReal)
      rw [hl_eq, ← hψ₂_apply bk]
      exact (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hℓ'_le bk hbk_mem))).trans_eq
        ENNReal.ofReal_one
    have hsup_eq : ∀ ω, (⨆ k : ℕ, F k ω) = ENNReal.ofReal
        |(ψ₂ : Ω →ₘ[μ] ℝ) ω * KoetheFunctionSpace.toAEEqFun (μ := μ) g ω| := fun ω ↦ by
      refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_) ?_
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
      · refine le_trans ?_ (le_iSup (fun k ↦ F k ω)
          ⌈|KoetheFunctionSpace.toAEEqFun (μ := μ) g ω|⌉₊)
        dsimp only [F]
        rw [min_eq_left (Nat.le_ceil _), ← abs_mul]
    simp_rw [← hsup_eq]
    rw [lintegral_iSup hF_meas hF_mono]
    exact iSup_le hF_int_le
  have heLp_le : ∀ f' : X,
      eLpNorm ((ψ₂ : Ω →ₘ[μ] ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ) f') 1 μ ≤
        ENNReal.ofReal ‖f'‖ := fun f' ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((ψ₂ : Ω →ₘ[μ] ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ) f').aestronglyMeasurable]
    by_cases hf'0 : ‖f'‖ = 0
    · rw [hf'0, norm_eq_zero.mp hf'0, map_zero, ENNReal.ofReal_zero]
      have h0 : ∀ᵐ ω ∂μ, ‖((ψ₂ : Ω →ₘ[μ] ℝ) * (0 : Ω →ₘ[μ] ℝ)) ω‖ₑ = 0 := by
        filter_upwards [AEEqFun.coeFn_mul (ψ₂ : Ω →ₘ[μ] ℝ) (0 : Ω →ₘ[μ] ℝ),
          (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0)] with ω hm hz
        simp [hm, hz]
      rw [lintegral_congr_ae h0, lintegral_zero]
    · have hf'_pos : 0 < ‖f'‖ := lt_of_le_of_ne (norm_nonneg f') (Ne.symm hf'0)
      let g : X := ‖f'‖⁻¹ • f'
      have hg_norm : ‖g‖ ≤ 1 := by
        dsimp only [g]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf'_pos),
          inv_mul_cancel₀ hf'_pos.ne']
      have hae_eq : (fun ω ↦ ‖((ψ₂ : Ω →ₘ[μ] ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ) f') ω‖ₑ)
          =ᵐ[μ] fun ω ↦ ENNReal.ofReal ‖f'‖ * ENNReal.ofReal
            |(ψ₂ : Ω →ₘ[μ] ℝ) ω * KoetheFunctionSpace.toAEEqFun (μ := μ) g ω| := by
        dsimp only [g]
        filter_upwards [
          AEEqFun.coeFn_mul (ψ₂ : Ω →ₘ[μ] ℝ) (KoetheFunctionSpace.toAEEqFun (μ := μ) f'),
          (map_smul (KoetheFunctionSpace.toAEEqFun (μ := μ)) ‖f'‖⁻¹ f') ▸
            AEEqFun.coeFn_smul ‖f'‖⁻¹ (KoetheFunctionSpace.toAEEqFun (μ := μ) f')]
          with ω hm hsm
        rw [Real.eNorm_eq_ofReal_abs, hm, Pi.mul_apply, hsm, Pi.smul_apply, smul_eq_mul,
          ← ENNReal.ofReal_mul hf'_pos.le]
        congr 1
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hf'_pos),
          mul_left_comm ‖f'‖, ← mul_assoc ‖f'‖, mul_inv_cancel₀ hf'_pos.ne', one_mul]
      have hmeas_g : Measurable fun ω ↦ ENNReal.ofReal
          |(ψ₂ : Ω →ₘ[μ] ℝ) ω * KoetheFunctionSpace.toAEEqFun (μ := μ) g ω| :=
        (continuous_abs.measurable.comp ((ψ₂ : Ω →ₘ[μ] ℝ).measurable.mul
          (KoetheFunctionSpace.toAEEqFun (μ := μ) g).measurable)).ennreal_ofReal
      rw [lintegral_congr_ae hae_eq, lintegral_const_mul _ hmeas_g]
      exact (mul_le_mul_of_nonneg_left (hunit_lint g hg_norm) zero_le).trans_eq (mul_one _)
  let ψ : AssociateSpace μ X :=
    { val := (ψ₂ : Ω →ₘ[μ] ℝ)
      exists_toAEEqFun_eq_mul := fun f' ↦
        ⟨⟨(ψ₂ : Ω →ₘ[μ] ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ) f',
          (Lp.mem_Lp_iff_eLpNorm_lt_top_of_ne_zero one_ne_zero).mpr
            ((heLp_le f').trans_lt ENNReal.ofReal_lt_top)⟩, rfl⟩ }
  have hψ_norm : ‖ψ‖ ≤ 1 := MultiplierSpace.norm_le_of_forall_norm_mulOp_le zero_le_one fun f' ↦ by
    have heq : ψ.mulOp f' = ⟨(ψ₂ : Ω →ₘ[μ] ℝ) * KoetheFunctionSpace.toAEEqFun (μ := μ) f',
        (Lp.mem_Lp_iff_eLpNorm_lt_top_of_ne_zero one_ne_zero).mpr
          ((heLp_le f').trans_lt ENNReal.ofReal_lt_top)⟩ :=
      KoetheFunctionSpace.ext (μ := μ) (MultiplierSpace.toAEEqFun_mulOp_apply ψ f')
    rw [one_mul, heq, Lp.norm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (heLp_le f')).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg f'))
  refine ⟨ψ, hψ_norm, ?_⟩
  rw [hψ₂_apply vu] at hℓ'_vu
  exact hℓ'_vu

/-- **Lorentz–Luxemburg norm formula** (signed integral form): over a finite measure space `(Ω, μ)`,
if `X` is a Banach function space satisfying `HasIsometricFatouProperty μ X`, then for every
`f : X`,
`‖f‖ = ⨆ h : {h : AssociateSpace μ X // ‖h‖ ≤ 1}, |∫ ω, h.val.val ω * toAEEqFun f ω ∂μ|`. -/
theorem norm_eq_iSup_abs_integral_mul_associate (f : X) :
    ‖f‖ = ⨆ h : {h : AssociateSpace μ X // ‖h‖ ≤ 1},
      |∫ ω, h.val.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω ∂μ| := by
  let h₀ : {h : AssociateSpace μ X // ‖h‖ ≤ 1} := ⟨0, by simp⟩
  have : Nonempty {h : AssociateSpace μ X // ‖h‖ ≤ 1} := ⟨h₀⟩
  have hbdd : BddAbove (Set.range fun h : {h : AssociateSpace μ X // ‖h‖ ≤ 1} ↦
      |∫ ω, h.val.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω ∂μ|) :=
    ⟨‖f‖, Set.forall_mem_range.mpr fun h ↦ (abs_integral_mul_le h.val f).trans
      ((mul_le_mul_of_nonneg_right h.property (norm_nonneg f)).trans_eq (one_mul _))⟩
  let R : ℝ := ⨆ h : {h : AssociateSpace μ X // ‖h‖ ≤ 1},
    |∫ ω, h.val.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω ∂μ|
  have hR_le : R ≤ ‖f‖ := ciSup_le fun h ↦ (abs_integral_mul_le h.val f).trans
    ((mul_le_mul_of_nonneg_right h.property (norm_nonneg f)).trans_eq (one_mul _))
  have hR_nn : 0 ≤ R := (abs_nonneg _).trans (le_ciSup hbdd h₀)
  refine le_antisymm ?_ hR_le
  let fn : ℕ → X := fun n ↦ |f| ⊓ KoetheFunctionSpace.const μ X (n : ℝ)
  have hfn_mono : Monotone fn := fun m n hmn ↦
    inf_le_inf_left |f| (const_mono_nonneg (Nat.cast_le.mpr hmn))
  have hfn0 : 0 ≤ fn 0 := by simp [fn]
  have hfn_bdd : BddAbove (Set.range fun n ↦ ‖fn n‖) :=
    ⟨‖f‖, Set.forall_mem_range.mpr fun n ↦ (HasSolidNorm.solid
      ((abs_of_nonneg (hfn0.trans (hfn_mono (Nat.zero_le n)))).trans_le
        ((inf_le_left : fn n ≤ |f|).trans (le_abs_self _)))).trans_eq (norm_abs_eq_norm f)⟩
  have hfn_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (fn n) ω)
      atTop (nhds (KoetheFunctionSpace.toAEEqFun (μ := μ) |f| ω)) := by
    filter_upwards [ae_all_iff.mpr (ae_toAEEqFun_abs_inf_const (μ := μ) f),
      (KoetheFunctionSpace.toAEEqFun_abs (μ := μ) f) ▸
        AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) f)] with ω hfn_ω habs_ω
    rw [habs_ω]
    let n₀ : ℕ := ⌈|KoetheFunctionSpace.toAEEqFun (μ := μ) f ω|⌉₊
    refine (tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦
      min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))).congr fun n ↦ (hfn_ω n).symm
  rw [← norm_abs_eq_norm f,
    HasIsometricFatouProperty.norm_eq_ciSup_of_nonneg hfn_mono hfn0 hfn_bdd hfn_ae]
  refine ciSup_le fun n ↦ ?_
  by_contra hlt; push Not at hlt
  let c : ℝ := (R + ‖fn n‖) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_lt : c < ‖fn n‖ := by dsimp only [c]; linarith
  have hR_lt_c : R < c := by dsimp only [c]; linarith
  let u : X := c⁻¹ • fn n
  have hu_gt : 1 < ‖u‖ := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
      lt_inv_mul_iff₀ hc_pos, mul_one]
    exact hc_lt
  have hu_bdd : ∀ᵐ ω ∂μ, |KoetheFunctionSpace.toAEEqFun (μ := μ) u ω| ≤ c⁻¹ * (n : ℝ) := by
    dsimp only [u]; rw [map_smul]
    filter_upwards [AEEqFun.coeFn_smul c⁻¹ (KoetheFunctionSpace.toAEEqFun (μ := μ) (fn n)),
      ae_toAEEqFun_abs_inf_const (μ := μ) f n] with ω hsm hfn_ω
    have hmin_nn : 0 ≤ min |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| (n : ℝ) :=
      le_min (abs_nonneg _) (Nat.cast_nonneg n)
    rw [hsm, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc_pos), hfn_ω,
      abs_of_nonneg hmin_nn]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hc_pos.le)
  obtain ⟨ψ, hψ_norm, hψ_gt⟩ := exists_associate_norm_le_one_and_one_lt_integral hu_gt hu_bdd
  have hc_lt_int : c < ∫ ω, ψ.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) (fn n) ω ∂μ := by
    dsimp only [u] at hψ_gt; rw [map_smul] at hψ_gt
    have hae_smul : (fun ω ↦ ψ.val ω * (c⁻¹ • KoetheFunctionSpace.toAEEqFun (μ := μ) (fn n)) ω)
        =ᵐ[μ] fun ω ↦ c⁻¹ * (ψ.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) (fn n) ω) := by
      filter_upwards [AEEqFun.coeFn_smul c⁻¹ (KoetheFunctionSpace.toAEEqFun (μ := μ) (fn n))]
        with ω hω
      rw [hω, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    rw [integral_congr_ae hae_smul, integral_const_mul, lt_inv_mul_iff₀ hc_pos, mul_one] at hψ_gt
    exact hψ_gt
  have hint_le_abs : ∫ ω, ψ.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) (fn n) ω ∂μ ≤
      ∫ ω, |ψ.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| ∂μ := by
    refine (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_)
    refine integral_mono_ae (integrable_mul ψ (fn n)).norm (integrable_abs_mul ψ f) ?_
    filter_upwards [ae_toAEEqFun_abs_inf_const (μ := μ) f n] with ω hfn_ω
    have hmin_nn : 0 ≤ min |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| (n : ℝ) :=
      le_min (abs_nonneg _) (Nat.cast_nonneg n)
    dsimp only [fn]
    rw [Real.norm_eq_abs, hfn_ω, abs_mul, abs_mul, abs_of_nonneg hmin_nn]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
  let P : Set Ω := {ω : Ω | 0 ≤ KoetheFunctionSpace.toAEEqFun (μ := μ) f ω}
  have hP : MeasurableSet P :=
    measurableSet_le measurable_const (KoetheFunctionSpace.toAEEqFun (μ := μ) f).measurable
  let h' : AssociateSpace μ X := signedBySet (μ := μ) hP |ψ|
  have hh'_norm : ‖h'‖ ≤ 1 :=
    (norm_signedBySet hP |ψ|).trans_le ((norm_abs_eq_norm ψ).trans_le hψ_norm)
  have hh'_eq : ∫ ω, |ψ.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| ∂μ =
      ∫ ω, h'.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toAEEqFun_signedBySet (μ := μ) hP |ψ|,
      AEEqFun.coeFn_abs ψ.val] with ω hsg habs
    rw [MultiplierSpace.toAEEqFun_eq_val, MultiplierSpace.toAEEqFun_eq_val,
      MultiplierSpace.val_abs] at hsg
    dsimp only [h']; rw [hsg, abs_mul]
    by_cases hωP : ω ∈ P
    · have hf_nn : 0 ≤ KoetheFunctionSpace.toAEEqFun (μ := μ) f ω := hωP
      simp [hωP, habs, abs_of_nonneg hf_nn]
    · have hf_neg : KoetheFunctionSpace.toAEEqFun (μ := μ) f ω < 0 := not_le.mp hωP
      simp [hωP, habs, abs_of_neg hf_neg]
  have hc_le_R : c < R := hc_lt_int.trans_le <|
    hint_le_abs.trans ((hh'_eq.trans_le (le_abs_self _)).trans (le_ciSup hbdd ⟨h', hh'_norm⟩))
  linarith

/-- **Lorentz–Luxemburg norm formula** (absolute integrand form): under `[IsFiniteMeasure μ]`,
`[IsBanachFunctionSpace μ X]`, and `[HasIsometricFatouProperty μ X]`,
`‖f‖ = ⨆ h : {h : AssociateSpace μ X // ‖h‖ ≤ 1}, ∫ ω, |h.val.val ω * toAEEqFun f ω| ∂μ`. -/
theorem norm_eq_iSup_integral_abs_mul_associate (f : X) :
    ‖f‖ = ⨆ h : {h : AssociateSpace μ X // ‖h‖ ≤ 1},
      ∫ ω, |h.val.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| ∂μ := by
  let h₀ : {h : AssociateSpace μ X // ‖h‖ ≤ 1} := ⟨0, by simp⟩
  have : Nonempty {h : AssociateSpace μ X // ‖h‖ ≤ 1} := ⟨h₀⟩
  have hbdd : BddAbove (Set.range fun h : {h : AssociateSpace μ X // ‖h‖ ≤ 1} ↦
      ∫ ω, |h.val.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| ∂μ) :=
    ⟨‖f‖, Set.forall_mem_range.mpr fun h ↦ (integral_abs_mul_le h.val f).trans
      ((mul_le_mul_of_nonneg_right h.property (norm_nonneg f)).trans_eq (one_mul _))⟩
  refine le_antisymm ?_ (ciSup_le fun h ↦ (integral_abs_mul_le h.val f).trans
    ((mul_le_mul_of_nonneg_right h.property (norm_nonneg f)).trans_eq (one_mul _)))
  rw [norm_eq_iSup_abs_integral_mul_associate (μ := μ) f]
  refine ciSup_le fun h ↦ le_trans ?_ (le_ciSup hbdd h)
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (fun ω ↦ h.val.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω)

/-- **Lorentz–Luxemburg norm isometry**: over a finite measure space `(Ω, μ)`, if `X` is a Banach
function space with `HasIsometricFatouProperty μ X`, then `‖toDoubleAssociate μ X f‖ = ‖f‖` for
every `f : X`. -/
@[simp, grind =] theorem norm_toDoubleAssociate (f : X) :
    ‖toDoubleAssociate μ X f‖ = ‖f‖ := by
  rw [norm_eq_iSup_abs_integral_mul (toDoubleAssociate μ X f),
    norm_eq_iSup_abs_integral_mul_associate (μ := μ) f]
  congr 1; ext h
  simp only [val_toDoubleAssociate, MultiplierSpace.toAEEqFun_eq_val, mul_comm]

/-- Surjectivity of `toDoubleAssociate μ X` under `[IsFiniteMeasure μ]`,
`[IsBanachFunctionSpace μ X]`, and `[HasIsometricFatouProperty μ X]`. -/
theorem toDoubleAssociate_surjective : Function.Surjective (toDoubleAssociate μ X) := by
  intro F
  let wfn : ℕ → Ω → ℝ := fun n ω ↦ min |F.val ω| (n : ℝ)
  have hwfn_meas : ∀ n, Measurable (wfn n) := fun n ↦
    (continuous_abs.measurable.comp F.val.measurable).min measurable_const
  have hwfn_dom : ∀ n : ℕ, |AEEqFun.mk (wfn n) (hwfn_meas n).aestronglyMeasurable| ≤
      |KoetheFunctionSpace.toAEEqFun (μ := μ) (KoetheFunctionSpace.const μ X (n : ℝ))| := fun n ↦ by
    rw [KoetheFunctionSpace.toAEEqFun_const, ← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_abs (AEEqFun.mk (wfn n) (hwfn_meas n).aestronglyMeasurable),
      AEEqFun.coeFn_mk (wfn n) (hwfn_meas n).aestronglyMeasurable,
      AEEqFun.coeFn_abs (AEEqFun.const Ω (n : ℝ)), AEEqFun.coeFn_const Ω (n : ℝ)]
      with ω ha1 hmk ha2 hc
    have hmin_nn : 0 ≤ wfn n ω := le_min (abs_nonneg _) (Nat.cast_nonneg n)
    rw [ha1, hmk, ha2, hc, Function.const_apply, abs_of_nonneg hmin_nn,
      abs_of_nonneg (Nat.cast_nonneg n)]
    exact min_le_right _ _
  let u : ℕ → X := fun n ↦ KoetheFunctionSpace.ofAbsLe (hwfn_dom n)
  have hu_ae : ∀ n, (KoetheFunctionSpace.toAEEqFun (μ := μ) (u n) : Ω → ℝ) =ᵐ[μ] wfn n := fun n ↦ by
    dsimp only [u]; rw [KoetheFunctionSpace.toAEEqFun_ofAbsLe]; exact AEEqFun.coeFn_mk _ _
  have hu_mono : Monotone u := fun m n hmn ↦ by
    rw [← KoetheFunctionSpace.ae_le_iff_le (μ := μ)]
    filter_upwards [hu_ae m, hu_ae n] with ω hm hn
    rw [hm, hn]; exact min_le_min_left _ (Nat.cast_le.mpr hmn)
  have hu_norm : ∀ n, ‖u n‖ ≤ ‖F‖ := fun n ↦ by
    rw [← norm_toDoubleAssociate (μ := μ) (u n)]
    refine MultiplierSpace.norm_le_norm_of_abs_le ?_
    rw [← MultiplierSpace.val_le_val, MultiplierSpace.val_abs, MultiplierSpace.val_abs,
      val_toDoubleAssociate, ← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) (u n)),
      hu_ae n, AEEqFun.coeFn_abs F.val] with ω ha1 hun ha2
    have hmin_nn : 0 ≤ wfn n ω := le_min (abs_nonneg _) (Nat.cast_nonneg n)
    rw [ha1, hun, ha2, abs_of_nonneg hmin_nn]
    exact min_le_left _ _
  have hu_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (u n) ω)
      atTop (nhds (|F.val| ω)) := by
    filter_upwards [ae_all_iff.mpr hu_ae, AEEqFun.coeFn_abs F.val] with ω hun habs
    rw [habs]
    refine (tendsto_atTop_of_eventually_const (i₀ := ⌈|F.val ω|⌉₊) fun n hn ↦
      min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))).congr fun n ↦ (hun n).symm
  obtain ⟨v, hv_eq, -⟩ := HasIsometricFatouProperty.exists_toAEEqFun_eq_and_norm_le_of_monotone
    hu_mono ⟨‖F‖, Set.forall_mem_range.mpr hu_norm⟩ hu_tendsto
  have hF_dom : |F.val| ≤ |KoetheFunctionSpace.toAEEqFun (μ := μ) v| :=
    hv_eq.symm.trans_le (le_abs_self _)
  exact ⟨KoetheFunctionSpace.ofAbsLe hF_dom,
    MultiplierSpace.ext (KoetheFunctionSpace.toAEEqFun_ofAbsLe hF_dom)⟩

variable (μ X) in
/-- **Lorentz–Luxemburg theorem**: over a finite measure space `(Ω, μ)`, every Banach function space
`X` satisfying `HasIsometricFatouProperty μ X` is canonically linearly isometric to its second Köthe
associate space `AssociateSpace μ (AssociateSpace μ X)`. -/
def lorentzLuxemburgEquiv : X ≃ₗᵢ[ℝ] AssociateSpace μ (AssociateSpace μ X) where
  toLinearEquiv := LinearEquiv.ofBijective (toDoubleAssociate μ X)
    ⟨toDoubleAssociate_injective, toDoubleAssociate_surjective⟩
  norm_map' := norm_toDoubleAssociate

/-- Applying `lorentzLuxemburgEquiv μ X` equals `toDoubleAssociate μ X`. -/
@[simp, grind =] theorem lorentzLuxemburgEquiv_apply (f : X) :
    lorentzLuxemburgEquiv μ X f = toDoubleAssociate μ X f := by rfl

/-- The `L⁰(μ)` class of `lorentzLuxemburgEquiv μ X f` is `toAEEqFun f`. -/
@[grind =] theorem val_lorentzLuxemburgEquiv (f : X) :
    (lorentzLuxemburgEquiv μ X f).val = KoetheFunctionSpace.toAEEqFun (μ := μ) f := by rfl

/-- The `L⁰(μ)` class of `(lorentzLuxemburgEquiv μ X).symm F` equals `F.val`. -/
@[simp, grind =] theorem toAEEqFun_lorentzLuxemburgEquiv_symm
    (F : AssociateSpace μ (AssociateSpace μ X)) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) ((lorentzLuxemburgEquiv μ X).symm F) = F.val := by
  simpa only [val_lorentzLuxemburgEquiv] using
    congrArg MultiplierSpace.val ((lorentzLuxemburgEquiv μ X).apply_symm_apply F)

end LorentzLuxemburg

/-! ### 4. Lebesgue Associate Identifications and Concrete Witnesses -/

section LebesgueAndWitnesses

section ArbitraryMeasure
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Over an arbitrary measure space `(Ω, μ)`, the Köthe associate space of `Lp ℝ ∞ μ` is linearly
isometric to `Lp ℝ 1 μ`. -/
def lpTopEquivLpOne : AssociateSpace μ (Lp ℝ ∞ μ) ≃ₗᵢ[ℝ] Lp ℝ 1 μ where
  toFun h := h.mulOp (KoetheFunctionSpace.constOne μ (Lp ℝ ∞ μ))
  map_add' h₁ h₂ := by simp
  map_smul' c h := by simp
  invFun := MultiplierSpace.ofLpHolder (by simp : (1 : ℝ≥0∞)⁻¹ = ∞⁻¹ + 1⁻¹)
  left_inv h := MultiplierSpace.ext <| by
    rw [MultiplierSpace.val_ofLpHolder, ← KoetheFunctionSpace.toAEEqFun_lp,
      MultiplierSpace.toAEEqFun_mulOp_constOne]
  right_inv g := Subtype.ext <| by
    rw [← KoetheFunctionSpace.toAEEqFun_lp, MultiplierSpace.toAEEqFun_mulOp_constOne,
      MultiplierSpace.val_ofLpHolder]
  norm_map' h := by
    let u₁ : Lp ℝ ∞ μ := KoetheFunctionSpace.constOne μ (Lp ℝ ∞ μ)
    change ‖h.mulOp u₁‖ = ‖h‖
    have hu₁_le : ‖u₁‖ ≤ 1 := by
      have h1 : (u₁ : Ω →ₘ[μ] ℝ) = AEEqFun.const Ω (1 : ℝ) :=
        KoetheFunctionSpace.toAEEqFun_constOne (μ := μ) (X := Lp ℝ ∞ μ)
      rw [Lp.norm_def]
      have heLp : eLpNorm (u₁ : Ω →ₘ[μ] ℝ) ∞ μ ≤ 1 := by
        rw [h1, eLpNorm_exponent_top (AEEqFun.const Ω (1 : ℝ)).aestronglyMeasurable]
        simpa only [ENNReal.ofReal_one] using
          eLpNormEssSup_le_of_ae_bound (C := (1 : ℝ))
            ((AEEqFun.coeFn_const Ω (1 : ℝ)).mono fun ω hω ↦ by simp [hω])
      exact (ENNReal.toReal_mono ENNReal.one_ne_top heLp).trans_eq ENNReal.toReal_one
    refine le_antisymm ((MultiplierSpace.norm_mulOp_apply_le h u₁).trans
      ((mul_le_mul_of_nonneg_left hu₁_le (norm_nonneg h)).trans_eq (mul_one _))) ?_
    refine MultiplierSpace.norm_le_of_forall_norm_mulOp_le (norm_nonneg (h.mulOp u₁)) fun f ↦ ?_
    have hf_ae : ∀ᵐ ω ∂μ, |(f : Ω →ₘ[μ] ℝ) ω| ≤ ‖f‖ := by
      have htop : eLpNorm f ∞ μ = eLpNormEssSup f μ :=
        eLpNorm_exponent_top (Lp.aestronglyMeasurable f)
      filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with ω hω
      simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
        Lp.norm_def, htop] using ENNReal.toReal_mono (htop ▸ Lp.eLpNorm_ne_top f) hω
    have hu₁_ae : (fun ω ↦ |h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) u₁ ω|) =ᵐ[μ]
        fun ω ↦ |h.val ω| := by
      filter_upwards [AEEqFun.coeFn_const Ω (1 : ℝ)] with ω hω
      dsimp only [u₁]
      rw [KoetheFunctionSpace.toAEEqFun_constOne, hω, Function.const_apply, mul_one]
    have hu₁_int : ‖h.mulOp u₁‖ = ∫ ω, |h.val ω| ∂μ :=
      (norm_mulOp_apply_eq_integral_abs h u₁).trans (integral_congr_ae hu₁_ae)
    rw [norm_mulOp_apply_eq_integral_abs, hu₁_int, ← integral_mul_const]
    have hint_val : Integrable (fun ω ↦ |h.val ω|) μ :=
      (integrable_abs_mul h u₁).congr hu₁_ae
    refine integral_mono_ae (integrable_abs_mul h f) (hint_val.mul_const ‖f‖) ?_
    filter_upwards [hf_ae] with ω hω
    rw [KoetheFunctionSpace.toAEEqFun_lp, abs_mul]
    exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)

/-- The `L⁰(μ)` class of `lpTopEquivLpOne μ h` equals `h.val`. -/
@[simp, grind =] theorem coe_lpTopEquivLpOne (h : AssociateSpace μ (Lp ℝ ∞ μ)) :
    (lpTopEquivLpOne μ h : Ω →ₘ[μ] ℝ) = h.val :=
  MultiplierSpace.toAEEqFun_mulOp_constOne h

/-- The `L⁰(μ)` class of `(lpTopEquivLpOne μ).symm g` equals `(g : Ω →ₘ[μ] ℝ)`. -/
@[simp, grind =] theorem val_lpTopEquivLpOne_symm (g : Lp ℝ 1 μ) :
    ((lpTopEquivLpOne μ).symm g).val = (g : Ω →ₘ[μ] ℝ) :=
  MultiplierSpace.val_ofLpHolder _ g

end ArbitraryMeasure

section FiniteMeasureLp
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Over a finite measure space `(Ω, μ)`, for `1 ≤ p < ∞` and `1 ≤ q ≤ ∞` satisfying
`1 = p⁻¹ + q⁻¹`, `AssociateSpace μ (Lp ℝ p μ)` is linearly isometric to `Lp ℝ q μ`. -/
def lpEquivLp (hp : p ≠ ∞) (hpq : 1 = p⁻¹ + q⁻¹) :
    AssociateSpace μ (Lp ℝ p μ) ≃ₗᵢ[ℝ] Lp ℝ q μ :=
  MultiplierSpace.lpEquivLp hp (Fact.out : 1 ≤ p) (by simpa only [inv_one] using hpq)

/-- The `L⁰(μ)` class of `lpEquivLp hp hpq h` equals `h.val`. -/
@[simp, grind =] theorem coe_lpEquivLp (hp : p ≠ ∞) (hpq : 1 = p⁻¹ + q⁻¹)
    (h : AssociateSpace μ (Lp ℝ p μ)) :
    (lpEquivLp hp hpq h : Ω →ₘ[μ] ℝ) = h.val :=
  MultiplierSpace.coe_lpEquivLp hp (Fact.out : 1 ≤ p) (by simpa only [inv_one] using hpq) h

/-- The `L⁰(μ)` class of `(lpEquivLp hp hpq).symm g` equals `(g : Ω →ₘ[μ] ℝ)`. -/
@[simp, grind =] theorem val_lpEquivLp_symm (hp : p ≠ ∞) (hpq : 1 = p⁻¹ + q⁻¹) (g : Lp ℝ q μ) :
    ((lpEquivLp hp hpq).symm g).val = (g : Ω →ₘ[μ] ℝ) :=
  MultiplierSpace.val_lpEquivLp_symm hp (Fact.out : 1 ≤ p) (by simpa only [inv_one] using hpq) g

end FiniteMeasureLp

/-- **Positive concrete witness on `([0, 1], dx)`**: for `μ₀ = volume.restrict (Set.Icc 0 1)`,
`AssociateSpace μ₀ (Lp ℝ 2 μ₀)` is a nontrivial Banach function space with the isometric Fatou
property, and `lorentzLuxemburgEquiv μ₀ (Lp ℝ 2 μ₀)` maps the unit constant `1` to an element of
second-associate norm `1`. -/
theorem nontrivial_and_lorentzLuxemburg_lp_two_Icc :
    Nontrivial (AssociateSpace ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
      IsBanachFunctionSpace ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (AssociateSpace ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
          (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
      HasIsometricFatouProperty ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (AssociateSpace ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
          (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))) ∧
      ‖lorentzLuxemburgEquiv ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
        (KoetheFunctionSpace.constOne ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
          (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))))‖ = 1 := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hfin : Fact ((volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) < ∞) := ⟨measure_Icc_lt_top⟩
  obtain ⟨hnt, hbfs, hfatou, -⟩ := MultiplierSpace.nontrivial_and_subsingleton_lp_Icc
  refine ⟨hnt, hbfs, hfatou, ?_⟩
  rw [(lorentzLuxemburgEquiv μ₀ (Lp ℝ 2 μ₀)).norm_map]
  have hu : KoetheFunctionSpace.constOne μ₀ (Lp ℝ 2 μ₀) =
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ₀ Set.univ) (1 : ℝ) := by
    apply KoetheFunctionSpace.ext (μ := μ₀)
    rw [KoetheFunctionSpace.toAEEqFun_constOne, KoetheFunctionSpace.toAEEqFun_lp]
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_const ℝ (1 : ℝ),
      indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top μ₀ Set.univ) (c := (1 : ℝ))] with ω h1 h2
    rw [h1, h2]; simp
  rw [hu, norm_indicatorConstLp (by norm_num) (by norm_num)]
  have hμ₀ : μ₀.real Set.univ = 1 := by
    dsimp only [μ₀]; rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  rw [hμ₀]; norm_num

/-- **Sharpness of finite-measure integrability**: although `Lp ℝ ∞ (volume : Measure ℝ)` is a
Banach function space with the isometric Fatou property over `(ℝ, volume)`, its associate space
`AssociateSpace volume (Lp ℝ ∞ volume)` is not a Banach function space (`1 ∉ L¹(ℝ)`). -/
theorem not_isBanachFunctionSpace_associateSpace_lp_top_real :
    ¬ IsBanachFunctionSpace (volume : Measure ℝ)
      (AssociateSpace (volume : Measure ℝ) (Lp ℝ ∞ (volume : Measure ℝ))) := by
  intro hbfs
  let μR : Measure ℝ := volume
  apply not_isBanachFunctionSpace_lp_one_real
  rw [isBanachFunctionSpace_iff]
  refine ⟨lpTopEquivLpOne μR
    (KoetheFunctionSpace.constOne μR (AssociateSpace μR (Lp ℝ ∞ μR))), ?_⟩
  rw [KoetheFunctionSpace.toAEEqFun_lp, coe_lpTopEquivLpOne]
  exact KoetheFunctionSpace.toAEEqFun_constOne (μ := μR) (X := AssociateSpace μR (Lp ℝ ∞ μR))

end LebesgueAndWitnesses

end AssociateSpace

end MeasureTheory
