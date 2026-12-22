module

public import PaperLib.Analysis.EllipticBoundaryContinuity.ContinuousRepresentative
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Formal Adjoint Ellipticity, Low-Dimensional Solvability, and Pointwise Comparison

This module develops the formal adjoint coefficient field `adjointMatrixField` for divergence-form
elliptic operators, proves adjoint ellipticity/measurability invariance, zero-drift transposition,
and Green's duality identity, establishes `L^p(Ω, μ)` (`p ≥ 6/5`, `1 ≤ n ≤ 3`) and 1D
`L^1((a₀, b₀))` Lax--Milgram solvability with continuous zero-boundary representatives, and proves
global pointwise comparison and maximum principles on `ℝ^n`.

## Main declarations

* `TauCeti.PDE.adjointMatrixField`: pointwise transpose `(a x)ᵀ` of `a : X → Matrix n n ℝ`, with
  `@[simp, grind =]` API, and 2D symmetric and nonsymmetric uniformly elliptic witnesses.
* `TauCeti.PDE.uniformlyEllipticOn_adjointMatrixField_iff`,
  `TauCeti.PDE.aestronglyMeasurable_adjointMatrixField_iff`,
  `TauCeti.PDE.energyFormH1_adjointMatrixField_zero_drift`,
  `TauCeti.PDE.setIntegral_mul_value_eq_of_adjointMatrixField`: adjoint invariance, zero-drift
  energy transposition, and Green's duality identity `∫_Ω g u dμ = ∫_Ω f p dμ`.
* `TauCeti.PDE.UniformlyEllipticOn.exists_constant_low_dim_dirichlet`,
  `TauCeti.PDE.UniformlyEllipticOn.existsUnique_energyFormH1_eq_of_card_le_three`: quantitative
  `W_0^{1,2}` bounds and unique solvability for `f ∈ L^p(Ω, μ)` (`p ≥ 6/5`, `1 ≤ n ≤ 3`).
* `TauCeti.PDE.intervalEnergyForm`, `TauCeti.PDE.exists_constant_interval_dirichlet_L1`,
  `TauCeti.PDE.existsUnique_intervalEnergyForm_eq_setIntegral_of_integrableOn`: 1D `L^1((a₀, b₀))`
  Dirichlet solvability, continuous zero-boundary representative, and `dirichletSupNorm` bound.
* `TauCeti.PDE.UniformlyEllipticOn.isContinuousRepresentative_le_of_energyFormH1_le`,
  `TauCeti.PDE.UniformlyEllipticOn.isContinuousRepresentative_le_of_ae_le_bounded`,
  `TauCeti.PDE.UniformlyEllipticOn.isContinuousRepresentative_nonneg_of_ae_nonneg_bounded`,
  `TauCeti.PDE.UniformlyEllipticOn.isContinuousRepresentative_le_of_ae_le_memLp`,
  `TauCeti.PDE.UniformlyEllipticOn.isContinuousRepresentative_nonneg_of_ae_nonneg_memLp`:
  global pointwise comparison and nonnegativity on `ℝ^n`.
-/
public section

noncomputable section

open _root_.MeasureTheory Set Filter TopologicalSpace Matrix Module
open scoped Distributions ENNReal NNReal InnerProductSpace Topology

namespace TauCeti.PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

/-! ### 1. Formal adjoint coefficient matrix field -/

section AdjointMatrixField

variable {X n : Type*}

/-- The formal adjoint coefficient matrix field `a^*(x) := (a x)ᵀ` of a matrix-valued coefficient
field `a : X → Matrix n n ℝ`, defined by pointwise matrix transposition. -/
def adjointMatrixField (a : X → Matrix n n ℝ) (x : X) : Matrix n n ℝ := (a x)ᵀ

/-- Pointwise evaluation of `TauCeti.PDE.adjointMatrixField`: `adjointMatrixField a x = (a x)ᵀ`. -/
@[simp, grind =]
theorem adjointMatrixField_apply (a : X → Matrix n n ℝ) (x : X) :
    adjointMatrixField a x = (a x)ᵀ := by rfl

/-- Matrix entry evaluation of `TauCeti.PDE.adjointMatrixField`: the `(i, j)` entry of
`adjointMatrixField a x` is `a x j i`. -/
@[simp, grind =]
theorem adjointMatrixField_entry (a : X → Matrix n n ℝ) (x : X) (i j : n) :
    adjointMatrixField a x i j = a x j i := by rfl

/-- Taking the formal adjoint coefficient field twice recovers the original matrix field. -/
@[simp, grind =]
theorem adjointMatrixField_adjointMatrixField (a : X → Matrix n n ℝ) :
    adjointMatrixField (adjointMatrixField a) = a := by ext; rfl

/-- The constant identity matrix field is fixed by `TauCeti.PDE.adjointMatrixField`. -/
@[simp]
theorem adjointMatrixField_const_one (X : Type*) (n : Type*) [DecidableEq n] :
    adjointMatrixField (fun _ : X ↦ (1 : Matrix n n ℝ)) = fun _ ↦ 1 := by
  ext; simp [adjointMatrixField, Matrix.one_apply, eq_comm]

/-- Nontrivial 2D positive symmetry witness: the constant identity matrix field on
`EuclideanSpace ℝ (Fin 2)` is uniformly `(1, 1)`-elliptic and fixed by `adjointMatrixField`. -/
theorem exists_symmetric_adjointMatrixField_fin_two :
    ∃ a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ,
      UniformlyEllipticOn Set.univ a 1 1 ∧ adjointMatrixField a = a :=
  ⟨fun _ ↦ 1, uniformlyEllipticOn_const_one_one Set.univ,
    adjointMatrixField_const_one (EuclideanSpace ℝ (Fin 2)) (Fin 2)⟩

/-- Nontrivial 2D nonsymmetric witness: the constant rotation-dilation field `[[1, 1], [-1, 1]]`
on `EuclideanSpace ℝ (Fin 2)` is uniformly `(1, 2)`-elliptic with `adjointMatrixField a ≠ a`. -/
theorem exists_nonsymmetric_uniformlyEllipticOn_adjointMatrixField_fin_two :
    ∃ a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ,
      UniformlyEllipticOn Set.univ a 1 2 ∧ adjointMatrixField a ≠ a := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 then 1 else -1
  refine ⟨fun _ ↦ A, UniformlyEllipticOn.of_bounds zero_lt_one (by norm_num)
    (fun _ _ ξ ↦ ?_) (fun _ _ η ξ ↦ ?_), fun h ↦ ?_⟩
  · rw [Matrix.toQuadraticForm'_apply, EuclideanSpace.real_norm_sq_eq]
    simp [A, Fin.sum_univ_two, Matrix.mulVec, dotProduct, sq]; ring_nf; exact le_rfl
  · have hvec : ‖(WithLp.toLp 2 (A *ᵥ ξ) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 * ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [A, Fin.sum_univ_two, Matrix.mulVec, dotProduct, sq]; ring
    have hcs : |η ⬝ᵥ (A *ᵥ ξ)| ≤ ‖η‖ * ‖(WithLp.toLp 2 (A *ᵥ ξ) : EuclideanSpace ℝ (Fin 2))‖ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        abs_real_inner_le_norm η (WithLp.toLp 2 (A *ᵥ ξ))
    have hnorm : ‖(WithLp.toLp 2 (A *ᵥ ξ) : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 * ‖ξ‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ ξ) : EuclideanSpace ℝ (Fin 2)), norm_nonneg ξ]
    nlinarith [norm_nonneg η]
  · have h01 := congrArg (fun f ↦ f 0 0 1) h; simp [A] at h01; norm_num at h01

end AdjointMatrixField

/-! ### 2. Adjoint invariance and Green's primal-adjoint duality -/

section AdjointDuality

/-- Uniform `(λ, Λ)`-ellipticity on `S` is invariant under passing to the formal adjoint
coefficient field `adjointMatrixField a`. -/
@[simp, grind =]
theorem uniformlyEllipticOn_adjointMatrixField_iff {X n : Type*} [Fintype n] [DecidableEq n]
    {S : Set X} {a : X → Matrix n n ℝ} {lam Lam : ℝ} :
    UniformlyEllipticOn S (adjointMatrixField a) lam Lam ↔ UniformlyEllipticOn S a lam Lam :=
  ⟨fun h ↦ h.transpose.congr fun x _ ↦ Matrix.transpose_transpose (a x), fun h ↦ h.transpose⟩

/-- Almost-everywhere strong measurability is invariant under passing to the formal adjoint
coefficient field `adjointMatrixField a`. -/
@[simp, grind =]
theorem aestronglyMeasurable_adjointMatrixField_iff {X n : Type*} [MeasurableSpace X]
    {ν : Measure X} {a : X → Matrix n n ℝ} :
    AEStronglyMeasurable (adjointMatrixField a) ν ↔ AEStronglyMeasurable a ν :=
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ Mᵀ) := continuous_id.matrix_transpose
  ⟨fun h ↦ by simpa only [adjointMatrixField_apply, Matrix.transpose_transpose] using
    hcont.comp_aestronglyMeasurable h, fun h ↦ hcont.comp_aestronglyMeasurable h⟩

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- Zero-drift Sobolev energy transposition identity: replacing `a` by `adjointMatrixField a`
swaps the two Sobolev arguments `u, v ∈ W^{1,2}(Ω, μ)`. -/
theorem energyFormH1_adjointMatrixField_zero_drift
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι → ℝ) (u v : W1p mu Omega 2) :
    energyFormH1 (adjointMatrixField a) 0 c v u = energyFormH1 a 0 c u v := by
  classical
  rw [energyFormH1_def, energyFormH1_def]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simpa only [adjointMatrixField_apply, Pi.zero_apply] using
      energyIntegrand_zero_drift_transpose_apply (a x) (c x) (jetField v x) (jetField u x))

/-- Green's primal-adjoint duality identity: if `u, p ∈ W_0^{1,2}(Ω, μ)` solve the primal (`f`)
and adjoint (`g`) Dirichlet equations, then `∫_Ω g u dμ = ∫_Ω f p dμ`. -/
theorem setIntegral_mul_value_eq_of_adjointMatrixField
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f g : EuclideanSpace ℝ ι → ℝ} {u p : W1p0 mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hp : ∀ v : W1p0 mu Omega 2,
      energyFormH1 (adjointMatrixField a) 0 c (p : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ∫ x in Omega, g x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∫ x in Omega, g x * W1p.value (u : W1p mu Omega 2) x ∂mu =
      ∫ x in Omega, f x * W1p.value (p : W1p mu Omega 2) x ∂mu := by
  rw [← hp u, energyFormH1_adjointMatrixField_zero_drift, hu p]

end AdjointDuality

/-! ### 3. Low-dimensional `L^p` (`1 ≤ n ≤ 3`, `p ≥ 6/5`) and 1D `L^1` solvability -/

section LowDimSolvability

section AbstractLowDim

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}

private lemma exists_eLpNorm_six_le_mul_enorm_gradient [Nontrivial E]
    (hdim : finrank ℝ E ≤ 3) (hOmega : mu Omega ≠ ∞) :
    ∃ S : ℝ≥0, ∀ v : W1p0 mu Omega 2,
      eLpNorm (W1p.value (v : W1p mu Omega 2)) 6 (mu.restrict Omega) ≤
        S * ‖W1p.gradient (v : W1p mu Omega 2)‖ₑ := by
  rcases lt_or_eq_of_le hdim with hlt3 | heq3
  · have hδn : (2 : ℝ≥0∞).toReal⁻¹ - ((6 : ℝ≥0) : ℝ)⁻¹ < (finrank ℝ E : ℝ)⁻¹ := by
      have hle2 : (finrank ℝ E : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hlt3
      have hinv : (2 : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹ :=
        inv_anti₀ (by exact_mod_cast finrank_pos (R := ℝ) (M := E)) hle2
      have hval : (2 : ℝ≥0∞).toReal⁻¹ - ((6 : ℝ≥0) : ℝ)⁻¹ = (3 : ℝ)⁻¹ := by norm_num
      linarith
    obtain ⟨C, hC, hle⟩ : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ v : W1p0 mu Omega 2,
        eLpNorm (W1p.value (v : W1p mu Omega 2)) 6 (mu.restrict Omega) ≤
          C * ‖W1p.gradient (v : W1p mu Omega 2)‖ₑ :=
      ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hδn.le) hOmega), fun v ↦
        W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
          hOmega (by norm_num) rfl hδn v.property⟩
    exact ⟨C.toNNReal, fun v ↦ (ENNReal.coe_toNNReal hC).symm ▸ hle v⟩
  · have hexp : (6 : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [heq3, show (6 : ℝ≥0∞) = (6 : ℝ≥0) by rfl, show ((3 : ℕ) : ℝ≥0∞) = (3 : ℝ≥0) by rfl,
        show (2 : ℝ≥0∞) = (2 : ℝ≥0) by rfl, ← ENNReal.coe_inv (by norm_num),
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
      exact_mod_cast (by norm_num : (6 : ℝ≥0)⁻¹ + (3 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹)
    exact ⟨SNormLESNormFDerivOfEqConst ℝ mu (2 : ℝ≥0∞).toReal, fun v ↦
      W1p.eLpNorm_value_le_mul_enorm_gradient (by norm_num) hexp v.property⟩

private def setIntegralValueCLM (f : E → ℝ) (B : ℝ)
    (hint : ∀ v : W1p0 mu Omega 2,
      Integrable (fun x ↦ f x * W1p.value (v : W1p mu Omega 2) x) (mu.restrict Omega))
    (hbound : ∀ v : W1p0 mu Omega 2,
      ‖∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu‖ ≤ B * ‖v‖) :
    StrongDual ℝ (W1p0 mu Omega 2) :=
  LinearMap.mkContinuous
    { toFun v := ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu
      map_add' u v := by
        simp only [Submodule.coe_add, ← integral_add (hint u) (hint v)]
        refine integral_congr_ae ?_
        filter_upwards [W1p.value_add_ae (u : W1p mu Omega 2) (v : W1p mu Omega 2)] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' c u := by
        simp only [RingHom.id_apply, Submodule.coe_smul, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [W1p.value_smul_ae c (u : W1p mu Omega 2)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
    B hbound

private lemma exists_strongDual_of_memLp_six_div_five_le [Nontrivial E]
    (hdim : finrank ℝ E ≤ 3) (hOmega : mu Omega ≠ ∞) {p : ℝ≥0∞} (hp : (6 / 5 : ℝ≥0∞) ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : E → ℝ}, MemLp f p (mu.restrict Omega) →
      ∃ ℓ : StrongDual ℝ (W1p0 mu Omega 2),
        ‖ℓ‖ ≤ K * (eLpNorm f p (mu.restrict Omega)).toReal ∧
        ∀ v : W1p0 mu Omega 2,
          ℓ v = ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  set ν := mu.restrict (Omega : Set E)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hOmega
  obtain ⟨S, hS⟩ := exists_eLpNorm_six_le_mul_enorm_gradient hdim hOmega
  set M_exp : ℝ := ((ν univ) ^ (1 / ((6 / 5 : ℝ≥0) : ℝ≥0∞).toReal - 1 / p.toReal)).toReal
  set K : ℝ := M_exp * (S : ℝ) + 1
  have hp65 : ((6 / 5 : ℝ≥0) : ℝ≥0∞) ≤ p := by simpa [ENNReal.coe_div] using hp
  have : ENNReal.HolderTriple ((6 / 5 : ℝ≥0) : ℝ≥0∞) ((6 : ℝ≥0) : ℝ≥0∞) 1 := ⟨by
    rw [inv_one, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (6 / 5 : ℝ≥0)⁻¹ + (6 : ℝ≥0)⁻¹ = 1)⟩
  refine ⟨K, by positivity, fun {f} hf ↦ ?_⟩
  have hf65 : MemLp f (6 / 5 : ℝ≥0) ν := hf.mono_exponent hp65
  have hf65_norm : (eLpNorm f (6 / 5 : ℝ≥0) ν).toReal ≤ M_exp * (eLpNorm f p ν).toReal := by
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp65 hf.aestronglyMeasurable
    have hne : eLpNorm f p ν * ν univ ^ (1 / ((6 / 5 : ℝ≥0) : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ∞ := by
      refine ENNReal.mul_ne_top hf.eLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top ν univ))
      rcases eq_or_ne p ∞ with rfl | hpne
      · norm_num
      · exact sub_nonneg.2 (one_div_le_one_div_of_le (by norm_num) (ENNReal.toReal_mono hpne hp65))
    have htr := ENNReal.toReal_mono hne hle
    rwa [ENNReal.toReal_mul, mul_comm] at htr
  have hv6 : ∀ v : W1p0 mu Omega 2, MemLp (W1p.value (v : W1p mu Omega 2)) (6 : ℝ≥0) ν :=
    fun v ↦ (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
      ((hS v).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top))
  have hint : ∀ v : W1p0 mu Omega 2,
      Integrable (fun x ↦ f x * W1p.value (v : W1p mu Omega 2) x) ν := fun v ↦
    (hf65.integrable_mul (hv6 v)).congr (Eventually.of_forall fun _ ↦ rfl)
  have hbound : ∀ v : W1p0 mu Omega 2,
      ‖∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu‖ ≤
        (K * (eLpNorm f p ν).toReal) * ‖v‖ := by
    intro v
    have hhol :=
      TauCeti.MeasureTheory.norm_integral_smul_le_eLpNorm_mul_eLpNorm_mul_measureReal_rpow
      (r := 6 / 5) (s := 6) (by norm_num) (by norm_num) (by norm_num) hf65 (hv6 v)
      (measure_ne_top ν univ) (Eventually.of_forall fun x hx ↦ absurd (mem_univ x) hx)
    have hexp0 : (1 : ℝ) - ((6 / 5 : ℝ≥0) : ℝ)⁻¹ - ((6 : ℝ≥0) : ℝ)⁻¹ = 0 := by norm_num
    rw [hexp0, Real.rpow_zero, mul_one] at hhol
    have hv_norm : (eLpNorm (W1p.value (v : W1p mu Omega 2)) (6 : ℝ≥0) ν).toReal ≤
        (S : ℝ) * ‖v‖ := by
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) (hS v)
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at htr
      exact htr.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le _) S.coe_nonneg)
    have h1 : ‖∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu‖ ≤
        (eLpNorm f (6 / 5 : ℝ≥0) ν).toReal *
          (eLpNorm (W1p.value (v : W1p mu Omega 2)) (6 : ℝ≥0) ν).toReal := by
      simpa [ν, smul_eq_mul] using hhol
    have h2 := h1.trans (mul_le_mul hf65_norm hv_norm ENNReal.toReal_nonneg (by positivity))
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm f p ν), norm_nonneg v]
  refine ⟨setIntegralValueCLM f (K * (eLpNorm f p ν).toReal) hint hbound, ?_, fun _ ↦ rfl⟩
  exact LinearMap.mkContinuous_norm_le _ (by positivity) hbound

end AbstractLowDim

private lemma memLp_energyIntegrand_zero_drift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι → ℝ} {lam Lam gamma : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) :
    MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) (c x)) ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_bounds (b := 0) (beta := 0) hell.upper_nonneg ha
    aestronglyMeasurable_const hc (fun _x hx eta xi ↦ hell.upper_bound hx eta xi)
    (fun _ _ ↦ by simp) hc_bound

private lemma exists_poincare_coercive_zero_drift {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} (hOmega : mu Omega ≠ ∞) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Lam gamma : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {c : EuclideanSpace ℝ ι → ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      ∀ w : W1p0 mu Omega 2,
        c₀ * ‖w‖ ^ 2 ≤ energyFormH1 a 0 c (w : W1p mu Omega 2) (w : W1p mu Omega 2) := by
  have hfin : finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  obtain ⟨P, hPfin, hP⟩ : ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ v : W1p0 mu Omega 2,
      eLpNorm (W1p.value (v : W1p mu Omega 2)) 2 (mu.restrict Omega) ≤
        P * ‖W1p.gradient (v : W1p mu Omega 2)‖ₑ :=
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hfin, sub_zero]; positivity) hOmega), fun v ↦
      W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (p := (2 : ℝ≥0∞)) hOmega
        (q := (2 : ℝ≥0)) (by norm_num) (by simp) (by rw [hfin]; positivity) v.property⟩
  have hPR : ∀ v : W1p0 mu Omega 2,
      ‖W1p.value (v : W1p mu Omega 2)‖ ≤ P.toReal * ‖W1p.gradient (v : W1p mu Omega 2)‖ :=
    fun v ↦ by
    simpa [ENNReal.toReal_mul, ← Lp.norm_def] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hPfin eNorm_ne_top) (hP v)
  exact ⟨lam / (P.toReal ^ 2 + 1), by positivity, fun hell ha hc hc_bound hc_nonneg w ↦
    hell.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0) ha hc
      (fun _ _ ↦ rfl) hc_bound hc_nonneg (hPR w)⟩

private lemma norm_le_of_coercive_apply_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {c₀ M : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M)
    {u : V} (hlow : c₀ * ‖u‖ ^ 2 ≤ B u u) {ℓ : StrongDual ℝ V} (hℓ_norm : ‖ℓ‖ ≤ M)
    (heq : B u u = ℓ u) : ‖u‖ ≤ (M / c₀) := by
  have hkey : c₀ * ‖u‖ ^ 2 ≤ M * ‖u‖ :=
    (hlow.trans_eq heq).trans ((Real.le_norm_self _).trans
      ((ℓ.le_opNorm u).trans (mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg u))))
  rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hpos
  · exact h0.symm ▸ div_nonneg hM hc₀.le
  · rw [le_div_iff₀ hc₀]; nlinarith

section LowDimEuclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- Quantitative low-dimensional (`1 ≤ n ≤ 3`, `p ≥ 6/5`) Lax--Milgram solvability with uniform
a priori `W_0^{1,2}(Ω, μ)` norm constant `C > 0` independent of `a`, `c`, and `f`. -/
theorem UniformlyEllipticOn.exists_constant_low_dim_dirichlet
    (hcard : Fintype.card ι ≤ 3) (hOmega : mu Omega ≠ ∞)
    {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : (6 / 5 : ℝ≥0∞) ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Lam gamma : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {c f : EuclideanSpace ℝ ι → ℝ},
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
        AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable c (mu.restrict Omega) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) → MemLp f p (mu.restrict Omega) →
        ∃ u : W1p0 mu Omega 2,
          (∀ v : W1p0 mu Omega 2,
            energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
              ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
          (∀ w : W1p0 mu Omega 2,
            (∀ v : W1p0 mu Omega 2,
              energyFormH1 a 0 c (w : W1p mu Omega 2) (v : W1p mu Omega 2) =
                ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) → w = u) ∧
          ‖u‖ ≤ C * (eLpNorm f p (mu.restrict Omega)).toReal := by
  have hdim : finrank ℝ (EuclideanSpace ℝ ι) ≤ 3 := finrank_euclideanSpace.trans_le hcard
  obtain ⟨c₀, hc₀, hlower⟩ := exists_poincare_coercive_zero_drift hOmega hlam
  obtain ⟨K, hK, hdual⟩ := exists_strongDual_of_memLp_six_div_five_le hdim hOmega hp
  refine ⟨K / c₀, div_pos hK hc₀, fun {Lam gamma a c f} hell ha hc hc_bound hc_nonneg hf ↦ ?_⟩
  have hcoeff := memLp_energyIntegrand_zero_drift hell ha hc hc_bound
  have hcoer : IsCoercive (energyFormH1L0 hcoeff) :=
    isCoercive_energyFormH1L0 hcoeff hc₀ (hlower hell ha hc hc_bound hc_nonneg)
  obtain ⟨ℓ, hℓ_norm, hℓ⟩ := hdual hf
  obtain ⟨u, hu, huniq⟩ := hcoer.existsUnique_forall_eq ℓ
  refine ⟨u, fun v ↦ ?_, fun w hw ↦ huniq w fun v ↦ ?_, ?_⟩
  · rw [← energyFormH1L0_apply hcoeff, hu v, hℓ v]
  · rw [energyFormH1L0_apply hcoeff, hw v, hℓ v]
  · exact (norm_le_of_coercive_apply_eq hc₀ (by positivity) ((hlower hell ha hc hc_bound hc_nonneg
      u).trans_eq (energyFormH1L0_apply hcoeff u u).symm) hℓ_norm (hu u)).trans_eq (by ring)

/-- Unique weak Dirichlet solvability in dimensions `1 ≤ n ≤ 3` for `f ∈ L^p(Ω, μ)` (`p ≥ 6/5`,
including critical `p = 6/5` at `n = 3` and `p = ∞`) on any finite-measure open `Ω`. -/
theorem UniformlyEllipticOn.existsUnique_energyFormH1_eq_of_card_le_three
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f : EuclideanSpace ℝ ι → ℝ}
    {lam Lam gamma : ℝ} {p : ℝ≥0∞} (hcard : Fintype.card ι ≤ 3)
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x)
    (hOmega : mu Omega ≠ ∞) (hp : (6 / 5 : ℝ≥0∞) ≤ p) (hf : MemLp f p (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  obtain ⟨_, -, hmain⟩ := UniformlyEllipticOn.exists_constant_low_dim_dirichlet hcard hOmega
    hell.pos hp
  rcases hmain hell ha hc hc_bound hc_nonneg hf with ⟨u, hu, huniq, -⟩; exact ⟨u, hu, huniq⟩

/-- Bounded-domain specialization of low-dimensional `L^p` (`p ≥ 6/5`, `1 ≤ n ≤ 3`) weak Dirichlet
solvability. -/
theorem UniformlyEllipticOn.existsUnique_energyFormH1_eq_of_card_le_three_isBounded
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c f : EuclideanSpace ℝ ι → ℝ}
    {lam Lam gamma : ℝ} {p : ℝ≥0∞} (hcard : Fintype.card ι ≤ 3)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x)
    (hp : (6 / 5 : ℝ≥0∞) ≤ p) (hf : MemLp f p (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu :=
  hell.existsUnique_energyFormH1_eq_of_card_le_three hcard ha hc hc_bound
    hc_nonneg hb.measure_lt_top.ne hp hf

end LowDimEuclidean

/-! ### 4. One-dimensional `L^1((a₀, b₀))` Dirichlet solvability and continuous representative -/

section IntervalDirichlet

variable {a₀ b₀ : ℝ}

/-- One-dimensional zero-drift divergence-form bilinear energy form
`∫_{a₀}^{b₀} (a(x) u'(x) v'(x) + c(x) u(x) v(x)) dx` on `W^{1,2}((a₀, b₀))`. -/
def intervalEnergyForm (a c : ℝ → ℝ) (a₀ b₀ : ℝ)
    (u v : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) : ℝ :=
  ∫ x in Ioo a₀ b₀,
    (a x * W1p.gradient u x * W1p.gradient v x + c x * W1p.value u x * W1p.value v x)

/-- Pointwise evaluation of the one-dimensional bilinear energy form
`TauCeti.PDE.intervalEnergyForm`. -/
@[simp, grind =]
theorem intervalEnergyForm_apply (a c : ℝ → ℝ) (a₀ b₀ : ℝ)
    (u v : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) :
    intervalEnergyForm a c a₀ b₀ u v = ∫ x in Ioo a₀ b₀,
      (a x * W1p.gradient u x * W1p.gradient v x + c x * W1p.value u x * W1p.value v x) := by rfl


private lemma norm_value_le_mul_norm_gradient_Ioo (hab : a₀ < b₀)
    (v : W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) :
    ‖W1p.value (v : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2)‖ ≤
      ((b₀ - a₀) / Real.sqrt 2) *
        ‖W1p.gradient (v : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2)‖ := by
  obtain ⟨vc, hrep, -, hsup⟩ := W1p0.exists_isContinuousRepresentative_Ioo hab v
  let v1 : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 := v
  have hrep' := (W1p0.isContinuousRepresentative_iff).1 hrep
  have hbdd := (Metric.isBounded_Ioo a₀ b₀).isCompact_closure.bddAbove_image
    hrep.continuous.abs.continuousOn
  set M := closureSupNorm (Ioo a₀ b₀) vc
  have hM0 : 0 ≤ M := closureSupNorm_nonneg _ _
  have hae : ∀ᵐ x ∂volume.restrict (Ioo a₀ b₀), W1p.value v1 x ^ 2 ≤ M ^ 2 := by
    filter_upwards [hrep'.2.2.symm, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    have habs : |W1p.value v1 x| ≤ M := hx ▸ abs_le_closureSupNorm hbdd (subset_closure hxI)
    nlinarith [abs_le.mp habs, hM0]
  have : IsFiniteMeasure (volume.restrict (Ioo a₀ b₀)) := Real.isFiniteMeasure_restrict_Ioo a₀ b₀
  have hsq : ‖W1p.value v1‖ ^ 2 ≤ (b₀ - a₀) * M ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    exact (integral_mono_ae (Lp.memLp (W1p.value v1)).integrable_sq (integrable_const _)
      hae).trans_eq (by
        rw [setIntegral_const, Opens.coe_mk, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul])
  have hM_sq : M ^ 2 ≤ ((b₀ - a₀) / 2) * ‖W1p.gradient v1‖ ^ 2 := by
    have h1 := mul_self_le_mul_self hM0 hsup
    have h2 : (Real.sqrt ((b₀ - a₀) / 2) * ‖W1p.gradient v1‖) ^ 2 =
        ((b₀ - a₀) / 2) * ‖W1p.gradient v1‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  have h3 : (((b₀ - a₀) / Real.sqrt 2) * ‖W1p.gradient v1‖) ^ 2 =
      (b₀ - a₀) * (((b₀ - a₀) / 2) * ‖W1p.gradient v1‖ ^ 2) := by
    rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]; ring
  have htot := hsq.trans ((mul_le_mul_of_nonneg_left hM_sq (sub_pos.2 hab).le).trans_eq h3.symm)
  have hrhs0 : 0 ≤ ((b₀ - a₀) / Real.sqrt 2) * ‖W1p.gradient v1‖ :=
    mul_nonneg (div_nonneg (sub_pos.2 hab).le (Real.sqrt_nonneg _)) (norm_nonneg _)
  nlinarith [norm_nonneg (W1p.value v1)]

private lemma integrable_intervalEnergyIntegrand {Lam gamma : ℝ} {a c : ℝ → ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (Ioo a₀ b₀)))
    (hc : AEStronglyMeasurable c (volume.restrict (Ioo a₀ b₀)))
    (ha_bound : ∀ x ∈ Ioo a₀ b₀, |a x| ≤ Lam) (hc_bound : ∀ x ∈ Ioo a₀ b₀, |c x| ≤ gamma)
    (u v : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) :
    Integrable (fun x ↦ a x * W1p.gradient u x * W1p.gradient v x +
      c x * W1p.value u x * W1p.value v x) (volume.restrict (Ioo a₀ b₀)) := by
  have hg_int : Integrable (fun x ↦ W1p.gradient u x * W1p.gradient v x)
      (volume.restrict (Ioo a₀ b₀)) :=
    ((Lp.memLp (W1p.gradient u)).integrable_mul
      (Lp.memLp (W1p.gradient v))).congr (.of_forall fun _ ↦ rfl)
  have hv_int : Integrable (fun x ↦ W1p.value u x * W1p.value v x)
      (volume.restrict (Ioo a₀ b₀)) :=
    ((Lp.memLp (W1p.value u)).integrable_mul
      (Lp.memLp (W1p.value v))).congr (.of_forall fun _ ↦ rfl)
  have h1 := hg_int.bdd_mul ha ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
    (Real.norm_eq_abs _).trans_le (ha_bound x hx))
  have h2 := hv_int.bdd_mul hc ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
    (Real.norm_eq_abs _).trans_le (hc_bound x hx))
  exact (h1.add h2).congr (.of_forall fun _ ↦ by simp only [Pi.add_apply, mul_assoc])

private lemma integral_norm_mul_norm_le_lp_two (f g : Lp ℝ 2 (volume.restrict (Ioo a₀ b₀))) :
    ∫ x in Ioo a₀ b₀, ‖f x‖ * ‖g x‖ ≤ ‖f‖ * ‖g‖ := by
  have hf_m : MemLp f (ENNReal.ofReal 2) (volume.restrict (Ioo a₀ b₀)) := by simpa using Lp.memLp f
  have hg_m : MemLp g (ENNReal.ofReal 2) (volume.restrict (Ioo a₀ b₀)) := by simpa using Lp.memLp g
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf_m hg_m
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  exact h.trans (mul_le_mul
    (Real.sqrt_le_iff.2 ⟨norm_nonneg f, (Lp.integral_norm_sq_eq_norm_sq f).le⟩)
    (Real.sqrt_le_iff.2 ⟨norm_nonneg g, (Lp.integral_norm_sq_eq_norm_sq g).le⟩)
    (Real.sqrt_nonneg _) (norm_nonneg f))

private def intervalEnergyFormRightₗ {Lam gamma : ℝ} {a c : ℝ → ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (Ioo a₀ b₀)))
    (hc : AEStronglyMeasurable c (volume.restrict (Ioo a₀ b₀)))
    (ha_bound : ∀ x ∈ Ioo a₀ b₀, |a x| ≤ Lam) (hc_bound : ∀ x ∈ Ioo a₀ b₀, |c x| ≤ gamma)
    (u : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) :
    W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 →ₗ[ℝ] ℝ where
  toFun v := ∫ x in Ioo a₀ b₀,
    (a x * W1p.gradient u x * W1p.gradient v x + c x * W1p.value u x * W1p.value v x)
  map_add' v w := by
    rw [← integral_add (integrable_intervalEnergyIntegrand ha hc ha_bound hc_bound u v)
      (integrable_intervalEnergyIntegrand ha hc ha_bound hc_bound u w)]
    refine integral_congr_ae ?_
    have hg : ⇑(W1p.gradient (v + w)) =ᵐ[volume.restrict (Ioo a₀ b₀)]
        ⇑(W1p.gradient v) + ⇑(W1p.gradient w) :=
      W1p.gradient_add_ae v w
    filter_upwards [hg, W1p.value_add_ae v w] with x hxg hxv
    rw [hxg, hxv, Pi.add_apply, Pi.add_apply]; ring
  map_smul' r v := by
    simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    have hg : ⇑(W1p.gradient (r • v)) =ᵐ[volume.restrict (Ioo a₀ b₀)] r • ⇑(W1p.gradient v) :=
      W1p.gradient_smul_ae r v
    refine integral_congr_ae ?_
    filter_upwards [hg, W1p.value_smul_ae r v] with x hxg hxv
    rw [hxg, hxv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

private def intervalEnergyFormL0 {Lam gamma : ℝ} {a c : ℝ → ℝ}
    (hLam : 0 ≤ Lam) (hgamma : 0 ≤ gamma)
    (ha : AEStronglyMeasurable a (volume.restrict (Ioo a₀ b₀)))
    (hc : AEStronglyMeasurable c (volume.restrict (Ioo a₀ b₀)))
    (ha_bound : ∀ x ∈ Ioo a₀ b₀, |a x| ≤ Lam) (hc_bound : ∀ x ∈ Ioo a₀ b₀, |c x| ≤ gamma) :
    W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 →L[ℝ]
      W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 →L[ℝ] ℝ := by
  let Ssub := (w1p0Submodule volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2).toSubmodule.subtype
  have hsymm : ∀ u v : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2,
      intervalEnergyFormRightₗ ha hc ha_bound hc_bound u v =
        intervalEnergyFormRightₗ ha hc ha_bound hc_bound v u := fun u v ↦
    integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  let B : W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 →ₗ[ℝ]
      W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 →ₗ[ℝ] ℝ :=
    { toFun u := (intervalEnergyFormRightₗ ha hc ha_bound hc_bound u).comp Ssub
      map_add' u w := by
        ext v
        change intervalEnergyFormRightₗ ha hc ha_bound hc_bound
          ((u + w : W1p0 _ _ 2) : W1p _ _ 2) v =
          intervalEnergyFormRightₗ ha hc ha_bound hc_bound u v +
            intervalEnergyFormRightₗ ha hc ha_bound hc_bound w v
        rw [hsymm _ v, hsymm u v, hsymm w v, Submodule.coe_add]
        exact (intervalEnergyFormRightₗ ha hc ha_bound hc_bound v).map_add u w
      map_smul' r u := by
        ext v
        change intervalEnergyFormRightₗ ha hc ha_bound hc_bound
          ((r • u : W1p0 _ _ 2) : W1p _ _ 2) v =
          r * intervalEnergyFormRightₗ ha hc ha_bound hc_bound u v
        rw [hsymm _ v, hsymm u v, Submodule.coe_smul]
        exact (intervalEnergyFormRightₗ ha hc ha_bound hc_bound v).map_smul r u }
  refine B.mkContinuous₂ (Lam + gamma) fun u v ↦ ?_
  let u1 : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 := u
  let v1 : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 := v
  have hg_int : Integrable (fun x ↦ ‖W1p.gradient u1 x‖ * ‖W1p.gradient v1 x‖)
      (volume.restrict (Ioo a₀ b₀)) :=
    ((Lp.memLp (W1p.gradient u1)).norm.integrable_mul
      (Lp.memLp (W1p.gradient v1)).norm).congr (.of_forall fun _ ↦ rfl)
  have hv_int : Integrable (fun x ↦ ‖W1p.value u1 x‖ * ‖W1p.value v1 x‖)
      (volume.restrict (Ioo a₀ b₀)) :=
    ((Lp.memLp (W1p.value u1)).norm.integrable_mul
      (Lp.memLp (W1p.value v1)).norm).congr (.of_forall fun _ ↦ rfl)
  have hint := integrable_intervalEnergyIntegrand ha hc ha_bound hc_bound u1 v1
  calc ‖B u v‖
      ≤ ∫ x in Ioo a₀ b₀, (Lam * (‖W1p.gradient u1 x‖ * ‖W1p.gradient v1 x‖) +
          gamma * (‖W1p.value u1 x‖ * ‖W1p.value v1 x‖)) := by
        refine (norm_integral_le_integral_norm _).trans
          (integral_mono_ae hint.norm ((hg_int.const_mul Lam).add (hv_int.const_mul gamma)) ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc] <;> simp only [Real.norm_eq_abs]
        · exact mul_le_mul_of_nonneg_right (ha_bound x hx) (by positivity)
        · exact mul_le_mul_of_nonneg_right (hc_bound x hx) (by positivity)
    _ = Lam * (∫ x in Ioo a₀ b₀, ‖W1p.gradient u1 x‖ * ‖W1p.gradient v1 x‖) +
          gamma * (∫ x in Ioo a₀ b₀, ‖W1p.value u1 x‖ * ‖W1p.value v1 x‖) := by
        rw [integral_add (hg_int.const_mul _) (hv_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ Lam * (‖u‖ * ‖v‖) + gamma * (‖u‖ * ‖v‖) :=
        add_le_add (mul_le_mul_of_nonneg_left
          ((integral_norm_mul_norm_le_lp_two _ _).trans (mul_le_mul (W1p.norm_gradient_le u1)
            (W1p.norm_gradient_le v1) (norm_nonneg _) (norm_nonneg _))) hLam)
          (mul_le_mul_of_nonneg_left
            ((integral_norm_mul_norm_le_lp_two _ _).trans (mul_le_mul (W1p.norm_value_le u1)
              (W1p.norm_value_le v1) (norm_nonneg _) (norm_nonneg _))) hgamma)
    _ = (Lam + gamma) * ‖u‖ * ‖v‖ := by ring

private lemma mul_norm_sq_le_intervalEnergyForm_self {lam Lam gamma : ℝ} (hab : a₀ < b₀)
    (hlam : 0 < lam) {a c : ℝ → ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (Ioo a₀ b₀)))
    (hc : AEStronglyMeasurable c (volume.restrict (Ioo a₀ b₀)))
    (ha_lower : ∀ x ∈ Ioo a₀ b₀, lam ≤ a x) (ha_upper : ∀ x ∈ Ioo a₀ b₀, a x ≤ Lam)
    (hc_nonneg : ∀ x ∈ Ioo a₀ b₀, 0 ≤ c x) (hc_upper : ∀ x ∈ Ioo a₀ b₀, c x ≤ gamma)
    (w : W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) :
    (lam / (((b₀ - a₀) / Real.sqrt 2) ^ 2 + 1)) * ‖w‖ ^ 2 ≤
      intervalEnergyForm a c a₀ b₀ w w := by
  let w1 : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2 := w
  have ha_abs : ∀ x ∈ Ioo a₀ b₀, |a x| ≤ Lam := fun x hx ↦
    abs_le.2 ⟨by linarith [hlam, ha_lower x hx, ha_upper x hx], ha_upper x hx⟩
  have hc_abs : ∀ x ∈ Ioo a₀ b₀, |c x| ≤ gamma := fun x hx ↦
    abs_le.2 ⟨by linarith [hc_nonneg x hx, hc_upper x hx], hc_upper x hx⟩
  have hgrad_le : lam * ‖W1p.gradient w1‖ ^ 2 ≤
      ∫ x in Ioo a₀ b₀, (a x * W1p.gradient w1 x * W1p.gradient w1 x +
        c x * W1p.value w1 x * W1p.value w1 x) := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
    refine integral_mono_ae
      (((memLp_two_iff_integrable_sq_norm
          (Lp.memLp (W1p.gradient w1)).aestronglyMeasurable).1
        (Lp.memLp (W1p.gradient w1))).const_mul lam)
      (integrable_intervalEnergyIntegrand ha hc ha_abs hc_abs w1 w1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1 : lam * ‖W1p.gradient w1 x‖ ^ 2 ≤ a x * W1p.gradient w1 x * W1p.gradient w1 x := by
      rw [Real.norm_eq_abs, sq_abs, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right (ha_lower x hx) (mul_self_nonneg _)
    have h2 : 0 ≤ c x * W1p.value w1 x * W1p.value w1 x := by
      rw [mul_assoc]; exact mul_nonneg (hc_nonneg x hx) (mul_self_nonneg _)
    linarith
  set P : ℝ := (b₀ - a₀) / Real.sqrt 2
  have hpoinc : ‖W1p.value w1‖ ^ 2 ≤ P ^ 2 * ‖W1p.gradient w1‖ ^ 2 := by
    have hsq := mul_self_le_mul_self (norm_nonneg _) (norm_value_le_mul_norm_gradient_Ioo hab w)
    nlinarith
  have hn : ‖w‖ ^ 2 = ‖W1p.value w1‖ ^ 2 + ‖W1p.gradient w1‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w1
  have hdiv : (lam / (P ^ 2 + 1)) * ‖w‖ ^ 2 ≤ lam * ‖W1p.gradient w1‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  exact hdiv.trans hgrad_le

private lemma exists_strongDual_Ioo_of_integrableOn (hab : a₀ < b₀) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a₀ b₀)) :
    ∃ ℓ : StrongDual ℝ (W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2),
      ‖ℓ‖ ≤ Real.sqrt ((b₀ - a₀) / 2) * (eLpNorm f 1 (volume.restrict (Ioo a₀ b₀))).toReal ∧
      ∀ v : W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2,
        ℓ v = ∫ x in Ioo a₀ b₀,
          f x * W1p.value (v : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) x := by
  have hb : Bornology.IsBounded (Ioo a₀ b₀) := Metric.isBounded_Ioo a₀ b₀
  have hf_mem : MemLp f 1 (volume.restrict (Ioo a₀ b₀)) := memLp_one_iff_integrable.2 hf
  have hint : ∀ v : W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2,
      Integrable (fun x ↦ f x * W1p.value (v : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) x)
        (volume.restrict (Ioo a₀ b₀)) := fun v ↦ by
    obtain ⟨_, hrep, -, -⟩ := W1p0.exists_isContinuousRepresentative_Ioo hab v
    exact ((hrep.memLp_top hb).integrable_mul hf_mem).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  set K := Real.sqrt ((b₀ - a₀) / 2) * (eLpNorm f 1 (volume.restrict (Ioo a₀ b₀))).toReal
  have hbound : ∀ v : W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2,
      ‖∫ x in Ioo a₀ b₀,
        f x * W1p.value (v : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) x‖ ≤ K * ‖v‖ := by
    intro v
    obtain ⟨vc, hrep, -, hsup⟩ := W1p0.exists_isContinuousRepresentative_Ioo hab v
    have hrep' := (W1p0.isContinuousRepresentative_iff).1 hrep
    have hbdd := hb.isCompact_closure.bddAbove_image hrep.continuous.abs.continuousOn
    set M := closureSupNorm (Ioo a₀ b₀) vc
    have hM_le : M ≤ Real.sqrt ((b₀ - a₀) / 2) * ‖v‖ :=
      hsup.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le _) (Real.sqrt_nonneg _))
    have hf_eq : ∫ x in Ioo a₀ b₀, ‖f x‖ =
        (eLpNorm f 1 (volume.restrict (Ioo a₀ b₀))).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hf,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hint v).norm
      (hf.norm.mul_const M) ?_).trans ?_)
    · filter_upwards [hrep'.2.2.symm, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [norm_mul, hx, Real.norm_eq_abs (vc x)]
      exact mul_le_mul_of_nonneg_left (abs_le_closureSupNorm hbdd (subset_closure hxI))
        (norm_nonneg _)
    · rw [integral_mul_const, hf_eq]
      nlinarith [ENNReal.toReal_nonneg (a := eLpNorm f 1 (volume.restrict (Ioo a₀ b₀)))]
  exact ⟨setIntegralValueCLM (Omega := ⟨Ioo a₀ b₀, isOpen_Ioo⟩) f K hint hbound,
    LinearMap.mkContinuous_norm_le _ (by positivity) hbound, fun _ ↦ rfl⟩

/-- Quantitative 1D `L^1((a₀, b₀))` Dirichlet solvability (`a₀ < b₀`, `0 < λ`): unique weak
solution `u ∈ W_0^{1,2}((a₀, b₀))`, unique continuous zero-boundary representative `uc : ℝ → ℝ`,
and `dirichletSupNorm u uc ≤ C * (eLpNorm f 1 (volume.restrict (Ioo a₀ b₀))).toReal`. -/
theorem exists_constant_interval_dirichlet_L1 (hab : a₀ < b₀) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Lam gamma : ℝ} {a c f : ℝ → ℝ},
        AEStronglyMeasurable a (volume.restrict (Ioo a₀ b₀)) →
        AEStronglyMeasurable c (volume.restrict (Ioo a₀ b₀)) →
        (∀ x ∈ Ioo a₀ b₀, lam ≤ a x ∧ a x ≤ Lam) → (∀ x ∈ Ioo a₀ b₀, 0 ≤ c x ∧ c x ≤ gamma) →
        IntegrableOn f (Ioo a₀ b₀) →
        ∃ (u : W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) (uc : ℝ → ℝ),
          (∀ v : W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2,
            intervalEnergyForm a c a₀ b₀ u v =
              ∫ x in Ioo a₀ b₀, f x * W1p.value (v : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) x) ∧
          (∀ w : W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2,
            (∀ v : W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2,
              intervalEnergyForm a c a₀ b₀ w v =
                ∫ x in Ioo a₀ b₀, f x * W1p.value (v : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) x) →
              w = u) ∧
          W1p0.IsContinuousRepresentative u uc ∧
          (∀ wc : ℝ → ℝ, W1p0.IsContinuousRepresentative u wc → wc = uc) ∧
          W1p0.dirichletSupNorm u uc ≤ C * (eLpNorm f 1 (volume.restrict (Ioo a₀ b₀))).toReal := by
  set P : ℝ := (b₀ - a₀) / Real.sqrt 2
  set c₀ : ℝ := lam / (P ^ 2 + 1)
  set S : ℝ := Real.sqrt ((b₀ - a₀) / 2)
  have hc₀ : 0 < c₀ := by positivity
  have hS : 0 < S := Real.sqrt_pos.2 (half_pos (sub_pos.2 hab))
  set C : ℝ := (1 + S) * (S / c₀)
  refine ⟨C, by positivity, fun {Lam gamma a c f} ha hc ha_bds hc_bds hf ↦ ?_⟩
  obtain ⟨x_mid, hx_mid⟩ : (Ioo a₀ b₀).Nonempty := nonempty_Ioo.2 hab
  have hLam0 : 0 ≤ Lam := hlam.le.trans ((ha_bds x_mid hx_mid).1.trans (ha_bds x_mid hx_mid).2)
  have hgamma0 : 0 ≤ gamma := (hc_bds x_mid hx_mid).1.trans (hc_bds x_mid hx_mid).2
  have ha_abs : ∀ x ∈ Ioo a₀ b₀, |a x| ≤ Lam := fun x hx ↦
    abs_le.2 ⟨by linarith [hlam, (ha_bds x hx).1, (ha_bds x hx).2], (ha_bds x hx).2⟩
  have hc_abs : ∀ x ∈ Ioo a₀ b₀, |c x| ≤ gamma := fun x hx ↦
    abs_le.2 ⟨by linarith [(hc_bds x hx).1, (hc_bds x hx).2], (hc_bds x hx).2⟩
  let B := intervalEnergyFormL0 hLam0 hgamma0 ha hc ha_abs hc_abs
  have hlow : ∀ w : W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2, c₀ * ‖w‖ ^ 2 ≤ B w w := fun w ↦
    mul_norm_sq_le_intervalEnergyForm_self hab hlam ha hc
      (fun x hx ↦ (ha_bds x hx).1) (fun x hx ↦ (ha_bds x hx).2)
      (fun x hx ↦ (hc_bds x hx).1) (fun x hx ↦ (hc_bds x hx).2) w
  have hcoer : IsCoercive B :=
    ⟨c₀, hc₀, fun w ↦ (by ring : c₀ * ‖w‖ * ‖w‖ = c₀ * ‖w‖ ^ 2).trans_le (hlow w)⟩
  obtain ⟨ℓ, hℓ_norm, hℓ⟩ := exists_strongDual_Ioo_of_integrableOn hab hf
  obtain ⟨u, hu, huniq⟩ := hcoer.existsUnique_forall_eq ℓ
  obtain ⟨uc, hrep, -, hsup⟩ := W1p0.exists_isContinuousRepresentative_Ioo hab u
  have hu_norm : ‖u‖ ≤ (S / c₀) * (eLpNorm f 1 (volume.restrict (Ioo a₀ b₀))).toReal :=
    (norm_le_of_coercive_apply_eq hc₀ (by positivity) (hlow u) hℓ_norm (hu u)).trans_eq (by ring)
  have hsup_le : closureSupNorm (Ioo a₀ b₀) uc ≤ S * ‖u‖ :=
    hsup.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le _) hS.le)
  refine ⟨u, uc, fun v ↦ (hu v).trans (hℓ v),
    fun w hw ↦ huniq w fun v ↦ (hw v).trans (hℓ v).symm,
    hrep, fun wc hwc ↦ hwc.unique hrep, ?_⟩
  rw [W1p0.dirichletSupNorm_apply, Submodule.norm_coe]
  change ‖u‖ + closureSupNorm (Ioo a₀ b₀) uc ≤
    C * (eLpNorm f 1 (volume.restrict (Ioo a₀ b₀))).toReal
  nlinarith

/-- Unique weak Dirichlet solvability on a bounded open interval `(a₀, b₀) ⊆ ℝ` (`a₀ < b₀`) for
every integrable source `f ∈ L^1((a₀, b₀))`. -/
theorem existsUnique_intervalEnergyForm_eq_setIntegral_of_integrableOn {lam Lam gamma : ℝ}
    (hab : a₀ < b₀) (hlam : 0 < lam) {a c f : ℝ → ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (Ioo a₀ b₀)))
    (hc : AEStronglyMeasurable c (volume.restrict (Ioo a₀ b₀)))
    (ha_bds : ∀ x ∈ Ioo a₀ b₀, lam ≤ a x ∧ a x ≤ Lam)
    (hc_bds : ∀ x ∈ Ioo a₀ b₀, 0 ≤ c x ∧ c x ≤ gamma) (hf : IntegrableOn f (Ioo a₀ b₀)) :
    ∃! u : W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2,
      ∀ v : W1p0 volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2,
        intervalEnergyForm a c a₀ b₀ u v =
          ∫ x in Ioo a₀ b₀, f x * W1p.value (v : W1p volume ⟨Ioo a₀ b₀, isOpen_Ioo⟩ 2) x := by
  obtain ⟨_, -, hmain⟩ := exists_constant_interval_dirichlet_L1 hab hlam
  rcases hmain ha hc ha_bds hc_bds hf with ⟨u, -, hu, huniq, -, -, -⟩; exact ⟨u, hu, huniq⟩

end IntervalDirichlet

end LowDimSolvability

/-! ### 5. Pointwise maximum and comparison principles on `ℝ^n` -/

section PointwiseComparison

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

private lemma isContinuousRepresentative_le_of_value_le
    {u₁ u₂ : W1p0 mu Omega 2} {uc₁ uc₂ : EuclideanSpace ℝ ι → ℝ}
    (h₁ : W1p0.IsContinuousRepresentative u₁ uc₁) (h₂ : W1p0.IsContinuousRepresentative u₂ uc₂)
    (hle : ∀ᵐ x ∂mu.restrict Omega,
      W1p.value (u₁ : W1p mu Omega 2) x ≤ W1p.value (u₂ : W1p mu Omega 2) x) :
    ∀ x : EuclideanSpace ℝ ι, uc₁ x ≤ uc₂ x := by
  have h₁' := (W1p0.isContinuousRepresentative_iff).1 h₁
  have h₂' := (W1p0.isContinuousRepresentative_iff).1 h₂
  have hae_res : uc₁ ≤ᵐ[mu.restrict Omega] uc₂ := by
    filter_upwards [h₁'.2.2, h₂'.2.2, hle] with x hx₁ hx₂ hx using by linarith
  rw [EventuallyLE, ae_restrict_iff' Omega.isOpen.measurableSet] at hae_res
  refine (Continuous.ae_le_iff_le mu h₁.continuous h₂.continuous).1 ?_
  filter_upwards [hae_res] with x hx
  by_cases hxO : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
  · exact hx hxO
  · simp [h₁'.2.1 x hxO, h₂'.2.1 x hxO]

private lemma isContinuousRepresentative_posPart
    {u : W1p0 mu Omega 2} {uc : EuclideanSpace ℝ ι → ℝ} (h : W1p0.IsContinuousRepresentative u uc) :
    W1p0.IsContinuousRepresentative
      ⟨W1p.posPart (by norm_num) (u : W1p mu Omega 2),
        W1p.posPart_mem_w1p0Submodule (by norm_num) u.property⟩
      (fun x ↦ max (uc x) 0) := by
  have h' := (W1p0.isContinuousRepresentative_iff).1 h
  rw [W1p0.isContinuousRepresentative_iff]
  refine ⟨(h.continuous.max continuous_const).continuousOn,
    fun x hx ↦ by simp [h'.2.1 x hx], ?_⟩
  rw [W1p.value_posPart]
  filter_upwards [h'.2.2, Lp.coeFn_posPart (W1p.value (u : W1p mu Omega 2))] with x hx hvx
  rw [hvx, hx]

variable [DecidableEq ι] [Nonempty ι] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {c : EuclideanSpace ℝ ι → ℝ} {lam Lam gamma : ℝ}

private lemma isContinuousRepresentative_le_of_posPart_test
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (hOmega : mu Omega ≠ ∞)
    {u₁ u₂ : W1p0 mu Omega 2} {uc₁ uc₂ : EuclideanSpace ℝ ι → ℝ}
    (hrep₁ : W1p0.IsContinuousRepresentative u₁ uc₁)
    (hrep₂ : W1p0.IsContinuousRepresentative u₂ uc₂)
    (htest : let w : W1p0 mu Omega 2 := ⟨W1p.posPart (by norm_num) ((u₁ - u₂ : W1p0 mu Omega 2) :
        W1p mu Omega 2), W1p.posPart_mem_w1p0Submodule (by norm_num) (u₁ - u₂).property⟩
      (∀ᵐ y ∂mu.restrict Omega, 0 ≤ W1p.value (w : W1p mu Omega 2) y) →
        energyFormH1 a 0 c (u₁ : W1p mu Omega 2) (w : W1p mu Omega 2) ≤
          energyFormH1 a 0 c (u₂ : W1p mu Omega 2) (w : W1p mu Omega 2))
    (x : EuclideanSpace ℝ ι) : uc₁ x ≤ uc₂ x := by
  obtain ⟨c₀, hc₀, hlower⟩ := exists_poincare_coercive_zero_drift hOmega hell.pos
  have hcoeff := memLp_energyIntegrand_zero_drift hell ha hc hc_bound
  let d : W1p0 mu Omega 2 := u₁ - u₂
  let w : W1p0 mu Omega 2 := ⟨W1p.posPart (by norm_num) (d : W1p mu Omega 2),
    W1p.posPart_mem_w1p0Submodule (by norm_num) d.property⟩
  have hv : ∀ᵐ y ∂mu.restrict Omega,
      W1p.value (w : W1p mu Omega 2) y = max (W1p.value (d : W1p mu Omega 2) y) 0 := by
    dsimp only [w]; rw [W1p.value_posPart]; exact Lp.coeFn_posPart _
  have henergy : energyFormH1 a 0 c (w : W1p mu Omega 2) (w : W1p mu Omega 2) ≤ 0 := by
    have hpos : energyFormH1 a 0 c (d : W1p mu Omega 2) (w : W1p mu Omega 2) =
        energyFormH1 a 0 c (w : W1p mu Omega 2) (w : W1p mu Omega 2) :=
      energyFormH1_posPart_right (d : W1p mu Omega 2)
    rw [← hpos, Submodule.coe_sub, energyFormH1_sub_left hcoeff, sub_nonpos]
    exact htest (hv.mono fun y hy ↦ hy.symm ▸ le_max_right _ _)
  have hw_zero := value_eq_zero_of_energyFormH1_self_nonpos hc₀
    (hlower hell ha hc hc_bound hc_nonneg) henergy
  refine isContinuousRepresentative_le_of_value_le hrep₁ hrep₂ ?_ x
  filter_upwards [hv, hw_zero,
    W1p.value_sub_ae (u₁ : W1p mu Omega 2) (u₂ : W1p mu Omega 2)] with y hvy hzy hsub
  have hd_le : W1p.value (d : W1p mu Omega 2) y ≤ 0 := (le_max_left _ _).trans (hzy ▸ hvy).symm.le
  rw [Submodule.coe_sub, hsub, Pi.sub_apply] at hd_le
  linarith

/-- Global pointwise comparison from variational energy ordering on finite-measure open `Ω ⊆ ℝ^n`
(`n ≥ 1`): `a_{a, 0, c}(u₁, v) ≤ a_{a, 0, c}(u₂, v)` for `v ≥ 0` implies `uc₁ ≤ uc₂` on `ℝ^n`. -/
theorem UniformlyEllipticOn.isContinuousRepresentative_le_of_energyFormH1_le
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (hOmega : mu Omega ≠ ∞)
    {u₁ u₂ : W1p0 mu Omega 2} {uc₁ uc₂ : EuclideanSpace ℝ ι → ℝ}
    (hrep₁ : W1p0.IsContinuousRepresentative u₁ uc₁)
    (hrep₂ : W1p0.IsContinuousRepresentative u₂ uc₂)
    (huv : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a 0 c (u₁ : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
          energyFormH1 a 0 c (u₂ : W1p mu Omega 2) (v : W1p mu Omega 2))
    (x : EuclideanSpace ℝ ι) : uc₁ x ≤ uc₂ x :=
  isContinuousRepresentative_le_of_posPart_test hell ha hc hc_bound hc_nonneg hOmega
    hrep₁ hrep₂ (huv _) x

/-- Global pointwise comparison principle on bounded open domains `Ω ⊆ ℝ^n` (`n ≥ 1`) for
`f₁, f₂ ∈ L^1(Ω, μ)`: if `f₁ ≤ f₂` `μ`-a.e. on `Ω`, then `uc₁ x ≤ uc₂ x` for all `x ∈ ℝ^n`. -/
theorem UniformlyEllipticOn.isContinuousRepresentative_le_of_ae_le_bounded
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x)
    {u₁ u₂ : W1p0 mu Omega 2} {uc₁ uc₂ : EuclideanSpace ℝ ι → ℝ}
    (hu₁ : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 c (u₁ : W1p mu Omega 2) (v : W1p mu Omega 2) =
      ∫ y in Omega, f₁ y * W1p.value (v : W1p mu Omega 2) y ∂mu)
    (hu₂ : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 c (u₂ : W1p mu Omega 2) (v : W1p mu Omega 2) =
      ∫ y in Omega, f₂ y * W1p.value (v : W1p mu Omega 2) y ∂mu)
    (hrep₁ : W1p0.IsContinuousRepresentative u₁ uc₁)
    (hrep₂ : W1p0.IsContinuousRepresentative u₂ uc₂)
    (hf₁ : Integrable f₁ (mu.restrict Omega)) (hf₂ : Integrable f₂ (mu.restrict Omega))
    (hf_le : f₁ ≤ᵐ[mu.restrict Omega] f₂) (x : EuclideanSpace ℝ ι) : uc₁ x ≤ uc₂ x := by
  refine isContinuousRepresentative_le_of_posPart_test hell ha hc hc_bound hc_nonneg
    hb.measure_lt_top.ne hrep₁ hrep₂ (fun hw_nonneg ↦ ?_) x
  have hw_top := (isContinuousRepresentative_posPart (hrep₁.sub hrep₂)).memLp_top hb
  rw [hu₁ _, hu₂ _]
  exact integral_mono_ae
    ((hw_top.integrable_mul (memLp_one_iff_integrable.2 hf₁)).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _))
    ((hw_top.integrable_mul (memLp_one_iff_integrable.2 hf₂)).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _))
    ((hf_le.and hw_nonneg).mono fun y ⟨hfy, hwy⟩ ↦ mul_le_mul_of_nonneg_right hfy hwy)

/-- Global pointwise nonnegativity on bounded open domains `Ω ⊆ ℝ^n` (`n ≥ 1`): if `f ∈ L^1(Ω, μ)`
satisfies `0 ≤ f` `μ`-a.e. on `Ω`, then `0 ≤ uc x` for every `x ∈ ℝ^n`. -/
theorem UniformlyEllipticOn.isContinuousRepresentative_nonneg_of_ae_nonneg_bounded
    {f : EuclideanSpace ℝ ι → ℝ}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x)
    {u : W1p0 mu Omega 2} {uc : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      ∫ y in Omega, f y * W1p.value (v : W1p mu Omega 2) y ∂mu)
    (hrep : W1p0.IsContinuousRepresentative u uc)
    (hf : Integrable f (mu.restrict Omega)) (hf_nonneg : 0 ≤ᵐ[mu.restrict Omega] f)
    (x : EuclideanSpace ℝ ι) : 0 ≤ uc x :=
  hell.isContinuousRepresentative_le_of_ae_le_bounded hb ha hc hc_bound hc_nonneg
    (fun _ ↦ by simp) hu W1p0.isContinuousRepresentative_zero hrep (integrable_zero _ _ _)
    hf hf_nonneg x

/-- Global pointwise comparison on finite-measure open `Ω ⊆ ℝ^n` (`μ(Ω) < ∞`) for `f₁, f₂ ∈ L^r`
(`r > 1`, `n(2 - r) < 2r`): `f₁ ≤ f₂` `μ`-a.e. implies `uc₁ ≤ uc₂` everywhere on `ℝ^n`. -/
theorem UniformlyEllipticOn.isContinuousRepresentative_le_of_ae_le_memLp
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} {r : ℝ≥0}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (hOmega : mu Omega ≠ ∞)
    (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) * (2 - r) < 2 * r)
    {u₁ u₂ : W1p0 mu Omega 2} {uc₁ uc₂ : EuclideanSpace ℝ ι → ℝ}
    (hu₁ : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 c (u₁ : W1p mu Omega 2) (v : W1p mu Omega 2) =
      ∫ y in Omega, f₁ y * W1p.value (v : W1p mu Omega 2) y ∂mu)
    (hu₂ : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 c (u₂ : W1p mu Omega 2) (v : W1p mu Omega 2) =
      ∫ y in Omega, f₂ y * W1p.value (v : W1p mu Omega 2) y ∂mu)
    (hrep₁ : W1p0.IsContinuousRepresentative u₁ uc₁)
    (hrep₂ : W1p0.IsContinuousRepresentative u₂ uc₂)
    (hf₁ : MemLp f₁ r (mu.restrict Omega)) (hf₂ : MemLp f₂ r (mu.restrict Omega))
    (hf_le : f₁ ≤ᵐ[mu.restrict Omega] f₂) (x : EuclideanSpace ℝ ι) : uc₁ x ≤ uc₂ x := by
  have hfin : finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  have : IsFiniteMeasure (mu.restrict Omega) := isFiniteMeasure_restrict.2 hOmega
  obtain ⟨t, ht0, h2t, hτn, hrt⟩ := ENNReal.exists_nnreal_two_le_inv_sub_lt_and_inv_add_le_one
    (by exact_mod_cast Fintype.card_pos (α := ι)) hr hrn
  have hτn' : 2⁻¹ - (t : ℝ)⁻¹ < (finrank ℝ (EuclideanSpace ℝ ι) : ℝ)⁻¹ := hfin.symm ▸ hτn
  have hmemt : ∀ v : W1p0 mu Omega 2,
      MemLp (W1p.value (v : W1p mu Omega 2)) t (mu.restrict Omega) :=
    fun v ↦ (memLp_iff_eLpNorm_of_ne_zero (ENNReal.coe_ne_zero.2 ht0.ne')).2
      ((W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
        hOmega h2t (by rw [ENNReal.toReal_ofNat]) hτn' v.property).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hτn'.le) hOmega)).lt_top eNorm_lt_top))
  have hq1 : (1 : ℝ≥0∞) ≤ ((r : ℝ≥0∞)⁻¹ + (t : ℝ≥0∞)⁻¹)⁻¹ := by
    rw [ENNReal.one_le_inv, ← ENNReal.coe_inv (zero_lt_one.trans hr).ne', ← ENNReal.coe_inv ht0.ne',
      ← ENNReal.coe_add]
    exact_mod_cast (show ((r⁻¹ + t⁻¹ : ℝ≥0) : ℝ) ≤ 1 by push_cast; exact hrt)
  refine isContinuousRepresentative_le_of_posPart_test hell ha hc hc_bound hc_nonneg hOmega
    hrep₁ hrep₂ (fun hv ↦ ?_) x
  rw [hu₁ _, hu₂ _]
  exact integral_mono_ae
    (((hf₁.mul (hmemt _) (hpqr := ENNReal.HolderTriple.of _ _)).integrable hq1).congr
      (.of_forall fun _ ↦ rfl))
    (((hf₂.mul (hmemt _) (hpqr := ENNReal.HolderTriple.of _ _)).integrable hq1).congr
      (.of_forall fun _ ↦ rfl))
    ((hf_le.and hv).mono fun y ⟨hfy, hvy⟩ ↦ mul_le_mul_of_nonneg_right hfy hvy)

/-- Global pointwise nonnegativity principle on finite-measure open domains `Ω ⊆ ℝ^n` (`μ(Ω) < ∞`)
for `f ∈ L^r(Ω, μ)` (`r > 1`, `n(2 - r) < 2r`) satisfying `0 ≤ f` `μ`-a.e. on `Ω`. -/
theorem UniformlyEllipticOn.isContinuousRepresentative_nonneg_of_ae_nonneg_memLp
    {f : EuclideanSpace ℝ ι → ℝ} {r : ℝ≥0}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (hOmega : mu Omega ≠ ∞)
    (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) * (2 - r) < 2 * r)
    {u : W1p0 mu Omega 2} {uc : EuclideanSpace ℝ ι → ℝ}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      ∫ y in Omega, f y * W1p.value (v : W1p mu Omega 2) y ∂mu)
    (hrep : W1p0.IsContinuousRepresentative u uc)
    (hf : MemLp f r (mu.restrict Omega)) (hf_nonneg : 0 ≤ᵐ[mu.restrict Omega] f)
    (x : EuclideanSpace ℝ ι) : 0 ≤ uc x :=
  hell.isContinuousRepresentative_le_of_ae_le_memLp ha hc hc_bound hc_nonneg hOmega hr hrn
    (fun _ ↦ by simp) hu W1p0.isContinuousRepresentative_zero hrep MemLp.zero hf hf_nonneg x

end PointwiseComparison

end TauCeti.PDE
