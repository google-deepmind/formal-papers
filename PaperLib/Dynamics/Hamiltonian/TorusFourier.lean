module

public import PaperLib.Dynamics.Hamiltonian.Diophantine
public import PaperLib.Dynamics.Hamiltonian.TameBounds
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Torus Fourier Smoothing, Homological Inversion, and Automatic Isotropy

This module connects $2\pi\mathbb{Z}^\iota$-periodic $C^\infty$ functions on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ with Fourier analysis on `UnitAddTorus ι` from
`TauCeti.Analysis.Fourier.Torus.Smooth`:

- Scaling isomorphism `Dynamics.scaleTorusEquiv : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι` and torus
  descents `Dynamics.toUnitTorusReal`, `Dynamics.toUnitTorus`.
- General Banach-valued torus mean `Dynamics.torusMeanV`, with exact operator norm bound $1$,
  commutation with continuous linear maps, vanishing on directional derivatives, and uniqueness for
  Diophantine directional derivatives.
- Real-valued Fourier mode truncation `Dynamics.fourierTrunc` ($S_N$) and Diophantine homological
  inverse `Dynamics.homologicalTrunc` ($R_N$), together with vector/product extensions
  (`Dynamics.fourierTruncVec`, `Dynamics.homologicalTruncVec`, `Dynamics.fourierTruncProd`),
  low-to-high, same-order, and rapid tail decay estimates in `Dynamics.cNorm`.
- Exactness of the symplectic pullback on deformed tori
  (`Dynamics.torusMeanV_symplectic_pullback_eq_zero`) and the automatic isotropy theorem
  (`Dynamics.isIsotropic_of_hamiltonian_invariance`).
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology MeasureTheory Complex
open scoped Real InnerProductSpace

/-! ### Scaling isomorphism and unit-torus descent -/

section TorusLift

/-- The continuous linear equivalence `(ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι` scaling each coordinate
by $2\pi$, converting $\mathbb{Z}^\iota$-periodicity into $2\pi\mathbb{Z}^\iota$-periodicity. -/
noncomputable def scaleTorusEquiv (ι : Type*) [Fintype ι] :
    (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun x := WithLp.toLp 2 (fun i ↦ (2 * Real.pi) * x i)
      invFun θ := fun i ↦ (2 * Real.pi)⁻¹ * θ.ofLp i
      left_inv x := by ext i; dsimp only; field_simp [Real.two_pi_pos.ne']
      right_inv θ := by ext i; dsimp only; field_simp [Real.two_pi_pos.ne']
      map_add' x y := by ext i; simp [mul_add]
      map_smul' c x := by ext i; simp; ring }

/-- Scaling constant `max 1 ‖scaleTorusEquiv ι‖` relating $C^k$ norms on `EuclideanSpace ℝ ι`
to `DerivBound` on `UnitAddTorus ι`. -/
noncomputable def torusScaleConst (ι : Type*) [Fintype ι] : ℝ :=
  max 1 ‖(scaleTorusEquiv ι : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)‖

lemma one_le_torusScaleConst (ι : Type*) [Fintype ι] : 1 ≤ torusScaleConst ι :=
  le_max_left _ _

lemma norm_scaleTorusEquiv_le (ι : Type*) [Fintype ι] :
    ‖(scaleTorusEquiv ι : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)‖ ≤ torusScaleConst ι :=
  le_max_right _ _

variable {ι : Type*} [Fintype ι] {F G : Type*}

@[simp]
lemma scaleTorusEquiv_ofLp (x : ι → ℝ) (i : ι) :
    (scaleTorusEquiv ι x).ofLp i = (2 * Real.pi) * x i := rfl

@[simp]
lemma scaleTorusEquiv_symm_apply (θ : EuclideanSpace ℝ ι) (i : ι) :
    (scaleTorusEquiv ι).symm θ i = (2 * Real.pi)⁻¹ * θ.ofLp i := rfl

lemma scaleTorusEquiv_add_int (x : ι → ℝ) (k : ι → ℤ) :
    scaleTorusEquiv ι (x + fun i ↦ (k i : ℝ)) = scaleTorusEquiv ι x + twoPiLatticeVec k := by
  ext i; simp [scaleTorusEquiv_ofLp, twoPiLatticeVec_ofLp]

/-- The real-valued descent of `g : EuclideanSpace ℝ ι → F` to `UnitAddTorus ι`. -/
noncomputable def toUnitTorusReal (g : EuclideanSpace ℝ ι → F) (z : UnitAddTorus ι) : F :=
  g (scaleTorusEquiv ι (fun i ↦ (z i).out))

/-- The complexified descent of `g : EuclideanSpace ℝ ι → ℝ` to `UnitAddTorus ι`. -/
noncomputable def toUnitTorus (g : EuclideanSpace ℝ ι → ℝ) (z : UnitAddTorus ι) : ℂ :=
  Complex.ofReal (toUnitTorusReal g z)

lemma toUnitTorusReal_coe {g : EuclideanSpace ℝ ι → F} (hg : IsTwoPiPeriodic g) (x : ι → ℝ) :
    toUnitTorusReal g (fun i ↦ (x i : UnitAddCircle)) = g (scaleTorusEquiv ι x) := by
  have hcoe : (fun i ↦ ((((x i : UnitAddCircle)).out : ℝ) : UnitAddCircle)) =
      (fun i ↦ (x i : UnitAddCircle)) := by
    ext i; simp
  obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1 hcoe
  have hsc : scaleTorusEquiv ι x =
      scaleTorusEquiv ι (fun i ↦ ((x i : UnitAddCircle)).out) + twoPiLatticeVec m := by
    conv_lhs => rw [hm]
    exact scaleTorusEquiv_add_int _ m
  rw [toUnitTorusReal, hsc, hg]

lemma toUnitTorus_coe {g : EuclideanSpace ℝ ι → ℝ} (hg : IsTwoPiPeriodic g) (x : ι → ℝ) :
    toUnitTorus g (fun i ↦ (x i : UnitAddCircle)) = Complex.ofReal (g (scaleTorusEquiv ι x)) :=
  congrArg Complex.ofReal (toUnitTorusReal_coe hg x)

variable [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ F] in
lemma continuous_toUnitTorusReal {g : EuclideanSpace ℝ ι → F} (hgc : Continuous g)
    (hgp : IsTwoPiPeriodic g) : Continuous (toUnitTorusReal g) := by
  refine (TauCeti.UnitAddTorus.isOpenQuotientMap_coe (d := ι)).isQuotientMap.continuous_iff.2 ?_
  change Continuous (fun x : ι → ℝ ↦ toUnitTorusReal g (fun i ↦ (x i : UnitAddCircle)))
  have heq : (fun x : ι → ℝ ↦ toUnitTorusReal g (fun i ↦ (x i : UnitAddCircle))) =
      g ∘ scaleTorusEquiv ι := funext (toUnitTorusReal_coe hgp)
  rw [heq]; exact hgc.comp (scaleTorusEquiv ι).continuous

omit [NormedSpace ℝ F] in
lemma integrable_toUnitTorusReal {g : EuclideanSpace ℝ ι → F} (hgc : Continuous g)
    (hgp : IsTwoPiPeriodic g) : Integrable (toUnitTorusReal g) :=
  (continuous_toUnitTorusReal hgc hgp).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma toUnitTorus_mem_smoothFunctions {g : EuclideanSpace ℝ ι → ℝ}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) :
    toUnitTorus g ∈ TauCeti.UnitAddTorus.smoothFunctions ι := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  have heq : (fun x : ι → ℝ ↦ toUnitTorus g (fun i ↦ (x i : UnitAddCircle))) =
      Complex.ofRealCLM ∘ g ∘ scaleTorusEquiv ι := funext (toUnitTorus_coe hg_per)
  rw [heq]; exact Complex.ofRealCLM.contDiff.comp (hg_sm.comp (scaleTorusEquiv ι).contDiff)

lemma derivBound_toUnitTorus {g : EuclideanSpace ℝ ι → ℝ}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) (k : ℕ) :
    TauCeti.UnitAddTorus.DerivBound k (torusScaleConst ι ^ k * cNorm k g) (toUnitTorus g) := by
  have hsb := hg_per.isSmoothBounded hg_sm
  rw [TauCeti.UnitAddTorus.derivBound_iff]
  intro j hj x
  have heq : (fun y : ι → ℝ ↦ toUnitTorus g (fun i ↦ (y i : UnitAddCircle))) =
      Complex.ofRealCLM ∘ (g ∘ (scaleTorusEquiv ι : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)) :=
    funext (toUnitTorus_coe hg_per)
  rw [heq]
  have hcd_comp : ContDiff ℝ (⊤ : ℕ∞) (g ∘ (scaleTorusEquiv ι : (ι → ℝ) →L[ℝ] _)) :=
    hg_sm.comp (scaleTorusEquiv ι).contDiff
  have h1 := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
    ((hcd_comp.contDiffAt (x := x)).of_le (by simp)) (n := j) le_rfl
  have hof : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
  have h2 := (scaleTorusEquiv ι : (ι → ℝ) →L[ℝ] _).iteratedFDeriv_comp_right
    (hg_sm.of_le (by simp)) x (i := j) le_rfl
  have h3 : ‖iteratedFDeriv ℝ j (g ∘ (scaleTorusEquiv ι : (ι → ℝ) →L[ℝ] _)) x‖ ≤
      ‖iteratedFDeriv ℝ j g (scaleTorusEquiv ι x)‖ *
        ‖(scaleTorusEquiv ι : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)‖ ^ j := by
    rw [h2]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq (by simp)
  have h4 : ‖iteratedFDeriv ℝ j g (scaleTorusEquiv ι x)‖ ≤ cNorm k g :=
    norm_iteratedFDeriv_le_cNorm hj (hsb.2 j) (scaleTorusEquiv ι x)
  have h5 : ‖(scaleTorusEquiv ι : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)‖ ^ j ≤
      torusScaleConst ι ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_scaleTorusEquiv_le ι) j).trans
      (pow_le_pow_right₀ (one_le_torusScaleConst ι) hj)
  calc ‖iteratedFDeriv ℝ j
        (Complex.ofRealCLM ∘ (g ∘ (scaleTorusEquiv ι : (ι → ℝ) →L[ℝ] _))) x‖
      ≤ ‖Complex.ofRealCLM‖ *
          ‖iteratedFDeriv ℝ j (g ∘ (scaleTorusEquiv ι : (ι → ℝ) →L[ℝ] _)) x‖ := h1
    _ ≤ 1 * ‖iteratedFDeriv ℝ j (g ∘ (scaleTorusEquiv ι : (ι → ℝ) →L[ℝ] _)) x‖ :=
        mul_le_mul_of_nonneg_right hof (norm_nonneg _)
    _ ≤ cNorm k g * torusScaleConst ι ^ k := by
        rw [one_mul]
        exact h3.trans (mul_le_mul h4 h5 (pow_nonneg (norm_nonneg _) j) (cNorm_nonneg k g))
    _ = torusScaleConst ι ^ k * cNorm k g := mul_comm _ _

end TorusLift

/-! ### Torus mean and directional derivatives -/

section TorusMean

variable {ι : Type*} [Fintype ι] {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The Haar mean of a $2\pi\mathbb{Z}^\iota$-periodic Banach-valued function over the torus. -/
noncomputable def torusMeanV (g : EuclideanSpace ℝ ι → F) : F :=
  ∫ z : UnitAddTorus ι, toUnitTorusReal g z

/-- Directional derivative of `g : EuclideanSpace ℝ ι → F` along `v`. -/
noncomputable def lineDerivR (g : EuclideanSpace ℝ ι → F) (v : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι → F :=
  fun θ ↦ fderiv ℝ g θ v

omit [Fintype ι] in
lemma lineDerivR_def (g : EuclideanSpace ℝ ι → F) (v θ : EuclideanSpace ℝ ι) :
    lineDerivR g v θ = fderiv ℝ g θ v := rfl

@[simp]
lemma torusMeanV_const [CompleteSpace F] (c : F) :
    torusMeanV (fun _ : EuclideanSpace ℝ ι ↦ c) = c := by
  rw [torusMeanV]
  change (∫ _ : UnitAddTorus ι, c) = c
  rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]

@[simp]
lemma torusMeanV_zero :
    torusMeanV (0 : EuclideanSpace ℝ ι → F) = 0 :=
  MeasureTheory.integral_zero _ _

lemma torusMeanV_add {g₁ g₂ : EuclideanSpace ℝ ι → F}
    (hc₁ : Continuous g₁) (hp₁ : IsTwoPiPeriodic g₁)
    (hc₂ : Continuous g₂) (hp₂ : IsTwoPiPeriodic g₂) :
    torusMeanV (g₁ + g₂) = torusMeanV g₁ + torusMeanV g₂ :=
  integral_add (integrable_toUnitTorusReal hc₁ hp₁) (integrable_toUnitTorusReal hc₂ hp₂)

@[simp]
lemma torusMeanV_neg (g : EuclideanSpace ℝ ι → F) :
    torusMeanV (-g) = -torusMeanV g :=
  integral_neg _

lemma torusMeanV_sub {g₁ g₂ : EuclideanSpace ℝ ι → F}
    (hc₁ : Continuous g₁) (hp₁ : IsTwoPiPeriodic g₁)
    (hc₂ : Continuous g₂) (hp₂ : IsTwoPiPeriodic g₂) :
    torusMeanV (g₁ - g₂) = torusMeanV g₁ - torusMeanV g₂ :=
  integral_sub (integrable_toUnitTorusReal hc₁ hp₁) (integrable_toUnitTorusReal hc₂ hp₂)

@[simp]
lemma torusMeanV_smul (c : ℝ) (g : EuclideanSpace ℝ ι → F) :
    torusMeanV (c • g) = c • torusMeanV g :=
  integral_smul c _

lemma torusMeanV_comp_clm [CompleteSpace F] [CompleteSpace G] (T : F →L[ℝ] G)
    {g : EuclideanSpace ℝ ι → F} (hgc : Continuous g) (hgp : IsTwoPiPeriodic g) :
    torusMeanV (T ∘ g) = T (torusMeanV g) :=
  T.integral_comp_comm (integrable_toUnitTorusReal hgc hgp)

lemma norm_torusMeanV_le {g : EuclideanSpace ℝ ι → F} {M : ℝ}
    (hM : ∀ θ, ‖g θ‖ ≤ M) : ‖torusMeanV g‖ ≤ M := by
  unfold torusMeanV
  have h := norm_integral_le_of_norm_le_const (C := M) (f := toUnitTorusReal g)
    (μ := (volume : Measure (UnitAddTorus ι)))
    (Filter.Eventually.of_forall fun z ↦ hM _)
  simpa only [MeasureTheory.probReal_univ, mul_one] using h

lemma norm_torusMeanV_le_cNorm_zero {g : EuclideanSpace ℝ ι → F} (hg : IsSmoothBounded g) :
    ‖torusMeanV g‖ ≤ cNorm 0 g :=
  norm_torusMeanV_le fun θ ↦ norm_apply_le_cNorm_zero hg θ

lemma ofReal_torusMeanV {g : EuclideanSpace ℝ ι → ℝ} (hgc : Continuous g)
    (hgp : IsTwoPiPeriodic g) :
    Complex.ofReal (torusMeanV g) = UnitAddTorus.mFourierCoeff (toUnitTorus g) 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hfun : (fun z : UnitAddTorus ι ↦ UnitAddTorus.mFourier (-0) z • toUnitTorus g z) =
      fun z ↦ Complex.ofRealCLM (toUnitTorusReal g z) := by
    ext z
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    simp [TauCeti.UnitAddTorus.mFourier_coe_apply, toUnitTorus]
  rw [hfun]
  exact (Complex.ofRealCLM.integral_comp_comm (integrable_toUnitTorusReal hgc hgp)).symm

lemma toUnitTorus_lineDerivR {g : EuclideanSpace ℝ ι → ℝ}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) (v : EuclideanSpace ℝ ι) :
    UnitAddTorus.lineDeriv (toUnitTorus g) ((scaleTorusEquiv ι).symm v) =
      toUnitTorus (lineDerivR g v) := by
  ext z; obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  have hlift : (fun y : ι → ℝ ↦ toUnitTorus g (fun i ↦ (y i : UnitAddCircle))) =
      Complex.ofRealCLM ∘ g ∘ scaleTorusEquiv ι := funext (toUnitTorus_coe hg_per)
  have hdiff : DifferentiableAt ℝ
      (fun y : ι → ℝ ↦ toUnitTorus g (fun i ↦ (y i : UnitAddCircle))) x := by
    rw [hlift]
    exact (Complex.ofRealCLM.contDiff.comp (hg_sm.comp (scaleTorusEquiv ι).contDiff)).differentiable
      (by simp) x
  rw [UnitAddTorus.lineDeriv_coe x _ hdiff, hlift]
  have hfd : HasFDerivAt (Complex.ofRealCLM ∘ g ∘ scaleTorusEquiv ι)
      (Complex.ofRealCLM.comp ((fderiv ℝ g (scaleTorusEquiv ι x)).comp
        (scaleTorusEquiv ι : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      ((hg_sm.differentiable (by simp) _).hasFDerivAt.comp x
        (scaleTorusEquiv ι : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).hasFDerivAt)
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, Complex.ofRealCLM_apply]
  have hp : IsTwoPiPeriodic (lineDerivR g v) :=
    fun θ k ↦ by simp only [lineDerivR, hg_per.fderiv_self θ k]
  rw [toUnitTorus_coe hp x]; rfl

lemma mFourierCoeff_toUnitTorus_lineDerivR {g : EuclideanSpace ℝ ι → ℝ}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) (v : EuclideanSpace ℝ ι)
    (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (toUnitTorus (lineDerivR g v)) m =
      (Complex.I * (freqPairing m v.ofLp : ℂ)) * UnitAddTorus.mFourierCoeff (toUnitTorus g) m := by
  rw [← toUnitTorus_lineDerivR hg_sm hg_per v,
    UnitAddTorus.mFourierCoeff_lineDeriv
      ((TauCeti.UnitAddTorus.mem_smoothFunctions.1
        (toUnitTorus_mem_smoothFunctions hg_sm hg_per)).of_le (by simp))]
  congr 1; rw [freqPairing_def]; push_cast
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [scaleTorusEquiv_symm_apply, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  field_simp [hpi]

lemma torusMeanV_lineDerivR_real {g : EuclideanSpace ℝ ι → ℝ}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) (v : EuclideanSpace ℝ ι) :
    torusMeanV (lineDerivR g v) = 0 := by
  have hp : IsTwoPiPeriodic (lineDerivR g v) :=
    fun θ k ↦ by simp only [lineDerivR, hg_per.fderiv_self θ k]
  have hc : Continuous (lineDerivR g v) :=
    (hg_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
  have h := ofReal_torusMeanV hc hp
  rw [mFourierCoeff_toUnitTorus_lineDerivR hg_sm hg_per v 0] at h
  simp only [freqPairing_zero_left, Complex.ofReal_zero, mul_zero, zero_mul] at h
  exact Complex.ofReal_eq_zero.mp h

lemma eq_zero_of_lineDerivR_eq_zero_of_torusMeanV_zero
    {ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    {g : EuclideanSpace ℝ ι → ℝ} (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g)
    (hder : ∀ θ, lineDerivR g ω θ = 0) (hmean : torusMeanV g = 0) :
    ∀ θ, g θ = 0 := by
  have hcoeff : ∀ m : ι → ℤ, UnitAddTorus.mFourierCoeff (toUnitTorus g) m = 0 := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; rw [← ofReal_torusMeanV hg_sm.continuous hg_per, hmean, Complex.ofReal_zero]
    · have h1 := mFourierCoeff_toUnitTorus_lineDerivR hg_sm hg_per ω m
      have hzero : toUnitTorus (0 : EuclideanSpace ℝ ι → ℝ) = 0 := by
        ext z; simp [toUnitTorus, toUnitTorusReal]
      rw [show lineDerivR g ω = 0 from funext hder, hzero] at h1
      have hfc0 : UnitAddTorus.mFourierCoeff (0 : UnitAddTorus ι → ℂ) m = 0 := by
        simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      rw [hfc0] at h1
      have hne : Complex.I * (freqPairing m ω.ofLp : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hdioph.freqPairing_ne_zero hm))
      exact (mul_eq_zero.mp h1.symm).resolve_left hne
  have hhs := TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier
    (toUnitTorus_mem_smoothFunctions hg_sm hg_per)
  simp_rw [hcoeff, zero_smul] at hhs
  have heq : toUnitTorus g = 0 := hhs.unique hasSum_zero
  intro θ
  have hpt := congrFun heq (fun i ↦ ((scaleTorusEquiv ι).symm θ i : UnitAddCircle))
  rw [toUnitTorus_coe hg_per, ContinuousLinearEquiv.apply_symm_apply] at hpt
  exact Complex.ofReal_eq_zero.mp hpt

end TorusMean

/-! ### Fourier truncation $S_N$ and homological inverse $R_N$ -/

section FourierOperators

/-- The finite frequency box `[-N, N]^ι ⊂ (ι → ℤ)`. -/
noncomputable def modeBox (ι : Type*) [Fintype ι] (N : ℕ) : Finset (ι → ℤ) := by
  classical exact Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- The universal lattice sum `∑' m : ι → ℤ, ((1 + ‖m‖) ^ (card ι + 1))⁻¹`. -/
noncomputable def latticeWeightSum (ι : Type*) [Fintype ι] : ℝ :=
  ∑' m : ι → ℤ, ((1 + ‖m‖) ^ (Fintype.card ι + 1))⁻¹

lemma latticeWeightSum_nonneg (ι : Type*) [Fintype ι] : 0 ≤ latticeWeightSum ι :=
  tsum_nonneg fun _ ↦ by positivity

variable {ι : Type*} [Fintype ι]

lemma mem_modeBox_iff {N : ℕ} {m : ι → ℤ} :
    m ∈ modeBox ι N ↔ ∀ i, -(N : ℤ) ≤ m i ∧ m i ≤ (N : ℤ) := by
  classical simp [modeBox, Fintype.mem_piFinset, Finset.mem_Icc]

lemma norm_le_of_mem_modeBox {N : ℕ} {m : ι → ℤ} (hm : m ∈ modeBox ι N) :
    ‖m‖ ≤ (N : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)]
  intro i; obtain ⟨hlo, hhi⟩ := mem_modeBox_iff.1 hm i
  rw [Int.norm_eq_abs]; exact_mod_cast abs_le.2 ⟨hlo, hhi⟩

lemma le_norm_of_notMem_modeBox {N : ℕ} {m : ι → ℤ} (hm : m ∉ modeBox ι N) :
    (N : ℝ) + 1 ≤ ‖m‖ := by
  rw [mem_modeBox_iff] at hm; push Not at hm; obtain ⟨i, hi⟩ := hm
  have habs : (N : ℤ) + 1 ≤ |m i| := by
    by_cases h1 : -(N : ℤ) ≤ m i
    · have h2 := hi h1; rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
  have hreal : (N : ℝ) + 1 ≤ ‖m i‖ := by rw [Int.norm_eq_abs]; exact_mod_cast habs
  exact hreal.trans (norm_le_pi_norm m i)

lemma card_modeBox_le (N : ℕ) (hN : 1 ≤ N) :
    ((modeBox ι N).card : ℝ) ≤ (3 : ℝ) ^ Fintype.card ι * (N : ℝ) ^ Fintype.card ι := by
  classical
  have hcard : (modeBox ι N).card = (2 * N + 1) ^ Fintype.card ι := by
    simp only [modeBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
    congr 1; omega
  rw [hcard, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  push_cast; linarith

/-- The complex linear phase `θ ↦ i ∑_j m_j θ_j` on `EuclideanSpace ℝ ι`. -/
noncomputable def fourierPhase (m : ι → ℤ) : EuclideanSpace ℝ ι →L[ℝ] ℂ :=
  ∑ i : ι, (Complex.I * (m i : ℂ)) •
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i))

lemma fourierPhase_apply (m : ι → ℤ) (θ : EuclideanSpace ℝ ι) :
    fourierPhase m θ = Complex.I * ∑ i : ι, (m i : ℂ) * (θ.ofLp i : ℂ) := by
  simp only [fourierPhase, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, EuclideanSpace.proj, PiLp.proj_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma fourierPhase_apply_freqPairing (m : ι → ℤ) (v : EuclideanSpace ℝ ι) :
    fourierPhase m v = Complex.I * (freqPairing m v.ofLp : ℂ) := by
  rw [fourierPhase_apply, freqPairing_def]; push_cast; rfl

lemma norm_fourierPhase_le (m : ι → ℤ) :
    ‖fourierPhase m‖ ≤ (Fintype.card ι : ℝ) * ‖m‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun θ ↦ ?_
  rw [fourierPhase_apply, norm_mul, Complex.norm_I, one_mul]
  calc ‖∑ i : ι, (m i : ℂ) * (θ.ofLp i : ℂ)‖
      ≤ ∑ i : ι, ‖(m i : ℂ) * (θ.ofLp i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖m‖ * ‖θ‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul, Complex.norm_intCast, Complex.norm_real, ← Int.norm_eq_abs]
        exact mul_le_mul (norm_le_pi_norm m i) (PiLp.norm_apply_le θ i) (norm_nonneg _)
          (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖m‖ * ‖θ‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The complex Fourier character `θ ↦ exp(i ∑_j m_j θ_j)` on `EuclideanSpace ℝ ι`. -/
noncomputable def tFourierMode (m : ι → ℤ) (θ : EuclideanSpace ℝ ι) : ℂ :=
  Complex.exp (fourierPhase m θ)

lemma fourierMode_scaleTorusEquiv (m : ι → ℤ) (x : ι → ℝ) :
    tFourierMode m (scaleTorusEquiv ι x) =
      UnitAddTorus.mFourier m (fun i ↦ (x i : UnitAddCircle)) := by
  rw [tFourierMode, fourierPhase_apply, TauCeti.UnitAddTorus.mFourier_coe_apply]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [scaleTorusEquiv_ofLp, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

@[simp]
lemma norm_tFourierMode (m : ι → ℤ) (θ : EuclideanSpace ℝ ι) : ‖tFourierMode m θ‖ = 1 := by
  rw [tFourierMode, fourierPhase_apply, Complex.norm_exp]
  have hreal : ∑ i : ι, (m i : ℂ) * (θ.ofLp i : ℂ) = ((freqPairing m θ.ofLp : ℝ) : ℂ) := by
    rw [freqPairing_def]; push_cast; rfl
  rw [hreal]; simp

lemma isTwoPiPeriodic_fourierMode (m : ι → ℤ) : IsTwoPiPeriodic (tFourierMode m) := fun θ k ↦ by
  have h := fourierMode_scaleTorusEquiv m ((scaleTorusEquiv ι).symm θ + fun i ↦ (k i : ℝ))
  have h0 := fourierMode_scaleTorusEquiv m ((scaleTorusEquiv ι).symm θ)
  rw [scaleTorusEquiv_add_int, ContinuousLinearEquiv.apply_symm_apply] at h
  rw [ContinuousLinearEquiv.apply_symm_apply] at h0
  rw [h, h0]; congr 1; ext i; simp

lemma contDiff_fourierMode (m : ι → ℤ) : ContDiff ℝ (⊤ : ℕ∞) (tFourierMode m) :=
  ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp (fourierPhase m).contDiff

lemma fderiv_fourierMode_apply (m : ι → ℤ) (θ v : EuclideanSpace ℝ ι) :
    fderiv ℝ (tFourierMode m) θ v =
      (Complex.I * (freqPairing m v.ofLp : ℂ)) * tFourierMode m θ := by
  have hexp : HasFDerivAt (fun z : ℂ ↦ Complex.exp z)
      ((Complex.exp (fourierPhase m θ)) • ContinuousLinearMap.id ℝ ℂ) (fourierPhase m θ) := by
    convert (Complex.hasDerivAt_exp (fourierPhase m θ)).hasFDerivAt.restrictScalars ℝ using 1
    ext z; simp [mul_comm]
  have hcomp := hexp.comp θ (fourierPhase m).hasFDerivAt
  rw [show tFourierMode m = (fun z : ℂ ↦ Complex.exp z) ∘ fourierPhase m from rfl, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    fourierPhase_apply_freqPairing, Function.comp_apply]; ring

lemma norm_iteratedFDeriv_fourierMode_le (m : ι → ℤ) (j : ℕ) (θ : EuclideanSpace ℝ ι) :
    ‖iteratedFDeriv ℝ j (tFourierMode m) θ‖ ≤ ((Fintype.card ι : ℝ) * ‖m‖) ^ j := by
  have h := (fourierPhase m).norm_iteratedFDeriv_cexp_comp_le j θ
  change ‖iteratedFDeriv ℝ j (tFourierMode m) θ‖ ≤ ‖tFourierMode m θ‖ * ‖fourierPhase m‖ ^ j at h
  rw [norm_tFourierMode, one_mul] at h
  exact h.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierPhase_le m) j)

lemma norm_iteratedFDeriv_re_mul_fourierMode_le (c : ℂ) (m : ι → ℤ) (j : ℕ)
    (θ : EuclideanSpace ℝ ι) :
    ‖iteratedFDeriv ℝ j (fun y ↦ (c * tFourierMode m y).re) θ‖ ≤
      ‖c‖ * ((Fintype.card ι : ℝ) * ‖m‖) ^ j := by
  change ‖iteratedFDeriv ℝ j (Complex.reCLM ∘ (c • tFourierMode m)) θ‖ ≤ _
  have hre : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa using Complex.abs_re_le_norm z
  have h1 := Complex.reCLM.norm_iteratedFDeriv_comp_left
    ((((contDiff_fourierMode m).const_smul c).contDiffAt (x := θ)).of_le (by simp)) (n := j) le_rfl
  rw [iteratedFDeriv_const_smul_apply' ((contDiff_fourierMode m).contDiffAt.of_le (by simp)),
    norm_smul] at h1
  calc ‖iteratedFDeriv ℝ j (Complex.reCLM ∘ (c • tFourierMode m)) θ‖
      ≤ ‖Complex.reCLM‖ * (‖c‖ * ‖iteratedFDeriv ℝ j (tFourierMode m) θ‖) := h1
    _ ≤ 1 * (‖c‖ * ‖iteratedFDeriv ℝ j (tFourierMode m) θ‖) :=
        mul_le_mul_of_nonneg_right hre (by positivity)
    _ ≤ ‖c‖ * ((Fintype.card ι : ℝ) * ‖m‖) ^ j := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_fourierMode_le m j θ) (norm_nonneg c)

private lemma cNorm_sum_re_fourierMode_le (S : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ) (k : ℕ)
    {M : ℝ} (hbound : ∀ m ∈ S, ∀ j ≤ k, ‖c m‖ * ((Fintype.card ι : ℝ) * ‖m‖) ^ j ≤ M) :
    cNorm k (fun θ ↦ ∑ m ∈ S, (c m * tFourierMode m θ).re) ≤
      (S.card : ℝ) * ((k + 1 : ℕ) : ℝ) * M := by
  have hsum := cNorm_sum_le S k (f := fun m θ ↦ (c m * tFourierMode m θ).re)
    (fun m _ ↦ ((isTwoPiPeriodic_fourierMode m).comp_left (fun z ↦ (c m * z).re)).isSmoothBounded
      (Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_fourierMode m))))
  refine hsum.trans ?_
  calc ∑ m ∈ S, cNorm k (fun θ ↦ (c m * tFourierMode m θ).re)
      ≤ ∑ _m ∈ S, ((k + 1 : ℕ) : ℝ) * M := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        calc cNorm k (fun θ ↦ (c m * tFourierMode m θ).re)
            = ∑ j ∈ Finset.range (k + 1), derivSup j (fun θ ↦ (c m * tFourierMode m θ).re) := rfl
          _ ≤ ∑ _j ∈ Finset.range (k + 1), M := Finset.sum_le_sum fun j hj ↦ derivSup_le fun θ ↦
              (norm_iteratedFDeriv_re_mul_fourierMode_le (c m) m j θ).trans
                (hbound m hm j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
          _ = ((k + 1 : ℕ) : ℝ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (S.card : ℝ) * ((k + 1 : ℕ) : ℝ) * M := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Real-valued Fourier truncation $S_N g$ keeping modes in `modeBox ι N`. -/
noncomputable def fourierTrunc (N : ℕ) (g : EuclideanSpace ℝ ι → ℝ)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  ∑ m ∈ modeBox ι N, (UnitAddTorus.mFourierCoeff (toUnitTorus g) m * tFourierMode m θ).re

/-- Real-valued truncated Diophantine homological inverse $R_N g$. -/
noncomputable def homologicalTrunc (ω : EuclideanSpace ℝ ι) (N : ℕ)
    (g : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) : ℝ := by
  classical exact ∑ m ∈ (modeBox ι N).erase 0,
    ((UnitAddTorus.mFourierCoeff (toUnitTorus g) m /
      (Complex.I * (freqPairing m ω.ofLp : ℂ))) * tFourierMode m θ).re

lemma contDiff_fourierTrunc (N : ℕ) (g : EuclideanSpace ℝ ι → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fourierTrunc N g) :=
  ContDiff.sum fun m _ ↦
    Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_fourierMode m))

lemma isTwoPiPeriodic_fourierTrunc (N : ℕ) (g : EuclideanSpace ℝ ι → ℝ) :
    IsTwoPiPeriodic (fourierTrunc N g) := fun θ k ↦ by
  simp only [fourierTrunc]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [isTwoPiPeriodic_fourierMode m θ k]

lemma isSmoothBounded_fourierTrunc (N : ℕ) (g : EuclideanSpace ℝ ι → ℝ) :
    IsSmoothBounded (fourierTrunc N g) :=
  (isTwoPiPeriodic_fourierTrunc N g).isSmoothBounded (contDiff_fourierTrunc N g)

lemma contDiff_homologicalTrunc (ω : EuclideanSpace ℝ ι) (N : ℕ) (g : EuclideanSpace ℝ ι → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (homologicalTrunc ω N g) := by
  classical
  exact ContDiff.sum fun m _ ↦
    Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_fourierMode m))

lemma isTwoPiPeriodic_homologicalTrunc (ω : EuclideanSpace ℝ ι) (N : ℕ)
    (g : EuclideanSpace ℝ ι → ℝ) :
    IsTwoPiPeriodic (homologicalTrunc ω N g) := fun θ k ↦ by
  classical
  simp only [homologicalTrunc]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [isTwoPiPeriodic_fourierMode m θ k]

lemma isSmoothBounded_homologicalTrunc (ω : EuclideanSpace ℝ ι) (N : ℕ)
    (g : EuclideanSpace ℝ ι → ℝ) :
    IsSmoothBounded (homologicalTrunc ω N g) :=
  (isTwoPiPeriodic_homologicalTrunc ω N g).isSmoothBounded (contDiff_homologicalTrunc ω N g)

lemma lineDerivR_homologicalTrunc
    {ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    (N : ℕ) {g : EuclideanSpace ℝ ι → ℝ}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) (hmean : torusMeanV g = 0) :
    lineDerivR (homologicalTrunc ω N g) ω = fourierTrunc N g := by
  classical
  funext θ
  have hht : homologicalTrunc ω N g = fun y ↦ ∑ m ∈ (modeBox ι N).erase 0,
      ((UnitAddTorus.mFourierCoeff (toUnitTorus g) m /
        (Complex.I * (freqPairing m ω.ofLp : ℂ))) * tFourierMode m y).re :=
    funext fun y ↦ by simp only [homologicalTrunc]
  simp only [lineDerivR, fourierTrunc]
  rw [hht]
  have hsum_fd := fderiv_fun_sum (𝕜 := ℝ) (u := (modeBox ι N).erase 0) (x := θ)
    (A := fun m y ↦ ((UnitAddTorus.mFourierCoeff (toUnitTorus g) m /
      (Complex.I * (freqPairing m ω.ofLp : ℂ))) * tFourierMode m y).re)
    fun m _ ↦ (Complex.reCLM.contDiff.comp
      (contDiff_const.mul (contDiff_fourierMode m))).differentiable (by simp) θ
  rw [hsum_fd, sum_apply]
  have hsum_eq : ∑ m ∈ (modeBox ι N).erase 0,
      fderiv ℝ (fun y ↦ ((UnitAddTorus.mFourierCoeff (toUnitTorus g) m /
        (Complex.I * (freqPairing m ω.ofLp : ℂ))) * tFourierMode m y).re) θ ω =
      ∑ m ∈ (modeBox ι N).erase 0,
        (UnitAddTorus.mFourierCoeff (toUnitTorus g) m * tFourierMode m θ).re := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := (Finset.mem_erase.1 hm).1
    have hne : (freqPairing m ω.ofLp : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hdioph.freqPairing_ne_zero hm0)
    set c : ℂ := UnitAddTorus.mFourierCoeff (toUnitTorus g) m /
      (Complex.I * (freqPairing m ω.ofLp : ℂ))
    have hfd : HasFDerivAt (fun y ↦ Complex.reCLM (c • tFourierMode m y))
        (Complex.reCLM.comp (c • fderiv ℝ (tFourierMode m) θ)) θ :=
      Complex.reCLM.hasFDerivAt.comp θ
        (((contDiff_fourierMode m).differentiable (by simp) θ).hasFDerivAt.const_smul c)
    change fderiv ℝ (fun y ↦ Complex.reCLM (c • tFourierMode m y)) θ ω = _
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      fderiv_fourierMode_apply, Complex.reCLM_apply, smul_eq_mul]
    congr 1; simp only [c]; field_simp [hne, Complex.I_ne_zero]
  rw [hsum_eq]
  have h0_mem : (0 : ι → ℤ) ∈ modeBox ι N :=
    mem_modeBox_iff.2 fun _ ↦ by simp only [Pi.zero_apply]; exact ⟨by omega, by omega⟩
  have h0_val : UnitAddTorus.mFourierCoeff (toUnitTorus g) 0 = 0 := by
    rw [← ofReal_torusMeanV hg_sm.continuous hg_per, hmean, Complex.ofReal_zero]
  rw [← Finset.add_sum_erase _ _ h0_mem, h0_val, zero_mul, Complex.zero_re, zero_add]

lemma homologicalTrunc_lineDerivR
    {ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    (N : ℕ) {g : EuclideanSpace ℝ ι → ℝ}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) (hmean : torusMeanV g = 0) :
    homologicalTrunc ω N (lineDerivR g ω) = fourierTrunc N g := by
  classical
  funext θ
  simp only [homologicalTrunc, fourierTrunc]
  have hterm : ∀ m ∈ (modeBox ι N).erase 0,
      ((UnitAddTorus.mFourierCoeff (toUnitTorus (lineDerivR g ω)) m /
        (Complex.I * (freqPairing m ω.ofLp : ℂ))) * tFourierMode m θ).re =
      (UnitAddTorus.mFourierCoeff (toUnitTorus g) m * tFourierMode m θ).re := by
    intro m hm
    have hm0 : m ≠ 0 := (Finset.mem_erase.1 hm).1
    have hne : Complex.I * (freqPairing m ω.ofLp : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hdioph.freqPairing_ne_zero hm0))
    rw [mFourierCoeff_toUnitTorus_lineDerivR hg_sm hg_per ω m, mul_div_cancel_left₀ _ hne]
  rw [Finset.sum_congr rfl hterm]
  have h0_mem : (0 : ι → ℤ) ∈ modeBox ι N :=
    mem_modeBox_iff.2 fun _ ↦ by simp only [Pi.zero_apply]; exact ⟨by omega, by omega⟩
  have h0_val : UnitAddTorus.mFourierCoeff (toUnitTorus g) 0 = 0 := by
    rw [← ofReal_torusMeanV hg_sm.continuous hg_per, hmean, Complex.ofReal_zero]
  rw [← Finset.add_sum_erase _ _ h0_mem, h0_val, zero_mul, Complex.zero_re, zero_add]

private lemma inv_abs_freqPairing_le_natPow
    {ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    {m : ι → ℤ} (hm : m ≠ 0) :
    |freqPairing m ω.ofLp|⁻¹ ≤
      γ⁻¹ * ((Fintype.card ι : ℝ) * ‖m‖) ^ (Nat.ceil τ) := by
  have hl1_pos : (1 : ℝ) ≤ (intL1Norm m : ℝ) := by
    exact_mod_cast one_le_intL1Norm_iff.2 hm
  have hlow := hdioph.le_abs_freqPairing hm
  have hpos_fp : 0 < |freqPairing m ω.ofLp| := hdioph.abs_freqPairing_pos hm
  have hγpos : 0 < γ := hdioph.gamma_pos
  have hinv : |freqPairing m ω.ofLp|⁻¹ ≤ γ⁻¹ * (intL1Norm m : ℝ) ^ τ := by
    rw [inv_le_iff_one_le_mul₀ hpos_fp]
    calc (1 : ℝ) = (γ⁻¹ * (intL1Norm m : ℝ) ^ τ) * (γ * (intL1Norm m : ℝ) ^ (-τ)) := by
          rw [mul_mul_mul_comm, inv_mul_cancel₀ hγpos.ne', one_mul,
            ← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
      _ ≤ (γ⁻¹ * (intL1Norm m : ℝ) ^ τ) * |freqPairing m ω.ofLp| :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  have hrpow : (intL1Norm m : ℝ) ^ τ ≤ (intL1Norm m : ℝ) ^ (Nat.ceil τ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl1_pos (Nat.le_ceil τ)
  have hl1_le : (intL1Norm m : ℝ) ≤ (Fintype.card ι : ℝ) * ‖m‖ := by
    rw [cast_intL1Norm]
    calc ∑ i : ι, |(m i : ℝ)| ≤ ∑ _i : ι, ‖m‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa [Int.norm_eq_abs] using norm_le_pi_norm m i
      _ = (Fintype.card ι : ℝ) * ‖m‖ := by simp
  exact hinv.trans <| mul_le_mul_of_nonneg_left
    (hrpow.trans (pow_le_pow_left₀ (by linarith) hl1_le _)) (inv_nonneg.2 hγpos.le)

private lemma pow_card_mul_norm_le_of_mem_modeBox {N j k : ℕ} (hN : 1 ≤ N) (hjk : j ≤ k)
    {m : ι → ℤ} (hm : m ∈ modeBox ι N) :
    ((Fintype.card ι : ℝ) * ‖m‖) ^ j ≤
      ((Fintype.card ι + 1 : ℕ) : ℝ) ^ k * (N : ℝ) ^ k := by
  have hmN : ‖m‖ ≤ (N : ℝ) := norm_le_of_mem_modeBox hm
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hbase : (Fintype.card ι : ℝ) * ‖m‖ ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) * (N : ℝ) := by
    push_cast; nlinarith [norm_nonneg m]
  have hge1 : 1 ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) * (N : ℝ) := by
    have : (1 : ℝ) ≤ (Fintype.card ι + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
    nlinarith
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hbase j).trans (pow_le_pow_right₀ hge1 hjk)

/-- Low-to-high $C^k$ bound for Fourier truncation $S_N$. -/
theorem cNorm_fourierTrunc_low_to_high (k N : ℕ) (hN : 1 ≤ N)
    {g : EuclideanSpace ℝ ι → ℝ} (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) :
    cNorm k (fourierTrunc N g) ≤
      ((3 : ℝ) ^ Fintype.card ι * ((k + 1 : ℕ) : ℝ) * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ k) *
        (N : ℝ) ^ (k + Fintype.card ι) * cNorm 0 g := by
  have hsb := hg_per.isSmoothBounded hg_sm
  have hM0 : 0 ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ k * (N : ℝ) ^ k * cNorm 0 g :=
    mul_nonneg (by positivity) (cNorm_nonneg 0 g)
  have hsum := cNorm_sum_re_fourierMode_le (modeBox ι N)
    (UnitAddTorus.mFourierCoeff (toUnitTorus g)) k fun m hm j hjk ↦ by
    have hcm : ‖UnitAddTorus.mFourierCoeff (toUnitTorus g) m‖ ≤ cNorm 0 g :=
      TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun z ↦ by
        simpa [toUnitTorus, toUnitTorusReal] using norm_apply_le_cNorm_zero hsb _) m
    calc ‖UnitAddTorus.mFourierCoeff (toUnitTorus g) m‖ * ((Fintype.card ι : ℝ) * ‖m‖) ^ j
        ≤ cNorm 0 g * (((Fintype.card ι + 1 : ℕ) : ℝ) ^ k * (N : ℝ) ^ k) :=
          mul_le_mul hcm (pow_card_mul_norm_le_of_mem_modeBox hN hjk hm)
            (by positivity) (cNorm_nonneg 0 g)
      _ = ((Fintype.card ι + 1 : ℕ) : ℝ) ^ k * (N : ℝ) ^ k * cNorm 0 g := by ring
  calc cNorm k (fourierTrunc N g)
      ≤ ((modeBox ι N).card : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (((Fintype.card ι + 1 : ℕ) : ℝ) ^ k * (N : ℝ) ^ k * cNorm 0 g) := hsum
    _ ≤ ((3 : ℝ) ^ Fintype.card ι * (N : ℝ) ^ Fintype.card ι) *
          (((k + 1 : ℕ) : ℝ) * (((Fintype.card ι + 1 : ℕ) : ℝ) ^ k * (N : ℝ) ^ k * cNorm 0 g)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (card_modeBox_le N hN) (mul_nonneg (by positivity) hM0)
    _ = ((3 : ℝ) ^ Fintype.card ι * ((k + 1 : ℕ) : ℝ) * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ k) *
          (N : ℝ) ^ (k + Fintype.card ι) * cNorm 0 g := by rw [pow_add]; ring

/-- Low-to-high $C^k$ bound for the Diophantine homological inverse $R_N$. -/
theorem cNorm_homologicalTrunc_low_to_high
    {ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    (k N : ℕ) (hN : 1 ≤ N)
    {g : EuclideanSpace ℝ ι → ℝ} (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) :
    cNorm k (homologicalTrunc ω N g) ≤
      (γ⁻¹ * (3 : ℝ) ^ Fintype.card ι * ((k + 1 : ℕ) : ℝ) *
        ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (k + Nat.ceil τ)) *
        (N : ℝ) ^ (k + Nat.ceil τ + Fintype.card ι) * cNorm 0 g := by
  classical
  have hsb := hg_per.isSmoothBounded hg_sm
  set M : ℝ := γ⁻¹ * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (k + Nat.ceil τ) *
      (N : ℝ) ^ (k + Nat.ceil τ) * cNorm 0 g
  have hM0 : 0 ≤ M := by
    have := hdioph.gamma_pos; have := cNorm_nonneg 0 g; positivity
  have hsum := cNorm_sum_re_fourierMode_le ((modeBox ι N).erase 0)
    (fun m ↦ UnitAddTorus.mFourierCoeff (toUnitTorus g) m /
      (Complex.I * (freqPairing m ω.ofLp : ℂ))) k (M := M) fun m hm j hjk ↦ by
    have hm0 : m ≠ 0 := (Finset.mem_erase.1 hm).1
    have hbox : m ∈ modeBox ι N := Finset.mem_of_mem_erase hm
    have hcm : ‖UnitAddTorus.mFourierCoeff (toUnitTorus g) m‖ ≤ cNorm 0 g :=
      TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun z ↦ by
        simpa [toUnitTorus, toUnitTorusReal] using norm_apply_le_cNorm_zero hsb _) m
    have hfp := (inv_abs_freqPairing_le_natPow hdioph hm0).trans
      (mul_le_mul_of_nonneg_left (pow_card_mul_norm_le_of_mem_modeBox hN le_rfl hbox)
        (inv_nonneg.2 hdioph.gamma_pos.le))
    have hpow := pow_card_mul_norm_le_of_mem_modeBox hN hjk hbox
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      div_eq_mul_inv]
    have h1 := mul_le_mul (mul_le_mul hcm hfp (inv_nonneg.2 (abs_nonneg _)) (cNorm_nonneg 0 g))
      hpow (by positivity) (by have := hdioph.gamma_pos; have := cNorm_nonneg 0 g; positivity)
    exact h1.trans_eq (by simp only [M, pow_add]; ring)
  have hcard : (((modeBox ι N).erase 0).card : ℝ) ≤
      (3 : ℝ) ^ Fintype.card ι * (N : ℝ) ^ Fintype.card ι :=
    (Nat.cast_le.2 Finset.card_erase_le).trans (card_modeBox_le N hN)
  calc cNorm k (homologicalTrunc ω N g)
      ≤ (((modeBox ι N).erase 0).card : ℝ) * (((k + 1 : ℕ) : ℝ) * M) := by
        rw [← mul_assoc]; exact hsum
    _ ≤ ((3 : ℝ) ^ Fintype.card ι * (N : ℝ) ^ Fintype.card ι) * (((k + 1 : ℕ) : ℝ) * M) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) hM0)
    _ = _ := by simp only [M, pow_add]; ring

/-- Same-order $C^s$ bound for the Diophantine homological inverse $R_N$:
`cNorm s (R_N g) ≤ C(s) * N ^ (⌈τ⌉ + card ι) * cNorm s g`. -/
theorem cNorm_homologicalTrunc_same_order
    {ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    (s N : ℕ) (hN : 1 ≤ N)
    {g : EuclideanSpace ℝ ι → ℝ} (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) :
    cNorm s (homologicalTrunc ω N g) ≤
      (γ⁻¹ * (3 : ℝ) ^ Fintype.card ι * ((s + 1 : ℕ) : ℝ) *
        ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (s + Nat.ceil τ) *
        (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s) *
        (N : ℝ) ^ (Nat.ceil τ + Fintype.card ι) * cNorm s g := by
  classical
  have hdb := derivBound_toUnitTorus hg_sm hg_per s
  have hsmooth : ContDiff ℝ (s : WithTop ℕ∞) (fun x : ι → ℝ ↦ toUnitTorus g fun i ↦ x i) :=
    (TauCeti.UnitAddTorus.mem_smoothFunctions.1
      (toUnitTorus_mem_smoothFunctions hg_sm hg_per)).of_le (by simp)
  set M : ℝ := γ⁻¹ * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (s + Nat.ceil τ) *
      (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s * (N : ℝ) ^ Nat.ceil τ * cNorm s g
  have hM0 : 0 ≤ M := by
    have := hdioph.gamma_pos; have := one_le_torusScaleConst ι; have := cNorm_nonneg s g
    positivity
  have hsum := cNorm_sum_re_fourierMode_le ((modeBox ι N).erase 0)
    (fun m ↦ UnitAddTorus.mFourierCoeff (toUnitTorus g) m /
      (Complex.I * (freqPairing m ω.ofLp : ℂ))) s (M := M) fun m hm j hjs ↦ by
    have hm0 : m ≠ 0 := (Finset.mem_erase.1 hm).1
    have hbox : m ∈ modeBox ι N := Finset.mem_of_mem_erase hm
    have hdec := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le
      (k := s) hsmooth hdb m
    have hfp := (inv_abs_freqPairing_le_natPow hdioph hm0).trans
      (mul_le_mul_of_nonneg_left (pow_card_mul_norm_le_of_mem_modeBox hN le_rfl hbox)
        (inv_nonneg.2 hdioph.gamma_pos.le))
    have hn_le : (Fintype.card ι : ℝ) ^ j ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ s :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) j).trans
        (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos _) hjs)
    have hm_le : ‖m‖ ^ j ≤ (1 + ‖m‖) ^ s :=
      (pow_le_pow_left₀ (norm_nonneg m) (by linarith) j).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg m]) hjs)
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      div_eq_mul_inv, mul_pow]
    calc ‖UnitAddTorus.mFourierCoeff (toUnitTorus g) m‖ * |freqPairing m ω.ofLp|⁻¹ *
          ((Fintype.card ι : ℝ) ^ j * ‖m‖ ^ j)
        = (|freqPairing m ω.ofLp|⁻¹ * (Fintype.card ι : ℝ) ^ j) *
            (‖m‖ ^ j * ‖UnitAddTorus.mFourierCoeff (toUnitTorus g) m‖) := by ring
      _ ≤ (γ⁻¹ * (((Fintype.card ι + 1 : ℕ) : ℝ) ^ Nat.ceil τ * (N : ℝ) ^ Nat.ceil τ) *
            ((Fintype.card ι + 1 : ℕ) : ℝ) ^ s) *
            ((1 + ‖m‖) ^ s * ‖UnitAddTorus.mFourierCoeff (toUnitTorus g) m‖) :=
          mul_le_mul
            (mul_le_mul hfp hn_le (by positivity) (by have := hdioph.gamma_pos; positivity))
            (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)) (by positivity)
            (by have := hdioph.gamma_pos; positivity)
      _ ≤ (γ⁻¹ * (((Fintype.card ι + 1 : ℕ) : ℝ) ^ Nat.ceil τ * (N : ℝ) ^ Nat.ceil τ) *
            ((Fintype.card ι + 1 : ℕ) : ℝ) ^ s) *
            ((2 : ℝ) ^ (s + 1) * (torusScaleConst ι ^ s * cNorm s g)) :=
          mul_le_mul_of_nonneg_left hdec (by have := hdioph.gamma_pos; positivity)
      _ = M := by simp only [M, pow_add]; ring
  have hcard : (((modeBox ι N).erase 0).card : ℝ) ≤
      (3 : ℝ) ^ Fintype.card ι * (N : ℝ) ^ Fintype.card ι :=
    (Nat.cast_le.2 Finset.card_erase_le).trans (card_modeBox_le N hN)
  calc cNorm s (homologicalTrunc ω N g)
      ≤ (((modeBox ι N).erase 0).card : ℝ) * (((s + 1 : ℕ) : ℝ) * M) := by
        rw [← mul_assoc]; exact hsum
    _ ≤ ((3 : ℝ) ^ Fintype.card ι * (N : ℝ) ^ Fintype.card ι) * (((s + 1 : ℕ) : ℝ) * M) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) hM0)
    _ = _ := by simp only [M, pow_add]; ring

/-- Rapid Fourier tail decay bound in `C^r` for `g - S_N g` when `s ≥ r + card ι + 1` and
`N ≥ 1`. -/
theorem cNorm_sub_fourierTrunc_le (r s N : ℕ) (hN : 1 ≤ N) (hs : r + Fintype.card ι + 1 ≤ s)
    {g : EuclideanSpace ℝ ι → ℝ} (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) :
    cNorm r (g - fourierTrunc N g) ≤
      (((r + 1 : ℕ) : ℝ) * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ r * (2 : ℝ) ^ (s + 1) *
        torusScaleConst ι ^ s * latticeWeightSum ι) *
        ((N : ℝ) ^ (s - (r + Fintype.card ι + 1)))⁻¹ * cNorm s g := by
  have htorus := toUnitTorus_mem_smoothFunctions hg_sm hg_per
  set c : (ι → ℤ) → ℂ := UnitAddTorus.mFourierCoeff (toUnitTorus g)
  set term : (ι → ℤ) → EuclideanSpace ℝ ι → ℝ := fun m θ ↦ (c m * tFourierMode m θ).re
  have hhasSum : ∀ θ : EuclideanSpace ℝ ι, HasSum (fun m ↦ term m θ) (g θ) := by
    intro θ
    have hpt := (Pi.hasSum.1 (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier htorus))
      (fun i ↦ ((scaleTorusEquiv ι).symm θ i : UnitAddCircle))
    have hre := Complex.reCLM.hasSum hpt
    have hlim : Complex.reCLM
        (toUnitTorus g (fun i ↦ ((scaleTorusEquiv ι).symm θ i : UnitAddCircle))) = g θ := by
      simp only [Complex.reCLM_apply]
      rw [toUnitTorus_coe hg_per, ContinuousLinearEquiv.apply_symm_apply, Complex.ofReal_re]
    rw [hlim] at hre
    exact hre.congr_fun fun m ↦ by
      simp only [term, Complex.reCLM_apply, Pi.smul_apply, smul_eq_mul]
      rw [← fourierMode_scaleTorusEquiv, ContinuousLinearEquiv.apply_symm_apply]
  have hdiff_eq : g - fourierTrunc N g =
      fun θ ↦ ∑' m : {m : ι → ℤ // m ∉ modeBox ι N}, term m.val θ := by
    funext θ
    have hhs := hhasSum θ
    have hsplit := hhs.summable.sum_add_tsum_subtype_compl (modeBox ι N)
    rw [hhs.tsum_eq] at hsplit
    rw [Pi.sub_apply, fourierTrunc, ← hsplit]
    exact add_sub_cancel_left _ _
  have hw_summable : ∀ k : ℕ, Summable fun m : ι → ℤ ↦
      ‖c m‖ * ((Fintype.card ι : ℝ) * ‖m‖) ^ k := fun k ↦ by
    have hs1 := TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow htorus
      (Nat.cast_nonneg (Fintype.card ι)) k
    refine hs1.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) k) (norm_nonneg _)
  have hdb := derivBound_toUnitTorus hg_sm hg_per s
  have hsmooth : ContDiff ℝ (s : WithTop ℕ∞) (fun x : ι → ℝ ↦ toUnitTorus g fun i ↦ x i) :=
    (TauCeti.UnitAddTorus.mem_smoothFunctions.1 htorus).of_le (by simp)
  set d : ℕ := s - (r + Fintype.card ι + 1)
  have hs_split : s = r + (Fintype.card ι + 1) + d := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have htsum_sub : (∑' m : {m : ι → ℤ // m ∉ modeBox ι N},
      ((1 + ‖m.val‖) ^ (Fintype.card ι + 1))⁻¹) ≤ latticeWeightSum ι := by
    have hfull := (TauCeti.summable_pi_int_one_add_norm_pow_inv (d := ι)
      (Nat.lt_succ_self _)).sum_add_tsum_subtype_compl (modeBox ι N)
    have hfin_nn : 0 ≤ ∑ m ∈ modeBox ι N, ((1 + ‖m‖) ^ (Fintype.card ι + 1))⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    change _ ≤ ∑' m : ι → ℤ, ((1 + ‖m‖) ^ (Fintype.card ι + 1))⁻¹
    linarith
  set M : ℝ := ((Fintype.card ι + 1 : ℕ) : ℝ) ^ r * (2 : ℝ) ^ (s + 1) *
    torusScaleConst ι ^ s * ((N : ℝ) ^ d)⁻¹ * cNorm s g
  have hM0 : 0 ≤ M := by
    have := one_le_torusScaleConst ι; have := cNorm_nonneg s g; positivity
  have hderiv : ∀ j ≤ r, derivSup j (g - fourierTrunc N g) ≤ M * latticeWeightSum ι := by
    intro j hj
    refine derivSup_le fun θ ↦ ?_
    rw [hdiff_eq]
    have hD := iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := (r : ℕ∞))
      (f := fun m : {m : ι → ℤ // m ∉ modeBox ι N} ↦ term m.val)
      (v := fun k (m : {m : ι → ℤ // m ∉ modeBox ι N}) ↦
        ‖c m.val‖ * ((Fintype.card ι : ℝ) * ‖m.val‖) ^ k)
      (fun m ↦ (Complex.reCLM.contDiff.comp (contDiff_const.mul
        (contDiff_fourierMode m.val))).of_le (by simp))
      (fun k _ ↦ (hw_summable k).subtype _)
      (fun k m y _ ↦ norm_iteratedFDeriv_re_mul_fourierMode_le (c m.val) m.val k y)
      (k := j) (by exact_mod_cast hj) θ
    rw [hD]
    have hbound : ∀ m : {m : ι → ℤ // m ∉ modeBox ι N},
        ‖iteratedFDeriv ℝ j (term m.val) θ‖ ≤
          M * ((1 + ‖m.val‖) ^ (Fintype.card ι + 1))⁻¹ := by
      intro m
      refine (norm_iteratedFDeriv_re_mul_fourierMode_le (c m.val) m.val j θ).trans ?_
      have hdec := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le
        (k := s) hsmooth hdb m.val
      have h1m : 1 ≤ 1 + ‖m.val‖ := le_add_of_nonneg_right (norm_nonneg _)
      have hNm : (N : ℝ) ≤ 1 + ‖m.val‖ := by
        have := le_norm_of_notMem_modeBox m.property; linarith
      have hn_le : (Fintype.card ι : ℝ) ^ j ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ r :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) j).trans
          (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos _) hj)
      have hm_le : ‖m.val‖ ^ j ≤ (1 + ‖m.val‖) ^ r :=
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith) j).trans (pow_le_pow_right₀ h1m hj)
      have hinv_d : ((1 + ‖m.val‖) ^ d)⁻¹ ≤ ((N : ℝ) ^ d)⁻¹ :=
        inv_anti₀ (pow_pos hNpos d) (pow_le_pow_left₀ hNpos.le hNm d)
      have hcm_eq : (1 + ‖m.val‖) ^ r * ‖c m.val‖ =
          ((1 + ‖m.val‖) ^ s * ‖c m.val‖) * ((1 + ‖m.val‖) ^ d)⁻¹ *
            ((1 + ‖m.val‖) ^ (Fintype.card ι + 1))⁻¹ := by
        rw [hs_split, pow_add, pow_add]
        have hp1 : (1 + ‖m.val‖) ^ (Fintype.card ι + 1) ≠ 0 := by positivity
        have hp2 : (1 + ‖m.val‖) ^ d ≠ 0 := by positivity
        field_simp [hp1, hp2]
      have hcm_le : (1 + ‖m.val‖) ^ r * ‖c m.val‖ ≤
          (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s * cNorm s g *
            ((N : ℝ) ^ d)⁻¹ * ((1 + ‖m.val‖) ^ (Fintype.card ι + 1))⁻¹ := by
        rw [hcm_eq]
        have h2 := mul_le_mul hdec hinv_d (by positivity) (by
          have := one_le_torusScaleConst ι; have := cNorm_nonneg s g; positivity)
        exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)
      rw [mul_pow]
      calc ‖c m.val‖ * ((Fintype.card ι : ℝ) ^ j * ‖m.val‖ ^ j)
          = (Fintype.card ι : ℝ) ^ j * (‖m.val‖ ^ j * ‖c m.val‖) := by ring
        _ ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ r * ((1 + ‖m.val‖) ^ r * ‖c m.val‖) :=
            mul_le_mul hn_le (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _))
              (by positivity) (by positivity)
        _ ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ r *
              ((2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s * cNorm s g *
                ((N : ℝ) ^ d)⁻¹ * ((1 + ‖m.val‖) ^ (Fintype.card ι + 1))⁻¹) :=
            mul_le_mul_of_nonneg_left hcm_le (by positivity)
        _ = M * ((1 + ‖m.val‖) ^ (Fintype.card ι + 1))⁻¹ := by simp only [M]; ring
    have hhas := (((TauCeti.summable_pi_int_one_add_norm_pow_inv (d := ι)
      (Nat.lt_succ_self _)).subtype
      (fun m : ι → ℤ ↦ m ∉ modeBox ι N)).hasSum).mul_left M
    exact (tsum_of_norm_bounded hhas hbound).trans (mul_le_mul_of_nonneg_left htsum_sub hM0)
  calc cNorm r (g - fourierTrunc N g)
      = ∑ j ∈ Finset.range (r + 1), derivSup j (g - fourierTrunc N g) := rfl
    _ ≤ ∑ _j ∈ Finset.range (r + 1), M * latticeWeightSum ι :=
        Finset.sum_le_sum fun j hj ↦ hderiv j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp only [M]; ring

/-- Recovery estimate for a zero-mean real smooth periodic function from its Diophantine
directional derivative. -/
theorem cNorm_zero_le_of_lineDerivR_of_torusMeanV_zero
    {ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    (s N : ℕ) (hN : 1 ≤ N) (hs : Fintype.card ι + 1 ≤ s)
    {g : EuclideanSpace ℝ ι → ℝ} (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g)
    (hmean : torusMeanV g = 0) :
    cNorm 0 g ≤
      (γ⁻¹ * (3 : ℝ) ^ Fintype.card ι * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ Nat.ceil τ) *
        (N : ℝ) ^ (Nat.ceil τ + Fintype.card ι) * cNorm 0 (lineDerivR g ω) +
      ((2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s * latticeWeightSum ι) *
        ((N : ℝ) ^ (s - (Fintype.card ι + 1)))⁻¹ * cNorm s g := by
  have hdecomp : g = homologicalTrunc ω N (lineDerivR g ω) + (g - fourierTrunc N g) := by
    rw [homologicalTrunc_lineDerivR hdioph N hg_sm hg_per hmean]
    funext θ; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hld_sm : ContDiff ℝ (⊤ : ℕ∞) (lineDerivR g ω) :=
    (hg_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hld_per : IsTwoPiPeriodic (lineDerivR g ω) := fun θ k ↦ by
    simp only [lineDerivR, hg_per.fderiv_self θ k]
  have hsb1 := isSmoothBounded_homologicalTrunc ω N (lineDerivR g ω)
  have hsb2 := (hg_per.isSmoothBounded hg_sm).sub (isSmoothBounded_fourierTrunc N g)
  have h1 := cNorm_homologicalTrunc_low_to_high hdioph 0 N hN hld_sm hld_per
  have h2 := cNorm_sub_fourierTrunc_le 0 s N hN (by omega) hg_sm hg_per
  simp only [Nat.zero_add, Nat.cast_one, mul_one, pow_zero, one_mul] at h1 h2
  conv_lhs => rw [hdecomp]
  exact (cNorm_add_le 0 hsb1 hsb2).trans (add_le_add h1 h2)

end FourierOperators

/-! ### Vector and product Fourier operators -/

section VectorFourier

variable {ι : Type*} [Fintype ι]

/-- Coordinatewise Fourier truncation $S_N$ on `EuclideanSpace ℝ ι → EuclideanSpace ℝ ι`. -/
noncomputable def fourierTruncVec (N : ℕ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ fourierTrunc N (fun x ↦ (g x).ofLp i) θ

/-- Coordinatewise Diophantine homological inverse $R_N$. -/
noncomputable def homologicalTruncVec (ω : EuclideanSpace ℝ ι) (N : ℕ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ homologicalTrunc ω N (fun x ↦ (g x).ofLp i) θ

/-- Coordinatewise Fourier truncation $S_N$ on phase-space deformations. -/
noncomputable def fourierTruncProd (N : ℕ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (fourierTruncVec N (fun x ↦ (g x).1) θ, fourierTruncVec N (fun x ↦ (g x).2) θ)

private lemma norm_euclideanProj_le_one (i : ι) :
    ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul, EuclideanSpace.proj, PiLp.proj_apply] using PiLp.norm_apply_le x i

private lemma cNorm_coord_le (k : ℕ) {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg : IsSmoothBounded g) (i : ι) :
    cNorm k (fun θ ↦ (g θ).ofLp i) ≤ cNorm k g :=
  (cNorm_comp_clm_left_le k (EuclideanSpace.proj (𝕜 := ℝ) i) hg).trans
    (mul_le_of_le_one_left (cNorm_nonneg k g) (norm_euclideanProj_le_one i))

private lemma cNorm_toLp_le (k : ℕ) {h : ι → EuclideanSpace ℝ ι → ℝ}
    (hh : ∀ i, IsSmoothBounded (h i)) :
    IsSmoothBounded (fun θ ↦ WithLp.toLp 2 fun i ↦ h i θ) ∧
      cNorm k (fun θ ↦ WithLp.toLp 2 fun i ↦ h i θ) ≤ ∑ i : ι, cNorm k (h i) := by
  classical
  let e (i : ι) : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have he_norm : ∀ i, ‖e i‖ = 1 := fun i ↦ by rw [EuclideanSpace.norm_eq]; simp [e, Pi.single_apply]
  let emb (i : ι) : ℝ →L[ℝ] EuclideanSpace ℝ ι :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e i)
  have hemb_norm : ∀ i, ‖emb i‖ ≤ 1 := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp [emb, norm_smul, he_norm i]
  have hfun : (fun θ ↦ WithLp.toLp 2 fun i ↦ h i θ) = fun θ ↦ ∑ i : ι, emb i (h i θ) := by
    funext θ; ext j; simp [emb, e, Pi.single_apply]
  rw [hfun]
  have hsb : ∀ i ∈ (Finset.univ : Finset ι), IsSmoothBounded (emb i ∘ h i) :=
    fun i _ ↦ (hh i).comp_clm_left (emb i)
  refine ⟨IsSmoothBounded.sum Finset.univ hsb, (cNorm_sum_le Finset.univ k hsb).trans ?_⟩
  exact Finset.sum_le_sum fun i _ ↦ (cNorm_comp_clm_left_le k (emb i) (hh i)).trans
    (mul_le_of_le_one_left (cNorm_nonneg k (h i)) (hemb_norm i))

lemma isTwoPiPeriodic_fourierTruncVec (N : ℕ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsTwoPiPeriodic (fourierTruncVec N g) := fun θ k ↦ by
  ext i; exact isTwoPiPeriodic_fourierTrunc N _ θ k

lemma contDiff_fourierTruncVec (N : ℕ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    ContDiff ℝ (⊤ : ℕ∞) (fourierTruncVec N g) :=
  (cNorm_toLp_le 0 (fun i ↦ isSmoothBounded_fourierTrunc N (fun x ↦ (g x).ofLp i))).1.1

lemma isSmoothBounded_fourierTruncVec (N : ℕ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsSmoothBounded (fourierTruncVec N g) :=
  (isTwoPiPeriodic_fourierTruncVec N g).isSmoothBounded (contDiff_fourierTruncVec N g)

lemma isTwoPiPeriodic_homologicalTruncVec (ω : EuclideanSpace ℝ ι) (N : ℕ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsTwoPiPeriodic (homologicalTruncVec ω N g) := fun θ k ↦ by
  ext i; exact isTwoPiPeriodic_homologicalTrunc ω N _ θ k

lemma contDiff_homologicalTruncVec (ω : EuclideanSpace ℝ ι) (N : ℕ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    ContDiff ℝ (⊤ : ℕ∞) (homologicalTruncVec ω N g) :=
  (cNorm_toLp_le 0 (fun i ↦ isSmoothBounded_homologicalTrunc ω N (fun x ↦ (g x).ofLp i))).1.1

lemma isSmoothBounded_homologicalTruncVec (ω : EuclideanSpace ℝ ι) (N : ℕ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsSmoothBounded (homologicalTruncVec ω N g) :=
  (isTwoPiPeriodic_homologicalTruncVec ω N g).isSmoothBounded (contDiff_homologicalTruncVec ω N g)

lemma isTwoPiPeriodic_fourierTruncProd (N : ℕ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    IsTwoPiPeriodic (fourierTruncProd N g) := fun θ k ↦
  Prod.ext (isTwoPiPeriodic_fourierTruncVec N _ θ k) (isTwoPiPeriodic_fourierTruncVec N _ θ k)

lemma contDiff_fourierTruncProd (N : ℕ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ContDiff ℝ (⊤ : ℕ∞) (fourierTruncProd N g) :=
  (contDiff_fourierTruncVec N _).prodMk (contDiff_fourierTruncVec N _)

lemma isSmoothBounded_fourierTruncProd (N : ℕ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    IsSmoothBounded (fourierTruncProd N g) :=
  (isTwoPiPeriodic_fourierTruncProd N g).isSmoothBounded (contDiff_fourierTruncProd N g)

lemma lineDerivR_homologicalTruncVec
    {ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    (N : ℕ) {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) (hmean : torusMeanV g = 0) :
    lineDerivR (homologicalTruncVec ω N g) ω = fourierTruncVec N g := by
  funext θ; ext i
  let hpi := EuclideanSpace.proj (𝕜 := ℝ) i
  have hdiff : DifferentiableAt ℝ (homologicalTruncVec ω N g) θ :=
    (contDiff_homologicalTruncVec ω N g).differentiable (by simp) θ
  have hfd := hpi.hasFDerivAt.comp θ hdiff.hasFDerivAt
  have hcoord_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (g x).ofLp i) := hpi.contDiff.comp hg_sm
  have hcoord_per : IsTwoPiPeriodic (fun x ↦ (g x).ofLp i) := fun x k ↦ by simp [hg_per x k]
  have hcoord_mean : torusMeanV (fun x ↦ (g x).ofLp i) = 0 := by
    change torusMeanV (hpi ∘ g) = 0
    rw [torusMeanV_comp_clm hpi hg_sm.continuous hg_per, hmean, map_zero]
  have hld := congrFun (lineDerivR_homologicalTrunc hdioph N hcoord_sm hcoord_per hcoord_mean) θ
  have h1 : (lineDerivR (homologicalTruncVec ω N g) ω θ).ofLp i =
      fderiv ℝ (hpi ∘ homologicalTruncVec ω N g) θ ω := by
    rw [hfd.fderiv]; rfl
  rw [h1]
  exact hld

lemma cNorm_fourierTruncVec_low_to_high (k N : ℕ) (hN : 1 ≤ N)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) :
    cNorm k (fourierTruncVec N g) ≤
      ((Fintype.card ι : ℝ) * (3 : ℝ) ^ Fintype.card ι * ((k + 1 : ℕ) : ℝ) *
        ((Fintype.card ι + 1 : ℕ) : ℝ) ^ k) *
        (N : ℝ) ^ (k + Fintype.card ι) * cNorm 0 g := by
  have hsb := hg_per.isSmoothBounded hg_sm
  refine (cNorm_toLp_le k (fun i ↦
    isSmoothBounded_fourierTrunc N (fun x ↦ (g x).ofLp i))).2.trans ?_
  calc ∑ i : ι, cNorm k (fourierTrunc N fun x ↦ (g x).ofLp i)
      ≤ ∑ _i : ι, ((3 : ℝ) ^ Fintype.card ι * ((k + 1 : ℕ) : ℝ) *
          ((Fintype.card ι + 1 : ℕ) : ℝ) ^ k) * (N : ℝ) ^ (k + Fintype.card ι) * cNorm 0 g :=
        Finset.sum_le_sum fun i _ ↦
          (cNorm_fourierTrunc_low_to_high k N hN
            ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg_sm)
            (fun x m ↦ by simp [hg_per x m])).trans
            (mul_le_mul_of_nonneg_left (cNorm_coord_le 0 hsb i) (by positivity))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma cNorm_fourierTruncProd_low_to_high (k N : ℕ) (hN : 1 ≤ N)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) :
    cNorm k (fourierTruncProd N g) ≤
      (2 * (Fintype.card ι : ℝ) * (3 : ℝ) ^ Fintype.card ι * ((k + 1 : ℕ) : ℝ) *
        ((Fintype.card ι + 1 : ℕ) : ℝ) ^ k) *
        (N : ℝ) ^ (k + Fintype.card ι) * cNorm 0 g := by
  have hsb := hg_per.isSmoothBounded hg_sm
  have h1 := cNorm_fourierTruncVec_low_to_high k N hN hg_sm.fst
    (fun θ m ↦ congrArg Prod.fst (hg_per θ m))
  have h2 := cNorm_fourierTruncVec_low_to_high k N hN hg_sm.snd
    (fun θ m ↦ congrArg Prod.snd (hg_per θ m))
  have hC0 : 0 ≤ ((Fintype.card ι : ℝ) * (3 : ℝ) ^ Fintype.card ι * ((k + 1 : ℕ) : ℝ) *
      ((Fintype.card ι + 1 : ℕ) : ℝ) ^ k) * (N : ℝ) ^ (k + Fintype.card ι) := by positivity
  exact (cNorm_prodMk_le k (isSmoothBounded_fourierTruncVec N _)
    (isSmoothBounded_fourierTruncVec N _)).trans
    ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left (cNorm_fst_le 0 hsb) hC0))
      (h2.trans (mul_le_mul_of_nonneg_left (cNorm_snd_le 0 hsb) hC0))).trans_eq (by ring))

lemma cNorm_homologicalTruncVec_low_to_high
    {ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    (k N : ℕ) (hN : 1 ≤ N)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) :
    cNorm k (homologicalTruncVec ω N g) ≤
      ((Fintype.card ι : ℝ) * γ⁻¹ * (3 : ℝ) ^ Fintype.card ι * ((k + 1 : ℕ) : ℝ) *
        ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (k + Nat.ceil τ)) *
        (N : ℝ) ^ (k + Nat.ceil τ + Fintype.card ι) * cNorm 0 g := by
  have hsb := hg_per.isSmoothBounded hg_sm
  refine (cNorm_toLp_le k (fun i ↦
    isSmoothBounded_homologicalTrunc ω N (fun x ↦ (g x).ofLp i))).2.trans ?_
  calc ∑ i : ι, cNorm k (homologicalTrunc ω N fun x ↦ (g x).ofLp i)
      ≤ ∑ _i : ι, (γ⁻¹ * (3 : ℝ) ^ Fintype.card ι * ((k + 1 : ℕ) : ℝ) *
          ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (k + Nat.ceil τ)) *
          (N : ℝ) ^ (k + Nat.ceil τ + Fintype.card ι) * cNorm 0 g :=
        Finset.sum_le_sum fun i _ ↦
          (cNorm_homologicalTrunc_low_to_high hdioph k N hN
            ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg_sm)
            (fun x m ↦ by simp [hg_per x m])).trans
            (mul_le_mul_of_nonneg_left (cNorm_coord_le 0 hsb i)
              (by have := hdioph.gamma_pos; positivity))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma cNorm_homologicalTruncVec_same_order
    {ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    (s N : ℕ) (hN : 1 ≤ N)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) :
    cNorm s (homologicalTruncVec ω N g) ≤
      ((Fintype.card ι : ℝ) * γ⁻¹ * (3 : ℝ) ^ Fintype.card ι * ((s + 1 : ℕ) : ℝ) *
        ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (s + Nat.ceil τ) *
        (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s) *
        (N : ℝ) ^ (Nat.ceil τ + Fintype.card ι) * cNorm s g := by
  have hsb := hg_per.isSmoothBounded hg_sm
  refine (cNorm_toLp_le s (fun i ↦
    isSmoothBounded_homologicalTrunc ω N (fun x ↦ (g x).ofLp i))).2.trans ?_
  calc ∑ i : ι, cNorm s (homologicalTrunc ω N fun x ↦ (g x).ofLp i)
      ≤ ∑ _i : ι, (γ⁻¹ * (3 : ℝ) ^ Fintype.card ι * ((s + 1 : ℕ) : ℝ) *
          ((Fintype.card ι + 1 : ℕ) : ℝ) ^ (s + Nat.ceil τ) *
          (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s) *
          (N : ℝ) ^ (Nat.ceil τ + Fintype.card ι) * cNorm s g :=
        Finset.sum_le_sum fun i _ ↦
          (cNorm_homologicalTrunc_same_order hdioph s N hN
            ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg_sm)
            (fun x m ↦ by simp [hg_per x m])).trans
            (mul_le_mul_of_nonneg_left (cNorm_coord_le s hsb i)
              (by have := hdioph.gamma_pos; have := one_le_torusScaleConst ι; positivity))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma cNorm_sub_fourierTruncVec_le (r s N : ℕ) (hN : 1 ≤ N) (hs : r + Fintype.card ι + 1 ≤ s)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) :
    cNorm r (g - fourierTruncVec N g) ≤
      ((Fintype.card ι : ℝ) * ((r + 1 : ℕ) : ℝ) * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ r *
        (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s * latticeWeightSum ι) *
        ((N : ℝ) ^ (s - (r + Fintype.card ι + 1)))⁻¹ * cNorm s g := by
  have hsb := hg_per.isSmoothBounded hg_sm
  let coord (i : ι) : EuclideanSpace ℝ ι → ℝ := fun x ↦ (g x).ofLp i
  have hcoord_per : ∀ i, IsTwoPiPeriodic (coord i) := fun i x m ↦ by simp [coord, hg_per x m]
  have hcoord_sb : ∀ i, IsSmoothBounded (coord i - fourierTrunc N (coord i)) := fun i ↦
    ((hcoord_per i).isSmoothBounded
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg_sm)).sub
      (isSmoothBounded_fourierTrunc N (coord i))
  have hsub_eq : g - fourierTruncVec N g =
      fun θ ↦ WithLp.toLp 2 fun i ↦ (coord i - fourierTrunc N (coord i)) θ := by
    funext θ; ext i; rfl
  rw [hsub_eq]
  refine (cNorm_toLp_le r hcoord_sb).2.trans ?_
  calc ∑ i : ι, cNorm r (coord i - fourierTrunc N (coord i))
      ≤ ∑ _i : ι, (((r + 1 : ℕ) : ℝ) * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ r * (2 : ℝ) ^ (s + 1) *
          torusScaleConst ι ^ s * latticeWeightSum ι) *
          ((N : ℝ) ^ (s - (r + Fintype.card ι + 1)))⁻¹ * cNorm s g :=
        Finset.sum_le_sum fun i _ ↦
          (cNorm_sub_fourierTrunc_le r s N hN hs
            ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg_sm) (hcoord_per i)).trans
            (mul_le_mul_of_nonneg_left (cNorm_coord_le s hsb i)
              (by have := one_le_torusScaleConst ι; have := latticeWeightSum_nonneg ι; positivity))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma cNorm_sub_fourierTruncProd_le (r s N : ℕ) (hN : 1 ≤ N) (hs : r + Fintype.card ι + 1 ≤ s)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hg_sm : ContDiff ℝ (⊤ : ℕ∞) g) (hg_per : IsTwoPiPeriodic g) :
    cNorm r (g - fourierTruncProd N g) ≤
      (2 * (Fintype.card ι : ℝ) * ((r + 1 : ℕ) : ℝ) * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ r *
        (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s * latticeWeightSum ι) *
        ((N : ℝ) ^ (s - (r + Fintype.card ι + 1)))⁻¹ * cNorm s g := by
  have hsb := hg_per.isSmoothBounded hg_sm
  have hsub_eq : g - fourierTruncProd N g =
      fun θ ↦ (((fun x ↦ (g x).1) - fourierTruncVec N (fun x ↦ (g x).1)) θ,
        ((fun x ↦ (g x).2) - fourierTruncVec N (fun x ↦ (g x).2)) θ) := rfl
  rw [hsub_eq]
  have hsb1 := (hsb.comp_clm_left (ContinuousLinearMap.fst ℝ _ _)).sub
    (isSmoothBounded_fourierTruncVec N (fun x ↦ (g x).1))
  have hsb2 := (hsb.comp_clm_left (ContinuousLinearMap.snd ℝ _ _)).sub
    (isSmoothBounded_fourierTruncVec N (fun x ↦ (g x).2))
  have h1 := cNorm_sub_fourierTruncVec_le r s N hN hs hg_sm.fst
    (fun θ m ↦ congrArg Prod.fst (hg_per θ m))
  have h2 := cNorm_sub_fourierTruncVec_le r s N hN hs hg_sm.snd
    (fun θ m ↦ congrArg Prod.snd (hg_per θ m))
  have hC0 : 0 ≤ ((Fintype.card ι : ℝ) * ((r + 1 : ℕ) : ℝ) * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ r *
      (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s * latticeWeightSum ι) *
      ((N : ℝ) ^ (s - (r + Fintype.card ι + 1)))⁻¹ := by
    have := one_le_torusScaleConst ι; have := latticeWeightSum_nonneg ι; positivity
  exact (cNorm_prodMk_le r hsb1 hsb2).trans
    ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left (cNorm_fst_le s hsb) hC0))
      (h2.trans (mul_le_mul_of_nonneg_left (cNorm_snd_le s hsb) hC0))).trans_eq (by ring))

/-- Matrix-entry recovery bound for an operator-valued zero-mean map `Ω : E → (E →L[ℝ] E)`. -/
theorem cNorm_zero_clm_le_of_lineDerivR_of_torusMeanV_zero
    {ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    (s N : ℕ) (hN : 1 ≤ N) (hs : Fintype.card ι + 1 ≤ s)
    {Ω : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)}
    (hΩ_sm : ContDiff ℝ (⊤ : ℕ∞) Ω) (hΩ_per : IsTwoPiPeriodic Ω) (hmean : torusMeanV Ω = 0) :
    cNorm 0 Ω ≤
      ((Fintype.card ι : ℝ) ^ 2 * γ⁻¹ * (3 : ℝ) ^ Fintype.card ι *
        ((Fintype.card ι + 1 : ℕ) : ℝ) ^ Nat.ceil τ) *
        (N : ℝ) ^ (Nat.ceil τ + Fintype.card ι) * cNorm 0 (lineDerivR Ω ω) +
      ((Fintype.card ι : ℝ) ^ 2 * (2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s *
        latticeWeightSum ι) * ((N : ℝ) ^ (s - (Fintype.card ι + 1)))⁻¹ * cNorm s Ω := by
  classical
  have hsb := hΩ_per.isSmoothBounded hΩ_sm
  have hsb_ld : IsSmoothBounded (lineDerivR Ω ω) := hsb.lineDeriv ω
  let e (i : ι) : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have he_norm : ∀ i, ‖e i‖ = 1 := fun i ↦ by
    rw [EuclideanSpace.norm_eq]; simp [e, Pi.single_apply]
  let entry (i j : ι) : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
    (innerSL ℝ (e i)).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (e j))
  have hentry_norm : ∀ i j, ‖entry i j‖ ≤ 1 := fun i j ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
      simp only [entry, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        ContinuousLinearMap.apply_apply, Real.norm_eq_abs, one_mul]
      calc |⟪e i, A (e j)⟫_ℝ| ≤ ‖e i‖ * ‖A (e j)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (‖A‖ * ‖e j‖) := mul_le_mul (by rw [he_norm i]) (A.le_opNorm _) (norm_nonneg _)
            zero_le_one
        _ = ‖A‖ := by rw [he_norm j, mul_one, one_mul]
  have hentry_bd : ∀ i j, cNorm 0 (entry i j ∘ Ω) ≤
      (γ⁻¹ * (3 : ℝ) ^ Fintype.card ι * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ Nat.ceil τ) *
        (N : ℝ) ^ (Nat.ceil τ + Fintype.card ι) * cNorm 0 (lineDerivR Ω ω) +
      ((2 : ℝ) ^ (s + 1) * torusScaleConst ι ^ s * latticeWeightSum ι) *
        ((N : ℝ) ^ (s - (Fintype.card ι + 1)))⁻¹ * cNorm s Ω := by
    intro i j
    have hg_sm : ContDiff ℝ (⊤ : ℕ∞) (entry i j ∘ Ω) := (entry i j).contDiff.comp hΩ_sm
    have hg_per : IsTwoPiPeriodic (entry i j ∘ Ω) := hΩ_per.comp_left _
    have hg_mean : torusMeanV (entry i j ∘ Ω) = 0 := by
      rw [torusMeanV_comp_clm (entry i j) hΩ_sm.continuous hΩ_per, hmean, map_zero]
    have hrec :=
      cNorm_zero_le_of_lineDerivR_of_torusMeanV_zero hdioph s N hN hs hg_sm hg_per hg_mean
    have hld_eq : lineDerivR (entry i j ∘ Ω) ω = entry i j ∘ lineDerivR Ω ω := by
      funext θ
      have hfd := (entry i j).hasFDerivAt.comp θ (hΩ_sm.differentiable (by simp) θ).hasFDerivAt
      simp only [lineDerivR, hfd.fderiv, ContinuousLinearMap.comp_apply, Function.comp_apply]
    have hld_le : cNorm 0 (lineDerivR (entry i j ∘ Ω) ω) ≤ cNorm 0 (lineDerivR Ω ω) := by
      rw [hld_eq]
      exact (cNorm_comp_clm_left_le 0 (entry i j) hsb_ld).trans
        (mul_le_of_le_one_left (cNorm_nonneg 0 _) (hentry_norm i j))
    have hs_le : cNorm s (entry i j ∘ Ω) ≤ cNorm s Ω :=
      (cNorm_comp_clm_left_le s (entry i j) hsb).trans
        (mul_le_of_le_one_left (cNorm_nonneg s Ω) (hentry_norm i j))
    exact hrec.trans (add_le_add
      (mul_le_mul_of_nonneg_left hld_le (by have := hdioph.gamma_pos; positivity))
      (mul_le_mul_of_nonneg_left hs_le (by
        have := one_le_torusScaleConst ι; have := latticeWeightSum_nonneg ι; positivity)))
  refine cNorm_zero_le fun θ ↦ ?_
  have hA_le : ‖Ω θ‖ ≤ ∑ i : ι, ∑ j : ι, ‖(entry i j ∘ Ω) θ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) fun v ↦ ?_
    have hv_decomp : v = ∑ j : ι, (v.ofLp j) • e j := by
      ext k; simp [e, Pi.single_apply]
    have hAv_decomp : Ω θ v = ∑ i : ι, ((Ω θ v).ofLp i) • e i := by
      ext k; simp [e, Pi.single_apply]
    calc ‖Ω θ v‖
        = ‖∑ i : ι, ((Ω θ v).ofLp i) • e i‖ := congrArg norm hAv_decomp
      _ ≤ ∑ i : ι, ‖((Ω θ v).ofLp i) • e i‖ := norm_sum_le _ _
      _ = ∑ i : ι, |(Ω θ v).ofLp i| := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, he_norm i, mul_one]
      _ ≤ ∑ i : ι, ∑ j : ι, ‖(entry i j ∘ Ω) θ‖ * ‖v‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcoord : (Ω θ v).ofLp i = ∑ j : ι, v.ofLp j * (entry i j ∘ Ω) θ := by
            change EuclideanSpace.proj (𝕜 := ℝ) i (Ω θ v) = _
            conv_lhs => rw [hv_decomp]
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, map_smul, smul_eq_mul]
            congr 1
            simp only [entry, Function.comp_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.apply_apply, innerSL_apply_apply, PiLp.inner_apply]
            simp [e, Pi.single_apply]
          rw [hcoord]
          exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (abs_nonneg _)
      _ = (∑ i : ι, ∑ j : ι, ‖(entry i j ∘ Ω) θ‖) * ‖v‖ := by simp only [← Finset.sum_mul]
  calc ‖Ω θ‖
      ≤ ∑ i : ι, ∑ j : ι, ‖(entry i j ∘ Ω) θ‖ := hA_le
    _ ≤ ∑ i : ι, ∑ j : ι, cNorm 0 (entry i j ∘ Ω) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          norm_apply_le_cNorm_zero (hsb.comp_clm_left (entry i j)) θ
    _ ≤ ∑ _i : ι, ∑ _j : ι, _ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_bd i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end VectorFourier

/-! ### Exactness of symplectic pullback and automatic isotropy -/

section AutomaticIsotropy

variable {ι : Type*}

lemma fderiv_torusEmbedding_apply [Finite ι] (I₀ : EuclideanSpace ℝ ι)
    {u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (φ a : EuclideanSpace ℝ ι) :
    fderiv ℝ (torusEmbedding I₀ u v) φ a = (a + fderiv ℝ u φ a, fderiv ℝ v φ a) := by
  have := Fintype.ofFinite ι
  have h : HasFDerivAt (fun x ↦ (x + u x, I₀ + v x))
      ((ContinuousLinearMap.id ℝ _ + fderiv ℝ u φ).prod (fderiv ℝ v φ)) φ :=
    ((hasFDerivAt_id φ).add (hu φ).hasFDerivAt).prodMk ((hv φ).hasFDerivAt.const_add I₀)
  change fderiv ℝ (fun x ↦ (x + u x, I₀ + v x)) φ a = _
  rw [h.fderiv]; simp

/-- Exactness of the symplectic pullback on any smooth $2\pi\mathbb{Z}^\iota$-periodic torus
embedding: `ω₀(DK(φ) a, DK(φ) b)` has torus mean zero. -/
theorem torusMeanV_symplectic_pullback_eq_zero [Fintype ι] (I₀ : EuclideanSpace ℝ ι)
    {u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu_sm : ContDiff ℝ (⊤ : ℕ∞) u) (hv_sm : ContDiff ℝ (⊤ : ℕ∞) v)
    (hu_per : IsTwoPiPeriodic u) (hv_per : IsTwoPiPeriodic v) (a b : EuclideanSpace ℝ ι) :
    torusMeanV (fun φ ↦ TauCeti.stdSymplecticForm
      (fderiv ℝ (torusEmbedding I₀ u v) φ a) (fderiv ℝ (torusEmbedding I₀ u v) φ b)) = 0 := by
  let g₁ : EuclideanSpace ℝ ι → ℝ := fun φ ↦ ⟪a + fderiv ℝ u φ a, v φ⟫_ℝ
  let g₂ : EuclideanSpace ℝ ι → ℝ := fun φ ↦ ⟪b + fderiv ℝ u φ b, v φ⟫_ℝ
  have hdu : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ u) := hu_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hg₁_sm : ContDiff ℝ (⊤ : ℕ∞) g₁ :=
    (contDiff_const.add (hdu.clm_apply contDiff_const)).inner ℝ hv_sm
  have hg₂_sm : ContDiff ℝ (⊤ : ℕ∞) g₂ :=
    (contDiff_const.add (hdu.clm_apply contDiff_const)).inner ℝ hv_sm
  have hg₁_per : IsTwoPiPeriodic g₁ := fun θ k ↦ by
    simp only [g₁, hu_per.fderiv_self θ k, hv_per θ k]
  have hg₂_per : IsTwoPiPeriodic g₂ := fun θ k ↦ by
    simp only [g₂, hu_per.fderiv_self θ k, hv_per θ k]
  have hdiff_eq : (fun φ ↦ TauCeti.stdSymplecticForm
      (fderiv ℝ (torusEmbedding I₀ u v) φ a) (fderiv ℝ (torusEmbedding I₀ u v) φ b)) =
      lineDerivR g₁ b - lineDerivR g₂ a := by
    funext φ
    have hfd_u : HasFDerivAt (fun x ↦ a + fderiv ℝ u x a)
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) a).comp
          (fderiv ℝ (fderiv ℝ u) φ)) φ :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) a).hasFDerivAt.comp φ
        (hdu.differentiable (by simp) φ).hasFDerivAt).const_add a
    have hfd_u' : HasFDerivAt (fun x ↦ b + fderiv ℝ u x b)
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) b).comp
          (fderiv ℝ (fderiv ℝ u) φ)) φ :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) b).hasFDerivAt.comp φ
        (hdu.differentiable (by simp) φ).hasFDerivAt).const_add b
    have hfd_g1 := hfd_u.inner ℝ ((hv_sm.differentiable (by simp) φ).hasFDerivAt)
    have hfd_g2 := hfd_u'.inner ℝ ((hv_sm.differentiable (by simp) φ).hasFDerivAt)
    have hsymm : fderiv ℝ (fderiv ℝ u) φ b a = fderiv ℝ (fderiv ℝ u) φ a b :=
      (hu_sm.contDiffAt.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).isSymmSndFDerivAt
        (by norm_num [minSmoothness_of_isRCLikeNormedField]) b a
    rw [Pi.sub_apply, lineDerivR, lineDerivR, hfd_g1.fderiv, hfd_g2.fderiv,
      fderiv_torusEmbedding_apply I₀ (hu_sm.differentiable (by simp))
        (hv_sm.differentiable (by simp)) φ a,
      fderiv_torusEmbedding_apply I₀ (hu_sm.differentiable (by simp))
        (hv_sm.differentiable (by simp)) φ b,
      TauCeti.stdSymplecticForm_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.apply_apply, fderivInnerCLM_apply, hsymm]
    rw [real_inner_comm (fderiv ℝ v φ a) (b + fderiv ℝ u φ b)]
    ring
  rw [hdiff_eq]
  have hc1 : Continuous (lineDerivR g₁ b) :=
    (hg₁_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
  have hc2 : Continuous (lineDerivR g₂ a) :=
    (hg₂_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
  have hp1 : IsTwoPiPeriodic (lineDerivR g₁ b) := fun θ k ↦ by
    simp only [lineDerivR, hg₁_per.fderiv_self θ k]
  have hp2 : IsTwoPiPeriodic (lineDerivR g₂ a) := fun θ k ↦ by
    simp only [lineDerivR, hg₂_per.fderiv_self θ k]
  rw [torusMeanV_sub hc1 hp1 hc2 hp2, torusMeanV_lineDerivR_real hg₁_sm hg₁_per b,
    torusMeanV_lineDerivR_real hg₂_sm hg₂_per a, sub_zero]

/-- **Automatic Isotropy**: every smooth $2\pi\mathbb{Z}^\iota$-periodic torus embedding carrying a
Diophantine linear flow of a $C^\infty$ Hamiltonian vector field is automatically isotropic for the
standard symplectic form. -/
theorem isIsotropic_of_hamiltonian_invariance [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {H : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (Set.univ ×ˢ D))
    {I₀ ω : EuclideanSpace ℝ ι} {γ τ : ℝ} (hdioph : IsDiophantineVector ω.ofLp γ τ)
    {u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu_sm : ContDiff ℝ (⊤ : ℕ∞) u) (hv_sm : ContDiff ℝ (⊤ : ℕ∞) v)
    (hu_per : IsTwoPiPeriodic u) (hv_per : IsTwoPiPeriodic v)
    (hvD : ∀ φ, I₀ + v φ ∈ D)
    (hinv : ∀ φ, fderiv ℝ (torusEmbedding I₀ u v) φ ω =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField H
        (torusEmbedding I₀ u v φ)) :
    ∀ φ a b, TauCeti.stdSymplecticForm
      (fderiv ℝ (torusEmbedding I₀ u v) φ a) (fderiv ℝ (torusEmbedding I₀ u v) φ b) = 0 := by
  intro φ a b
  let K := torusEmbedding I₀ u v
  let X := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField H
  let ψ : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ TauCeti.stdSymplecticForm (fderiv ℝ K x a) (fderiv ℝ K x b)
  have hK_sm : ContDiff ℝ (⊤ : ℕ∞) K :=
    (contDiff_id.add hu_sm).prodMk (contDiff_const.add hv_sm)
  have hK_df : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ K) := hK_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hK_df_per : IsTwoPiPeriodic (fderiv ℝ K) := fun x k ↦ ContinuousLinearMap.ext fun c ↦ by
    rw [fderiv_torusEmbedding_apply I₀ (hu_sm.differentiable (by simp))
          (hv_sm.differentiable (by simp)),
      fderiv_torusEmbedding_apply I₀ (hu_sm.differentiable (by simp))
          (hv_sm.differentiable (by simp)),
      hu_per.fderiv_self x k, hv_per.fderiv_self x k]
  have hψ_eq : ψ = fun x ↦ ⟪(fderiv ℝ K x a).1, (fderiv ℝ K x b).2⟫_ℝ -
      ⟪(fderiv ℝ K x a).2, (fderiv ℝ K x b).1⟫_ℝ :=
    funext fun x ↦ TauCeti.stdSymplecticForm_apply _ _
  have hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    rw [hψ_eq]
    have ha := hK_df.clm_apply (contDiff_const (c := a))
    have hb := hK_df.clm_apply (contDiff_const (c := b))
    exact (ha.fst.inner ℝ hb.snd).sub (ha.snd.inner ℝ hb.fst)
  have hψ_per : IsTwoPiPeriodic ψ := fun x k ↦ by simp only [ψ, hK_df_per x k]
  have hψ_mean : torusMeanV ψ = 0 :=
    torusMeanV_symplectic_pullback_eq_zero I₀ hu_sm hv_sm hu_per hv_per a b
  have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D) := isOpen_univ.prod hD
  have hψ_der : ∀ x, lineDerivR ψ ω x = 0 := by
    intro x
    have hx_mem : K x ∈ (Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D := ⟨mem_univ _, hvD x⟩
    have hH_at : ContDiffAt ℝ (⊤ : ℕ∞) H (K x) := hH.contDiffAt (hopen.mem_nhds hx_mem)
    have hX_at : DifferentiableAt ℝ X (K x) := by
      have hfdH : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ H) (K x) :=
        hH_at.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      let hbil := LinearMap.toContinuousBilinearMap
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).toBilinForm
      have hX_eq : X = hbil.inverse ∘ fderiv ℝ H :=
        funext fun y ↦ (TauCeti.stdSymplecticForm
          (V := EuclideanSpace ℝ ι)).hamiltonianVectorField_def H y
      rw [hX_eq]
      exact (hbil.inverse.contDiff.contDiffAt.comp (K x) hfdH).differentiableAt (by simp)
    have hsymm : ∀ c : EuclideanSpace ℝ ι,
        fderiv ℝ (fun y ↦ fderiv ℝ K y c) x ω = fderiv ℝ X (K x) (fderiv ℝ K x c) := by
      intro c
      have h1 : HasFDerivAt (fun y ↦ fderiv ℝ K y c)
          ((ContinuousLinearMap.apply ℝ _ c).comp (fderiv ℝ (fderiv ℝ K) x)) x := by
        change HasFDerivAt ((ContinuousLinearMap.apply ℝ _ c) ∘ fderiv ℝ K) _ x
        exact (ContinuousLinearMap.apply ℝ _ c).hasFDerivAt.comp x
          (hK_df.differentiable (by simp) x).hasFDerivAt
      have h2 : HasFDerivAt (fun y ↦ fderiv ℝ K y ω)
          ((ContinuousLinearMap.apply ℝ _ ω).comp (fderiv ℝ (fderiv ℝ K) x)) x := by
        change HasFDerivAt ((ContinuousLinearMap.apply ℝ _ ω) ∘ fderiv ℝ K) _ x
        exact (ContinuousLinearMap.apply ℝ _ ω).hasFDerivAt.comp x
          (hK_df.differentiable (by simp) x).hasFDerivAt
      have h3 : HasFDerivAt (X ∘ K) ((fderiv ℝ X (K x)).comp (fderiv ℝ K x)) x :=
        hX_at.hasFDerivAt.comp x (hK_sm.differentiable (by simp) x).hasFDerivAt
      have hfun : (fun y ↦ fderiv ℝ K y ω) = X ∘ K := funext hinv
      rw [hfun] at h2
      have h23 := congrArg (fun L ↦ L c) (h2.unique h3)
      have hsym := ((hK_sm.contDiffAt (x := x)).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).isSymmSndFDerivAt
        (by norm_num [minSmoothness_of_isRCLikeNormedField]) ω c
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hsym]
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using h23
    have hfa : HasFDerivAt (fun y ↦ fderiv ℝ K y a) (fderiv ℝ (fun y ↦ fderiv ℝ K y a) x) x :=
      ((hK_df.clm_apply contDiff_const).differentiable (by simp) x).hasFDerivAt
    have hfb : HasFDerivAt (fun y ↦ fderiv ℝ K y b) (fderiv ℝ (fun y ↦ fderiv ℝ K y b) x) x :=
      ((hK_df.clm_apply contDiff_const).differentiable (by simp) x).hasFDerivAt
    have hfd_ψ : HasFDerivAt
        (fun y ↦ ⟪(fderiv ℝ K y a).1, (fderiv ℝ K y b).2⟫_ℝ -
          ⟪(fderiv ℝ K y a).2, (fderiv ℝ K y b).1⟫_ℝ) _ x :=
      ((hasFDerivAt_fst.comp x hfa).inner ℝ (hasFDerivAt_snd.comp x hfb)).sub
        ((hasFDerivAt_snd.comp x hfa).inner ℝ (hasFDerivAt_fst.comp x hfb))
    have hval : lineDerivR ψ ω x =
        TauCeti.stdSymplecticForm (fderiv ℝ (fun y ↦ fderiv ℝ K y a) x ω) (fderiv ℝ K x b) +
        TauCeti.stdSymplecticForm (fderiv ℝ K x a) (fderiv ℝ (fun y ↦ fderiv ℝ K y b) x ω) := by
      rw [lineDerivR, hψ_eq, hfd_ψ.fderiv]
      simp only [sub_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', TauCeti.stdSymplecticForm_apply]
      ring
    rw [hval, hsymm a, hsymm b]
    exact (TauCeti.stdSymplecticForm
      (V := EuclideanSpace ℝ ι)).apply_fderiv_hamiltonianVectorField_add
      (hH_at.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) (fderiv ℝ K x a) (fderiv ℝ K x b)
  exact eq_zero_of_lineDerivR_eq_zero_of_torusMeanV_zero hdioph hψ_sm hψ_per hψ_der hψ_mean φ

end AutomaticIsotropy

end Dynamics
