module

public import PaperLib.Analysis.Fourier.BohrCharacters
public import PaperLib.Analysis.Fourier.BohrAlmostPeriodic
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Star

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Besicovitch Space of Almost Periodic Functions

Standard theory of the Besicovitch space $AP^2(\mathbb{R})$ as the Hilbert space completion of
trigonometric polynomials under the Besicovitch inner product, its unitary identification with
$L^2_\mu(\mathbb{R}_B)$ on the Bohr compactification and $\ell^2(\mathbb{R})$ via the Bohr
transform, and the $C^*$-algebra identification
$AP(\mathbb{R}) \simeq⋆ₐ[ℂ] C(\mathbb{R}_B, \mathbb{C})$, building on the Bohr compactification
and character theory in `PaperLib.Analysis.Fourier.BohrCharacters`. All proofs use only the
standard Lean axioms.

## Main declarations

- `Fourier.trigPolySubmodule`, `Fourier.trigPolyOfFinsupp`, `Fourier.besicovitchInner`,
  `Fourier.besicovitchInner_realExpChar`: trigonometric polynomials and orthonormality of
  exponential characters in the Besicovitch inner product.
- `Fourier.meanValueL2`, `Fourier.bohrCoeffL2`, `Fourier.bohrSpectrumL2`, `Fourier.shiftEll2`,
  `Fourier.bohrHilbertBasis`: $L^2_\mu(\mathbb{R}_B)$ Fourier operators and the orthonormal
  Hilbert basis of Bohr characters.
- `Fourier.TrigPoly`, `Fourier.BesicovitchSpace`, `Fourier.besicovitchToL2Bohr`,
  `Fourier.besicovitchToL2Bohr_unique`: Hilbert completion $AP^2(\mathbb{R})$ and its unique
  unitary identification with $L^2_\mu(\mathbb{R}_B)$.
- `Fourier.bohrTransformL2`, `Fourier.bohrTransform`, `Fourier.meanValue`,
  `Fourier.mulRealExpCharBesicovitch`, `Fourier.BesicovitchSpace.bohrSpectrum`: unitary Bohr
  transforms, mean value, modulation, and Bohr spectrum.
- `Fourier.almostPeriodicSubalgebra`, `Fourier.apBohrEquiv`, `Fourier.apToBesicovitch`:
  isometric $*$-algebra isomorphism $AP(\mathbb{R}) \simeq⋆ₐ[ℂ] C(\mathbb{R}_B, \mathbb{C})$ and
  continuous embedding into $AP^2(\mathbb{R})$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction

namespace Fourier

/-! ### 1. Trigonometric polynomials and the Besicovitch inner product -/

/-- The subspace $\mathcal{T} \subset (\mathbb{R} \to \mathbb{C})$ of trigonometric polynomials. -/
@[expose] def trigPolySubmodule : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ (Set.range realExpChar)

/-- Definitional unfolding of `trigPolySubmodule`. -/
theorem trigPolySubmodule_def :
    trigPolySubmodule = Submodule.span ℂ (Set.range realExpChar) := rfl

/-- A trigonometric polynomial on $\mathbb{R}$ associated with `a : ℝ →₀ ℂ`. -/
@[expose] def trigPolyOfFinsupp (a : ℝ →₀ ℂ) (x : ℝ) : ℂ :=
  ∑ lam ∈ a.support, a lam * realExpChar lam x

/-- Definitional unfolding of `trigPolyOfFinsupp`. -/
theorem trigPolyOfFinsupp_def (a : ℝ →₀ ℂ) (x : ℝ) :
    trigPolyOfFinsupp a x = ∑ lam ∈ a.support, a lam * realExpChar lam x := rfl

private theorem trigPolyOfFinsupp_eq_linearCombination (a : ℝ →₀ ℂ) :
    trigPolyOfFinsupp a = Finsupp.linearCombination ℂ realExpChar a := by
  ext x; simp [trigPolyOfFinsupp_def, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

/-- Every finitely supported linear combination `trigPolyOfFinsupp a` lies in
`trigPolySubmodule`. -/
theorem trigPolyOfFinsupp_mem (a : ℝ →₀ ℂ) :
    trigPolyOfFinsupp a ∈ trigPolySubmodule := by
  rw [trigPolyOfFinsupp_eq_linearCombination, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem trigPolySubmodule fun lam _ ↦
    Submodule.smul_mem trigPolySubmodule (a lam) (Submodule.subset_span ⟨lam, rfl⟩)

/-- The Besicovitch inner product
$\langle p, q \rangle = \lim_{R \to \infty} \frac{1}{2R} \int_{-R}^R p(x)\overline{q(x)}\,dx$. -/
@[expose] def besicovitchInner (p q : ℝ → ℂ) : ℂ :=
  limUnder atTop fun R : ℝ ↦ ((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R, p x * star (q x)

/-- Definitional unfolding of `besicovitchInner`. -/
theorem besicovitchInner_def (p q : ℝ → ℂ) :
    besicovitchInner p q =
      limUnder atTop fun R : ℝ ↦ ((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R, p x * star (q x) := rfl

private theorem tendsto_realExpChar_average (alpha beta : ℝ) :
    Tendsto
      (fun R : ℝ ↦ ((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R,
        realExpChar alpha x * star (realExpChar beta x))
      atTop (𝓝 (by classical exact if alpha = beta then 1 else 0)) := by
  classical
  by_cases hab : alpha = beta
  · subst hab; simp only [↓reduceIte]
    have hev : ∀ᶠ R : ℝ in atTop,
        ((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R,
          realExpChar alpha x * star (realExpChar alpha x) = 1 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hprod : ∀ x : ℝ, realExpChar alpha x * star (realExpChar alpha x) = 1 := fun x ↦ by
        rw [← realExpChar_neg, ← realExpChar_add, add_neg_cancel, realExpChar_zero]
      simp_rw [hprod, intervalIntegral.integral_const]
      have hRne : (2 * (R : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hR.ne')
      have hsub : (R - -R : ℝ) • (1 : ℂ) = 2 * (R : ℂ) := by
        rw [Complex.real_smul]; push_cast; ring
      rw [hsub, inv_mul_cancel₀ hRne]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · simp only [hab, ↓reduceIte]
    set delta : ℝ := alpha - beta
    have hdelta : delta ≠ 0 := sub_ne_zero.mpr hab
    have hcid : Complex.I * (delta : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hdelta)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ R : ℝ in atTop,
        ‖((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R,
          realExpChar alpha x * star (realExpChar beta x)‖ ≤ (|delta|⁻¹) * R⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hprod : ∀ x : ℝ,
          realExpChar alpha x * star (realExpChar beta x) =
            Complex.exp (Complex.I * (delta : ℂ) * (x : ℂ)) := fun x ↦ by
        rw [← realExpChar_neg, ← realExpChar_add, ← sub_eq_add_neg, realExpChar_def]
      simp_rw [hprod]
      have hderiv : ∀ x ∈ Set.uIcc (-R) R,
          HasDerivAt (fun t : ℝ ↦ (Complex.I * (delta : ℂ))⁻¹ *
            Complex.exp (Complex.I * (delta : ℂ) * (t : ℂ)))
            (Complex.exp (Complex.I * (delta : ℂ) * (x : ℂ))) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (delta : ℂ) * (t : ℂ))
            (Complex.I * (delta : ℂ)) x := by
          simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (delta : ℂ))
        convert ((Complex.hasDerivAt_exp (Complex.I * (delta : ℂ) * (x : ℂ))).comp x h1).const_mul
          (Complex.I * (delta : ℂ))⁻¹ using 1
        · rfl
        · field_simp [hcid]
      have hint : IntervalIntegrable
          (fun x : ℝ ↦ Complex.exp (Complex.I * (delta : ℂ) * (x : ℂ)))
          MeasureTheory.volume (-R) R :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← mul_sub,
        norm_mul, norm_mul, norm_inv, norm_inv, norm_mul, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
      have hexp_diff : ‖Complex.exp (Complex.I * (delta : ℂ) * (R : ℂ)) -
          Complex.exp (Complex.I * (delta : ℂ) * ((-R : ℝ) : ℂ))‖ ≤ 2 := by
        calc ‖Complex.exp (Complex.I * (delta : ℂ) * (R : ℂ)) -
              Complex.exp (Complex.I * (delta : ℂ) * ((-R : ℝ) : ℂ))‖
            ≤ ‖Complex.exp (Complex.I * (delta : ℂ) * (R : ℂ))‖ +
                ‖Complex.exp (Complex.I * (delta : ℂ) * ((-R : ℝ) : ℂ))‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              rw [← realExpChar_def, ← realExpChar_def, norm_realExpChar, norm_realExpChar]
          _ = 2 := by norm_num
      calc (2 * R)⁻¹ * (|delta|⁻¹ *
            ‖Complex.exp (Complex.I * (delta : ℂ) * (R : ℂ)) -
              Complex.exp (Complex.I * (delta : ℂ) * ((-R : ℝ) : ℂ))‖)
          ≤ (2 * R)⁻¹ * (|delta|⁻¹ * 2) := by gcongr
        _ = |delta|⁻¹ * R⁻¹ := by field_simp [hR.ne']
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
    simpa using tendsto_inv_atTop_zero.const_mul (|delta|⁻¹)

/-- Orthonormality of $\{e_\lambda : \lambda \in \mathbb{R}\}$ in the Besicovitch inner product. -/
theorem besicovitchInner_realExpChar (alpha beta : ℝ) :
    besicovitchInner (realExpChar alpha) (realExpChar beta) =
      by classical exact if alpha = beta then 1 else 0 :=
  (tendsto_realExpChar_average alpha beta).limUnder_eq

/-! ### 2. Orthonormal Hilbert basis of Bohr characters in $L^2_\mu(\mathbb{R}_B)$ -/

/-- The mean value $\mathbf{m}(f) = \int_{\mathbb{R}_B} f(\xi)\,d\mu(\xi)$ for
$f \in L^2_\mu(\mathbb{R}_B)$. -/
@[expose] def meanValueL2 (f : Lp ℂ 2 bohrMeasure) : ℂ :=
  ∫ xi, (f : BohrReal → ℂ) xi ∂bohrMeasure

/-- Definitional unfolding of `meanValueL2`. -/
theorem meanValueL2_def (f : Lp ℂ 2 bohrMeasure) :
    meanValueL2 f = ∫ xi, (f : BohrReal → ℂ) xi ∂bohrMeasure := rfl

/-- The $\lambda$-th Bohr coefficient of $f \in L^2_\mu(\mathbb{R}_B)$. -/
@[expose] def bohrCoeffL2 (f : Lp ℂ 2 bohrMeasure) (lam : ℝ) : ℂ :=
  ∫ xi, (f : BohrReal → ℂ) xi * star (bohrCharCts lam xi) ∂bohrMeasure

/-- Definitional unfolding of `bohrCoeffL2`. -/
theorem bohrCoeffL2_def (f : Lp ℂ 2 bohrMeasure) (lam : ℝ) :
    bohrCoeffL2 f lam =
      ∫ xi, (f : BohrReal → ℂ) xi * star (bohrCharCts lam xi) ∂bohrMeasure := rfl

/-- The Bohr spectrum $\Sigma(f) = \{\lambda \in \mathbb{R} : \widehat{f}(\lambda) \neq 0\}$ of
$f \in L^2_\mu(\mathbb{R}_B)$. -/
@[expose] def bohrSpectrumL2 (f : Lp ℂ 2 bohrMeasure) : Set ℝ :=
  {lam : ℝ | bohrCoeffL2 f lam ≠ 0}

/-- Definitional unfolding of `bohrSpectrumL2`. -/
theorem bohrSpectrumL2_def (f : Lp ℂ 2 bohrMeasure) :
    bohrSpectrumL2 f = {lam : ℝ | bohrCoeffL2 f lam ≠ 0} := rfl

/-- The translation shift operator
$S_\lambda : \ell^2(\mathbb{R}) \simeqₗᵢ[ℂ] \ell^2(\mathbb{R})$. -/
@[expose] def shiftEll2 (lam : ℝ) : lp (fun _ : ℝ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℝ ↦ ℂ) 2 where
  toFun f := ⟨fun alpha ↦ f (alpha - lam), (memℓp_gen_iff (by norm_num)).mpr
    (((memℓp_gen_iff (by norm_num)).mp (lp.memℓp f)).comp_injective (Equiv.subRight lam).injective)⟩
  invFun f := ⟨fun alpha ↦ f (alpha + lam), (memℓp_gen_iff (by norm_num)).mpr
    (((memℓp_gen_iff (by norm_num)).mp (lp.memℓp f)).comp_injective (Equiv.addRight lam).injective)⟩
  left_inv f := by ext alpha; simp
  right_inv f := by ext alpha; simp
  map_add' f g := by ext alpha; rfl
  map_smul' c f := by ext alpha; rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1; exact (Equiv.subRight lam).tsum_eq fun alpha ↦ ‖f alpha‖ ^ (2 : ℝ≥0∞).toReal

/-- Pointwise evaluation of `shiftEll2 lam f`. -/
@[simp] theorem shiftEll2_apply (lam : ℝ) (f : lp (fun _ : ℝ ↦ ℂ) 2) (alpha : ℝ) :
    shiftEll2 lam f alpha = f (alpha - lam) := rfl

/-- Inner product of two Bohr characters in $L^2_\mu(\mathbb{R}_B)$. -/
theorem inner_bohrCharLp (alpha beta : ℝ) :
    ⟪bohrCharLp alpha, bohrCharLp beta⟫_ℂ =
      by classical exact if alpha = beta then 1 else 0 := by
  classical
  rw [L2.inner_def, bohrCharLp_def, bohrCharLp_def]
  have hae : (fun xi : BohrReal ↦
      ⟪(ContinuousMap.toLp 2 bohrMeasure ℂ (bohrCharCts alpha) : BohrReal → ℂ) xi,
        (ContinuousMap.toLp 2 bohrMeasure ℂ (bohrCharCts beta) : BohrReal → ℂ) xi⟫_ℂ)
      =ᵐ[bohrMeasure] fun xi : BohrReal ↦ bohrCharCts (-alpha + beta) xi := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) bohrMeasure (bohrCharCts alpha),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) bohrMeasure (bohrCharCts beta)] with xi ha hb
    rw [RCLike.inner_apply, ha, hb]
    have hsub : (-alpha + beta : ℝ) = beta - alpha := by ring
    rw [hsub, bohrCharCts_sub_apply]; simp only [RCLike.star_def]
  rw [integral_congr_ae hae, integral_bohrChar_eq_ite]
  by_cases hab : alpha = beta
  · subst hab; simp
  · have hne : (-alpha + beta : ℝ) ≠ 0 := fun h ↦ hab (by linarith)
    simp [hab, hne]

/-- Orthonormality of $\{\chi_\lambda : \lambda \in \mathbb{R}\}$ in $L^2_\mu(\mathbb{R}_B)$. -/
theorem orthonormal_bohrCharLp : Orthonormal ℂ bohrCharLp := by
  classical
  refine orthonormal_iff_ite.mpr fun alpha beta ↦ ?_; rw [inner_bohrCharLp]

/-- The orthogonal complement of the span of `{bohrCharLp lam | lam : ℝ}` is `⊥`. -/
theorem span_bohrCharLp_orthogonal_eq_bot :
    (Submodule.span ℂ (Set.range bohrCharLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf; rw [Submodule.mem_orthogonal] at hf
  have hchar : ∀ g ∈ bohrCharStarSubalgebra,
      ⟪ContinuousMap.toLp 2 bohrMeasure ℂ g, f⟫_ℂ = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_
      (mem_span_bohrCharCts_of_mem_bohrCharStarSubalgebra hg)
    · rintro _ ⟨lam, rfl⟩; exact hf (bohrCharLp lam) (Submodule.subset_span ⟨lam, rfl⟩)
    · simp
    · intro u v _ _ hu hv; rw [map_add, inner_add_left, hu, hv, add_zero]
    · intro c u _ hu; rw [map_smul, inner_smul_left, hu, mul_zero]
  have hcts : ∀ g : C(BohrReal, ℂ), ⟪ContinuousMap.toLp 2 bohrMeasure ℂ g, f⟫_ℂ = 0 := fun g ↦ by
    have hcont : Continuous
        (fun h : C(BohrReal, ℂ) ↦ ⟪ContinuousMap.toLp 2 bohrMeasure ℂ h, f⟫_ℂ) :=
      ((ContinuousMap.toLp 2 bohrMeasure ℂ).continuous).inner continuous_const
    have hcl : g ∈ closure (bohrCharStarSubalgebra : Set C(BohrReal, ℂ)) := by
      rw [← StarSubalgebra.topologicalClosure_coe, bohrCharStarSubalgebra_topologicalClosure_eq_top]
      exact SetLike.mem_coe.mpr trivial
    exact (isClosed_singleton.preimage hcont).closure_subset_iff.mpr (fun h hh ↦ hchar h hh) hcl
  have hdense : DenseRange (ContinuousMap.toLp 2 bohrMeasure ℂ) :=
    ContinuousMap.toLp_denseRange ℂ bohrMeasure ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hall : ∀ y : Lp ℂ 2 bohrMeasure, ⟪y, f⟫_ℂ = 0 := fun y ↦ by
    have hcont : Continuous (fun z : Lp ℂ 2 bohrMeasure ↦ ⟪z, f⟫_ℂ) :=
      continuous_id.inner continuous_const
    have hsub : Set.range (ContinuousMap.toLp 2 bohrMeasure ℂ) ⊆
        (fun z : Lp ℂ 2 bohrMeasure ↦ ⟪z, f⟫_ℂ) ⁻¹' {0} := by rintro _ ⟨g, rfl⟩; exact hcts g
    have hcl := (isClosed_singleton.preimage hcont).closure_subset_iff.mpr hsub
    rw [hdense.closure_range] at hcl; exact hcl (Set.mem_univ y)
  exact inner_self_eq_zero.mp (hall f)

/-- The canonical orthonormal Hilbert basis of $L^2_\mu(\mathbb{R}_B)$ indexed by $\mathbb{R}$. -/
def bohrHilbertBasis : HilbertBasis ℝ ℂ (Lp ℂ 2 bohrMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_bohrCharLp span_bohrCharLp_orthogonal_eq_bot

/-- Evaluation of `bohrHilbertBasis` at frequency `lam` gives `bohrCharLp lam`. -/
@[simp] theorem bohrHilbertBasis_apply (lam : ℝ) : bohrHilbertBasis lam = bohrCharLp lam := by
  rw [bohrHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- The $\lambda$-th coordinate of $f \in L^2_\mu(\mathbb{R}_B)$ in `bohrHilbertBasis`. -/
theorem bohrHilbertBasis_repr_apply (f : Lp ℂ 2 bohrMeasure) (lam : ℝ) :
    bohrHilbertBasis.repr f lam = bohrCoeffL2 f lam := by
  rw [HilbertBasis.repr_apply_apply, bohrHilbertBasis_apply, bohrCharLp_def,
    L2.inner_def, bohrCoeffL2_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) bohrMeasure (bohrCharCts lam)]
    with xi hxi
  rw [RCLike.inner_apply, hxi]; simp only [RCLike.star_def]

private theorem intervalIntegrable_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : (fun x : ℝ ↦ ∑ j ∈ insert i s, f j x) =
        fun x : ℝ ↦ f i x + ∑ j ∈ s, f j x := by ext x; exact Finset.sum_insert hi
    rw [hsum]; exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : (fun x : ℝ ↦ ∑ j ∈ insert i s, f j x) =
        fun x : ℝ ↦ f i x + ∑ j ∈ s, f j x := by ext x; exact Finset.sum_insert hi
    rw [hsum, Finset.sum_insert hi,
      intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum_complex s f a b fun j hj ↦
          hf j (Finset.mem_insert_of_mem hj)), ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem tendsto_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (l : ι → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun R : ℝ ↦ ∑ i ∈ s, f i R) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- On finite trigonometric polynomials, the Besicovitch inner product coincides with the
$L^2_\mu(\mathbb{R}_B)$ inner product. -/
theorem besicovitchInner_trigPoly_eq_inner_bohr (a b : ℝ →₀ ℂ) :
    besicovitchInner (trigPolyOfFinsupp a) (trigPolyOfFinsupp b) =
      ⟪∑ lam ∈ b.support, b lam • bohrCharLp lam,
        ∑ lam ∈ a.support, a lam • bohrCharLp lam⟫_ℂ := by
  classical
  have hRHS :
      ⟪∑ lam ∈ b.support, b lam • bohrCharLp lam,
          ∑ lam ∈ a.support, a lam • bohrCharLp lam⟫_ℂ =
        ∑ alpha ∈ a.support, ∑ beta ∈ b.support,
          a alpha * star (b beta) * (if alpha = beta then 1 else 0) := by
    rw [sum_inner]
    have hswap : (∑ beta ∈ b.support,
        ⟪b beta • bohrCharLp beta, ∑ alpha ∈ a.support, a alpha • bohrCharLp alpha⟫_ℂ) =
      ∑ alpha ∈ a.support, ∑ beta ∈ b.support,
        ⟪b beta • bohrCharLp beta, a alpha • bohrCharLp alpha⟫_ℂ := by
      simp_rw [inner_sum]; exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun alpha _ ↦ Finset.sum_congr rfl fun beta _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, inner_bohrCharLp]
    by_cases hab : alpha = beta
    · subst hab; simp [mul_comm]
    · have hba : beta ≠ alpha := Ne.symm hab; simp [hab, hba]
  rw [hRHS, besicovitchInner_def]
  have hint_term : ∀ (alpha beta R : ℝ),
      IntervalIntegrable (fun x : ℝ ↦ realExpChar alpha x * star (realExpChar beta x))
        volume (-R) R := fun alpha beta R ↦
    (by simp only [realExpChar_def]; fun_prop :
      Continuous fun x : ℝ ↦ realExpChar alpha x * star (realExpChar beta x)).intervalIntegrable
      (-R) R
  have htend : Tendsto (fun R : ℝ ↦ ((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R,
      trigPolyOfFinsupp a x * star (trigPolyOfFinsupp b x)) atTop
      (𝓝 (∑ alpha ∈ a.support, ∑ beta ∈ b.support,
        a alpha * star (b beta) * (if alpha = beta then 1 else 0))) := by
    have heq : ∀ R : ℝ, ((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R,
        trigPolyOfFinsupp a x * star (trigPolyOfFinsupp b x) =
        ∑ alpha ∈ a.support, ∑ beta ∈ b.support, a alpha * star (b beta) *
          (((2 * (R : ℂ))⁻¹) * ∫ x in (-R)..R,
            realExpChar alpha x * star (realExpChar beta x)) := fun R ↦ by
      have hpoint : ∀ x : ℝ, trigPolyOfFinsupp a x * star (trigPolyOfFinsupp b x) =
          ∑ alpha ∈ a.support, ∑ beta ∈ b.support,
            (a alpha * star (b beta)) * (realExpChar alpha x * star (realExpChar beta x)) := by
        intro x; rw [trigPolyOfFinsupp_def, trigPolyOfFinsupp_def, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun alpha _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun beta _ ↦ ?_; rw [star_mul']; ring
      simp_rw [hpoint]
      rw [intervalIntegral_finset_sum_complex a.support _ (-R) R
        (fun alpha _ ↦ intervalIntegrable_finset_sum_complex b.support _ (-R) R
          fun beta _ ↦ (hint_term alpha beta R).const_mul _)]
      simp_rw [intervalIntegral_finset_sum_complex b.support _ (-R) R
        (fun beta _ ↦ (hint_term _ beta R).const_mul _), intervalIntegral.integral_const_mul]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun alpha _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun beta _ ↦ ?_; ring
    simp_rw [heq]
    refine tendsto_finset_sum_complex a.support _ _ fun alpha _ ↦ ?_
    refine tendsto_finset_sum_complex b.support _ _ fun beta _ ↦ ?_
    exact tendsto_const_nhds.mul (tendsto_realExpChar_average alpha beta)
  exact htend.limUnder_eq

/-! ### 3. Bundled trigonometric polynomials and the Besicovitch space $AP^2$ -/

/-- Bundled diamond-free carrier for trigonometric polynomials on $\mathbb{R}$. -/
structure TrigPoly : Type where
  /-- Underlying complex-valued function on $\mathbb{R}$. -/
  toFun : ℝ → ℂ
  /-- Membership in the $\mathbb{C}$-linear span of $\{e_\lambda : \lambda \in \mathbb{R}\}$. -/
  mem_trigPoly' : toFun ∈ trigPolySubmodule

/-- Coercion of `TrigPoly` to functions `ℝ → ℂ`. -/
instance : FunLike TrigPoly ℝ ℂ where
  coe p := p.toFun
  coe_injective p q h := by cases p; cases q; congr

/-- Extensionality for trigonometric polynomials. -/
@[ext] theorem TrigPoly.ext {p q : TrigPoly} (h : ∀ x : ℝ, p x = q x) : p = q :=
  DFunLike.ext p q h

/-- Pointwise evaluation of a `TrigPoly` constructed by `⟨f, hf⟩`. -/
@[simp] theorem TrigPoly.coe_mk (f : ℝ → ℂ) (hf : f ∈ trigPolySubmodule) (x : ℝ) :
    (⟨f, hf⟩ : TrigPoly) x = f x := rfl

/-- Every `p : TrigPoly` belongs to `trigPolySubmodule`. -/
theorem TrigPoly.mem_trigPoly (p : TrigPoly) : (p : ℝ → ℂ) ∈ trigPolySubmodule := p.mem_trigPoly'

/-- Zero element of `TrigPoly`. -/
instance : Zero TrigPoly := ⟨⟨0, Submodule.zero_mem _⟩⟩

/-- Pointwise addition on `TrigPoly`. -/
instance : Add TrigPoly :=
  ⟨fun p q ↦ ⟨p.toFun + q.toFun, Submodule.add_mem _ p.mem_trigPoly' q.mem_trigPoly'⟩⟩

/-- Pointwise negation on `TrigPoly`. -/
instance : Neg TrigPoly := ⟨fun p ↦ ⟨-p.toFun, Submodule.neg_mem _ p.mem_trigPoly'⟩⟩

/-- Pointwise subtraction on `TrigPoly`. -/
instance : Sub TrigPoly :=
  ⟨fun p q ↦ ⟨p.toFun - q.toFun, Submodule.sub_mem _ p.mem_trigPoly' q.mem_trigPoly'⟩⟩

/-- Additive commutative group structure on `TrigPoly`. -/
instance : AddCommGroup TrigPoly where
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel _
  add_comm a b := by ext x; exact add_comm _ _

/-- Complex vector space structure on `TrigPoly`. -/
instance : Module ℂ TrigPoly where
  smul c p := ⟨c • p.toFun, Submodule.smul_mem _ c p.mem_trigPoly'⟩
  one_smul p := by ext x; exact one_mul (p x)
  mul_smul c d p := by ext x; exact mul_assoc c d (p x)
  smul_zero c := by ext x; exact mul_zero c
  smul_add c p q := by ext x; exact mul_add c (p x) (q x)
  add_smul c d p := by ext x; exact add_mul c d (p x)
  zero_smul p := by ext x; exact zero_mul (p x)

/-- Pointwise evaluation of `0 : TrigPoly`. -/
@[simp] theorem TrigPoly.zero_apply (x : ℝ) : (0 : TrigPoly) x = 0 := rfl

/-- Pointwise evaluation of `p + q` in `TrigPoly`. -/
@[simp] theorem TrigPoly.add_apply (p q : TrigPoly) (x : ℝ) : (p + q) x = p x + q x := rfl

/-- Pointwise evaluation of `-p` in `TrigPoly`. -/
@[simp] theorem TrigPoly.neg_apply (p : TrigPoly) (x : ℝ) : (-p) x = -p x := rfl

/-- Pointwise evaluation of `p - q` in `TrigPoly`. -/
@[simp] theorem TrigPoly.sub_apply (p q : TrigPoly) (x : ℝ) : (p - q) x = p x - q x := rfl

/-- Pointwise evaluation of `c • p` in `TrigPoly`. -/
@[simp] theorem TrigPoly.smul_apply (c : ℂ) (p : TrigPoly) (x : ℝ) : (c • p) x = c * p x := rfl

private theorem exists_finsupp_of_mem_trigPolySubmodule {f : ℝ → ℂ}
    (hf : f ∈ trigPolySubmodule) : ∃ a : ℝ →₀ ℂ, trigPolyOfFinsupp a = f := by
  rw [trigPolySubmodule_def, Finsupp.mem_span_range_iff_exists_finsupp] at hf
  obtain ⟨a, rfl⟩ := hf
  exact ⟨a, trigPolyOfFinsupp_eq_linearCombination a⟩

private theorem trigPolyOfFinsupp_injective : Function.Injective trigPolyOfFinsupp := by
  classical
  intro a b hab; ext mu
  have hsingle : trigPolyOfFinsupp (Finsupp.single mu 1) = realExpChar mu := by
    ext x; simp [trigPolyOfFinsupp_def]
  have hinner : ∀ c : ℝ →₀ ℂ,
      besicovitchInner (trigPolyOfFinsupp c) (realExpChar mu) = c mu := fun c ↦ by
    have hsum1 :
        ∑ lam ∈ (Finsupp.single mu (1 : ℂ)).support,
          (Finsupp.single mu (1 : ℂ)) lam • bohrCharLp lam = bohrCharLp mu := by
      simp [Finsupp.support_single]
    rw [← hsingle, besicovitchInner_trigPoly_eq_inner_bohr, hsum1, inner_sum]
    by_cases hmu : mu ∈ c.support
    · rw [Finset.sum_eq_single mu]
      · rw [inner_smul_right, inner_bohrCharLp]; simp
      · intro lam _ hlam
        have hne : mu ≠ lam := Ne.symm hlam
        rw [inner_smul_right, inner_bohrCharLp]; simp [hne]
      · intro hnot; exact False.elim (hnot hmu)
    · rw [Finsupp.notMem_support_iff.mp hmu, Finset.sum_eq_zero]
      intro lam hlam
      have hne : mu ≠ lam := fun h ↦ hmu (h ▸ hlam)
      rw [inner_smul_right, inner_bohrCharLp]; simp [hne]
  rw [← hinner a, hab, hinner b]

private def trigPolyToFinsupp (p : TrigPoly) : ℝ →₀ ℂ :=
  Classical.choose (exists_finsupp_of_mem_trigPolySubmodule p.mem_trigPoly')

private theorem trigPolyOfFinsupp_trigPolyToFinsupp_fun (p : TrigPoly) :
    trigPolyOfFinsupp (trigPolyToFinsupp p) = (p : ℝ → ℂ) :=
  Classical.choose_spec (exists_finsupp_of_mem_trigPolySubmodule p.mem_trigPoly')

private theorem trigPolyToFinsupp_add (p q : TrigPoly) :
    trigPolyToFinsupp (p + q) = trigPolyToFinsupp p + trigPolyToFinsupp q := by
  apply trigPolyOfFinsupp_injective
  ext x
  have hp := congrFun (trigPolyOfFinsupp_trigPolyToFinsupp_fun p) x
  have hq := congrFun (trigPolyOfFinsupp_trigPolyToFinsupp_fun q) x
  have hpq := congrFun (trigPolyOfFinsupp_trigPolyToFinsupp_fun (p + q)) x
  have hrhs : trigPolyOfFinsupp (trigPolyToFinsupp p + trigPolyToFinsupp q) x =
      trigPolyOfFinsupp (trigPolyToFinsupp p) x + trigPolyOfFinsupp (trigPolyToFinsupp q) x := by
    simp only [trigPolyOfFinsupp_eq_linearCombination, map_add, Pi.add_apply]
  rw [hpq, hrhs, hp, hq]; rfl

private theorem trigPolyToFinsupp_smul (c : ℂ) (p : TrigPoly) :
    trigPolyToFinsupp (c • p) = c • trigPolyToFinsupp p := by
  apply trigPolyOfFinsupp_injective
  ext x
  have hp := congrFun (trigPolyOfFinsupp_trigPolyToFinsupp_fun p) x
  have hcp := congrFun (trigPolyOfFinsupp_trigPolyToFinsupp_fun (c • p)) x
  have hrhs : trigPolyOfFinsupp (c • trigPolyToFinsupp p) x =
      c * trigPolyOfFinsupp (trigPolyToFinsupp p) x := by
    simp only [trigPolyOfFinsupp_eq_linearCombination, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hcp, hrhs, hp]; rfl

private def trigPolyToL2Fun (p : TrigPoly) : Lp ℂ 2 bohrMeasure :=
  Finsupp.linearCombination ℂ bohrCharLp (trigPolyToFinsupp p)

private theorem trigPolyToL2Fun_apply (p : TrigPoly) :
    trigPolyToL2Fun p =
      ∑ lam ∈ (trigPolyToFinsupp p).support, (trigPolyToFinsupp p) lam • bohrCharLp lam := by
  simp [trigPolyToL2Fun, Finsupp.linearCombination_apply, Finsupp.sum]

private theorem trigPolyToL2Fun_injective : Function.Injective trigPolyToL2Fun := by
  intro p q h
  have hlin : Function.Injective (Finsupp.linearCombination ℂ bohrCharLp) :=
    orthonormal_bohrCharLp.linearIndependent
  have hfin : trigPolyToFinsupp p = trigPolyToFinsupp q := hlin h
  apply TrigPoly.ext; intro x
  exact congrFun ((trigPolyOfFinsupp_trigPolyToFinsupp_fun p).symm.trans
    ((congrArg trigPolyOfFinsupp hfin).trans (trigPolyOfFinsupp_trigPolyToFinsupp_fun q))) x

private theorem inner_trigPolyToL2Fun (p q : TrigPoly) :
    ⟪trigPolyToL2Fun p, trigPolyToL2Fun q⟫_ℂ = besicovitchInner q p := by
  rw [trigPolyToL2Fun_apply, trigPolyToL2Fun_apply,
    ← besicovitchInner_trigPoly_eq_inner_bohr (trigPolyToFinsupp q) (trigPolyToFinsupp p),
    trigPolyOfFinsupp_trigPolyToFinsupp_fun, trigPolyOfFinsupp_trigPolyToFinsupp_fun]

/-- Core inner product space structure on trigonometric polynomials `TrigPoly`. -/
@[expose, instance_reducible]
def trigPolyCore : InnerProductSpace.Core ℂ TrigPoly where
  inner p q := besicovitchInner q p
  conj_inner_symm p q := by rw [← inner_trigPolyToL2Fun, ← inner_trigPolyToL2Fun, inner_conj_symm]
  re_inner_nonneg p := by rw [← inner_trigPolyToL2Fun]; exact inner_self_nonneg
  definite p h := by
    have h0 : trigPolyToL2Fun 0 = 0 := by
      have hfin0 : trigPolyToFinsupp 0 = 0 := trigPolyOfFinsupp_injective (by
        ext x; rw [trigPolyOfFinsupp_trigPolyToFinsupp_fun]; simp [trigPolyOfFinsupp_def])
      simp [trigPolyToL2Fun, hfin0]
    rw [← inner_trigPolyToL2Fun, inner_self_eq_zero] at h
    exact trigPolyToL2Fun_injective (h.trans h0.symm)
  add_left p q r := by
    have hadd : trigPolyToL2Fun (p + q) = trigPolyToL2Fun p + trigPolyToL2Fun q := by
      simp [trigPolyToL2Fun, trigPolyToFinsupp_add, map_add]
    rw [← inner_trigPolyToL2Fun, ← inner_trigPolyToL2Fun, ← inner_trigPolyToL2Fun,
      hadd, inner_add_left]
  smul_left p q c := by
    have hsmul : trigPolyToL2Fun (c • p) = c • trigPolyToL2Fun p := by
      simp [trigPolyToL2Fun, trigPolyToFinsupp_smul, map_smul]
    rw [← inner_trigPolyToL2Fun, ← inner_trigPolyToL2Fun, hsmul, inner_smul_left]

/-- Normed additive commutative group structure on `TrigPoly` from `trigPolyCore`. -/
instance : NormedAddCommGroup TrigPoly := trigPolyCore.toNormedAddCommGroup

/-- Complex inner product space structure on `TrigPoly` from `trigPolyCore`. -/
instance : InnerProductSpace ℂ TrigPoly := InnerProductSpace.ofCore trigPolyCore.toCore

/-- The inner product on `TrigPoly` satisfies `⟪p, q⟫_ℂ = besicovitchInner q p`. -/
theorem TrigPoly.inner_eq_besicovitchInner (p q : TrigPoly) :
    ⟪p, q⟫_ℂ = besicovitchInner q p := rfl

/-- Construct a `TrigPoly` from finitely supported Fourier coefficients `a : ℝ →₀ ℂ`. -/
@[expose] def TrigPoly.ofFinsupp (a : ℝ →₀ ℂ) : TrigPoly :=
  ⟨trigPolyOfFinsupp a, trigPolyOfFinsupp_mem a⟩

/-- Pointwise evaluation of `TrigPoly.ofFinsupp a`. -/
@[simp] theorem TrigPoly.ofFinsupp_apply (a : ℝ →₀ ℂ) (x : ℝ) :
    TrigPoly.ofFinsupp a x = trigPolyOfFinsupp a x := rfl

private theorem trigPolyToFinsupp_ofFinsupp (a : ℝ →₀ ℂ) :
    trigPolyToFinsupp (TrigPoly.ofFinsupp a) = a :=
  trigPolyOfFinsupp_injective (trigPolyOfFinsupp_trigPolyToFinsupp_fun _)

/-- The character $e_\lambda(x) = e^{i\lambda x}$ bundled as a `TrigPoly`. -/
@[expose] def TrigPoly.expChar (lam : ℝ) : TrigPoly :=
  ⟨realExpChar lam, Submodule.subset_span ⟨lam, rfl⟩⟩

/-- Pointwise evaluation of `TrigPoly.expChar lam`. -/
@[simp] theorem TrigPoly.expChar_apply (lam x : ℝ) :
    TrigPoly.expChar lam x = realExpChar lam x := rfl

/-- Multiplication by $e_\lambda$ preserves `trigPolySubmodule`. -/
theorem mul_realExpChar_mem_trigPolySubmodule (lam : ℝ) {f : ℝ → ℂ}
    (hf : f ∈ trigPolySubmodule) :
    (fun x ↦ realExpChar lam x * f x) ∈ trigPolySubmodule := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨mu, rfl⟩
    have heq : (fun x ↦ realExpChar lam x * realExpChar mu x) = realExpChar (lam + mu) := by
      ext x; exact (realExpChar_add lam mu x).symm
    rw [heq]; exact Submodule.subset_span ⟨lam + mu, rfl⟩
  · have h0 : (fun x : ℝ ↦ realExpChar lam x * (0 : ℝ → ℂ) x) = 0 := by ext x; simp
    rw [h0]; exact Submodule.zero_mem trigPolySubmodule
  · intro u v _ _ hu hv
    have heq : (fun x ↦ realExpChar lam x * (u + v) x) =
        (fun x ↦ realExpChar lam x * u x) + (fun x ↦ realExpChar lam x * v x) := by
      ext x; simp [mul_add]
    rw [heq]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    have heq : (fun x ↦ realExpChar lam x * (c • u) x) =
        c • (fun x ↦ realExpChar lam x * u x) := by
      ext x; simp [smul_eq_mul, mul_left_comm]
    rw [heq]; exact Submodule.smul_mem _ c hu

/-- Multiplication by $e_\lambda$ as a $\mathbb{C}$-linear endomorphism of `TrigPoly`. -/
@[expose] def TrigPoly.mulRealExpChar (lam : ℝ) : TrigPoly →ₗ[ℂ] TrigPoly where
  toFun p := ⟨fun x ↦ realExpChar lam x * p x,
    mul_realExpChar_mem_trigPolySubmodule lam p.mem_trigPoly'⟩
  map_add' p q := by ext x; simp [mul_add]
  map_smul' c p := by ext x; simp [mul_left_comm]

/-- Pointwise evaluation of `TrigPoly.mulRealExpChar lam p`. -/
@[simp] theorem TrigPoly.mulRealExpChar_apply (lam : ℝ) (p : TrigPoly) (x : ℝ) :
    TrigPoly.mulRealExpChar lam p x = realExpChar lam x * p x := rfl

/-- The Besicovitch space $AP^2(\mathbb{R})$, defined as the Hilbert space completion of
`TrigPoly` under the Besicovitch inner product. -/
@[expose] def BesicovitchSpace : Type := UniformSpace.Completion TrigPoly

/-- Normed additive commutative group structure on `BesicovitchSpace`. -/
instance : NormedAddCommGroup BesicovitchSpace :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion TrigPoly))

/-- Complex inner product space structure on `BesicovitchSpace`. -/
instance : InnerProductSpace ℂ BesicovitchSpace :=
  inferInstanceAs (InnerProductSpace ℂ (UniformSpace.Completion TrigPoly))

/-- Completeness of `BesicovitchSpace`. -/
instance : CompleteSpace BesicovitchSpace :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion TrigPoly))

/-- Canonical isometric embedding of `TrigPoly` into `BesicovitchSpace`. -/
@[expose] def trigPolyToBesicovitch : TrigPoly →ₗᵢ[ℂ] BesicovitchSpace where
  toFun p := UniformSpace.Completion.coe' p
  map_add' p q := UniformSpace.Completion.coe_add p q
  map_smul' c p := UniformSpace.Completion.coe_smul c p
  norm_map' p := UniformSpace.Completion.norm_coe p

/-- Definitional unfolding of `trigPolyToBesicovitch`. -/
theorem trigPolyToBesicovitch_def :
    trigPolyToBesicovitch =
      { toFun := fun p : TrigPoly ↦ UniformSpace.Completion.coe' p
        map_add' := fun p q ↦ UniformSpace.Completion.coe_add p q
        map_smul' := fun c p ↦ UniformSpace.Completion.coe_smul c p
        norm_map' := fun p ↦ UniformSpace.Completion.norm_coe p } := rfl

/-- `TrigPoly` embeds densely into `BesicovitchSpace`. -/
theorem denseRange_trigPolyToBesicovitch : DenseRange trigPolyToBesicovitch :=
  UniformSpace.Completion.denseRange_coe

/-! ### 4. Isometric isomorphism $AP^2(\mathbb{R}) \simeqₗᵢ[ℂ] L^2_\mu(\mathbb{R}_B)$ -/

private def extendCompletionLI {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (f : TrigPoly →ₗᵢ[ℂ] V) : BesicovitchSpace →ₗᵢ[ℂ] V where
  toFun := UniformSpace.Completion.extension f
  map_add' x y := by
    have huc := f.isometry.uniformContinuous
    have hcont1 : Continuous fun z : BesicovitchSpace × BesicovitchSpace ↦
        UniformSpace.Completion.extension f (z.1 + z.2) :=
      UniformSpace.Completion.continuous_extension.comp (continuous_fst.add continuous_snd)
    have hcont2 : Continuous fun z : BesicovitchSpace × BesicovitchSpace ↦
        UniformSpace.Completion.extension f z.1 + UniformSpace.Completion.extension f z.2 :=
      (UniformSpace.Completion.continuous_extension.comp continuous_fst).add
        (UniformSpace.Completion.continuous_extension.comp continuous_snd)
    have heq : ∀ p : TrigPoly × TrigPoly,
        UniformSpace.Completion.extension f
            (trigPolyToBesicovitch p.1 + trigPolyToBesicovitch p.2) =
          UniformSpace.Completion.extension f (trigPolyToBesicovitch p.1) +
            UniformSpace.Completion.extension f (trigPolyToBesicovitch p.2) := fun p ↦ by
      change UniformSpace.Completion.extension f
          (UniformSpace.Completion.coe' p.1 + UniformSpace.Completion.coe' p.2) =
        UniformSpace.Completion.extension f (UniformSpace.Completion.coe' p.1) +
          UniformSpace.Completion.extension f (UniformSpace.Completion.coe' p.2)
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.extension_coe huc,
        UniformSpace.Completion.extension_coe huc, UniformSpace.Completion.extension_coe huc,
        map_add]
    have hdense := denseRange_trigPolyToBesicovitch.prodMap denseRange_trigPolyToBesicovitch
    exact congrFun (hdense.equalizer hcont1 hcont2 (funext heq)) (x, y)
  map_smul' c x := by
    have huc := f.isometry.uniformContinuous
    have hcont1 : Continuous fun y : BesicovitchSpace ↦
        UniformSpace.Completion.extension f (c • y) :=
      UniformSpace.Completion.continuous_extension.comp (continuous_const_smul c)
    have hcont2 : Continuous fun y : BesicovitchSpace ↦
        c • UniformSpace.Completion.extension f y :=
      (continuous_const_smul c).comp UniformSpace.Completion.continuous_extension
    have heq : ∀ p : TrigPoly,
        UniformSpace.Completion.extension f (c • trigPolyToBesicovitch p) =
          c • UniformSpace.Completion.extension f (trigPolyToBesicovitch p) := fun p ↦ by
      change UniformSpace.Completion.extension f (c • UniformSpace.Completion.coe' p) =
        c • UniformSpace.Completion.extension f (UniformSpace.Completion.coe' p)
      rw [← UniformSpace.Completion.coe_smul, UniformSpace.Completion.extension_coe huc,
        UniformSpace.Completion.extension_coe huc, map_smul]
    exact congrFun (denseRange_trigPolyToBesicovitch.equalizer hcont1 hcont2 (funext heq)) x
  norm_map' x := by
    have huc := f.isometry.uniformContinuous
    have hcont1 : Continuous fun y : BesicovitchSpace ↦
        ‖UniformSpace.Completion.extension f y‖ :=
      UniformSpace.Completion.continuous_extension.norm
    have heq : ∀ p : TrigPoly,
        ‖UniformSpace.Completion.extension f (trigPolyToBesicovitch p)‖ =
          ‖trigPolyToBesicovitch p‖ := fun p ↦ by
      change ‖UniformSpace.Completion.extension f (UniformSpace.Completion.coe' p)‖ =
        ‖UniformSpace.Completion.coe' p‖
      rw [UniformSpace.Completion.extension_coe huc, UniformSpace.Completion.norm_coe]
      exact f.norm_map p
    exact congrFun (denseRange_trigPolyToBesicovitch.equalizer hcont1 continuous_norm
      (funext heq)) x

private theorem extendCompletionLI_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (f : TrigPoly →ₗᵢ[ℂ] V) (p : TrigPoly) :
    extendCompletionLI f (trigPolyToBesicovitch p) = f p :=
  UniformSpace.Completion.extension_coe f.isometry.uniformContinuous p

private def trigPolyToL2 : TrigPoly →ₗᵢ[ℂ] Lp ℂ 2 bohrMeasure where
  toFun := trigPolyToL2Fun
  map_add' p q := by simp [trigPolyToL2Fun, trigPolyToFinsupp_add, map_add]
  map_smul' c p := by simp [trigPolyToL2Fun, trigPolyToFinsupp_smul, map_smul]
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ)]
    change RCLike.re ⟪trigPolyToL2Fun p, trigPolyToL2Fun p⟫_ℂ = RCLike.re ⟪p, p⟫_ℂ
    rw [inner_trigPolyToL2Fun, TrigPoly.inner_eq_besicovitchInner]

private theorem denseRange_trigPolyToL2 : DenseRange trigPolyToL2 := by
  rw [denseRange_iff_closure_range]
  have hspan : Submodule.span ℂ (Set.range bohrCharLp) ≤
      LinearMap.range trigPolyToL2.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨lam, rfl⟩
    refine ⟨TrigPoly.expChar lam, ?_⟩
    have hexp : TrigPoly.expChar lam = TrigPoly.ofFinsupp (Finsupp.single lam 1) := by
      ext x; simp [trigPolyOfFinsupp_def]
    change trigPolyToL2Fun (TrigPoly.expChar lam) = bohrCharLp lam
    rw [hexp, trigPolyToL2Fun_apply, trigPolyToFinsupp_ofFinsupp]
    simp [Finsupp.support_single]
  have htop : (Submodule.span ℂ (Set.range bohrCharLp)).topologicalClosure = ⊤ := by
    have horth : (Submodule.span ℂ (Set.range bohrCharLp)).topologicalClosureᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro z hz
      have hz' : z ∈ (Submodule.span ℂ (Set.range bohrCharLp))ᗮ :=
        Submodule.orthogonal_le (Submodule.le_topologicalClosure _) hz
      rw [span_bohrCharLp_orthogonal_eq_bot] at hz'; exact hz'
    exact (Submodule.orthogonal_eq_bot_iff).mp horth
  have hcl : ((Submodule.span ℂ (Set.range bohrCharLp)).topologicalClosure :
      Set (Lp ℂ 2 bohrMeasure)) ⊆ closure (Set.range trigPolyToL2) := closure_mono hspan
  rw [htop] at hcl; exact Set.univ_subset_iff.mp hcl

private theorem surjective_extendCompletionLI_trigPolyToL2 :
    Function.Surjective (extendCompletionLI trigPolyToL2) := by
  have hclosed : IsClosed (Set.range (extendCompletionLI trigPolyToL2)) :=
    (extendCompletionLI trigPolyToL2).isometry.isClosedEmbedding.isClosed_range
  have hsub : Set.range trigPolyToL2 ⊆ Set.range (extendCompletionLI trigPolyToL2) := by
    rintro _ ⟨p, rfl⟩; exact ⟨trigPolyToBesicovitch p, extendCompletionLI_apply trigPolyToL2 p⟩
  have hcl := hclosed.closure_subset_iff.mpr hsub
  rw [denseRange_trigPolyToL2.closure_range] at hcl
  exact Set.range_eq_univ.mp (Set.univ_subset_iff.mp hcl)

/-- Hilbert space isomorphism $\iota : AP^2(\mathbb{R}) \simeqₗᵢ[ℂ] L^2_\mu(\mathbb{R}_B)$. -/
def besicovitchToL2Bohr : BesicovitchSpace ≃ₗᵢ[ℂ] Lp ℂ 2 bohrMeasure :=
  LinearIsometryEquiv.ofSurjective (extendCompletionLI trigPolyToL2)
    surjective_extendCompletionLI_trigPolyToL2

/-- Action of `besicovitchToL2Bohr` on a trigonometric polynomial `TrigPoly.ofFinsupp a`. -/
theorem besicovitchToL2Bohr_trigPoly (a : ℝ →₀ ℂ) :
    besicovitchToL2Bohr (trigPolyToBesicovitch (TrigPoly.ofFinsupp a)) =
      ∑ lam ∈ a.support, a lam • bohrCharLp lam := by
  change extendCompletionLI trigPolyToL2 (trigPolyToBesicovitch (TrigPoly.ofFinsupp a)) = _
  rw [extendCompletionLI_apply]
  change trigPolyToL2Fun (TrigPoly.ofFinsupp a) = _
  rw [trigPolyToL2Fun_apply, trigPolyToFinsupp_ofFinsupp]

/-- Action of `besicovitchToL2Bohr` on a pure exponential character $e_\lambda$. -/
theorem besicovitchToL2Bohr_expChar (lam : ℝ) :
    besicovitchToL2Bohr (trigPolyToBesicovitch (TrigPoly.expChar lam)) = bohrCharLp lam := by
  have hexp : TrigPoly.expChar lam = TrigPoly.ofFinsupp (Finsupp.single lam 1) := by
    ext x; simp [trigPolyOfFinsupp_def]
  rw [hexp, besicovitchToL2Bohr_trigPoly]; simp [Finsupp.support_single]

/-- Agreement of the Besicovitch inner product with $L^2_\mu(\mathbb{R}_B)$ under
`besicovitchToL2Bohr`. -/
theorem besicovitchInner_eq_inner_besicovitchToL2Bohr (p q : TrigPoly) :
    besicovitchInner p q =
      ⟪besicovitchToL2Bohr (trigPolyToBesicovitch q),
        besicovitchToL2Bohr (trigPolyToBesicovitch p)⟫_ℂ := by
  change besicovitchInner p q =
    ⟪extendCompletionLI trigPolyToL2 (trigPolyToBesicovitch q),
      extendCompletionLI trigPolyToL2 (trigPolyToBesicovitch p)⟫_ℂ
  rw [extendCompletionLI_apply, extendCompletionLI_apply]
  exact (inner_trigPolyToL2Fun q p).symm

/-- Uniqueness of the unitary isomorphism `besicovitchToL2Bohr` determined by its values on
trigonometric polynomials `TrigPoly.ofFinsupp a`. -/
theorem besicovitchToL2Bohr_unique (f : BesicovitchSpace ≃ₗᵢ[ℂ] Lp ℂ 2 bohrMeasure)
    (hf : ∀ a : ℝ →₀ ℂ,
      f (trigPolyToBesicovitch (TrigPoly.ofFinsupp a)) =
        ∑ lam ∈ a.support, a lam • bohrCharLp lam) :
    f = besicovitchToL2Bohr := by
  apply LinearIsometryEquiv.ext; intro x
  have heq : ∀ p : TrigPoly,
      f (trigPolyToBesicovitch p) = besicovitchToL2Bohr (trigPolyToBesicovitch p) := by
    intro p
    have hp : p = TrigPoly.ofFinsupp (trigPolyToFinsupp p) := by
      ext t; exact (congrFun (trigPolyOfFinsupp_trigPolyToFinsupp_fun p) t).symm
    rw [hp, hf, besicovitchToL2Bohr_trigPoly]
  exact congrFun
    (denseRange_trigPolyToBesicovitch.equalizer f.continuous besicovitchToL2Bohr.continuous
      (funext heq)) x

/-! ### 5. Unitary Bohr transforms on $L^2_\mu(\mathbb{R}_B)$ and $AP^2(\mathbb{R})$ -/

/-- The unitary Bohr transform $\ell^2(\mathbb{R}) \simeqₗᵢ[ℂ] L^2_\mu(\mathbb{R}_B)$. -/
def bohrTransformL2 : lp (fun _ : ℝ ↦ ℂ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 bohrMeasure :=
  bohrHilbertBasis.repr.symm

/-- `bohrTransformL2` maps $\delta_\lambda \in \ell^2(\mathbb{R})$ to $\chi_\lambda$. -/
theorem bohrTransformL2_single (lam : ℝ) :
    bohrTransformL2 (lp.single (E := fun _ : ℝ ↦ ℂ) 2 lam (1 : ℂ)) = bohrCharLp lam := by
  classical
  rw [bohrTransformL2, ← bohrHilbertBasis_apply lam, ← bohrHilbertBasis.repr_self lam,
    LinearIsometryEquiv.symm_apply_apply]

/-- `bohrTransformL2` maps $c \delta_\lambda \in \ell^2(\mathbb{R})$ to $c \chi_\lambda$. -/
theorem bohrTransformL2_single_smul (lam : ℝ) (c : ℂ) :
    bohrTransformL2 (lp.single (E := fun _ : ℝ ↦ ℂ) 2 lam c) = c • bohrCharLp lam := by
  have hsingle : lp.single (E := fun _ : ℝ ↦ ℂ) 2 lam c =
      c • lp.single (E := fun _ : ℝ ↦ ℂ) 2 lam (1 : ℂ) := by
    ext alpha; by_cases h : alpha = lam
    · subst h; simp
    · simp [lp.single_apply, h]
  rw [hsingle, map_smul, bohrTransformL2_single]

/-- Pointwise evaluation of the inverse Bohr transform on $L^2_\mu(\mathbb{R}_B)$. -/
theorem bohrTransformL2_symm_apply (f : Lp ℂ 2 bohrMeasure) (lam : ℝ) :
    bohrTransformL2.symm f lam = bohrCoeffL2 f lam := by
  rw [bohrTransformL2, LinearIsometryEquiv.symm_symm, bohrHilbertBasis_repr_apply]

/-- Multiplication by $\chi_\lambda$ corresponds under `bohrTransformL2` to `shiftEll2 lam`. -/
theorem bohrTransformL2_symm_mul_bohrChar (lam : ℝ) (f g : Lp ℂ 2 bohrMeasure)
    (hg : (g : BohrReal → ℂ) =ᵐ[bohrMeasure]
      fun xi ↦ bohrCharCts lam xi * (f : BohrReal → ℂ) xi) :
    bohrTransformL2.symm g = shiftEll2 lam (bohrTransformL2.symm f) := by
  ext alpha
  rw [bohrTransformL2_symm_apply, shiftEll2_apply, bohrTransformL2_symm_apply,
    bohrCoeffL2_def, bohrCoeffL2_def]
  refine integral_congr_ae ?_
  filter_upwards [hg] with xi hxi
  rw [hxi, bohrCharCts_sub_apply, star_mul', star_star]; ring

/-- The unitary Bohr transform $\mathcal{F} : \ell^2(\mathbb{R}) \simeqₗᵢ[ℂ] AP^2(\mathbb{R})$. -/
def bohrTransform : lp (fun _ : ℝ ↦ ℂ) 2 ≃ₗᵢ[ℂ] BesicovitchSpace :=
  bohrTransformL2.trans besicovitchToL2Bohr.symm

/-- `bohrTransform` maps $\delta_\lambda \in \ell^2(\mathbb{R})$ to
$e_\lambda \in AP^2(\mathbb{R})$. -/
theorem bohrTransform_single (lam : ℝ) :
    bohrTransform (lp.single (E := fun _ : ℝ ↦ ℂ) 2 lam (1 : ℂ)) =
      trigPolyToBesicovitch (TrigPoly.expChar lam) := by
  rw [bohrTransform, LinearIsometryEquiv.trans_apply, bohrTransformL2_single,
    ← besicovitchToL2Bohr_expChar, LinearIsometryEquiv.symm_apply_apply]

/-- Decomposition of `bohrTransform` as `besicovitchToL2Bohr.symm ∘ bohrTransformL2`. -/
theorem bohrTransform_eq_besicovitchToL2Bohr_symm_comp :
    (bohrTransform : lp (fun _ : ℝ ↦ ℂ) 2 → BesicovitchSpace) =
      besicovitchToL2Bohr.symm ∘ bohrTransformL2 := by
  ext c; rfl

/-! ### 6. Mean value, modulation, and Bohr spectrum -/

/-- The mean value functional $\mathbf{m} : AP^2(\mathbb{R}) \toL[ℂ] \mathbb{C}$. -/
def meanValue : BesicovitchSpace →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟪bohrCharLp 0, besicovitchToL2Bohr f⟫_ℂ
      map_add' := fun f g ↦ by rw [map_add, inner_add_right]
      map_smul' := fun c f ↦ by
        rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
    1
    (fun f ↦ by
      have h0 : ‖bohrCharLp 0‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_re_inner (𝕜 := ℂ),
          inner_bohrCharLp]
        simp
      calc ‖⟪bohrCharLp 0, besicovitchToL2Bohr f⟫_ℂ‖
          ≤ ‖bohrCharLp 0‖ * ‖besicovitchToL2Bohr f‖ := norm_inner_le_norm _ _
        _ = 1 * ‖f‖ := by rw [h0, besicovitchToL2Bohr.norm_map])

/-- Integral representation of `meanValue` on $L^2_\mu(\mathbb{R}_B)$. -/
theorem meanValue_eq_integral (f : BesicovitchSpace) :
    meanValue f = ∫ xi, (besicovitchToL2Bohr f : BohrReal → ℂ) xi ∂bohrMeasure := by
  have hm : meanValue f = ⟪bohrCharLp 0, besicovitchToL2Bohr f⟫_ℂ := rfl
  rw [hm, L2.inner_def, bohrCharLp_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) bohrMeasure (bohrCharCts 0)]
    with xi hxi
  rw [RCLike.inner_apply, hxi, bohrCharCts_zero, one_apply, map_one, mul_one]

/-- Inner-product representation $\mathbf{m}(f) = \langle e_0, f \rangle_{AP^2}$. -/
theorem meanValue_eq_inner_e0 (f : BesicovitchSpace) :
    meanValue f = ⟪trigPolyToBesicovitch (TrigPoly.expChar 0), f⟫_ℂ := by
  have hm : meanValue f = ⟪bohrCharLp 0, besicovitchToL2Bohr f⟫_ℂ := rfl
  rw [hm, ← besicovitchToL2Bohr.inner_map_map, besicovitchToL2Bohr_expChar]

private def trigPolyMulRealExpCharLI (lam : ℝ) : TrigPoly →ₗᵢ[ℂ] BesicovitchSpace where
  toLinearMap := trigPolyToBesicovitch.toLinearMap.comp (TrigPoly.mulRealExpChar lam)
  norm_map' p := by
    change ‖trigPolyToBesicovitch (TrigPoly.mulRealExpChar lam p)‖ = ‖p‖
    rw [trigPolyToBesicovitch.norm_map,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ), TrigPoly.inner_eq_besicovitchInner,
      TrigPoly.inner_eq_besicovitchInner]
    congr 1; simp only [besicovitchInner_def, TrigPoly.mulRealExpChar_apply]
    congr 1; ext R; congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hunit : realExpChar lam x * star (realExpChar lam x) = 1 := by
      rw [← realExpChar_neg, ← realExpChar_add, add_neg_cancel, realExpChar_zero]
    calc (realExpChar lam x * p x) * star (realExpChar lam x * p x)
        = (realExpChar lam x * star (realExpChar lam x)) * (p x * star (p x)) := by
          rw [star_mul']; ring
      _ = p x * star (p x) := by rw [hunit, one_mul]

private theorem mulRealExpChar_extend_comp (lam mu : ℝ) (f : BesicovitchSpace) :
    extendCompletionLI (trigPolyMulRealExpCharLI lam)
        (extendCompletionLI (trigPolyMulRealExpCharLI mu) f) =
      extendCompletionLI (trigPolyMulRealExpCharLI (lam + mu)) f := by
  have hcont1 : Continuous
      (fun g : BesicovitchSpace ↦
        extendCompletionLI (trigPolyMulRealExpCharLI lam)
          (extendCompletionLI (trigPolyMulRealExpCharLI mu) g)) :=
    (extendCompletionLI (trigPolyMulRealExpCharLI lam)).continuous.comp
      (extendCompletionLI (trigPolyMulRealExpCharLI mu)).continuous
  have heq_on : ∀ p : TrigPoly,
      extendCompletionLI (trigPolyMulRealExpCharLI lam)
        (extendCompletionLI (trigPolyMulRealExpCharLI mu) (trigPolyToBesicovitch p)) =
      extendCompletionLI (trigPolyMulRealExpCharLI (lam + mu)) (trigPolyToBesicovitch p) := by
    intro p
    rw [extendCompletionLI_apply, extendCompletionLI_apply]
    change extendCompletionLI (trigPolyMulRealExpCharLI lam)
        (trigPolyToBesicovitch (TrigPoly.mulRealExpChar mu p)) =
      trigPolyToBesicovitch (TrigPoly.mulRealExpChar (lam + mu) p)
    rw [extendCompletionLI_apply]
    refine congrArg trigPolyToBesicovitch ?_
    apply TrigPoly.ext; intro x
    rw [TrigPoly.mulRealExpChar_apply, TrigPoly.mulRealExpChar_apply,
      TrigPoly.mulRealExpChar_apply, realExpChar_add, mul_assoc]
  exact congrFun (denseRange_trigPolyToBesicovitch.equalizer hcont1
    (extendCompletionLI (trigPolyMulRealExpCharLI (lam + mu))).continuous (funext heq_on)) f

private theorem mulRealExpChar_extend_zero (f : BesicovitchSpace) :
    extendCompletionLI (trigPolyMulRealExpCharLI 0) f = f := by
  have heq_on : ∀ p : TrigPoly,
      extendCompletionLI (trigPolyMulRealExpCharLI 0) (trigPolyToBesicovitch p) =
        trigPolyToBesicovitch p := fun p ↦ by
    rw [extendCompletionLI_apply]
    change trigPolyToBesicovitch (TrigPoly.mulRealExpChar 0 p) = trigPolyToBesicovitch p
    congr 1; apply TrigPoly.ext; intro x
    rw [TrigPoly.mulRealExpChar_apply, realExpChar_zero, one_mul]
  exact congrFun (denseRange_trigPolyToBesicovitch.equalizer
    (extendCompletionLI (trigPolyMulRealExpCharLI 0)).continuous continuous_id (funext heq_on)) f

/-- Modulation $f \mapsto e_\lambda f$ as a unitary operator on `BesicovitchSpace`. -/
def mulRealExpCharBesicovitch (lam : ℝ) : BesicovitchSpace ≃ₗᵢ[ℂ] BesicovitchSpace where
  toLinearEquiv :=
    { toFun := extendCompletionLI (trigPolyMulRealExpCharLI lam)
      invFun := extendCompletionLI (trigPolyMulRealExpCharLI (-lam))
      map_add' := (extendCompletionLI (trigPolyMulRealExpCharLI lam)).map_add
      map_smul' := (extendCompletionLI (trigPolyMulRealExpCharLI lam)).map_smul
      left_inv := fun f ↦ by
        rw [mulRealExpChar_extend_comp, neg_add_cancel, mulRealExpChar_extend_zero]
      right_inv := fun f ↦ by
        rw [mulRealExpChar_extend_comp, add_neg_cancel, mulRealExpChar_extend_zero] }
  norm_map' f := (extendCompletionLI (trigPolyMulRealExpCharLI lam)).norm_map f

/-- Action of `mulRealExpCharBesicovitch lam` on a pure exponential character $e_\mu$. -/
theorem mulRealExpCharBesicovitch_expChar (lam mu : ℝ) :
    mulRealExpCharBesicovitch lam (trigPolyToBesicovitch (TrigPoly.expChar mu)) =
      trigPolyToBesicovitch (TrigPoly.expChar (lam + mu)) := by
  change extendCompletionLI (trigPolyMulRealExpCharLI lam)
      (trigPolyToBesicovitch (TrigPoly.expChar mu)) = _
  rw [extendCompletionLI_apply]
  change trigPolyToBesicovitch (TrigPoly.mulRealExpChar lam (TrigPoly.expChar mu)) = _
  congr 1; ext x; simp [realExpChar_add]

/-- The Bohr spectrum $\Sigma(f) = \{\lambda \in \mathbb{R} : \widehat{f}(\lambda) \neq 0\}$ of
$f \in AP^2(\mathbb{R})$. -/
@[expose] def BesicovitchSpace.bohrSpectrum (f : BesicovitchSpace) : Set ℝ :=
  {lam : ℝ | bohrTransform.symm f lam ≠ 0}

/-- Definitional unfolding of `BesicovitchSpace.bohrSpectrum`. -/
theorem BesicovitchSpace.bohrSpectrum_def (f : BesicovitchSpace) :
    BesicovitchSpace.bohrSpectrum f = {lam : ℝ | bohrTransform.symm f lam ≠ 0} := rfl

/-- Agreement of `BesicovitchSpace.bohrSpectrum f` with `bohrSpectrumL2 (besicovitchToL2Bohr f)`. -/
theorem bohrSpectrum_eq_bohrSpectrumL2 (f : BesicovitchSpace) :
    BesicovitchSpace.bohrSpectrum f = bohrSpectrumL2 (besicovitchToL2Bohr f) := by
  ext lam
  simp [BesicovitchSpace.bohrSpectrum_def, bohrSpectrumL2_def, bohrTransform,
    bohrTransformL2_symm_apply]

/-- Every element of `BesicovitchSpace` has a countable Bohr spectrum. -/
theorem countable_bohrSpectrum (f : BesicovitchSpace) :
    (BesicovitchSpace.bohrSpectrum f).Countable := by
  have hsum : Summable fun lam : ℝ ↦ ‖bohrTransform.symm f lam‖ ^ (2 : ℝ≥0∞).toReal :=
    (memℓp_gen_iff (by norm_num)).mp (lp.memℓp (bohrTransform.symm f))
  refine hsum.countable_support.mono ?_
  intro lam hlam; dsimp [BesicovitchSpace.bohrSpectrum] at hlam
  rw [Function.mem_support, ENNReal.toReal_ofNat, Real.rpow_two]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hlam)

private theorem trigPoly_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → TrigPoly) (x : ℝ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- The $\lambda$-th Bohr coefficient $(\mathcal{F}^{-1} f)(\lambda)$ equals the mean value
$\mathbf{m}(e_{-\lambda} f)$. -/
theorem bohrTransform_symm_apply (f : BesicovitchSpace) (lam : ℝ) :
    bohrTransform.symm f lam = meanValue (mulRealExpCharBesicovitch (-lam) f) := by
  have hcont1 : Continuous (fun g : BesicovitchSpace ↦ bohrTransform.symm g lam) :=
    (lp.evalCLM ℂ (fun _ : ℝ ↦ ℂ) 2 lam).continuous.comp bohrTransform.symm.continuous
  have hcont2 : Continuous (fun g : BesicovitchSpace ↦
      meanValue (mulRealExpCharBesicovitch (-lam) g)) :=
    meanValue.continuous.comp (mulRealExpCharBesicovitch (-lam)).continuous
  have heq_on : ∀ p : TrigPoly,
      bohrTransform.symm (trigPolyToBesicovitch p) lam =
        meanValue (mulRealExpCharBesicovitch (-lam) (trigPolyToBesicovitch p)) := by
    intro p; set a := trigPolyToFinsupp p
    have hp_eq : p = ∑ mu ∈ a.support, a mu • TrigPoly.expChar mu := by
      ext x
      have hfun := congrFun (trigPolyOfFinsupp_trigPolyToFinsupp_fun p) x
      rw [← hfun, trigPolyOfFinsupp_def, trigPoly_finset_sum_apply]
      simp [a]
    have hexp_sum : trigPolyToBesicovitch p =
        ∑ mu ∈ a.support, a mu • trigPolyToBesicovitch (TrigPoly.expChar mu) := by
      rw [hp_eq, map_sum]; simp_rw [map_smul]
    rw [hexp_sum, map_sum, FunLike.coe_sum, Finset.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_smul, map_smul, smul_eq_mul]
    congr 1
    rw [mulRealExpCharBesicovitch_expChar, meanValue_eq_inner_e0,
      ← besicovitchToL2Bohr.inner_map_map, besicovitchToL2Bohr_expChar,
      besicovitchToL2Bohr_expChar, inner_bohrCharLp]
    have hcoeff : bohrTransform.symm (trigPolyToBesicovitch (TrigPoly.expChar mu)) lam =
        by classical exact if 0 = -lam + mu then 1 else 0 := by
      change bohrTransformL2.symm
        (besicovitchToL2Bohr (trigPolyToBesicovitch (TrigPoly.expChar mu))) lam = _
      rw [besicovitchToL2Bohr_expChar, bohrTransformL2_symm_apply, ← bohrHilbertBasis_repr_apply,
        ← bohrHilbertBasis_apply mu, bohrHilbertBasis.repr_self mu, lp.single_apply]
      classical
      by_cases h : mu = lam
      · subst h; simp
      · have h0 : (0 : ℝ) ≠ -lam + mu := fun hzero ↦ h (by linarith)
        simp [h, h0]
    exact hcoeff
  exact congrFun (denseRange_trigPolyToBesicovitch.equalizer hcont1 hcont2 (funext heq_on)) f

/-! ### 7. The almost periodic $C^*$-algebra $AP(\mathbb{R}) \simeq⋆ₐ[ℂ] C(\mathbb{R}_B,
  \mathbb{C})$ -/

/-- The $C^*$-algebra $AP \subset (\mathbb{R} \toᵇ \mathbb{C})$ of almost periodic functions. -/
@[expose] def almostPeriodicSubalgebra : StarSubalgebra ℂ (ℝ →ᵇ ℂ) :=
  (StarAlgebra.adjoin ℂ (Set.range realExpCharBCF)).topologicalClosure

/-- Definitional unfolding of `almostPeriodicSubalgebra`. -/
theorem almostPeriodicSubalgebra_def :
    almostPeriodicSubalgebra =
      (StarAlgebra.adjoin ℂ (Set.range realExpCharBCF)).topologicalClosure := rfl

/-- Coerce a bounded continuous function in `almostPeriodicSubalgebra` to a subtype element. -/
@[expose] def mkAP (f : ℝ →ᵇ ℂ) (hf : f ∈ almostPeriodicSubalgebra) :
    {g : ℝ →ᵇ ℂ // g ∈ almostPeriodicSubalgebra} := ⟨f, hf⟩

/-- Coercion of `mkAP f hf` back to `ℝ →ᵇ ℂ` recovers `f`. -/
@[simp] theorem mkAP_coe (f : ℝ →ᵇ ℂ) (hf : f ∈ almostPeriodicSubalgebra) :
    (mkAP f hf : ℝ →ᵇ ℂ) = f := rfl

private def restrictRealStarAlgHom : C(BohrReal, ℂ) →⋆ₐ[ℂ] (ℝ →ᵇ ℂ) where
  toFun g :=
    { toFun := fun x ↦ g (realToBohr x)
      continuous_toFun := g.continuous.comp continuous_realToBohr
      map_bounded' := ⟨2 * ‖g‖, fun x y ↦ by
        calc dist (g (realToBohr x)) (g (realToBohr y))
            ≤ ‖g (realToBohr x)‖ + ‖g (realToBohr y)‖ :=
              dist_le_norm_add_norm _ _
          _ ≤ ‖g‖ + ‖g‖ :=
              add_le_add (ContinuousMap.norm_coe_le_norm g _) (ContinuousMap.norm_coe_le_norm g _)
          _ = 2 * ‖g‖ := (two_mul ‖g‖).symm⟩ }
  map_one' := by ext x; simp
  map_mul' g1 g2 := by ext x; simp
  map_zero' := by ext x; simp
  map_add' g1 g2 := by ext x; simp
  commutes' c := by ext x; simp
  map_star' g := by ext x; simp

private theorem isometry_restrictRealStarAlgHom : Isometry restrictRealStarAlgHom := by
  refine AddMonoidHomClass.isometry_of_norm restrictRealStarAlgHom fun g ↦ ?_
  rw [BoundedContinuousFunction.norm_eq_iSup_norm, norm_eq_iSup_realToBohr]; rfl

private theorem restrictRealStarAlgHom_mem_almostPeriodicSubalgebra (g : C(BohrReal, ℂ)) :
    restrictRealStarAlgHom g ∈ almostPeriodicSubalgebra := by
  have hgen : Set.range bohrCharCts ⊆
      (restrictRealStarAlgHom ⁻¹' (almostPeriodicSubalgebra : Set (ℝ →ᵇ ℂ))) := by
    rintro _ ⟨lam, rfl⟩
    have heq : restrictRealStarAlgHom (bohrCharCts lam) = realExpCharBCF lam := by
      ext x; exact bohrChar_realToBohr lam x
    change restrictRealStarAlgHom (bohrCharCts lam) ∈ almostPeriodicSubalgebra
    rw [heq, almostPeriodicSubalgebra_def]
    have hmem : realExpCharBCF lam ∈ StarAlgebra.adjoin ℂ (Set.range realExpCharBCF) :=
      StarAlgebra.subset_adjoin (R := ℂ) (s := Set.range realExpCharBCF)
        (⟨lam, rfl⟩ : realExpCharBCF lam ∈ Set.range realExpCharBCF)
    exact subset_closure hmem
  have hspan : bohrCharStarSubalgebra ≤
      almostPeriodicSubalgebra.comap restrictRealStarAlgHom := by
    intro h hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_
      (mem_span_bohrCharCts_of_mem_bohrCharStarSubalgebra hh)
    · rintro _ ⟨lam, rfl⟩; exact hgen ⟨lam, rfl⟩
    · exact zero_mem _
    · intro u v _ _ hu hv; exact add_mem hu hv
    · intro c u _ hu; exact Subalgebra.smul_mem _ hu c
  have hclosed : IsClosed
      (restrictRealStarAlgHom ⁻¹' (almostPeriodicSubalgebra : Set (ℝ →ᵇ ℂ))) :=
    (StarAlgebra.adjoin ℂ (Set.range realExpCharBCF)).isClosed_topologicalClosure.preimage
      isometry_restrictRealStarAlgHom.continuous
  have hcl : g ∈ closure (bohrCharStarSubalgebra : Set C(BohrReal, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, bohrCharStarSubalgebra_topologicalClosure_eq_top]
    exact SetLike.mem_coe.mpr trivial
  exact (hclosed.closure_subset_iff.mpr hspan) hcl

private theorem mem_range_restrictRealStarAlgHom_of_mem_AP {f : ℝ →ᵇ ℂ}
    (hf : f ∈ almostPeriodicSubalgebra) :
    ∃ g : C(BohrReal, ℂ), restrictRealStarAlgHom g = f := by
  have hgen : Set.range realExpCharBCF ⊆
      (StarAlgHom.range restrictRealStarAlgHom : Set (ℝ →ᵇ ℂ)) := by
    rintro _ ⟨lam, rfl⟩; exact ⟨bohrCharCts lam, by ext x; exact bohrChar_realToBohr lam x⟩
  have htop : almostPeriodicSubalgebra ≤ StarAlgHom.range restrictRealStarAlgHom := by
    rw [almostPeriodicSubalgebra_def]
    exact Subalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le hgen)
      isometry_restrictRealStarAlgHom.isClosedEmbedding.isClosed_range
  exact htop hf

private def bohrToAPEquiv : C(BohrReal, ℂ) ≃⋆ₐ[ℂ] almostPeriodicSubalgebra where
  toFun g := mkAP (restrictRealStarAlgHom g)
    (restrictRealStarAlgHom_mem_almostPeriodicSubalgebra g)
  invFun f := Classical.choose (mem_range_restrictRealStarAlgHom_of_mem_AP f.property)
  left_inv g := isometry_restrictRealStarAlgHom.injective
    (Classical.choose_spec (mem_range_restrictRealStarAlgHom_of_mem_AP
      (restrictRealStarAlgHom_mem_almostPeriodicSubalgebra g)))
  right_inv f := Subtype.ext
    (Classical.choose_spec (mem_range_restrictRealStarAlgHom_of_mem_AP f.property))
  map_mul' g1 g2 := Subtype.ext (map_mul restrictRealStarAlgHom g1 g2)
  map_add' g1 g2 := Subtype.ext (map_add restrictRealStarAlgHom g1 g2)
  map_smul' c g := Subtype.ext (map_smul restrictRealStarAlgHom c g)
  map_star' g := Subtype.ext (map_star restrictRealStarAlgHom g)

/-- Isometric $*$-algebra isomorphism $AP(\mathbb{R}) \simeq⋆ₐ[ℂ] C(\mathbb{R}_B, \mathbb{C})$. -/
def apBohrEquiv : almostPeriodicSubalgebra ≃⋆ₐ[ℂ] C(BohrReal, ℂ) :=
  bohrToAPEquiv.symm

/-- `apBohrEquiv` is an isometry. -/
theorem norm_apBohrEquiv (f : almostPeriodicSubalgebra) :
    ‖apBohrEquiv f‖ = ‖f‖ := by
  have hinv : bohrToAPEquiv (apBohrEquiv f) = f := bohrToAPEquiv.apply_symm_apply f
  have hnorm : ‖(bohrToAPEquiv (apBohrEquiv f) : ℝ →ᵇ ℂ)‖ = ‖apBohrEquiv f‖ :=
    isometry_restrictRealStarAlgHom.norm_map_of_map_zero
      (map_zero restrictRealStarAlgHom) (apBohrEquiv f)
  rw [← hnorm, hinv]; rfl

/-- `apBohrEquiv` sends the real-line character $e_\lambda \in AP(\mathbb{R})$ to
$\chi_\lambda \in C(\mathbb{R}_B, \mathbb{C})$. -/
theorem apBohrEquiv_realExpCharBCF (lam : ℝ) :
    apBohrEquiv (mkAP (realExpCharBCF lam)
      (subset_closure (StarAlgebra.subset_adjoin (R := ℂ) (s := Set.range realExpCharBCF)
        (⟨lam, rfl⟩ : realExpCharBCF lam ∈ Set.range realExpCharBCF)))) =
      bohrCharCts lam := by
  apply bohrToAPEquiv.injective
  change bohrToAPEquiv (apBohrEquiv _) = bohrToAPEquiv (bohrCharCts lam)
  rw [apBohrEquiv, StarAlgEquiv.apply_symm_apply]
  ext x; exact (bohrChar_realToBohr lam x).symm

/-- Evaluating `apBohrEquiv f` along `realToBohr x` recovers `f x`. -/
theorem apBohrEquiv_apply_realToBohr (f : almostPeriodicSubalgebra) (x : ℝ) :
    apBohrEquiv f (realToBohr x) = (f : ℝ →ᵇ ℂ) x := by
  have hinv : bohrToAPEquiv (apBohrEquiv f) = f := bohrToAPEquiv.apply_symm_apply f
  exact DFunLike.congr_fun (congrArg Subtype.val hinv) x

private def apBohrLinearMap :
    {f : ℝ →ᵇ ℂ // f ∈ almostPeriodicSubalgebra} →ₗ[ℂ] C(BohrReal, ℂ) where
  toFun f := apBohrEquiv f
  map_add' f g := map_add apBohrEquiv f g
  map_smul' c f := map_smul apBohrEquiv c f

/-- Canonical continuous linear embedding $AP(\mathbb{R}) \toL[ℂ] AP^2(\mathbb{R})$. -/
def apToBesicovitch : almostPeriodicSubalgebra →L[ℂ] BesicovitchSpace :=
  besicovitchToL2Bohr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousMap.toLp 2 bohrMeasure ℂ).comp
      (LinearMap.mkContinuous apBohrLinearMap 1 fun f ↦ by
        change ‖apBohrEquiv f‖ ≤ 1 * ‖f‖
        rw [one_mul, norm_apBohrEquiv]))

/-- Under `besicovitchToL2Bohr`, `apToBesicovitch f` agrees with the $L^2_\mu(\mathbb{R}_B)$
image of `apBohrEquiv f`. -/
theorem besicovitchToL2Bohr_apToBesicovitch (f : almostPeriodicSubalgebra) :
    besicovitchToL2Bohr (apToBesicovitch f) =
      ContinuousMap.toLp 2 bohrMeasure ℂ (apBohrEquiv f) := by
  simp [apToBesicovitch, apBohrLinearMap]

/-- Contraction bound $\|f\|_{AP^2} \le \|f\|_\infty$ for $f \in AP(\mathbb{R})$. -/
theorem norm_apToBesicovitch_le (f : almostPeriodicSubalgebra) :
    ‖apToBesicovitch f‖ ≤ ‖f‖ := by
  let g : C(BohrReal, ℂ) := apBohrEquiv f
  let glp : Lp ℂ 2 bohrMeasure := ContinuousMap.toLp 2 bohrMeasure ℂ g
  have heLp : eLpNorm (glp : BohrReal → ℂ) 2 bohrMeasure ≤ ENNReal.ofReal ‖g‖ := by
    have hle := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable glp) (C := ‖g‖) (by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) bohrMeasure g] with xi hxi
      rw [hxi]
      exact g.norm_coe_le_norm xi)
    simpa [measure_univ] using hle
  have hlp : ‖glp‖ ≤ ‖g‖ := by
    calc ‖glp‖ = (eLpNorm (glp : BohrReal → ℂ) 2 bohrMeasure).toReal := Lp.norm_def glp
      _ ≤ (ENNReal.ofReal ‖g‖).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp
      _ = ‖g‖ := ENNReal.toReal_ofReal (norm_nonneg g)
  calc ‖apToBesicovitch f‖
      = ‖besicovitchToL2Bohr (apToBesicovitch f)‖ := (besicovitchToL2Bohr.norm_map _).symm
    _ = ‖glp‖ := by rw [besicovitchToL2Bohr_apToBesicovitch]
    _ ≤ ‖g‖ := hlp
    _ = ‖f‖ := norm_apBohrEquiv f

/-- Every element of `almostPeriodicSubalgebra` is Bohr almost periodic on $\mathbb{R}$. -/
theorem isBohrAlmostPeriodic_of_mem_almostPeriodicSubalgebra {f : ℝ →ᵇ ℂ}
    (hf : f ∈ almostPeriodicSubalgebra) :
    IsBohrAlmostPeriodic (f : ℝ → ℂ) := by
  have hexp : ∀ lam : ℝ, IsBohrAlmostPeriodic (realExpChar lam) := by
    intro lam
    have hcexp := isBohrAlmostPeriodic_cexp_inner (E := ℝ) (lam / (2 * Real.pi))
    refine hcexp.congr fun x ↦ ?_
    simp only [realExpChar_def, RCLike.inner_apply, conj_trivial]
    congr 1; have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hpi]
  have hadj : ∀ g ∈ StarAlgebra.adjoin ℂ (Set.range realExpCharBCF),
      IsBohrAlmostPeriodic (g : ℝ → ℂ) := by
    intro g hg
    refine StarAlgebra.adjoin_induction (R := ℂ) (A := ℝ →ᵇ ℂ) ?_ ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨lam, rfl⟩; exact hexp lam
    · exact fun c : ℂ ↦ isBohrAlmostPeriodic_const c
    · intro u v _ _ hu hv; exact hu.add hv
    · intro u v _ _ hu hv; exact hu.mul hv
    · intro u _ hu; exact hu.conj
  change f ∈ closure (StarAlgebra.adjoin ℂ (Set.range realExpCharBCF) : Set (ℝ →ᵇ ℂ)) at hf
  rw [Metric.mem_closure_iff] at hf
  choose u hu_mem hu_dist using fun n : ℕ ↦ hf (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim : TendstoUniformly (fun n : ℕ ↦ (u n : ℝ → ℂ)) (f : ℝ → ℂ) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro eps heps
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / eps)
    filter_upwards [eventually_ge_atTop N] with n hn x
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : 1 / ((n : ℝ) + 1) < eps := by
      rw [div_lt_iff₀ hpos]
      calc 1 = eps * (1 / eps) := by field_simp [heps.ne']
        _ < eps * (N : ℝ) := mul_lt_mul_of_pos_left hN heps
        _ ≤ eps * ((n : ℝ) + 1) := by gcongr; linarith [Nat.cast_le (α := ℝ).mpr hn]
    calc dist (f x) (u n x) ≤ dist f (u n) := BoundedContinuousFunction.dist_coe_le_dist x
      _ < 1 / ((n : ℝ) + 1) := hu_dist n
      _ < eps := hlt
  exact isBohrAlmostPeriodic_of_tendstoUniformly hlim
    (Eventually.of_forall fun n ↦ hadj _ (hu_mem n))

end Fourier
