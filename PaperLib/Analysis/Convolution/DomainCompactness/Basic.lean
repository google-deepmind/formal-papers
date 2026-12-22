module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint

/-!
# Spatial Domain Convolution Operators and Schur `L²` Self-Adjointness

This module establishes the foundations of spatial domain convolution operators
$(K_\Omega v)(x) = \int_\Omega k(x - y)\,v(y)\,\mathrm{d}\mu_E(y)$ on subsets $\Omega \subseteq E$
of a finite-dimensional real inner product space $E$ with canonical Haar measure $\mu_E$: the
essential-supremum kernel slice condition `MeasureTheory.HasBoundedKernelSlice`, $L^\infty(\Omega)$
preservation, and the self-adjoint Schur $L^2(\Omega) \to L^2(\Omega)$ operator
`MeasureTheory.domainConvL2CLM`.

## Main declarations

- `MeasureTheory.domainConv`, `MeasureTheory.domainConv_def`, `MeasureTheory.domainConv_apply`,
  `MeasureTheory.domainConv_eq_convolution`: spatial domain convolution and identification with
  `MeasureTheory.convolution` against `volume.restrict Ω`.
- `MeasureTheory.HasBoundedKernelSlice`, `MeasureTheory.hasBoundedKernelSlice_iff`,
  `MeasureTheory.HasBoundedKernelSlice.sliceBound`,
  `MeasureTheory.hasBoundedKernelSlice_of_integrableOn_sub`,
  `MeasureTheory.Integrable.hasBoundedKernelSlice`: essential-supremum slice condition and
  sufficient $L^1(\Omega - \Omega)$ / $L^1(E)$ criteria.
- `MeasureTheory.eLpNorm_top_domainConv_le`, `MeasureTheory.memLp_top_domainConv`:
  $L^\infty(\Omega)$ norm bound and preservation.
- `MeasureTheory.domainConvL2CLM`, `MeasureTheory.domainConvL2CLM_def`,
  `MeasureTheory.coeFn_domainConvL2CLM`, `MeasureTheory.norm_domainConvL2CLM_le`,
  `MeasureTheory.isSelfAdjoint_domainConvL2CLM`, `MeasureTheory.inner_domainConvL2CLM_eq`:
  Schur $L^2(\Omega)$ operator, norm bound, self-adjointness, and symmetry.
-/

public section

noncomputable section

open Filter InnerProductSpace Set
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

section DomainConvFoundations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Spatial domain convolution $(K_\Omega v)(x) = \int_{y \in \Omega} k(x - y)\,v(y)\,\mathrm{d}y$
over $\Omega \subseteq E$. -/
def domainConv (k : E → ℝ) (Ω : Set E) (v : E → ℝ) (x : E) : ℝ :=
  ∫ y in Ω, k (x - y) * v y

/-- Definitional formula for `MeasureTheory.domainConv`. -/
lemma domainConv_def (k : E → ℝ) (Ω : Set E) (v : E → ℝ) :
    domainConv k Ω v = fun x ↦ ∫ y in Ω, k (x - y) * v y := by rfl

/-- Pointwise evaluation of `MeasureTheory.domainConv`. -/
@[simp, grind =]
lemma domainConv_apply (k : E → ℝ) (Ω : Set E) (v : E → ℝ) (x : E) :
    domainConv k Ω v x = ∫ y in Ω, k (x - y) * v y := by rfl

/-- Spatial domain convolution `MeasureTheory.domainConv` agrees with `MeasureTheory.convolution`
against `volume.restrict Ω`. -/
theorem domainConv_eq_convolution (k : E → ℝ) (Ω : Set E) (v : E → ℝ) :
    domainConv k Ω v =
      MeasureTheory.convolution v k (ContinuousLinearMap.mul ℝ ℝ) (volume.restrict Ω) := by
  ext x; rw [domainConv_apply, MeasureTheory.convolution_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Almost-everywhere congruence on $\Omega$ preserves `MeasureTheory.domainConv`. -/
lemma domainConv_congr_ae {k : E → ℝ} {Ω : Set E} {u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v) (x : E) :
    domainConv k Ω u x = domainConv k Ω v x :=
  integral_congr_ae (huv.mono fun _ hy ↦ by dsimp only; rw [hy])

/-- Scalar homogeneity of `MeasureTheory.domainConv` in the input function. -/
lemma domainConv_smul_right (k : E → ℝ) (Ω : Set E) (c : ℝ) (v : E → ℝ) (x : E) :
    domainConv k Ω (c • v) x = c * domainConv k Ω v x := by
  simp only [domainConv_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, integral_const_mul]

/-- Essential-supremum slice condition on $\Omega \subseteq E$: $k$ is Haar a.e. strongly
measurable on $E$, almost every slice $y \mapsto k(x - y)$ is integrable on $\Omega$, and the
absolute slice integrals admit an essential upper bound $k_1 \ge 0$ on $\Omega$. -/
def HasBoundedKernelSlice (k : E → ℝ) (Ω : Set E) : Prop :=
  AEStronglyMeasurable k volume ∧
    (∀ᵐ x ∂volume.restrict Ω, IntegrableOn (fun y ↦ k (x - y)) Ω volume) ∧
    ∃ k₁ : ℝ, 0 ≤ k₁ ∧ ∀ᵐ x ∂volume.restrict Ω, ∫ y in Ω, |k (x - y)| ≤ k₁

/-- Definitional characterization of `MeasureTheory.HasBoundedKernelSlice`. -/
lemma hasBoundedKernelSlice_iff {k : E → ℝ} {Ω : Set E} :
    HasBoundedKernelSlice k Ω ↔
      AEStronglyMeasurable k volume ∧
        (∀ᵐ x ∂volume.restrict Ω, IntegrableOn (fun y ↦ k (x - y)) Ω volume) ∧
        ∃ k₁ : ℝ, 0 ≤ k₁ ∧ ∀ᵐ x ∂volume.restrict Ω, ∫ y in Ω, |k (x - y)| ≤ k₁ := by rfl

/-- Extract Haar a.e. strong measurability of the kernel from
`MeasureTheory.HasBoundedKernelSlice`. -/
lemma HasBoundedKernelSlice.aestronglyMeasurable {k : E → ℝ} {Ω : Set E}
    (hk : HasBoundedKernelSlice k Ω) : AEStronglyMeasurable k volume := hk.1

/-- Extract almost-everywhere slice integrability on $\Omega$ from
`MeasureTheory.HasBoundedKernelSlice`. -/
lemma HasBoundedKernelSlice.ae_integrableOn {k : E → ℝ} {Ω : Set E}
    (hk : HasBoundedKernelSlice k Ω) :
    ∀ᵐ x ∂volume.restrict Ω, IntegrableOn (fun y ↦ k (x - y)) Ω volume := hk.2.1

/-- Chosen nonnegative essential slice bound $\ge 0$ from `MeasureTheory.HasBoundedKernelSlice`. -/
def HasBoundedKernelSlice.sliceBound {k : E → ℝ} {Ω : Set E}
    (hk : HasBoundedKernelSlice k Ω) : ℝ≥0 :=
  ⟨hk.2.2.choose, hk.2.2.choose_spec.1⟩

/-- Almost-everywhere absolute slice integral bound by `HasBoundedKernelSlice.sliceBound`. -/
lemma HasBoundedKernelSlice.ae_integral_abs_le_sliceBound {k : E → ℝ} {Ω : Set E}
    (hk : HasBoundedKernelSlice k Ω) :
    ∀ᵐ x ∂volume.restrict Ω, ∫ y in Ω, |k (x - y)| ≤ (hk.sliceBound : ℝ) :=
  hk.2.2.choose_spec.2

/-- If $k \in L^1(S)$ and the reflected slice $\{x - y : y \in \Omega\}$ is contained in $S$,
then $y \mapsto k(x - y)$ is integrable on $\Omega$ with
$\int_\Omega |k(x - y)|\,\mathrm{d}y \le \int_S |k(z)|\,\mathrm{d}z$. -/
theorem integrableOn_and_setIntegral_abs_le_of_image_sub {k : E → ℝ} {Ω S : Set E}
    (hk : IntegrableOn k S volume) {x : E} (himg : (fun y ↦ x - y) '' Ω ⊆ S) :
    IntegrableOn (fun y ↦ k (x - y)) Ω volume ∧ ∫ y in Ω, |k (x - y)| ≤ ∫ z in S, |k z| := by
  have hmp := (Measure.measurePreserving_sub_left volume x).restrict_image_emb
    (measurableEmbedding_subLeft x) Ω
  refine ⟨(hmp.integrable_comp_emb (measurableEmbedding_subLeft x)).mpr (hk.mono_set himg), ?_⟩
  simp_rw [← Real.norm_eq_abs]
  rw [hmp.integral_comp (measurableEmbedding_subLeft x) (fun z ↦ ‖k z‖)]
  exact setIntegral_mono_set hk.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall himg)

/-- If $\Omega \subseteq E$ is measurable, $k$ is Haar a.e. strongly measurable on $E$, and
$k \in L^1(\Omega - \Omega)$, then $k$ satisfies `MeasureTheory.HasBoundedKernelSlice` on
$\Omega$. -/
theorem hasBoundedKernelSlice_of_integrableOn_sub {k : E → ℝ} {Ω : Set E}
    (hΩ : MeasurableSet Ω) (hk_meas : AEStronglyMeasurable k volume)
    (hk : IntegrableOn k (Ω - Ω) volume) :
    HasBoundedKernelSlice k Ω := by
  have hmem : ∀ x ∈ Ω, (fun y ↦ x - y) '' Ω ⊆ Ω - Ω := fun x hx ↦ by
    rintro _ ⟨y, hy, rfl⟩; exact sub_mem_sub hx hy
  exact ⟨hk_meas,
    (ae_restrict_mem hΩ).mono fun x hx ↦
      (integrableOn_and_setIntegral_abs_le_of_image_sub hk (hmem x hx)).1,
    ∫ z in Ω - Ω, |k z|, integral_nonneg fun _ ↦ abs_nonneg _,
    (ae_restrict_mem hΩ).mono fun x hx ↦
      (integrableOn_and_setIntegral_abs_le_of_image_sub hk (hmem x hx)).2⟩

/-- Every globally integrable kernel $k \in L^1(E)$ satisfies `MeasureTheory.HasBoundedKernelSlice`
on any subset $\Omega \subseteq E$. -/
theorem Integrable.hasBoundedKernelSlice {k : E → ℝ} (hk : Integrable k volume) (Ω : Set E) :
    HasBoundedKernelSlice k Ω := by
  refine ⟨hk.aestronglyMeasurable, Eventually.of_forall fun x ↦ (hk.comp_sub_left x).integrableOn,
    ∫ z, |k z|, integral_nonneg fun _ ↦ abs_nonneg _, Eventually.of_forall fun x ↦ ?_⟩
  have h_abs : Integrable (fun z ↦ |k z|) volume := by simpa [Real.norm_eq_abs] using hk.norm
  exact (setIntegral_le_integral (h_abs.comp_sub_left x)
    (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans_eq
    (integral_sub_left_eq_self (fun z ↦ |k z|) volume x)

private lemma aestronglyMeasurable_domainConv {k : E → ℝ} (hk : AEStronglyMeasurable k volume)
    {Ω : Set E} {v : E → ℝ} (hv : AEStronglyMeasurable v (volume.restrict Ω)) :
    AEStronglyMeasurable (domainConv k Ω v) (volume.restrict Ω) := by
  have hk_sub : AEStronglyMeasurable (fun p : E × E ↦ k (p.1 - p.2))
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
    rw [Measure.prod_restrict]
    exact (hk.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub volume volume)).mono_measure Measure.restrict_le_self
  exact (hk_sub.mul hv.comp_snd).integral_prod_right'

/-- If $v \in L^\infty(\Omega)$ satisfies $\|v\|_{L^\infty(\Omega)} \le M$ for $M \ge 0$, then
$|v(y)| \le M$ for almost every $y \in \Omega$. -/
theorem ae_abs_le_of_eLpNorm_top_le {Ω : Set E} {v : E → ℝ}
    (hv : MemLp v ⊤ (volume.restrict Ω)) {M : ℝ} (hM : 0 ≤ M)
    (hle : eLpNorm v ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal M) :
    ∀ᵐ y ∂volume.restrict Ω, |v y| ≤ M := by
  have h_eq := eLpNorm_exponent_top hv.aestronglyMeasurable
  filter_upwards [(ae_le_eLpNormEssSup (f := v) (μ := volume.restrict Ω)).mono fun _ hy ↦
    hy.trans (h_eq ▸ hle)] with _ hy
  rw [Real.eNorm_eq_ofReal_abs] at hy
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp hy

/-- Under `MeasureTheory.HasBoundedKernelSlice` with essential slice bound $k_1 \ge 0$, spatial
domain convolution maps $L^\infty(\Omega)$ into $L^\infty(\Omega)$ with
$\|K_\Omega v\|_{L^\infty(\Omega)} \le k_1 \|v\|_{L^\infty(\Omega)}$. -/
theorem eLpNorm_top_domainConv_le {k : E → ℝ} {Ω : Set E} (hk : HasBoundedKernelSlice k Ω)
    {k₁ : ℝ} (hk₁_nn : 0 ≤ k₁) (hk₁ : ∀ᵐ x ∂volume.restrict Ω, ∫ y in Ω, |k (x - y)| ≤ k₁)
    {v : E → ℝ} (hv : MemLp v ⊤ (volume.restrict Ω)) :
    eLpNorm (domainConv k Ω v) ⊤ (volume.restrict Ω) ≤
      ENNReal.ofReal k₁ * eLpNorm v ⊤ (volume.restrict Ω) := by
  let M : ℝ := (eLpNorm v ⊤ (volume.restrict Ω)).toReal
  have hM_ofReal : ENNReal.ofReal M = eLpNorm v ⊤ (volume.restrict Ω) :=
    ENNReal.ofReal_toReal hv.eLpNorm_lt_top.ne
  have hv_ae := ae_abs_le_of_eLpNorm_top_le hv ENNReal.toReal_nonneg hM_ofReal.ge
  have h_ae : ∀ᵐ x ∂volume.restrict Ω, ‖domainConv k Ω v x‖ ≤ k₁ * M := by
    filter_upwards [hk.ae_integrableOn, hk₁] with x hx_int hx_le
    have h_dom : ∀ᵐ y ∂volume.restrict Ω, ‖k (x - y) * v y‖ ≤ |k (x - y)| * M :=
      hv_ae.mono fun y hy ↦ by
        simpa only [norm_mul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    have hint_kv : Integrable (fun y ↦ k (x - y) * v y) (volume.restrict Ω) :=
      (hx_int.norm.mul_const M).mono'
        (hx_int.aestronglyMeasurable.mul hv.aestronglyMeasurable) h_dom
    calc
      ‖domainConv k Ω v x‖ ≤ ∫ y in Ω, ‖k (x - y) * v y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ω, |k (x - y)| * M := integral_mono_ae hint_kv.norm (hx_int.norm.mul_const M) h_dom
      _ = (∫ y in Ω, |k (x - y)|) * M := by
        simpa [Real.norm_eq_abs] using integral_mul_const M (fun y ↦ ‖k (x - y)‖)
      _ ≤ k₁ * M := mul_le_mul_of_nonneg_right hx_le ENNReal.toReal_nonneg
  rw [eLpNorm_exponent_top (aestronglyMeasurable_domainConv hk.aestronglyMeasurable
    hv.aestronglyMeasurable)]
  exact (eLpNormEssSup_le_of_ae_bound h_ae).trans_eq
    (by rw [ENNReal.ofReal_mul hk₁_nn, hM_ofReal])

/-- Under `MeasureTheory.HasBoundedKernelSlice`, spatial domain convolution preserves
`MeasureTheory.MemLp` at exponent $\infty$. -/
theorem memLp_top_domainConv {k : E → ℝ} {Ω : Set E} (hk : HasBoundedKernelSlice k Ω)
    {v : E → ℝ} (hv : MemLp v ⊤ (volume.restrict Ω)) :
    MemLp (domainConv k Ω v) ⊤ (volume.restrict Ω) :=
  (memLp_iff_eLpNorm_of_pos (by simp)).mpr
    ((eLpNorm_top_domainConv_le hk hk.sliceBound.coe_nonneg hk.ae_integral_abs_le_sliceBound
      hv).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.eLpNorm_lt_top))

end DomainConvFoundations

section SchurL2SelfAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma enorm_smul_id_clm (c : ℝ) :
    ‖c • ContinuousLinearMap.id ℝ ℝ‖ₑ = ‖c‖ₑ := by
  rw [eNorm_smul, ← ofReal_norm (ContinuousLinearMap.id ℝ ℝ),
    ContinuousLinearMap.norm_id, ENNReal.ofReal_one, mul_one]

/-- Product-measure a.e. strong measurability of $(x, y) \mapsto k(x - y)\,\mathrm{id}_{\mathbb{R}}$
on $\Omega \times \Omega$. -/
theorem aestronglyMeasurable_kernel_smul_id {k : E → ℝ} (hk : AEStronglyMeasurable k volume)
    (Ω : Set E) :
    AEStronglyMeasurable (Function.uncurry fun x y : E ↦ k (x - y) • ContinuousLinearMap.id ℝ ℝ)
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have hk_sub : AEStronglyMeasurable (fun p : E × E ↦ k (p.1 - p.2)) (volume.prod volume) :=
    hk.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
  rw [Measure.prod_restrict]
  exact ((continuous_id.smul continuous_const :
    Continuous fun c : ℝ ↦ c • ContinuousLinearMap.id ℝ ℝ).comp_aestronglyMeasurable
      hk_sub).mono_measure Measure.restrict_le_self

/-- Row integral bound in extended norm for $(x, y) \mapsto k(x - y)\,\mathrm{id}_{\mathbb{R}}$. -/
theorem ae_lintegral_enorm_kernel_smul_id_row_le {k : E → ℝ} {Ω : Set E}
    (hk_int : ∀ᵐ x ∂volume.restrict Ω, IntegrableOn (fun y ↦ k (x - y)) Ω volume)
    {A : ℝ≥0} (hkA : ∀ᵐ x ∂volume.restrict Ω, ∫ y in Ω, |k (x - y)| ≤ (A : ℝ)) :
    ∀ᵐ x ∂volume.restrict Ω,
      ∫⁻ y, ‖k (x - y) • ContinuousLinearMap.id ℝ ℝ‖ₑ ∂volume.restrict Ω ≤ A := by
  filter_upwards [hk_int, hkA] with x hx_int hx_le
  simp_rw [enorm_smul_id_clm]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hx_int, ← ENNReal.ofReal_coe_nnreal]
  simpa only [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hx_le

/-- Column integral bound in extended norm for $(x, y) \mapsto k(x - y)\,\mathrm{id}_{\mathbb{R}}$
when $k$ is even. -/
theorem ae_lintegral_enorm_kernel_smul_id_col_le {k : E → ℝ} {Ω : Set E} (hk_even : k.Even)
    (hk_int : ∀ᵐ x ∂volume.restrict Ω, IntegrableOn (fun y ↦ k (x - y)) Ω volume)
    {A : ℝ≥0} (hkA : ∀ᵐ x ∂volume.restrict Ω, ∫ y in Ω, |k (x - y)| ≤ (A : ℝ)) :
    ∀ᵐ y ∂volume.restrict Ω,
      ∫⁻ x, ‖k (x - y) • ContinuousLinearMap.id ℝ ℝ‖ₑ ∂volume.restrict Ω ≤ A := by
  filter_upwards [ae_lintegral_enorm_kernel_smul_id_row_le hk_int hkA] with y hy
  have hsym : (fun x : E ↦ ‖k (x - y) • ContinuousLinearMap.id ℝ ℝ‖ₑ) =
      fun x ↦ ‖k (y - x) • ContinuousLinearMap.id ℝ ℝ‖ₑ :=
    funext fun x ↦ by simp only [enorm_smul_id_clm, ← neg_sub y x, hk_even.eq]
  rwa [hsym]

/-- Continuous linear spatial convolution operator $\mathcal{K}_\Omega \colon L^2(\Omega) \to
L^2(\Omega)$ constructed via Schur's test (`TauCeti.integralOperatorLp`) from an even kernel $k$
satisfying `MeasureTheory.HasBoundedKernelSlice`. -/
def domainConvL2CLM {k : E → ℝ} {Ω : Set E} (hk_even : k.Even) (hk : HasBoundedKernelSlice k Ω) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  TauCeti.integralOperatorLp (fun x y ↦ k (x - y) • ContinuousLinearMap.id ℝ ℝ) 2
    (aestronglyMeasurable_kernel_smul_id hk.aestronglyMeasurable Ω)
    (ae_lintegral_enorm_kernel_smul_id_row_le hk.ae_integrableOn hk.ae_integral_abs_le_sliceBound)
    (ae_lintegral_enorm_kernel_smul_id_col_le hk_even hk.ae_integrableOn
      hk.ae_integral_abs_le_sliceBound)

/-- Definitional formula for `MeasureTheory.domainConvL2CLM`. -/
lemma domainConvL2CLM_def {k : E → ℝ} {Ω : Set E} (hk_even : k.Even)
    (hk : HasBoundedKernelSlice k Ω) :
    domainConvL2CLM hk_even hk =
      TauCeti.integralOperatorLp (fun x y ↦ k (x - y) • ContinuousLinearMap.id ℝ ℝ) 2
        (aestronglyMeasurable_kernel_smul_id hk.aestronglyMeasurable Ω)
        (ae_lintegral_enorm_kernel_smul_id_row_le hk.ae_integrableOn
          hk.ae_integral_abs_le_sliceBound)
        (ae_lintegral_enorm_kernel_smul_id_col_le hk_even hk.ae_integrableOn
          hk.ae_integral_abs_le_sliceBound) := by rfl

/-- Almost-everywhere evaluation of `MeasureTheory.domainConvL2CLM` on $\Omega$ as
`MeasureTheory.domainConv`. -/
theorem coeFn_domainConvL2CLM {k : E → ℝ} {Ω : Set E} (hk_even : k.Even)
    (hk : HasBoundedKernelSlice k Ω) (u : Lp ℝ 2 (volume.restrict Ω)) :
    (domainConvL2CLM hk_even hk u : E → ℝ) =ᵐ[volume.restrict Ω] domainConv k Ω u := by
  rw [domainConvL2CLM_def]
  filter_upwards [TauCeti.coeFn_integralOperatorLp
    (hK := aestronglyMeasurable_kernel_smul_id hk.aestronglyMeasurable Ω)
    (hA := ae_lintegral_enorm_kernel_smul_id_row_le hk.ae_integrableOn
      hk.ae_integral_abs_le_sliceBound)
    (hB := ae_lintegral_enorm_kernel_smul_id_col_le hk_even hk.ae_integrableOn
      hk.ae_integral_abs_le_sliceBound) u] with x hx
  simpa [domainConv_apply] using hx

/-- Schur operator norm bound $\|\mathcal{K}_\Omega\|_{L^2(\Omega) \to L^2(\Omega)} \le k_1$ for
any essential slice bound $k_1 \ge 0$. -/
theorem norm_domainConvL2CLM_le {k : E → ℝ} {Ω : Set E} (hk_even : k.Even)
    (hk : HasBoundedKernelSlice k Ω) {k₁ : ℝ} (hk₁_nn : 0 ≤ k₁)
    (hk₁ : ∀ᵐ x ∂volume.restrict Ω, ∫ y in Ω, |k (x - y)| ≤ k₁) :
    ‖domainConvL2CLM hk_even hk‖ ≤ k₁ := by
  let A : ℝ≥0 := ⟨k₁, hk₁_nn⟩
  have hA := ae_lintegral_enorm_kernel_smul_id_row_le (A := A) hk.ae_integrableOn hk₁
  have hB := ae_lintegral_enorm_kernel_smul_id_col_le (A := A) hk_even hk.ae_integrableOn hk₁
  have heq : domainConvL2CLM hk_even hk =
      TauCeti.integralOperatorLp (fun x y ↦ k (x - y) • ContinuousLinearMap.id ℝ ℝ) 2
        (aestronglyMeasurable_kernel_smul_id hk.aestronglyMeasurable Ω) hA hB := by
    refine ContinuousLinearMap.ext fun u ↦ (TauCeti.integralOperatorLp_eq_iff.2 ?_).symm
    filter_upwards [coeFn_domainConvL2CLM hk_even hk u] with x hx
    simpa [domainConv_apply] using hx.symm
  rw [heq]
  exact TauCeti.norm_integralOperatorLp_le_max.trans_eq (by rw [max_self]; rfl)

/-- Under `Function.Even` and `MeasureTheory.HasBoundedKernelSlice`,
`MeasureTheory.domainConvL2CLM` is self-adjoint on $L^2(\Omega)$. -/
theorem isSelfAdjoint_domainConvL2CLM {k : E → ℝ} {Ω : Set E} (hk_even : k.Even)
    (hk : HasBoundedKernelSlice k Ω) :
    IsSelfAdjoint (domainConvL2CLM hk_even hk) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', domainConvL2CLM_def,
    TauCeti.adjoint_integralOperatorLp]
  refine ContinuousLinearMap.ext fun u ↦ TauCeti.integralOperatorLp_eq_iff.2 ?_
  filter_upwards [TauCeti.coeFn_integralOperatorLp
    (hK := aestronglyMeasurable_kernel_smul_id hk.aestronglyMeasurable Ω)
    (hA := ae_lintegral_enorm_kernel_smul_id_row_le hk.ae_integrableOn
      hk.ae_integral_abs_le_sliceBound)
    (hB := ae_lintegral_enorm_kernel_smul_id_col_le hk_even hk.ae_integrableOn
      hk.ae_integral_abs_le_sliceBound) u] with x hx
  rw [hx]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [map_smul, ContinuousLinearMap.adjoint_id, ← neg_sub x y, hk_even.eq]

/-- Symmetry of `MeasureTheory.domainConvL2CLM` with respect to the real $L^2(\Omega)$ inner
product: $\langle \mathcal{K}_\Omega u, v \rangle_{L^2(\Omega)} =
\langle u, \mathcal{K}_\Omega v \rangle_{L^2(\Omega)}$. -/
theorem inner_domainConvL2CLM_eq {k : E → ℝ} {Ω : Set E} (hk_even : k.Even)
    (hk : HasBoundedKernelSlice k Ω) (u v : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪domainConvL2CLM hk_even hk u, v⟫_ℝ = ⟪u, domainConvL2CLM hk_even hk v⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,
    (isSelfAdjoint_domainConvL2CLM hk_even hk).adjoint_eq]

end SchurL2SelfAdjoint

end MeasureTheory
