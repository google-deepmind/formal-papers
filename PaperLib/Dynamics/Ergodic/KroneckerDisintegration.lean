module

public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import PaperLib.Dynamics.Ergodic.AbelianFolnerSpectral
public import PaperLib.Dynamics.Ergodic.AbelianKroneckerFactor
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Kronecker Disintegrations, Conditional Expectations, and Relative Products

This module develops Hilbert-space weighted weak-mixing decay, conditional kernel disintegrations,
fiberwise conditional expectations, and relative product joinings over the Halmos--von Neumann
Kronecker factor `MeasureTheory.AbelianKroneckerGroup α`:

1. **Weighted weak-mixing $L^2$ decay** (`MeasureTheory.tendsto_l2_folnerSumAvg_of_ortho_eigen`):
   combining Koopman--von Neumann correlation decay along Følner sequences with double-Følner
   domination to establish $L^2(\mu)$ vanishing of boundedly weighted Følner averages of observables
   orthogonal to all $L^2(\mu)$ group Koopman eigenfunctions.
2. **Kronecker disintegrations and fiberwise conditional expectations**
   (`MeasureTheory.kroneckerDisintegration`, `MeasureTheory.kroneckerCondExp`):
   standard Borel kernel disintegration of `(Y, μ)` over an abelian Kronecker factor map
   `κ : Y → AbelianKroneckerGroup α`, establishing the defining projection identity,
   almost-everywhere $\Gamma$-equivariance, and eigenfunction orthogonality of
   `y ↦ F y - kroneckerCondExp μ κ F (κ y)`.
3. **Relative product measures over the Kronecker factor** (`MeasureTheory.kroneckerRelProd`):
   the shifted fiber-product joining $J_s = \int_{K_\alpha} \mu_z \otimes \mu_{z+s}\,dm_\alpha(z)$,
   its tensor integral and measurable-rectangle formulas, and continuity of
   `s ↦ (kroneckerRelProd μ κ s).real (A ×ˢ B)`.

## Main declarations

- `MeasureTheory.tendsto_l2_folnerSumAvg_of_ortho_eigen`
- `MeasureTheory.kroneckerDisintegration`, `MeasureTheory.kroneckerDisintegration_def`,
  `MeasureTheory.kroneckerCondExp`, `MeasureTheory.kroneckerCondExp_def`,
  `MeasureTheory.kroneckerCondExp_apply`, `MeasureTheory.kroneckerCondExp_zero`,
  `MeasureTheory.kroneckerCondExp_const`
- `MeasureTheory.IsAbelianKroneckerMap.map_prodMk_eq_compProd`,
  `MeasureTheory.IsAbelianKroneckerMap.integral_mul_kroneckerCondExp`,
  `MeasureTheory.IsAbelianKroneckerMap.ae_kroneckerCondExp_vadd`,
  `MeasureTheory.IsAbelianKroneckerMap.ae_disintegration_real_vadd`,
  `MeasureTheory.IsAbelianKroneckerMap.ortho_eigenfunction_sub_kroneckerCondExp`
- `MeasureTheory.kroneckerRelProd`,
  `MeasureTheory.integral_kroneckerRelProd_mul`, `MeasureTheory.kroneckerRelProd_real_prod`,
  `MeasureTheory.tendsto_integral_abs_translate_sub_zero`,
  `MeasureTheory.continuous_kroneckerRelProd_real_prod`

## References

* Shisheng Li, Yong Su, *Solutions to several problems on infinite sumset configurations*,
  arXiv:2610.39637 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2610.39637): https://github.com/daizisheng/kmrr25.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace MeasureTheory

/-! ### 1. Private bounded-measurability helpers -/

section PrivateHelpers

private def IsBddMeas {α : Type*} [MeasurableSpace α] (f : α → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

private lemma IsBddMeas.meas {α : Type*} [MeasurableSpace α] {f : α → ℂ} (hf : IsBddMeas f) :
    Measurable f := hf.1

private lemma IsBddMeas.exists_nonneg_bound {α : Type*} [MeasurableSpace α] {f : α → ℂ}
    (hf : IsBddMeas f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

private lemma IsBddMeas.indicator_one {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) : IsBddMeas (S.indicator fun _ ↦ (1 : ℂ)) :=
  ⟨measurable_const.indicator hS, 1, fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]⟩

private lemma IsBddMeas.sub {α : Type*} [MeasurableSpace α] {f g : α → ℂ} (hf : IsBddMeas f)
    (hg : IsBddMeas g) : IsBddMeas (fun x ↦ f x - g x) := by
  obtain ⟨C₁, _, hC₁⟩ := hf.exists_nonneg_bound
  obtain ⟨C₂, _, hC₂⟩ := hg.exists_nonneg_bound
  exact ⟨hf.meas.sub hg.meas, C₁ + C₂,
    fun x ↦ (norm_sub_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩

private lemma IsBddMeas.mul {α : Type*} [MeasurableSpace α] {f g : α → ℂ} (hf : IsBddMeas f)
    (hg : IsBddMeas g) : IsBddMeas (fun x ↦ f x * g x) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := hf.exists_nonneg_bound
  obtain ⟨C₂, _, hC₂⟩ := hg.exists_nonneg_bound
  refine ⟨hf.meas.mul hg.meas, C₁ * C₂, fun x ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) hC₁0

private lemma IsBddMeas.conj {α : Type*} [MeasurableSpace α] {f : α → ℂ} (hf : IsBddMeas f) :
    IsBddMeas (fun x ↦ conj (f x)) := by
  obtain ⟨C, _, hC⟩ := hf.exists_nonneg_bound
  exact ⟨Complex.continuous_conj.measurable.comp hf.meas, C, fun x ↦ by simpa using hC x⟩

private lemma IsBddMeas.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : β → ℂ}
    (hf : IsBddMeas f) {p : α → β} (hp : Measurable p) : IsBddMeas (fun x ↦ f (p x)) := by
  obtain ⟨C, _, hC⟩ := hf.exists_nonneg_bound
  exact ⟨hf.meas.comp hp, C, fun x ↦ hC (p x)⟩

private lemma IsBddMeas.integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℂ} (hf : IsBddMeas f) : Integrable f μ := by
  obtain ⟨C, _, hC⟩ := hf.exists_nonneg_bound
  exact Integrable.of_bound hf.meas.aestronglyMeasurable C (.of_forall hC)

private lemma IsBddMeas.memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℂ} (hf : IsBddMeas f) (p : ℝ≥0∞) : MemLp f p μ := by
  obtain ⟨C, _, hC⟩ := hf.exists_nonneg_bound
  exact MemLp.of_bound hf.meas.aestronglyMeasurable C (.of_forall hC)

private lemma integrable_mul_conj_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * conj (g x)) μ := by
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine Integrable.mono' ((hf2.add hg2).div_const 2)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable.star) (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

private lemma folnerSumAvg_comm_finset {ι κ E : Type*} [AddCommMonoid E] [Module ℝ E]
    (F : Finset ι) (H : Finset κ) (g : ι → κ → E) :
    folnerSumAvg F (fun i ↦ folnerSumAvg H (fun j ↦ g i j)) =
      folnerSumAvg H (fun j ↦ folnerSumAvg F (fun i ↦ g i j)) := by
  simp only [folnerSumAvg_def, ← Finset.smul_sum]
  rw [Finset.sum_comm, smul_comm]

private lemma folnerSumAvg_comp_sub_map {Γ E : Type*} [AddGroup Γ] [AddCommMonoid E] [Module ℝ E]
    (F : Finset Γ) (f : Γ → E) (δ : Γ) :
    folnerSumAvg F (fun γ ↦ f (γ - δ)) =
      folnerSumAvg (F.map (Equiv.addRight (-δ)).toEmbedding) f := by
  simp [folnerSumAvg_def, sub_eq_add_neg]

end PrivateHelpers

/-! ### 2. Weighted $L^2$ decay for observables orthogonal to group eigenfunctions -/

section WeakMixingL2

private lemma integral_normSq_weighted_sum {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] {μ : Measure Y} [VAddInvariantMeasure Γ Y μ]
    {v : Y → ℂ} (hv : MemLp v 2 μ) (F : Finset Γ) (a : Γ → ℂ) :
    ((∫ y, ‖∑ γ ∈ F, a γ * v (γ +ᵥ y)‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ γ ∈ F, ∑ δ ∈ F, a γ * conj (a δ) * ∫ y, v ((γ - δ) +ᵥ y) * conj (v y) ∂μ := by
  have hvγ : ∀ γ : Γ, MemLp (fun y ↦ v (γ +ᵥ y)) 2 μ :=
    fun γ ↦ hv.comp_measurePreserving (measurePreserving_vadd γ μ)
  rw [← integral_complex_ofReal]
  have heq : (fun y ↦ ((‖∑ γ ∈ F, a γ * v (γ +ᵥ y)‖ ^ 2 : ℝ) : ℂ)) =
      fun y ↦ ∑ γ ∈ F, ∑ δ ∈ F, a γ * conj (a δ) * (v (γ +ᵥ y) * conj (v (δ +ᵥ y))) := by
    funext y
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [map_mul]; ring
  rw [heq, integral_finsetSum _ fun γ _ ↦ integrable_finsetSum _ fun δ _ ↦
    (integrable_mul_conj_of_memLp (hvγ γ) (hvγ δ)).const_mul _]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [integral_finsetSum _ fun δ _ ↦ (integrable_mul_conj_of_memLp (hvγ γ) (hvγ δ)).const_mul _]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  rw [← integral_vadd_eq_self (μ := μ) (g := δ) (fun y ↦ v ((γ - δ) +ᵥ y) * conj (v y))]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [← add_vadd, sub_add_cancel])

private lemma tendsto_double_folnerSumAvg_local {Γ : Type*} [AddCommGroup Γ] {c : Γ → ℝ}
    (hc0 : ∀ β, 0 ≤ c β)
    (hc : ∀ Θ : ℕ → Finset Γ, AddCommGroup.IsFolnerSeq Θ →
      Tendsto (fun M ↦ folnerSumAvg (Θ M) c) atTop (𝓝 0))
    {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) :
    Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ folnerSumAvg (Φ N) (fun δ ↦ c (γ - δ))))
      atTop (𝓝 0) := by
  have hmax : ∀ N, ∃ δ ∈ Φ N, ∀ δ' ∈ Φ N,
      folnerSumAvg (Φ N) (fun γ ↦ c (γ - δ')) ≤ folnerSumAvg (Φ N) (fun γ ↦ c (γ - δ)) :=
    fun N ↦ Finset.exists_max_image _ _ (hΦ.nonempty N)
  choose δ _ hδmax using hmax
  refine squeeze_zero
    (fun _ ↦ folnerSumAvg_nonneg fun _ _ ↦ folnerSumAvg_nonneg fun _ _ ↦ hc0 _)
    (fun N ↦ ?_) (hc _ (hΦ.map_addRight fun N ↦ -δ N))
  rw [folnerSumAvg_comm_finset, ← folnerSumAvg_comp_sub_map]
  exact (folnerSumAvg_mono fun δ' hδ' ↦ hδmax N δ' hδ').trans_eq
    (folnerSumAvg_const (hΦ.nonempty N) _)

/-- **Weighted $L^2$ mean decay for observables orthogonal to group Koopman eigenfunctions**: if
`v ∈ L^2(μ; ℂ)` is orthogonal to every `L^2(μ)` group Koopman eigenfunction of a
measure-preserving abelian action on a `σ`-finite space `(Y, μ)`, then for every Følner sequence
`Φ` in `Γ` and every uniformly bounded weight family `w : ℕ → Γ → ℂ`, the weighted empirical
averages `folnerSumAvg (Φ N) (fun γ ↦ w N γ * v (γ +ᵥ y))` converge to `0` in `L^2(μ)`. -/
theorem tendsto_l2_folnerSumAvg_of_ortho_eigen {Γ Y : Type*} [AddCommGroup Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    (μ : Measure Y) [SigmaFinite μ] [VAddInvariantMeasure Γ Y μ]
    {v : Y → ℂ} (hv : MemLp v 2 μ)
    (hortho : ∀ h : Y → ℂ, MemLp h 2 μ → IsGroupEigenfunction (Γ := Γ) μ h →
      ∫ y, v y * conj (h y) ∂μ = 0)
    {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ)
    (w : ℕ → Γ → ℂ) {B : ℝ} (hB0 : 0 ≤ B) (hw : ∀ N γ, ‖w N γ‖ ≤ B) :
    Tendsto (fun N ↦ ∫ y, ‖folnerSumAvg (Φ N) (fun γ ↦ w N γ * v (γ +ᵥ y))‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let c : Γ → ℝ := fun β ↦ ‖∫ y, v (β +ᵥ y) * conj (v y) ∂μ‖
  have hc_lim : ∀ Θ : ℕ → Finset Γ, AddCommGroup.IsFolnerSeq Θ →
      Tendsto (fun M ↦ folnerSumAvg (Θ M) c) atTop (𝓝 0) :=
    fun Θ hΘ ↦ tendsto_folnerAvg_norm_inner_eq_zero_of_ortho_eigenfunction μ hv hortho hΘ
  have hd := (tendsto_double_folnerSumAvg_local (fun _ ↦ norm_nonneg _) hc_lim hΦ).const_mul
    (B ^ 2)
  rw [mul_zero] at hd
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun N ↦ ?_) hd
  have hpull : ∫ y, ‖folnerSumAvg (Φ N) (fun γ ↦ w N γ * v (γ +ᵥ y))‖ ^ 2 ∂μ =
      (((Φ N).card : ℝ)⁻¹) ^ 2 * ∫ y, ‖∑ γ ∈ Φ N, w N γ * v (γ +ᵥ y)‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]; congr 1; funext y
    rw [folnerSumAvg_def, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  rw [hpull]
  have key := integral_normSq_weighted_sum (μ := μ) hv (Φ N) (w N)
  have h1 : ∫ y, ‖∑ γ ∈ Φ N, w N γ * v (γ +ᵥ y)‖ ^ 2 ∂μ ≤
      ∑ γ ∈ Φ N, ∑ δ ∈ Φ N, B ^ 2 * c (γ - δ) := by
    have h0 : 0 ≤ ∫ y, ‖∑ γ ∈ Φ N, w N γ * v (γ +ᵥ y)‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ by positivity
    calc
      ∫ y, ‖∑ γ ∈ Φ N, w N γ * v (γ +ᵥ y)‖ ^ 2 ∂μ
        = ‖((∫ y, ‖∑ γ ∈ Φ N, w N γ * v (γ +ᵥ y)‖ ^ 2 ∂μ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      _ = ‖∑ γ ∈ Φ N, ∑ δ ∈ Φ N, w N γ * conj (w N δ) *
            ∫ y, v ((γ - δ) +ᵥ y) * conj (v y) ∂μ‖ := by rw [key]
      _ ≤ ∑ γ ∈ Φ N, ∑ δ ∈ Φ N,
            ‖w N γ * conj (w N δ) * ∫ y, v ((γ - δ) +ᵥ y) * conj (v y) ∂μ‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ γ ∈ Φ N, ∑ δ ∈ Φ N, B ^ 2 * c (γ - δ) :=
          Finset.sum_le_sum fun γ _ ↦ Finset.sum_le_sum fun δ _ ↦ by
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have hp : ‖w N γ‖ * ‖w N δ‖ ≤ B ^ 2 := by
              rw [sq]
              exact mul_le_mul (hw N γ) (hw N δ) (norm_nonneg _) hB0
            exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  simp only [folnerSumAvg_def, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end WeakMixingL2

/-! ### 3. Kronecker disintegrations and fiberwise conditional expectations -/

section Disintegrations

private lemma nonempty_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra! h
  exact IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_isEmpty μ)

private lemma ae_eq_of_forall_integral_mul_eq_local {K : Type*} [MeasurableSpace K]
    {m : Measure K} [IsFiniteMeasure m] {h₁ h₂ : K → ℂ} (hb₁ : IsBddMeas h₁) (hb₂ : IsBddMeas h₂)
    (h : ∀ G : K → ℂ, IsBddMeas G → ∫ z, G z * h₁ z ∂m = ∫ z, G z * h₂ z ∂m) :
    h₁ =ᵐ[m] h₂ := by
  have hd := hb₁.sub hb₂
  have h0 := h (fun z ↦ conj (h₁ z - h₂ z)) hd.conj
  have hint : ∫ z, ((‖h₁ z - h₂ z‖ ^ 2 : ℝ) : ℂ) ∂m = 0 := by
    have heq : (fun z ↦ ((‖h₁ z - h₂ z‖ ^ 2 : ℝ) : ℂ)) =
        fun z ↦ conj (h₁ z - h₂ z) * h₁ z - conj (h₁ z - h₂ z) * h₂ z := by
      funext z; rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm, mul_sub]
    rw [heq, integral_sub (hd.conj.mul hb₁).integrable (hd.conj.mul hb₂).integrable, h0, sub_self]
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hint
  have hint2 : Integrable (fun z ↦ ‖h₁ z - h₂ z‖ ^ 2) m :=
    (memLp_two_iff_integrable_sq_norm hd.meas.aestronglyMeasurable).mp (hd.memLp 2)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint2).mp hint] with z hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

section KernelDefs

variable {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y] {α : Γ →+ CountableTorus}

/-- Conditional kernel disintegration `z ↦ μ_z` of a probability measure `μ` on a standard Borel
space `Y` over a map `κ : Y → AbelianKroneckerGroup α`. -/
noncomputable def kroneckerDisintegration [StandardBorelSpace Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] (κ : Y → AbelianKroneckerGroup α) :
    Kernel (AbelianKroneckerGroup α) Y :=
  have : Nonempty Y := nonempty_of_prob μ
  (μ.map fun y ↦ (κ y, y)).condKernel

/-- Definitional unfolding of `MeasureTheory.kroneckerDisintegration`. -/
theorem kroneckerDisintegration_def [StandardBorelSpace Y] [Nonempty Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] (κ : Y → AbelianKroneckerGroup α) :
    kroneckerDisintegration μ κ = (μ.map fun y ↦ (κ y, y)).condKernel := by rfl

/-- The disintegration kernel `kroneckerDisintegration μ κ` is a Markov kernel. -/
instance instIsMarkovKernelKroneckerDisintegration [StandardBorelSpace Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] (κ : Y → AbelianKroneckerGroup α) :
    IsMarkovKernel (kroneckerDisintegration μ κ) := by
  have : Nonempty Y := nonempty_of_prob μ
  unfold kroneckerDisintegration
  infer_instance

/-- Fiberwise conditional expectation `f̃(z) = ∫ y, F y ∂(kroneckerDisintegration μ κ z)` of
`F : Y → ℂ` along `kroneckerDisintegration μ κ`. -/
noncomputable def kroneckerCondExp [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (F : Y → ℂ) (z : AbelianKroneckerGroup α) : ℂ :=
  ∫ y, F y ∂(kroneckerDisintegration μ κ z)

/-- Definitional unfolding of `MeasureTheory.kroneckerCondExp`. -/
theorem kroneckerCondExp_def [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (F : Y → ℂ) (z : AbelianKroneckerGroup α) :
    kroneckerCondExp μ κ F z = ∫ y, F y ∂(kroneckerDisintegration μ κ z) := by rfl

/-- Pointwise evaluation of `MeasureTheory.kroneckerCondExp`. -/
@[simp, grind =]
theorem kroneckerCondExp_apply [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (F : Y → ℂ) (z : AbelianKroneckerGroup α) :
    kroneckerCondExp μ κ F z = ∫ y, F y ∂(kroneckerDisintegration μ κ z) := by rfl

/-- `kroneckerCondExp` of the identically zero function is zero. -/
theorem kroneckerCondExp_zero [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (z : AbelianKroneckerGroup α) :
    kroneckerCondExp μ κ (0 : Y → ℂ) z = 0 := by simp

/-- `kroneckerCondExp` of a constant function evaluates to that constant. -/
theorem kroneckerCondExp_const [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (c : ℂ) (z : AbelianKroneckerGroup α) :
    kroneckerCondExp μ κ (fun _ ↦ c) z = c := by simp

private lemma IsBddMeas.kroneckerCondExp [StandardBorelSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} {F : Y → ℂ} (hF : IsBddMeas F) :
    IsBddMeas (MeasureTheory.kroneckerCondExp μ κ F) := by
  obtain ⟨C, _, hC⟩ := hF.exists_nonneg_bound
  refine ⟨(hF.meas.stronglyMeasurable.integral_kernel
    (κ := kroneckerDisintegration μ κ)).measurable, C, fun z ↦ ?_⟩
  simpa using norm_integral_le_of_norm_le_const
    (μ := kroneckerDisintegration μ κ z) (.of_forall hC)

private lemma kroneckerCondExp_sub [StandardBorelSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {F G : Y → ℂ} (hF : IsBddMeas F) (hG : IsBddMeas G)
    (z : AbelianKroneckerGroup α) :
    kroneckerCondExp μ κ (fun y ↦ F y - G y) z =
      kroneckerCondExp μ κ F z - kroneckerCondExp μ κ G z :=
  integral_sub hF.integrable hG.integrable

private lemma kroneckerCondExp_indicator_eq_real [StandardBorelSpace Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] (κ : Y → AbelianKroneckerGroup α) {S : Set Y} (hS : MeasurableSet S)
    (z : AbelianKroneckerGroup α) :
    kroneckerCondExp μ κ (S.indicator fun _ ↦ (1 : ℂ)) z =
      (((kroneckerDisintegration μ κ z).real S : ℝ) : ℂ) := by
  have heq : (S.indicator fun _ ↦ (1 : ℂ)) = fun y ↦ ((S.indicator (1 : Y → ℝ) y : ℝ) : ℂ) := by
    funext y; by_cases hy : y ∈ S <;> simp [hy]
  rw [kroneckerCondExp_def, heq, integral_complex_ofReal, integral_indicator_one hS]

end KernelDefs

section KroneckerFactorProps

variable {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y] [StandardBorelSpace Y]
  [AddAction Γ Y] {α : Γ →+ CountableTorus}

/-- Joint-law disintegration identity `(κ, id)_* μ = m_α ⊗ₘ kroneckerDisintegration μ κ`. -/
theorem IsAbelianKroneckerMap.map_prodMk_eq_compProd {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} (h : IsAbelianKroneckerMap μ α κ) :
    μ.map (fun y ↦ (κ y, y)) = abelianKroneckerHaar α ⊗ₘ kroneckerDisintegration μ κ := by
  have : Nonempty Y := nonempty_of_prob μ
  have hfst : (μ.map fun y ↦ (κ y, y)).fst = abelianKroneckerHaar α := by
    rw [Measure.fst, Measure.map_map measurable_fst (h.measurable.prodMk measurable_id')]
    exact h.map_eq
  have hd := Measure.disintegrate (μ.map fun y ↦ (κ y, y))
    ((μ.map fun y ↦ (κ y, y)).condKernel)
  rw [hfst] at hd
  exact hd.symm

private lemma IsAbelianKroneckerMap.ae_ae_fiber {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} (h : IsAbelianKroneckerMap μ α κ) :
    ∀ᵐ z ∂abelianKroneckerHaar α, ∀ᵐ y ∂(kroneckerDisintegration μ κ z), κ y = z := by
  have hmeas : MeasurableSet {p : AbelianKroneckerGroup α × Y | κ p.2 = p.1} :=
    (isClosed_diagonal (X := AbelianKroneckerGroup α)).measurableSet.preimage
      ((h.measurable.comp measurable_snd).prodMk measurable_fst)
  have h1 : ∀ᵐ p ∂(μ.map fun y ↦ (κ y, y)), κ p.2 = p.1 := by
    rw [ae_map_iff (h.measurable.prodMk measurable_id').aemeasurable hmeas]
    exact .of_forall fun _ ↦ rfl
  rw [h.map_prodMk_eq_compProd] at h1
  exact Measure.ae_ae_of_ae_compProd h1

/-- Defining projection identity for `kroneckerCondExp`:
`∫ y, G (κ y) * F y ∂μ = ∫ z, G z * kroneckerCondExp μ κ F z ∂abelianKroneckerHaar α`. -/
theorem IsAbelianKroneckerMap.integral_mul_kroneckerCondExp {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsAbelianKroneckerMap μ α κ)
    {G : AbelianKroneckerGroup α → ℂ} (hGm : Measurable G)
    (hG : Integrable G (abelianKroneckerHaar α)) {F : Y → ℂ} (hFm : Measurable F)
    {C : ℝ} (hFC : ∀ y, ‖F y‖ ≤ C) :
    ∫ y, G (κ y) * F y ∂μ =
      ∫ z, G z * kroneckerCondExp μ κ F z ∂abelianKroneckerHaar α := by
  have hFb : IsBddMeas F := ⟨hFm, C, hFC⟩
  obtain ⟨C₀, _, hC₀⟩ := hFb.exists_nonneg_bound
  have hm : Measurable fun p : AbelianKroneckerGroup α × Y ↦ G p.1 * F p.2 :=
    (hGm.comp measurable_fst).mul (hFm.comp measurable_snd)
  have e1 : ∫ y, G (κ y) * F y ∂μ = ∫ p, G p.1 * F p.2 ∂(μ.map fun y ↦ (κ y, y)) :=
    (integral_map (h.measurable.prodMk measurable_id').aemeasurable
      hm.aestronglyMeasurable).symm
  have hint : Integrable (fun p : AbelianKroneckerGroup α × Y ↦ G p.1 * F p.2)
      (abelianKroneckerHaar α ⊗ₘ kroneckerDisintegration μ κ) := by
    have h1 : Integrable (fun p : AbelianKroneckerGroup α × Y ↦ G p.1)
        (abelianKroneckerHaar α ⊗ₘ kroneckerDisintegration μ κ) := by
      have hfst : (abelianKroneckerHaar α ⊗ₘ kroneckerDisintegration μ κ).map Prod.fst =
          abelianKroneckerHaar α := Measure.fst_compProd _ _
      rw [← hfst] at hG
      exact (integrable_map_measure hGm.aestronglyMeasurable measurable_fst.aemeasurable).mp hG
    refine (h1.norm.const_mul C₀).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC₀ _) (norm_nonneg _)
  rw [e1, h.map_prodMk_eq_compProd, Measure.integral_compProd hint]
  simp only [integral_const_mul, kroneckerCondExp_def]

/-- Almost-everywhere equivariance of `kroneckerCondExp` under the `Γ`-action. -/
theorem IsAbelianKroneckerMap.ae_kroneckerCondExp_vadd [MeasurableConstVAdd Γ Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Y μ]
    {κ : Y → AbelianKroneckerGroup α} (h : IsAbelianKroneckerMap μ α κ)
    {F : Y → ℂ} (hFm : Measurable F) {C : ℝ} (hFC : ∀ y, ‖F y‖ ≤ C) (γ : Γ) :
    kroneckerCondExp μ κ (fun y ↦ F (γ +ᵥ y)) =ᵐ[abelianKroneckerHaar α]
      fun z ↦ kroneckerCondExp μ κ F (z + abelianKroneckerHom α γ) := by
  have hFb : IsBddMeas F := ⟨hFm, C, hFC⟩
  have hFγ : IsBddMeas fun y ↦ F (γ +ᵥ y) := hFb.comp (measurable_const_vadd γ)
  obtain ⟨Cγ, _, hCγ⟩ := hFγ.exists_nonneg_bound
  refine ae_eq_of_forall_integral_mul_eq_local hFγ.kroneckerCondExp
    (hFb.kroneckerCondExp.comp (measurable_add_const _)) fun G hG ↦ ?_
  rw [← h.integral_mul_kroneckerCondExp hG.meas hG.integrable hFγ.meas hCγ]
  have e1 : ∫ z, G z * kroneckerCondExp μ κ F (z + abelianKroneckerHom α γ)
        ∂abelianKroneckerHaar α =
      ∫ z, G (z - abelianKroneckerHom α γ) * kroneckerCondExp μ κ F z
        ∂abelianKroneckerHaar α := by
    rw [← integral_add_right_abelianKroneckerHaar α
      (fun z ↦ G (z - abelianKroneckerHom α γ) * kroneckerCondExp μ κ F z)
      (abelianKroneckerHom α γ)]
    simp
  rw [e1, ← h.integral_mul_kroneckerCondExp (G := fun z ↦ G (z - abelianKroneckerHom α γ))
    (hG.meas.comp (measurable_sub_const _)) (hG.comp (measurable_sub_const _)).integrable
    hFm hFC]
  rw [← integral_vadd_eq_self (μ := μ)
    (fun y ↦ G (κ y - abelianKroneckerHom α γ) * F y) (g := γ)]
  exact integral_congr_ae ((h.ae_equivariant γ).mono fun y hy ↦ by simp [hy])

/-- Real set-measure specialization of almost-everywhere equivariance for
`kroneckerDisintegration`: for any measurable `S ⊆ Y` and `γ : Γ`,
`(dis z).real ((γ +ᵥ ·) ⁻¹' S) = (dis (z + α(γ))).real S` for Haar-almost every `z`. -/
theorem IsAbelianKroneckerMap.ae_disintegration_real_vadd [MeasurableConstVAdd Γ Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Y μ]
    {κ : Y → AbelianKroneckerGroup α} (h : IsAbelianKroneckerMap μ α κ)
    {S : Set Y} (hS : MeasurableSet S) (γ : Γ) :
    (fun z ↦ (kroneckerDisintegration μ κ z).real ((γ +ᵥ ·) ⁻¹' S)) =ᵐ[abelianKroneckerHaar α]
      fun z ↦ (kroneckerDisintegration μ κ (z + abelianKroneckerHom α γ)).real S := by
  have hFb := IsBddMeas.indicator_one hS
  obtain ⟨C, _, hC⟩ := hFb.exists_nonneg_bound
  have hae := h.ae_kroneckerCondExp_vadd hFb.meas hC γ
  have hS' : MeasurableSet ((γ +ᵥ ·) ⁻¹' S) := hS.preimage (measurable_const_vadd γ)
  filter_upwards [hae] with z hz
  have hpre : (fun y ↦ (S.indicator fun _ ↦ (1 : ℂ)) (γ +ᵥ y)) =
      ((γ +ᵥ ·) ⁻¹' S).indicator fun _ ↦ (1 : ℂ) := by
    funext y; by_cases hy : γ +ᵥ y ∈ S <;> simp [hy]
  rw [hpre, kroneckerCondExp_indicator_eq_real μ κ hS',
    kroneckerCondExp_indicator_eq_real μ κ hS] at hz
  exact Complex.ofReal_injective hz

/-- Subtracting `kroneckerCondExp μ κ F ∘ κ` makes any bounded measurable observable `F : Y → ℂ`
orthogonal in `L^2(μ)` to every `L^2(μ)` group Koopman eigenfunction. -/
theorem IsAbelianKroneckerMap.ortho_eigenfunction_sub_kroneckerCondExp
    {μ : Measure Y} [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α}
    (h : IsAbelianKroneckerMap μ α κ) {F : Y → ℂ} (hFm : Measurable F) {C : ℝ}
    (hFC : ∀ y, ‖F y‖ ≤ C) {g : Y → ℂ} (hg : MemLp g 2 μ)
    (heig : IsGroupEigenfunction (Γ := Γ) μ g) :
    ∫ y, (F y - kroneckerCondExp μ κ F (κ y)) * conj (g y) ∂μ = 0 := by
  have hFb : IsBddMeas F := ⟨hFm, C, hFC⟩
  have hv : IsBddMeas fun y ↦ F y - kroneckerCondExp μ κ F (κ y) :=
    hFb.sub (hFb.kroneckerCondExp.comp h.measurable)
  obtain ⟨Cv, _, hCv⟩ := hv.exists_nonneg_bound
  obtain ⟨G, hGm, hgG⟩ := h.eigen g hg heig
  have hGl2 : MemLp G 2 (abelianKroneckerHaar α) := by
    rw [← h.map_eq]
    exact (memLp_map_measure_iff hGm.aestronglyMeasurable h.measurable.aemeasurable).mpr
      (hg.ae_eq hgG)
  have hGint : Integrable (fun z ↦ conj (G z)) (abelianKroneckerHaar α) :=
    (hGl2.integrable one_le_two).norm.mono'
      (Complex.continuous_conj.comp_aestronglyMeasurable hGm.aestronglyMeasurable)
      (.of_forall fun _ ↦ by simp)
  rw [integral_congr_ae (hgG.mono fun _ hy ↦ by dsimp only [Function.comp_apply] at hy; rw [hy])]
  have hproj := h.integral_mul_kroneckerCondExp (G := fun z ↦ conj (G z))
    (Complex.continuous_conj.measurable.comp hGm) hGint hv.meas hCv
  rw [show (fun y ↦ (F y - kroneckerCondExp μ κ F (κ y)) * conj (G (κ y))) =
      fun y ↦ conj (G (κ y)) * (F y - kroneckerCondExp μ κ F (κ y)) from
      funext fun _ ↦ mul_comm _ _, hproj]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h.ae_ae_fiber] with z hz
  dsimp only [Pi.zero_apply]
  have hconst_z : kroneckerCondExp μ κ (fun y ↦ kroneckerCondExp μ κ F (κ y)) z =
      kroneckerCondExp μ κ F z := by
    rw [kroneckerCondExp_def, integral_congr_ae (hz.mono fun _ hy ↦ by rw [hy])]
    simp
  rw [kroneckerCondExp_sub hFb (hFb.kroneckerCondExp.comp h.measurable), hconst_z, sub_self,
    mul_zero]

end KroneckerFactorProps

end Disintegrations

/-! ### 4. Relative product measures over the Kronecker factor -/

section RelativeProducts

variable {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y] [StandardBorelSpace Y]
  {α : Γ →+ CountableTorus}

private noncomputable def kroneckerRelProdKernel (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (s : AbelianKroneckerGroup α) :
    Kernel (AbelianKroneckerGroup α) (Y × Y) :=
  ProbabilityTheory.Kernel.prod (kroneckerDisintegration μ κ)
    ((kroneckerDisintegration μ κ).comap (· + s) (measurable_add_const s))

private instance instIsMarkovKernelKroneckerRelProdKernel (μ : Measure Y)
    [IsProbabilityMeasure μ] (κ : Y → AbelianKroneckerGroup α) (s : AbelianKroneckerGroup α) :
    IsMarkovKernel (kroneckerRelProdKernel μ κ s) := by
  unfold kroneckerRelProdKernel
  infer_instance

/-- Relative product probability measure
`kroneckerRelProd μ κ s = ∫_K (μ_z ⊗ μ_{z + s}) dm_K(z)` on `Y × Y`. -/
noncomputable def kroneckerRelProd (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (s : AbelianKroneckerGroup α) : Measure (Y × Y) :=
  (abelianKroneckerHaar α ⊗ₘ kroneckerRelProdKernel μ κ s).snd

private lemma kroneckerRelProd_def (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (s : AbelianKroneckerGroup α) :
    kroneckerRelProd μ κ s =
      (abelianKroneckerHaar α ⊗ₘ kroneckerRelProdKernel μ κ s).snd := by rfl

/-- `kroneckerRelProd μ κ s` is a probability measure on `Y × Y` for every shift `s`. -/
instance instIsProbabilityMeasureKroneckerRelProd (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (s : AbelianKroneckerGroup α) :
    IsProbabilityMeasure (kroneckerRelProd μ κ s) := by
  rw [kroneckerRelProd_def]; infer_instance

/-- Tensor-product integral identity for `kroneckerRelProd`:
`∫ p, f p.1 * g p.2 ∂kroneckerRelProd μ κ s =
  ∫ z, kroneckerCondExp μ κ f z * kroneckerCondExp μ κ g (z + s) ∂abelianKroneckerHaar α`. -/
theorem integral_kroneckerRelProd_mul {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {f g : Y → ℂ} (hfm : Measurable f) {Cf : ℝ}
    (hfC : ∀ y, ‖f y‖ ≤ Cf) (hgm : Measurable g) {Cg : ℝ} (hgC : ∀ y, ‖g y‖ ≤ Cg)
    (s : AbelianKroneckerGroup α) :
    ∫ p, f p.1 * g p.2 ∂kroneckerRelProd μ κ s =
      ∫ z, kroneckerCondExp μ κ f z * kroneckerCondExp μ κ g (z + s)
        ∂abelianKroneckerHaar α := by
  have hfb : IsBddMeas f := ⟨hfm, Cf, hfC⟩
  have hgb : IsBddMeas g := ⟨hgm, Cg, hgC⟩
  have hF : IsBddMeas fun p : Y × Y ↦ f p.1 * g p.2 :=
    (hfb.comp measurable_fst).mul (hgb.comp measurable_snd)
  have hb : IsBddMeas fun x : AbelianKroneckerGroup α × (Y × Y) ↦ f x.2.1 * g x.2.2 :=
    hF.comp measurable_snd
  rw [kroneckerRelProd_def, Measure.snd,
    integral_map measurable_snd.aemeasurable hF.meas.aestronglyMeasurable,
    Measure.integral_compProd hb.integrable]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [kroneckerRelProdKernel, ProbabilityTheory.Kernel.prod_apply,
    ProbabilityTheory.Kernel.comap_apply, kroneckerCondExp_apply, kroneckerCondExp_apply]
  exact integral_prod_mul (μ := kroneckerDisintegration μ κ z)
    (ν := kroneckerDisintegration μ κ (z + s)) f g

/-- Measurable-rectangle identity for `kroneckerRelProd`:
`(kroneckerRelProd μ κ s).real (A ×ˢ B) =
  ∫ z, (dis z).real A * (dis (z + s)).real B ∂abelianKroneckerHaar α`. -/
theorem kroneckerRelProd_real_prod {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (s : AbelianKroneckerGroup α) :
    (kroneckerRelProd μ κ s).real (A ×ˢ B) =
      ∫ z, (kroneckerDisintegration μ κ z).real A *
        (kroneckerDisintegration μ κ (z + s)).real B ∂abelianKroneckerHaar α := by
  apply Complex.ofReal_injective
  have hfA := IsBddMeas.indicator_one hA
  have hfB := IsBddMeas.indicator_one hB
  obtain ⟨CA, _, hCA⟩ := hfA.exists_nonneg_bound
  obtain ⟨CB, _, hCB⟩ := hfB.exists_nonneg_bound
  have hmul := integral_kroneckerRelProd_mul (μ := μ) (κ := κ) hfA.meas hCA hfB.meas hCB s
  have lhs_eq : (((kroneckerRelProd μ κ s).real (A ×ˢ B) : ℝ) : ℂ) =
      ∫ p, (A.indicator fun _ ↦ (1 : ℂ)) p.1 * (B.indicator fun _ ↦ (1 : ℂ)) p.2
        ∂kroneckerRelProd μ κ s := by
    rw [← integral_indicator_one (hA.prod hB), ← integral_complex_ofReal]
    congr 1; funext p
    by_cases hp1 : p.1 ∈ A <;> by_cases hp2 : p.2 ∈ B <;>
      simp [Set.indicator, Set.mem_prod, hp1, hp2]
  rw [lhs_eq, hmul, ← integral_complex_ofReal]
  congr 1; funext z
  rw [kroneckerCondExp_indicator_eq_real μ κ hA, kroneckerCondExp_indicator_eq_real μ κ hB]
  push_cast; rfl

end RelativeProducts

section HaarContinuity

/-- Continuity of translation at `0` in `L^1(abelianKroneckerHaar α)` for bounded measurable
real-valued functions. -/
theorem tendsto_integral_abs_translate_sub_zero {Γ : Type*} [AddCommGroup Γ]
    {α : Γ →+ CountableTorus} {g : AbelianKroneckerGroup α → ℝ}
    (hg : Measurable g) {C : ℝ} (hgC : ∀ z, |g z| ≤ C) :
    Tendsto (fun k : AbelianKroneckerGroup α ↦
      ∫ z, |g (z + k) - g z| ∂abelianKroneckerHaar α) (𝓝 0) (𝓝 0) := by
  let m := abelianKroneckerHaar α
  set C₀ : ℝ := max C 0
  have hg_norm : ∀ z, ‖g z‖ ≤ C₀ := fun z ↦ by
    rw [Real.norm_eq_abs]; exact (hgC z).trans (le_max_left _ _)
  have hg_int : Integrable g m :=
    Integrable.of_bound hg.aestronglyMeasurable C₀ (.of_forall hg_norm)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g₀, hg₀, -⟩ :=
    hg_int.exists_boundedContinuous_integral_sub_le (ε := ε / 4) (by positivity)
  have htube : ∀ᶠ k in 𝓝 (0 : AbelianKroneckerGroup α),
      ∀ z ∈ (Set.univ : Set (AbelianKroneckerGroup α)), |g₀ (z + k) - g₀ z| < ε / 4 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ ↦ ?_
    have hc : Continuous fun p : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
        |g₀ (p.2 + p.1) - g₀ p.2| :=
      continuous_abs.comp ((g₀.continuous.comp (continuous_snd.add continuous_fst)).sub
        (g₀.continuous.comp continuous_snd))
    have hca := hc.continuousAt (x := ((0 : AbelianKroneckerGroup α), z))
    have h0 : |g₀ (z + 0) - g₀ z| = 0 := by simp
    rw [ContinuousAt, h0] at hca
    exact hca.eventually (gt_mem_nhds (by positivity))
  filter_upwards [htube] with k hk
  have hgk_int : Integrable (fun z ↦ g (z + k)) m :=
    Integrable.of_bound (hg.comp (measurable_add_const k)).aestronglyMeasurable C₀
      (.of_forall fun z ↦ hg_norm (z + k))
  have hg₀_int : Integrable (fun z ↦ g₀ z) m :=
    Integrable.of_bound g₀.continuous.aestronglyMeasurable ‖g₀‖
      (.of_forall fun z ↦ g₀.norm_coe_le_norm z)
  have hg₀k_int : Integrable (fun z ↦ g₀ (z + k)) m :=
    Integrable.of_bound
      (g₀.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      ‖g₀‖ (.of_forall fun z ↦ g₀.norm_coe_le_norm (z + k))
  have i1 : Integrable (fun z ↦ |g (z + k) - g₀ (z + k)|) m := (hgk_int.sub hg₀k_int).norm
  have i2 : Integrable (fun z ↦ |g₀ (z + k) - g₀ z|) m := (hg₀k_int.sub hg₀_int).norm
  have i3 : Integrable (fun z ↦ |g₀ z - g z|) m := (hg₀_int.sub hg_int).norm
  have e1 : ∫ z, |g (z + k) - g₀ (z + k)| ∂m = ∫ z, ‖g z - g₀ z‖ ∂m := by
    simpa only [Real.norm_eq_abs] using
      integral_add_right_abelianKroneckerHaar α (fun z ↦ |g z - g₀ z|) k
  have e2 : ∫ z, |g₀ (z + k) - g₀ z| ∂m ≤ ε / 4 := by
    calc ∫ z, |g₀ (z + k) - g₀ z| ∂m
        ≤ ∫ _, ε / 4 ∂m :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const _)
            (.of_forall fun z ↦ (hk z trivial).le)
      _ = ε / 4 := by simp
  have e3 : ∫ z, |g₀ z - g z| ∂m = ∫ z, ‖g z - g₀ z‖ ∂m := by
    congr 1; funext z; rw [abs_sub_comm, Real.norm_eq_abs]
  have i12 : Integrable (fun z ↦ |g (z + k) - g₀ (z + k)| + |g₀ (z + k) - g₀ z|) m := i1.add i2
  have hle : ∫ z, |g (z + k) - g z| ∂m ≤
      ∫ z, ((|g (z + k) - g₀ (z + k)| + |g₀ (z + k) - g₀ z|) + |g₀ z - g z|) ∂m := by
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (i12.add i3)
      (.of_forall fun z ↦ ?_)
    dsimp only
    have ht1 := abs_sub_le (g (z + k)) (g₀ (z + k)) (g z)
    have ht2 := abs_sub_le (g₀ (z + k)) (g₀ z) (g z)
    linarith
  rw [integral_add i12 i3, integral_add i1 i2, e1, e3] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith

private lemma continuous_integral_mul_translate_haar {Γ : Type*} [AddCommGroup Γ]
    {α : Γ →+ CountableTorus} {f g : AbelianKroneckerGroup α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf1 : ∀ z, |f z| ≤ 1) (hg1 : ∀ z, |g z| ≤ 1) :
    Continuous (fun s : AbelianKroneckerGroup α ↦
      ∫ z, f z * g (z + s) ∂abelianKroneckerHaar α) := by
  let m := abelianKroneckerHaar α
  have hint : ∀ t : AbelianKroneckerGroup α, Integrable (fun z ↦ f z * g (z + t)) m := fun t ↦
    Integrable.of_bound (hf.mul (hg.comp (measurable_add_const t))).aestronglyMeasurable 1
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hf1 z) (hg1 (z + t)) (abs_nonneg _) zero_le_one).trans (by norm_num))
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hev0 := (tendsto_integral_abs_translate_sub_zero hg hg1).eventually
    (Metric.ball_mem_nhds 0 (half_pos hε))
  have hev := (tendsto_sub_nhds_zero_iff.mpr (tendsto_id (x := 𝓝 s₀))).eventually hev0
  filter_upwards [hev] with s hs
  dsimp only [id] at hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hs
  have hshift : ∫ z, |g (z + s) - g (z + s₀)| ∂m < ε / 2 := by
    have e := integral_add_right_abelianKroneckerHaar α (fun z ↦ |g (z + (s - s₀)) - g z|) s₀
    simp only [show ∀ z : AbelianKroneckerGroup α, z + s₀ + (s - s₀) = z + s from
      fun z ↦ by abel] at e
    rwa [e]
  have hi_abs : Integrable (fun z ↦ |g (z + s) - g (z + s₀)|) m :=
    Integrable.of_bound (continuous_abs.measurable.comp
      ((hg.comp (measurable_add_const s)).sub
        (hg.comp (measurable_add_const s₀)))).aestronglyMeasurable 2
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [hg1 (z + s), hg1 (z + s₀)]))
  rw [Real.dist_eq, ← integral_sub (hint s) (hint s₀)]
  calc |∫ z, (f z * g (z + s) - f z * g (z + s₀)) ∂m|
      = ‖∫ z, (f z * g (z + s) - f z * g (z + s₀)) ∂m‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖f z * g (z + s) - f z * g (z + s₀)‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ ∫ z, |g (z + s) - g (z + s₀)| ∂m := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hi_abs
          (.of_forall fun z ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        exact (mul_le_mul_of_nonneg_right (hf1 z) (abs_nonneg _)).trans (one_mul _).le
    _ < ε / 2 := hshift
    _ < ε := half_lt_self hε

/-- Continuity of the relative-product rectangle mass
`s ↦ (kroneckerRelProd μ κ s).real (A ×ˢ B)` on `AbelianKroneckerGroup α`. -/
theorem continuous_kroneckerRelProd_real_prod {Γ Y : Type*} [AddCommGroup Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] {α : Γ →+ CountableTorus}
    {μ : Measure Y} [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α}
    {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Continuous (fun s : AbelianKroneckerGroup α ↦ (kroneckerRelProd μ κ s).real (A ×ˢ B)) := by
  simp_rw [kroneckerRelProd_real_prod hA hB]
  exact continuous_integral_mul_translate_haar
    (((kroneckerDisintegration μ κ).measurable_coe hA).ennreal_toReal)
    (((kroneckerDisintegration μ κ).measurable_coe hB).ennreal_toReal)
    (fun z ↦ by
      change |(kroneckerDisintegration μ κ z).real A| ≤ 1
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    (fun z ↦ by
      change |(kroneckerDisintegration μ κ z).real B| ≤ 1
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

end HaarContinuity

end MeasureTheory
