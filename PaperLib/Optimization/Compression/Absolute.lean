/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Compression.Contractive

import PaperLib.Optimization.Compression.Cocoercive
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Absolute Compression Operators

Reusable theory of deterministic and stochastic $\Delta$-absolute (bounded-error) compression
operators on real normed and Hilbert spaces $H$, including finite-sum averaging, product-measure
lifting, independent multi-client averaging, and sharpness and class-separation witnesses:

- **Deterministic (`Optimization.IsDetAbsoluteCompressor`)**: $\Delta \ge 0$ and
  $\|C(u) - u\|^2 \le \Delta^2$, monotonicity, identity ($\Delta = 0$), shift ($\Delta = \|e\|$),
  and finite uniform averaging via Jensen's inequality.
- **Stochastic (`Optimization.IsAbsoluteCompressor`)**: $\Delta \ge 0$, $L^2(\mu)$ membership,
  uniform error bound $\int \|C(\xi, u) - u\|^2\,d\mu(\xi) \le \Delta^2$, second-moment bound
  $\le 2\Delta^2 + 2\|u\|^2$, and deterministic liftings.
- **Product lifting & multi-client averaging**: $L^2(P_0 \otimes \mu)$ lifting and uniform bound
  $\le \Delta^2$ over $L^2(P_0)$ inputs, product averaging on $\bigotimes_i \mu_i$, and $n$-client
  random-input averaging on $P_0 \otimes \bigotimes_{i=0}^{n-1} \mu_i$.
- **Witnesses & separation**: Rademacher additive dithering (`Optimization.rademacherDither`) under
  `Optimization.fairCoinMeasure`, sharpness, separation at $0$ from contractive compressors, and a
  witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Deterministic**: `IsDetAbsoluteCompressor`, `isDetAbsoluteCompressor_def`,
  `isDetAbsoluteCompressor_iff`, `IsDetAbsoluteCompressor.nonneg`, `IsDetAbsoluteCompressor.apply`,
  `IsDetAbsoluteCompressor.mono`, `isDetAbsoluteCompressor_id`, `isDetAbsoluteCompressor_shift`,
  `isDetAbsoluteCompressor_finset_avg`.
- **Stochastic**: `IsAbsoluteCompressor`, `isAbsoluteCompressor_def`, `isAbsoluteCompressor_iff`,
  `IsAbsoluteCompressor.nonneg`, `IsAbsoluteCompressor.memLp_apply`,
  `IsAbsoluteCompressor.aestronglyMeasurable`, `IsAbsoluteCompressor.integrable`,
  `IsAbsoluteCompressor.memLp_sub`, `IsAbsoluteCompressor.integrable_sub`,
  `IsAbsoluteCompressor.integral_norm_sub_sq_le`, `IsAbsoluteCompressor.integral_norm_sq_le`,
  `IsAbsoluteCompressor.mono`, `isAbsoluteCompressor_id`,
  `IsDetAbsoluteCompressor.isAbsoluteCompressor`, `isAbsoluteCompressor_of_det`.
- **Product lifting & multi-client averaging**: `IsAbsoluteCompressor.memLp_prod_comp`,
  `IsAbsoluteCompressor.memLp_prod_comp_sub`,
  `IsAbsoluteCompressor.integral_prod_norm_comp_sub_sq_le`, `isAbsoluteCompressor_pi_avg`,
  `memLp_prod_pi_avg_of_isAbsoluteCompressor`, `memLp_prod_pi_avg_sub_of_isAbsoluteCompressor`,
  `integral_prod_pi_norm_avg_sub_sq_le_of_isAbsoluteCompressor`.
- **Witnesses & separation**: `not_isDetContractiveCompressor_of_apply_zero_ne_zero`,
  `IsContractiveCompressor.ae_apply_zero_eq_zero`,
  `not_isContractiveCompressor_of_apply_zero_ne_zero`, `rademacherDither`, `rademacherDither_def`,
  `rademacherDither_true`, `rademacherDither_false`, `stronglyMeasurable_rademacherDither`,
  `stronglyMeasurable_uncurry_rademacherDither`, `integral_norm_rademacherDither_sub_sq`,
  `isAbsoluteCompressor_rademacherDither`, `not_isAbsoluteCompressor_of_lt`,
  `exists_nontrivial_absoluteCompressor_witness`.

## References

* Yuan Gao, Anton Rodomanov, Jeremy Rack, Sebastian U. Stich, *Accelerated Distributed
  Optimization with Compression and Error Feedback*, arXiv:2503.08427 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal MeasureTheory

namespace Optimization

/-! ### Deterministic absolute compression operators -/

section DeterministicAbsolute

variable {H : Type*} [NormedAddCommGroup H]

/-- A deterministic operator $C : H \to H$ is a $\Delta$-absolute compressor if $\Delta \ge 0$ and
$\|C(u) - u\|^2 \le \Delta^2$ for every $u \in H$. -/
def IsDetAbsoluteCompressor (C : H → H) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ ∀ u : H, ‖C u - u‖ ^ 2 ≤ Δ ^ 2

theorem isDetAbsoluteCompressor_def (C : H → H) (Δ : ℝ) :
    IsDetAbsoluteCompressor C Δ = (0 ≤ Δ ∧ ∀ u : H, ‖C u - u‖ ^ 2 ≤ Δ ^ 2) := rfl

@[simp, grind =]
theorem isDetAbsoluteCompressor_iff {C : H → H} {Δ : ℝ} :
    IsDetAbsoluteCompressor C Δ ↔ 0 ≤ Δ ∧ ∀ u : H, ‖C u - u‖ ^ 2 ≤ Δ ^ 2 := Iff.rfl

variable {C : H → H} {Δ : ℝ}

theorem IsDetAbsoluteCompressor.nonneg (hC : IsDetAbsoluteCompressor C Δ) : 0 ≤ Δ := hC.1

theorem IsDetAbsoluteCompressor.apply (hC : IsDetAbsoluteCompressor C Δ) (u : H) :
    ‖C u - u‖ ^ 2 ≤ Δ ^ 2 := hC.2 u

/-- Monotonicity of `IsDetAbsoluteCompressor` in the error threshold $\Delta$. -/
theorem IsDetAbsoluteCompressor.mono {Δ' : ℝ}
    (hC : IsDetAbsoluteCompressor C Δ) (hΔ : Δ ≤ Δ') : IsDetAbsoluteCompressor C Δ' :=
  ⟨hC.nonneg.trans hΔ, fun u ↦ (hC.apply u).trans (pow_le_pow_left₀ hC.nonneg hΔ 2)⟩

/-- The identity map is a deterministic absolute compressor with threshold $\Delta = 0$. -/
theorem isDetAbsoluteCompressor_id : IsDetAbsoluteCompressor (fun u : H ↦ u) 0 := by
  refine ⟨le_rfl, fun u ↦ ?_⟩; simp

/-- Constant shift $u \mapsto u + e$ is a deterministic $\|e\|$-absolute compressor. -/
theorem isDetAbsoluteCompressor_shift (e : H) :
    IsDetAbsoluteCompressor (fun u : H ↦ u + e) ‖e‖ := by
  refine ⟨norm_nonneg e, fun u ↦ ?_⟩; simp

/-- A uniform average over a nonempty finite set `s` of deterministic $\Delta$-absolute compressors
on a real normed space is again a deterministic $\Delta$-absolute compressor. -/
theorem isDetAbsoluteCompressor_finset_avg [NormedSpace ℝ H] {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {C : ι → H → H} {Δ : ℝ} (hC : ∀ i ∈ s, IsDetAbsoluteCompressor (C i) Δ) :
    IsDetAbsoluteCompressor (fun u ↦ (s.card : ℝ)⁻¹ • ∑ i ∈ s, C i u) Δ := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hcard_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩).ne'
  refine ⟨(hC i₀ hi₀).nonneg, fun u ↦ ?_⟩
  have hsub : ((s.card : ℝ)⁻¹ • ∑ i ∈ s, C i u) - u = (s.card : ℝ)⁻¹ • ∑ i ∈ s, (C i u - u) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
      inv_smul_smul₀ hcard_ne]
  rw [hsub]
  calc
    ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, (C i u - u)‖ ^ 2
      ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖C i u - u‖ ^ 2 := norm_finset_avg_sq_le s fun i ↦ C i u - u
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _ ∈ s, Δ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ (hC i hi).apply u) (by positivity)
    _ = Δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]

end DeterministicAbsolute

/-! ### Stochastic absolute compression operators -/

section StochasticAbsolute

variable {Ξ H : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup H]

/-- An operator $C : \Xi \to H \to H$ is a stochastic $\Delta$-absolute compressor with respect to
$\mu$ if $\Delta \ge 0$, $C(\cdot, u) \in L^2(\mu)$, and
$\int \|C(\xi, u) - u\|^2\,d\mu(\xi) \le \Delta^2$ for every $u \in H$. -/
def IsAbsoluteCompressor (C : Ξ → H → H) (μ : Measure Ξ) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ (∀ u : H, MemLp (fun ξ ↦ C ξ u) 2 μ) ∧ ∀ u : H, ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ ≤ Δ ^ 2

theorem isAbsoluteCompressor_def (C : Ξ → H → H) (μ : Measure Ξ) (Δ : ℝ) :
    IsAbsoluteCompressor C μ Δ =
      (0 ≤ Δ ∧ (∀ u : H, MemLp (fun ξ ↦ C ξ u) 2 μ) ∧
        ∀ u : H, ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ ≤ Δ ^ 2) := rfl

@[simp, grind =]
theorem isAbsoluteCompressor_iff {C : Ξ → H → H} {μ : Measure Ξ} {Δ : ℝ} :
    IsAbsoluteCompressor C μ Δ ↔
      0 ≤ Δ ∧ (∀ u : H, MemLp (fun ξ ↦ C ξ u) 2 μ) ∧
        ∀ u : H, ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ ≤ Δ ^ 2 := Iff.rfl

variable {C : Ξ → H → H} {μ : Measure Ξ} {Δ : ℝ}

theorem IsAbsoluteCompressor.nonneg (hC : IsAbsoluteCompressor C μ Δ) : 0 ≤ Δ := hC.1

theorem IsAbsoluteCompressor.memLp_apply (hC : IsAbsoluteCompressor C μ Δ) (u : H) :
    MemLp (fun ξ ↦ C ξ u) 2 μ := hC.2.1 u

theorem IsAbsoluteCompressor.aestronglyMeasurable (hC : IsAbsoluteCompressor C μ Δ) (u : H) :
    AEStronglyMeasurable (fun ξ ↦ C ξ u) μ := (hC.memLp_apply u).aestronglyMeasurable

theorem IsAbsoluteCompressor.integrable [IsFiniteMeasure μ]
    (hC : IsAbsoluteCompressor C μ Δ) (u : H) : Integrable (fun ξ ↦ C ξ u) μ :=
  (hC.memLp_apply u).integrable one_le_two

theorem IsAbsoluteCompressor.memLp_sub [IsFiniteMeasure μ]
    (hC : IsAbsoluteCompressor C μ Δ) (u : H) : MemLp (fun ξ ↦ C ξ u - u) 2 μ :=
  (hC.memLp_apply u).sub (memLp_const u)

theorem IsAbsoluteCompressor.integrable_sub [IsFiniteMeasure μ]
    (hC : IsAbsoluteCompressor C μ Δ) (u : H) : Integrable (fun ξ ↦ C ξ u - u) μ :=
  (hC.memLp_sub u).integrable one_le_two

theorem IsAbsoluteCompressor.integral_norm_sub_sq_le (hC : IsAbsoluteCompressor C μ Δ) (u : H) :
    ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ ≤ Δ ^ 2 := hC.2.2 u

private lemma norm_sq_le_two_mul_sub_sq_add_two_mul_sq {E : Type*} [NormedAddCommGroup E]
    (x y : E) : ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
  have hsq : ‖x‖ ^ 2 ≤ (‖x - y‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖x - y‖ - ‖y‖)]

/-- Second-moment bound on a probability space:
$\int \|C(\xi, u)\|^2\,d\mu(\xi) \le 2\Delta^2 + 2\|u\|^2$. -/
theorem IsAbsoluteCompressor.integral_norm_sq_le [IsProbabilityMeasure μ]
    (hC : IsAbsoluteCompressor C μ Δ) (u : H) :
    ∫ ξ, ‖C ξ u‖ ^ 2 ∂μ ≤ 2 * Δ ^ 2 + 2 * ‖u‖ ^ 2 := by
  have hint_c : Integrable (fun ξ ↦ ‖C ξ u‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hC.aestronglyMeasurable u)).mp (hC.memLp_apply u)
  have hint_sub : Integrable (fun ξ ↦ ‖C ξ u - u‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hC.memLp_sub u).aestronglyMeasurable).mp (hC.memLp_sub u)
  have hint_rhs : Integrable (fun _ : Ξ ↦ 2 * ‖u‖ ^ 2) μ := integrable_const _
  calc
    ∫ ξ, ‖C ξ u‖ ^ 2 ∂μ
      ≤ ∫ ξ, (2 * ‖C ξ u - u‖ ^ 2 + 2 * ‖u‖ ^ 2) ∂μ :=
        integral_mono hint_c ((hint_sub.const_mul 2).add hint_rhs)
          fun ξ ↦ norm_sq_le_two_mul_sub_sq_add_two_mul_sq (C ξ u) u
    _ = 2 * ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ + 2 * ‖u‖ ^ 2 := by
        rw [integral_add (hint_sub.const_mul 2) hint_rhs, integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ 2 * Δ ^ 2 + 2 * ‖u‖ ^ 2 := by linarith [hC.integral_norm_sub_sq_le u]

/-- Monotonicity of `IsAbsoluteCompressor` in the error threshold $\Delta$. -/
theorem IsAbsoluteCompressor.mono {Δ' : ℝ}
    (hC : IsAbsoluteCompressor C μ Δ) (hΔ : Δ ≤ Δ') : IsAbsoluteCompressor C μ Δ' :=
  ⟨hC.nonneg.trans hΔ, hC.memLp_apply,
    fun u ↦ (hC.integral_norm_sub_sq_le u).trans (pow_le_pow_left₀ hC.nonneg hΔ 2)⟩

/-- On any finite measure space, the identity operator is a $0$-absolute compressor. -/
theorem isAbsoluteCompressor_id (μ : Measure Ξ) [IsFiniteMeasure μ] :
    IsAbsoluteCompressor (fun (_ : Ξ) (u : H) ↦ u) μ 0 := by
  refine ⟨le_rfl, fun u ↦ memLp_const u, fun u ↦ ?_⟩; simp

/-- Any deterministic $\Delta$-absolute compressor induces a constant stochastic $\Delta$-absolute
compressor on every probability space. -/
theorem IsDetAbsoluteCompressor.isAbsoluteCompressor {C : H → H}
    (hC : IsDetAbsoluteCompressor C Δ) (μ : Measure Ξ) [IsProbabilityMeasure μ] :
    IsAbsoluteCompressor (fun (_ : Ξ) (u : H) ↦ C u) μ Δ := by
  refine ⟨hC.nonneg, fun u ↦ memLp_const (C u), fun u ↦ ?_⟩
  rw [integral_const, probReal_univ, one_smul]; exact hC.apply u

/-- Any measurable family of deterministic $\Delta$-absolute compressors is a stochastic
$\Delta$-absolute compressor on every probability space. -/
theorem isAbsoluteCompressor_of_det [IsProbabilityMeasure μ]
    (hC_meas : ∀ u : H, StronglyMeasurable (fun ξ ↦ C ξ u))
    (hC_det : ∀ ξ : Ξ, IsDetAbsoluteCompressor (C ξ) Δ) :
    IsAbsoluteCompressor C μ Δ := by
  have hne : Nonempty Ξ := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 : μ Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1; exact zero_ne_one h1
  obtain ⟨ξ₀⟩ := hne
  refine ⟨(hC_det ξ₀).nonneg, fun u ↦ ?_, fun u ↦ ?_⟩
  · refine (memLp_two_iff_integrable_sq_norm (hC_meas u).aestronglyMeasurable).mpr ?_
    refine (integrable_const (2 * Δ ^ 2 + 2 * ‖u‖ ^ 2)).mono'
      ((hC_meas u).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [norm_sq_le_two_mul_sub_sq_add_two_mul_sq (C ξ u) u, (hC_det ξ).apply u]
  · calc
      ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ ≤ ∫ _, Δ ^ 2 ∂μ := by
        refine integral_mono ?_ (integrable_const _) fun ξ ↦ (hC_det ξ).apply u
        refine (integrable_const (Δ ^ 2)).mono'
          (((hC_meas u).sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
          (ae_of_all _ fun ξ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hC_det ξ).apply u
      _ = Δ ^ 2 := by rw [integral_const, probReal_univ, one_smul]

end StochasticAbsolute

/-! ### Product-measure lifting and multi-client averaging -/

private lemma aestronglyMeasurable_prod_comp {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω₀] [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀}
    (hC_meas : StronglyMeasurable (Function.uncurry C)) {v : Ω₀ → H}
    (hv : AEStronglyMeasurable v P₀) :
    AEStronglyMeasurable (fun p : Ω₀ × Ξ ↦ C p.2 (v p.1)) (P₀.prod μ) := by
  refine ⟨fun p : Ω₀ × Ξ ↦ C p.2 (hv.mk v p.1),
    hC_meas.comp_measurable
      (measurable_snd.prodMk (hv.stronglyMeasurable_mk.measurable.comp measurable_fst)), ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hv.ae_eq_mk] with p hp
  simp only [hp]

private lemma MeasurePreserving.integral_comp_aestronglyMeasurable {α β E : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → E}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hmap := hf.map_eq; rw [← hmap] at hg ⊢; exact (integral_map hf.aemeasurable hg).symm

private lemma integral_norm_fintype_avg_sq_le {α ι H : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (hne : Nonempty ι) {ν : Measure α} {e : ι → α → H}
    {Δ : ℝ} (he_mem : ∀ i, MemLp (e i) 2 ν) (he_le : ∀ i, ∫ a, ‖e i a‖ ^ 2 ∂ν ≤ Δ ^ 2) :
    ∫ a, ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, e i a‖ ^ 2 ∂ν ≤ Δ ^ 2 := by
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero ι _ hne)
  have herr_int : ∀ i : ι, Integrable (fun a ↦ ‖e i a‖ ^ 2) ν := fun i ↦
    (memLp_two_iff_integrable_sq_norm (he_mem i).aestronglyMeasurable).mp (he_mem i)
  have havg_mem : MemLp (fun a ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, e i a) 2 ν :=
    (memLp_finsetSum Finset.univ fun i _ ↦ he_mem i).const_smul _
  have havg_int : Integrable (fun a ↦ ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, e i a‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm havg_mem.aestronglyMeasurable).mp havg_mem
  calc
    ∫ a, ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, e i a‖ ^ 2 ∂ν
      ≤ ∫ a, ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖e i a‖ ^ 2) ∂ν := by
        refine integral_mono havg_int
          ((integrable_finsetSum Finset.univ fun i _ ↦ herr_int i).const_mul _) fun a ↦ ?_
        simpa only [Finset.card_univ] using norm_finset_avg_sq_le Finset.univ fun i : ι ↦ e i a
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ a, ‖e i a‖ ^ 2 ∂ν := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ herr_int i]
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _ : ι, Δ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ he_le i) (by positivity)
    _ = Δ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]

section ProductLifting

variable {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
  [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
  {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀} {Δ : ℝ}

/-- Product-measure $L^2$-lifting for a jointly strongly measurable absolute compressor applied to
an $L^2(P_0)$ random vector $v : \Omega_0 \to H$ over a finite measure $P_0$. -/
theorem IsAbsoluteCompressor.memLp_prod_comp [IsProbabilityMeasure μ] [IsFiniteMeasure P₀]
    (hC : IsAbsoluteCompressor C μ Δ) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {v : Ω₀ → H} (hv : MemLp v 2 P₀) :
    MemLp (fun p : Ω₀ × Ξ ↦ C p.2 (v p.1)) 2 (P₀.prod μ) := by
  have hae := aestronglyMeasurable_prod_comp (μ := μ) hC_meas hv.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hae).mpr ?_
  have hsq_ae : AEStronglyMeasurable (fun p : Ω₀ × Ξ ↦ ‖C p.2 (v p.1)‖ ^ 2) (P₀.prod μ) :=
    hae.norm.pow 2
  refine (integrable_prod_iff hsq_ae).mpr ⟨ae_of_all _ fun ω ↦ ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq_norm (hC.aestronglyMeasurable (v ω))).mp
      (hC.memLp_apply (v ω))
  · have hv_sq : Integrable (fun ω ↦ 2 * Δ ^ 2 + 2 * ‖v ω‖ ^ 2) P₀ :=
      (integrable_const (2 * Δ ^ 2)).add
        (((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).const_mul 2)
    refine hv_sq.mono' hsq_ae.norm.integral_prod_right' (ae_of_all _ fun ω ↦ ?_)
    simp_rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hC.integral_norm_sq_le (v ω)

/-- Product-measure $L^2$-membership of $C(\xi, v(\omega)) - v(\omega)$ on $P_0 \otimes \mu$. -/
theorem IsAbsoluteCompressor.memLp_prod_comp_sub [IsProbabilityMeasure μ] [IsFiniteMeasure P₀]
    (hC : IsAbsoluteCompressor C μ Δ) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {v : Ω₀ → H} (hv : MemLp v 2 P₀) :
    MemLp (fun p : Ω₀ × Ξ ↦ C p.2 (v p.1) - v p.1) 2 (P₀.prod μ) :=
  (hC.memLp_prod_comp hC_meas hv).sub (hv.comp_fst μ)

/-- Lifted uniform expected squared-error bound on product probability spaces:
$\int \|C(\xi, v(\omega)) - v(\omega)\|^2\,d(P_0 \otimes \mu) \le \Delta^2$. -/
theorem IsAbsoluteCompressor.integral_prod_norm_comp_sub_sq_le
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P₀]
    (hC : IsAbsoluteCompressor C μ Δ) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {v : Ω₀ → H} (hv : MemLp v 2 P₀) :
    ∫ p : Ω₀ × Ξ, ‖C p.2 (v p.1) - v p.1‖ ^ 2 ∂(P₀.prod μ) ≤ Δ ^ 2 := by
  have hsub_mem := hC.memLp_prod_comp_sub hC_meas hv
  have hint : Integrable (fun p : Ω₀ × Ξ ↦ ‖C p.2 (v p.1) - v p.1‖ ^ 2) (P₀.prod μ) :=
    (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
  rw [integral_prod _ hint]
  calc
    ∫ ω, (∫ ξ, ‖C ξ (v ω) - v ω‖ ^ 2 ∂μ) ∂P₀ ≤ ∫ _, Δ ^ 2 ∂P₀ :=
      integral_mono hint.integral_prod_left (integrable_const _)
        fun ω ↦ hC.integral_norm_sub_sq_le (v ω)
    _ = Δ ^ 2 := by rw [integral_const, probReal_univ, one_smul]

end ProductLifting

section MultiClientAveraging

/-- Coordinatewise average of a nonempty finite family of stochastic $\Delta$-absolute compressors
on $\bigotimes_{i \in \iota} \mu_i$ is again a stochastic $\Delta$-absolute compressor. -/
theorem isAbsoluteCompressor_pi_avg {ι Ξ H : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ξ] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C : ι → Ξ → H → H} {μ : ι → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)] {Δ : ℝ}
    (hC : ∀ i : ι, IsAbsoluteCompressor (C i) (μ i) Δ) :
    IsAbsoluteCompressor
      (fun (ξ : ι → Ξ) (u : H) ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, C i (ξ i) u)
      (Measure.pi μ) Δ := by
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(hC (Classical.arbitrary ι)).nonneg, fun u ↦
    (memLp_finsetSum Finset.univ fun i _ ↦
      ((hC i).memLp_apply u).comp_measurePreserving (measurePreserving_eval μ i)).const_smul _,
    fun u ↦ ?_⟩
  have hsub : ∀ ξ : ι → Ξ, ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, C i (ξ i) u) - u =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (C i (ξ i) u - u) := fun ξ ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, inv_smul_smul₀ hcard_ne]
  simp_rw [hsub]
  refine integral_norm_fintype_avg_sq_le inferInstance
    (fun i ↦ ((hC i).memLp_sub u).comp_measurePreserving (measurePreserving_eval μ i)) fun i ↦ ?_
  have heval : ∫ ξ : ι → Ξ, ‖C i (ξ i) u - u‖ ^ 2 ∂(Measure.pi μ) =
      ∫ x : Ξ, ‖C i x u - u‖ ^ 2 ∂(μ i) :=
    MeasurePreserving.integral_comp_aestronglyMeasurable (measurePreserving_eval μ i)
      (((hC i).memLp_sub u).aestronglyMeasurable.norm.pow 2)
  exact heval.trans_le ((hC i).integral_norm_sub_sq_le u)

variable {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  {n : ℕ} {C : Fin n → Ξ → H → H} {μ : Fin n → Measure Ξ} {P₀ : Measure Ω₀} {Δ : ℝ}

/-- Product-$L^2$ membership of $\frac{1}{n} \sum_{i=0}^{n-1} C_i(\xi_i, v_i(\omega))$ on
$P_0 \otimes \bigotimes_{i=0}^{n-1} \mu_i$. -/
theorem memLp_prod_pi_avg_of_isAbsoluteCompressor
    [∀ i, IsProbabilityMeasure (μ i)] [IsFiniteMeasure P₀]
    (hC : ∀ i : Fin n, IsAbsoluteCompressor (C i) (μ i) Δ)
    (hC_meas : ∀ i : Fin n, StronglyMeasurable (Function.uncurry (C i)))
    {v : Fin n → Ω₀ → H} (hv : ∀ i : Fin n, MemLp (v i) 2 P₀) :
    MemLp (fun p : Ω₀ × (Fin n → Ξ) ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, C i (p.2 i) (v i p.1))
      2 (P₀.prod (Measure.pi μ)) :=
  (memLp_finsetSum Finset.univ fun i _ ↦
    ((hC i).memLp_prod_comp (hC_meas i) (hv i)).comp_measurePreserving
      ((MeasurePreserving.id P₀).prod (measurePreserving_eval μ i))).const_smul (n : ℝ)⁻¹

/-- Product-$L^2$ membership of the $n$-client average compression residual on
$P_0 \otimes \bigotimes_{i=0}^{n-1} \mu_i$. -/
theorem memLp_prod_pi_avg_sub_of_isAbsoluteCompressor
    [∀ i, IsProbabilityMeasure (μ i)] [IsFiniteMeasure P₀]
    (hC : ∀ i : Fin n, IsAbsoluteCompressor (C i) (μ i) Δ)
    (hC_meas : ∀ i : Fin n, StronglyMeasurable (Function.uncurry (C i)))
    {v : Fin n → Ω₀ → H} (hv : ∀ i : Fin n, MemLp (v i) 2 P₀) :
    MemLp (fun p : Ω₀ × (Fin n → Ξ) ↦
        ((n : ℝ)⁻¹ • ∑ i : Fin n, C i (p.2 i) (v i p.1)) -
          ((n : ℝ)⁻¹ • ∑ i : Fin n, v i p.1))
      2 (P₀.prod (Measure.pi μ)) :=
  (memLp_prod_pi_avg_of_isAbsoluteCompressor hC hC_meas hv).sub
    ((memLp_finsetSum Finset.univ fun i _ ↦ (hv i).comp_fst (Measure.pi μ)).const_smul (n : ℝ)⁻¹)

/-- Uniform expected squared-error bound for the difference of $n$-client averages ($n > 0$) on
$P_0 \otimes \bigotimes_{i=0}^{n-1} \mu_i$. -/
theorem integral_prod_pi_norm_avg_sub_sq_le_of_isAbsoluteCompressor
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure P₀] (hn : 0 < n)
    (hC : ∀ i : Fin n, IsAbsoluteCompressor (C i) (μ i) Δ)
    (hC_meas : ∀ i : Fin n, StronglyMeasurable (Function.uncurry (C i)))
    {v : Fin n → Ω₀ → H} (hv : ∀ i : Fin n, MemLp (v i) 2 P₀) :
    ∫ p : Ω₀ × (Fin n → Ξ),
        ‖((n : ℝ)⁻¹ • ∑ i : Fin n, C i (p.2 i) (v i p.1)) -
          ((n : ℝ)⁻¹ • ∑ i : Fin n, v i p.1)‖ ^ 2
      ∂(P₀.prod (Measure.pi μ)) ≤ Δ ^ 2 := by
  have hmp : ∀ i : Fin n, MeasurePreserving (Prod.map id (Function.eval i))
      (P₀.prod (Measure.pi μ)) (P₀.prod (μ i)) := fun i ↦
    (MeasurePreserving.id P₀).prod (measurePreserving_eval μ i)
  have hsub_i : ∀ i : Fin n,
      MemLp (fun q : Ω₀ × Ξ ↦ C i q.2 (v i q.1) - v i q.1) 2 (P₀.prod (μ i)) := fun i ↦
    (hC i).memLp_prod_comp_sub (hC_meas i) (hv i)
  have hsub : ∀ p : Ω₀ × (Fin n → Ξ),
      ((n : ℝ)⁻¹ • ∑ i : Fin n, C i (p.2 i) (v i p.1)) - ((n : ℝ)⁻¹ • ∑ i : Fin n, v i p.1) =
        (Fintype.card (Fin n) : ℝ)⁻¹ • ∑ i : Fin n, (C i (p.2 i) (v i p.1) - v i p.1) := fun p ↦ by
    rw [Fintype.card_fin, ← smul_sub, ← Finset.sum_sub_distrib]
  simp_rw [hsub]
  refine integral_norm_fintype_avg_sq_le ⟨⟨0, hn⟩⟩
    (fun i ↦ (hsub_i i).comp_measurePreserving (hmp i)) fun i ↦ ?_
  have heval : ∫ p : Ω₀ × (Fin n → Ξ), ‖C i (p.2 i) (v i p.1) - v i p.1‖ ^ 2
        ∂(P₀.prod (Measure.pi μ)) =
      ∫ q : Ω₀ × Ξ, ‖C i q.2 (v i q.1) - v i q.1‖ ^ 2 ∂(P₀.prod (μ i)) :=
    MeasurePreserving.integral_comp_aestronglyMeasurable (hmp i)
      ((hsub_i i).aestronglyMeasurable.norm.pow 2)
  exact heval.trans_le ((hC i).integral_prod_norm_comp_sub_sq_le (hC_meas i) (hv i))

end MultiClientAveraging

/-! ### Positive, sharpness, and separation witnesses -/

section Witnesses

/-- Any deterministic operator $C : H \to H$ with $C(0) \neq 0$ fails
`Optimization.IsDetContractiveCompressor` for every $\alpha \in \mathbb{R}$. -/
theorem not_isDetContractiveCompressor_of_apply_zero_ne_zero {H : Type*} [NormedAddCommGroup H]
    {C : H → H} (h0 : C 0 ≠ 0) {α : ℝ} : ¬ IsDetContractiveCompressor C α := by
  intro hC
  have hpos : 0 < ‖C 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
  have hle := hC.apply 0
  simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at hle
  linarith

/-- Every stochastic contractive compressor vanishes $\mu$-almost everywhere at the origin. -/
theorem IsContractiveCompressor.ae_apply_zero_eq_zero {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] {C : Ξ → H → H} {μ : Measure Ξ} {α : ℝ}
    (hC : IsContractiveCompressor C μ α) : ∀ᵐ ξ ∂μ, C ξ 0 = 0 := by
  have hint : Integrable (fun ξ ↦ ‖C ξ 0‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hC.aestronglyMeasurable 0)).mp (hC.memLp_apply 0)
  have hle : ∫ ξ, ‖C ξ 0‖ ^ 2 ∂μ ≤ 0 := by
    simpa only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] using hC.integral_norm_sub_sq_le 0
  have heq : ∫ ξ, ‖C ξ 0‖ ^ 2 ∂μ = 0 := le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp heq] with ξ hξ
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hξ)

/-- On a nonzero measure space, any stochastic operator with $C(\xi, 0) \neq 0$ for all $\xi$ fails
`Optimization.IsContractiveCompressor` for all $\alpha \in \mathbb{R}$. -/
theorem not_isContractiveCompressor_of_apply_zero_ne_zero {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] {C : Ξ → H → H} {μ : Measure Ξ} [NeZero μ]
    (h0 : ∀ ξ : Ξ, C ξ 0 ≠ 0) {α : ℝ} : ¬ IsContractiveCompressor C μ α := by
  intro hC
  have hae : ∀ᵐ _ ∂μ, False := hC.ae_apply_zero_eq_zero.mono fun ξ hξ ↦ h0 ξ hξ
  simp only [ae_iff, not_false_eq_true, Set.ofPred_true] at hae
  exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp hae)

/-- Rademacher additive dithering operator on `Bool`: adds $e$ on `true` and subtracts $e$ on
`false`. -/
def rademacherDither {H : Type*} [AddGroup H] (e : H) (b : Bool) (u : H) : H :=
  if b then u + e else u - e

theorem rademacherDither_def {H : Type*} [AddGroup H] (e : H) (b : Bool) (u : H) :
    rademacherDither e b u = if b then u + e else u - e := rfl

@[simp, grind =]
theorem rademacherDither_true {H : Type*} [AddGroup H] (e u : H) :
    rademacherDither e true u = u + e := rfl

@[simp, grind =]
theorem rademacherDither_false {H : Type*} [AddGroup H] (e u : H) :
    rademacherDither e false u = u - e := rfl

/-- For fixed $e$ and $u$, `fun b ↦ rademacherDither e b u` is strongly measurable on `Bool`. -/
theorem stronglyMeasurable_rademacherDither {H : Type*} [NormedAddCommGroup H] (e u : H) :
    StronglyMeasurable (fun b : Bool ↦ rademacherDither e b u) := StronglyMeasurable.of_discrete

/-- On a second-countable Borel normed space, the uncurried Rademacher dithering operator is
strongly measurable. -/
theorem stronglyMeasurable_uncurry_rademacherDither {H : Type*} [NormedAddCommGroup H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (e : H) :
    StronglyMeasurable (Function.uncurry (rademacherDither e)) :=
  StronglyMeasurable.ite ((measurableSet_singleton true).preimage measurable_fst)
    (continuous_snd.add continuous_const).stronglyMeasurable
    (continuous_snd.sub continuous_const).stronglyMeasurable

/-- Exact expected squared compression error of `Optimization.rademacherDither` under
`Optimization.fairCoinMeasure`: $\int \|C(b, u) - u\|^2\,d\mu(b) = \|e\|^2$. -/
theorem integral_norm_rademacherDither_sub_sq {H : Type*} [NormedAddCommGroup H] (e u : H) :
    ∫ b, ‖rademacherDither e b u - u‖ ^ 2 ∂fairCoinMeasure = ‖e‖ ^ 2 := by
  rw [integral_fairCoinMeasure]
  simp only [rademacherDither_true, rademacherDither_false, add_sub_cancel_left,
    sub_sub_cancel_left, norm_neg, smul_eq_mul]
  ring

/-- `Optimization.rademacherDither e` is a stochastic $\|e\|$-absolute compressor under
`Optimization.fairCoinMeasure`. -/
theorem isAbsoluteCompressor_rademacherDither {H : Type*} [NormedAddCommGroup H] (e : H) :
    IsAbsoluteCompressor (rademacherDither e) fairCoinMeasure ‖e‖ := by
  refine ⟨norm_nonneg e, fun u ↦ ?_, fun u ↦ (integral_norm_rademacherDither_sub_sq e u).le⟩
  refine MemLp.of_bound (stronglyMeasurable_rademacherDither e u).aestronglyMeasurable
    (‖u‖ + ‖e‖) (ae_of_all _ fun b ↦ ?_)
  cases b
  · simpa using norm_sub_le u e
  · exact norm_add_le u e

/-- Sharpness of $\|e\|$ for `Optimization.rademacherDither` on `fairCoinMeasure`. -/
theorem not_isAbsoluteCompressor_of_lt {H : Type*} [NormedAddCommGroup H]
    (e : H) {Δ' : ℝ} (hΔ' : Δ' < ‖e‖) :
    ¬ IsAbsoluteCompressor (rademacherDither e) fairCoinMeasure Δ' := by
  intro hC
  have hle := hC.integral_norm_sub_sq_le 0
  rw [integral_norm_rademacherDither_sub_sq] at hle
  have hlt : Δ' ^ 2 < ‖e‖ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hC.nonneg, abs_norm]; exact hΔ')
  linarith

/-- Concrete nontrivial stochastic $\Delta$-absolute compressor witness on
`EuclideanSpace ℝ (Fin 2)` for every $\Delta > 0$. -/
theorem exists_nontrivial_absoluteCompressor_witness {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsAbsoluteCompressor C fairCoinMeasure Δ ∧
      StronglyMeasurable (Function.uncurry C) ∧
      (∀ u, C true u ≠ C false u) ∧
      (∀ u, ∫ b, ‖C b u - u‖ ^ 2 ∂fairCoinMeasure = Δ ^ 2) ∧
      (∀ Δ' < Δ, ¬ IsAbsoluteCompressor C fairCoinMeasure Δ') ∧
      (∀ α : ℝ, ¬ IsContractiveCompressor C fairCoinMeasure α) := by
  let e : EuclideanSpace ℝ (Fin 2) := Δ • EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = Δ := by simp [e, norm_smul, Real.norm_of_nonneg hΔ.le]
  have he_ne : e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he_norm; linarith
  have h0_ne : ∀ b : Bool, rademacherDither e b 0 ≠ 0 := by
    rintro (_ | _) <;> simpa [rademacherDither_false, rademacherDither_true] using he_ne
  refine ⟨rademacherDither e, he_norm ▸ isAbsoluteCompressor_rademacherDither e,
    stronglyMeasurable_uncurry_rademacherDither e, ?_, ?_, ?_,
    fun _ ↦ not_isContractiveCompressor_of_apply_zero_ne_zero h0_ne⟩
  · intro u heq
    have h2e : (2 : ℝ) • e = 0 := by
      calc
        (2 : ℝ) • e = (u + e) - (u - e) := by module
        _ = 0 := sub_eq_zero.mpr heq
    rcases smul_eq_zero.mp h2e with h2 | he0
    · norm_num at h2
    · exact he_ne he0
  · intro u; rw [integral_norm_rademacherDither_sub_sq, he_norm]
  · intro Δ' hΔ'; exact not_isAbsoluteCompressor_of_lt e (he_norm.symm ▸ hΔ')

end Witnesses

end Optimization
