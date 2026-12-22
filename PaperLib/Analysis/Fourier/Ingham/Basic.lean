module

public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import PaperLib.Analysis.Fourier.InghamInequality.Upper
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Classical Ingham Theorem and Frequency-Gap Foundations

This module extends the canonical Ingham core (`PaperLib.Analysis.Fourier.InghamInequality.Upper`)
with asymptotic frequency gaps (`Fourier.asymptoticFreqGap`) in $\mathbb{R}_{\ge 0}^\infty$,
nonharmonic complex exponentials `Fourier.expIccZeroLp T ξ` in $L^2([0, T], \mathbb{C})$, uniform
Bessel synthesis bounds for $\delta$-separated frequencies, and Ingham's classical (1936)
Riesz-sequence theorem for $T \cdot \gamma(\mu) > 2\pi$.

## Main declarations

- Asymptotic frequency gaps in $\mathbb{R}_{\ge 0}^\infty$ (`Fourier`):
  `asymptoticFreqGap`, `asymptoticFreqGap_def`, `freqGap_le_asymptoticFreqGap`,
  `asymptoticFreqGap_comp_equiv`, `lt_asymptoticFreqGap_iff`, `exists_finset_freqGap_gt`,
  `one_le_freqGap_and_asymptoticFreqGap_of_int`, `asymptoticFreqGap_intCast`.
- Nonharmonic complex exponentials on $L^2([0, T], \mathbb{C})$ (`Fourier`):
  `norm_exp_neg_I_mul_mul`, `memLp_expIccZero`, `expIccZeroLp`, `expIccZeroLp_def`,
  `coeFn_expIccZeroLp`, `inner_right_expIccZeroLp`, `inner_left_expIccZeroLp`,
  `norm_expIccZeroLp_sq`, `expIccZeroLp_ne_zero`, `norm_lp_iccZero_sq_eq_intervalIntegral`,
  `coeFn_sum_expIccZeroLp`, `norm_sum_expIccZeroLp_sq_eq_intervalIntegral`.
- Cosine-kernel Bessel and classical Ingham Riesz bounds (`Fourier`):
  `norm_sum_expIccZeroLp_sq_le_of_sep`, `isBesselFamily_expIccZeroLp_of_sep`,
  `exists_pos_sep_of_freqGap_pos`, `exists_isBesselFamily_expIccZeroLp_of_freqGap_pos`,
  `exists_isRieszSequence_expIccZeroLp_explicit`, `exists_isRieszSequence_expIccZeroLp_of_freqGap`.

## References

* Francisco J. Vielma-Leal, Ademir Pastor, *Exact Controllability and Stabilization for Linear
  Dispersive PDE’s on the Two-Dimensional Torus*, arXiv:2210.09130 (2022) (source licensed under
  CC BY 4.0).
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Fourier

/-! ### Asymptotic frequency gaps in `ℝ≥0∞` -/

section FreqGap

/-- Asymptotic frequency gap `⨆ S : Finset ι, freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.1)` of an
indexed real family `μ : ι → ℝ`, valued in `ℝ≥0∞`. -/
@[expose] def asymptoticFreqGap {ι : Type*} (μ : ι → ℝ) : ℝ≥0∞ :=
  ⨆ (S : Finset ι), freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.val)

/-- Definitional equation for `Fourier.asymptoticFreqGap`. -/
theorem asymptoticFreqGap_def {ι : Type*} (μ : ι → ℝ) :
    asymptoticFreqGap μ = ⨆ (S : Finset ι), freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.val) := rfl

/-- The uniform frequency gap does not exceed the asymptotic frequency gap. -/
theorem freqGap_le_asymptoticFreqGap {ι : Type*} (μ : ι → ℝ) :
    freqGap μ ≤ asymptoticFreqGap μ := by
  let e : {k : ι // k ∉ (∅ : Finset ι)} ≃ ι :=
    ⟨Subtype.val, fun k ↦ ⟨k, Finset.notMem_empty k⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (freqGap_comp_equiv μ e) ▸
    le_iSup (fun S : Finset ι ↦ freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.val)) ∅

private lemma asymptoticFreqGap_comp_equiv_le {ι ι' : Type*} (μ : ι → ℝ) (σ : ι' ≃ ι) :
    asymptoticFreqGap (μ ∘ σ) ≤ asymptoticFreqGap μ := by
  classical
  refine iSup_le fun S' ↦ ?_
  let S : Finset ι := S'.map σ.toEmbedding
  let e : {k : ι' // k ∉ S'} ≃ {k : ι // k ∉ S} :=
    ⟨fun x ↦ ⟨σ x.val, by simp [S, x.property]⟩, fun y ↦ ⟨σ.symm y.val, fun h ↦ y.property
        (by simp [S, h])⟩,
      fun x ↦ Subtype.ext (σ.symm_apply_apply x.val), fun y ↦ Subtype.ext
          (σ.apply_symm_apply y.val)⟩
  have hfg : freqGap (fun i : {k : ι' // k ∉ S'} ↦ (μ ∘ σ) i.val) =
      freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.val) := by
    simpa [Function.comp_def, e] using freqGap_comp_equiv (fun i : {k : ι // k ∉ S} ↦ μ i.val) e
  exact hfg.trans_le (le_iSup (fun T : Finset ι ↦ freqGap (fun i : {k : ι // k ∉ T} ↦ μ i.val)) S)

/-- Invariance of `Fourier.asymptoticFreqGap` under index reparametrization by `σ : ι' ≃ ι`. -/
@[simp, grind =]
theorem asymptoticFreqGap_comp_equiv {ι ι' : Type*} (μ : ι → ℝ) (σ : ι' ≃ ι) :
    asymptoticFreqGap (μ ∘ σ) = asymptoticFreqGap μ :=
  le_antisymm (asymptoticFreqGap_comp_equiv_le μ σ)
    (by simpa [Function.comp_def] using asymptoticFreqGap_comp_equiv_le (μ ∘ σ) σ.symm)

/-- Characterization of `c < asymptoticFreqGap μ` via complement of a finite defect set. -/
theorem lt_asymptoticFreqGap_iff {ι : Type*} {μ : ι → ℝ} {c : ℝ≥0∞} :
    c < asymptoticFreqGap μ ↔
      ∃ S : Finset ι, c < freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.val) :=
  lt_iSup_iff

/-- If `c < asymptoticFreqGap μ`, there exists `S : Finset ι` on whose complement the uniform
frequency gap strictly exceeds `c`. -/
theorem exists_finset_freqGap_gt {ι : Type*} {μ : ι → ℝ} {c : ℝ≥0∞}
    (hc : c < asymptoticFreqGap μ) :
    ∃ S : Finset ι, c < freqGap (fun i : {k : ι // k ∉ S} ↦ μ i.val) :=
  lt_asymptoticFreqGap_iff.mp hc

/-- Every injective integer-valued family `μ : ι → ℝ` satisfies `1 ≤ freqGap μ` and
`1 ≤ asymptoticFreqGap μ`. -/
theorem one_le_freqGap_and_asymptoticFreqGap_of_int {ι : Type*} {μ : ι → ℝ}
    (hinj : Function.Injective μ) (hint : ∀ i : ι, ∃ n : ℤ, μ i = n) :
    1 ≤ freqGap μ ∧ 1 ≤ asymptoticFreqGap μ := by
  have h1 : (1 : ℝ≥0∞) ≤ freqGap μ := by
    rw [← ENNReal.ofReal_one, ofReal_le_freqGap_iff]
    intro i j hij
    obtain ⟨m, hm⟩ := hint i; obtain ⟨n, hn⟩ := hint j
    have hmn : m ≠ n := fun h ↦ hij (hinj (by rw [hm, hn, h]))
    rw [hm, hn, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
  exact ⟨h1, h1.trans (freqGap_le_asymptoticFreqGap μ)⟩

/-- For the canonical integer cast `(Int.cast : ℤ → ℝ)`, the asymptotic frequency gap equals `1`. -/
@[simp, grind =]
theorem asymptoticFreqGap_intCast : asymptoticFreqGap (Int.cast : ℤ → ℝ) = 1 := by
  refine le_antisymm (iSup_le fun S ↦ ?_)
    (one_le_freqGap_and_asymptoticFreqGap_of_int Int.cast_injective (fun n ↦ ⟨n, rfl⟩)).2
  let M : ℤ := 1 + ∑ s ∈ S, |s|
  have hsum_nn : 0 ≤ ∑ s ∈ S, |s| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnot1 : M ∉ S := fun hm ↦ by
    have hle : |M| ≤ ∑ s ∈ S, |s| := Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hm
    linarith [abs_of_pos (show 0 < M by linarith)]
  have hnot2 : M + 1 ∉ S := fun hm ↦ by
    have hle : |M + 1| ≤ ∑ s ∈ S, |s| := Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hm
    linarith [abs_of_pos (show 0 < M + 1 by linarith)]
  have hne : (⟨M + 1, hnot2⟩ : {k : ℤ // k ∉ S}) ≠ ⟨M, hnot1⟩ := fun h ↦ by
    have := congrArg Subtype.val h; linarith
  have hle := freqGap_le_of_ne (μ := fun i : {k : ℤ // k ∉ S} ↦ (i.val : ℝ)) hne
  simpa [show ((M + 1 : ℤ) : ℝ) - (M : ℝ) = 1 by push_cast; ring] using hle

end FreqGap

/-! ### Complex exponentials on `L²([0, T], ℂ)` -/

section ExpIccZero

private lemma isFiniteMeasure_iccZero (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) := ⟨by simp⟩

/-- Unit modulus `‖exp (-i ξ t)‖ = 1` for real `ξ, t`. -/
theorem norm_exp_neg_I_mul_mul (ξ t : ℝ) :
    ‖Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show -Complex.I * (ξ : ℂ) * (t : ℂ) = ((-(ξ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Square-integrability of `t ↦ exp (-i ξ t)` on `[0, T]`. -/
theorem memLp_expIccZero (T : ℝ) (ξ : ℝ) :
    MemLp (fun t : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) 2
      (volume.restrict (Set.Icc 0 T)) := by
  have := isFiniteMeasure_iccZero T
  exact MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (Eventually.of_forall fun t ↦ (norm_exp_neg_I_mul_mul ξ t).le)

/-- The complex exponential `t ↦ exp (-i ξ t)` viewed as an element of
`Lp ℂ 2 (volume.restrict (Set.Icc 0 T))`. -/
@[expose] def expIccZeroLp (T : ℝ) (ξ : ℝ) : Lp ℂ 2 (volume.restrict (Set.Icc 0 T)) :=
  (memLp_expIccZero T ξ).toLp _

/-- Definitional equation for `Fourier.expIccZeroLp`. -/
theorem expIccZeroLp_def (T : ℝ) (ξ : ℝ) :
    expIccZeroLp T ξ =
      (memLp_expIccZero T ξ).toLp
        (fun t : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) := by rfl

/-- Almost-everywhere evaluation of `Fourier.expIccZeroLp` on `[0, T]`. -/
theorem coeFn_expIccZeroLp (T : ℝ) (ξ : ℝ) :
    (expIccZeroLp T ξ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 T)]
      fun t : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) :=
  (memLp_expIccZero T ξ).coeFn_toLp

/-- Interval-integral representation of `⟪q, expIccZeroLp T ξ⟫_ℂ` for `0 ≤ T`. -/
theorem inner_right_expIccZeroLp {T : ℝ} (hT : 0 ≤ T) (ξ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Set.Icc 0 T))) :
    ⟪q, expIccZeroLp T ξ⟫_ℂ =
      ∫ t in (0 : ℝ)..T,
        starRingEnd ℂ (q t) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expIccZeroLp T ξ] with t ht
  rw [ht, RCLike.inner_apply, mul_comm]

/-- Interval-integral representation of `⟪expIccZeroLp T ξ, q⟫_ℂ` for `0 ≤ T`. -/
theorem inner_left_expIccZeroLp {T : ℝ} (hT : 0 ≤ T) (ξ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Set.Icc 0 T))) :
    ⟪expIccZeroLp T ξ, q⟫_ℂ =
      ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * q t := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expIccZeroLp T ξ] with t ht
  rw [ht, RCLike.inner_apply, ← Complex.exp_conj,
    show starRingEnd ℂ (-Complex.I * (ξ : ℂ) * (t : ℂ)) = Complex.I * (ξ : ℂ) * (t : ℂ) by simp,
    mul_comm]

/-- Squared `L²([0, T])` norm `‖expIccZeroLp T ξ‖ ^ 2 = T` for `0 ≤ T`. -/
@[simp, grind =]
theorem norm_expIccZeroLp_sq {T : ℝ} (hT : 0 ≤ T) (ξ : ℝ) :
    ‖expIccZeroLp T ξ‖ ^ 2 = T := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (expIccZeroLp T ξ), inner_left_expIccZeroLp hT,
    intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  have hint : (∫ t in Set.Icc 0 T,
      Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * (expIccZeroLp T ξ) t) =
      ∫ _ in Set.Icc 0 T, (1 : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expIccZeroLp T ξ] with t ht
    rw [ht, ← Complex.exp_add,
      show Complex.I * (ξ : ℂ) * (t : ℂ) + -Complex.I * (ξ : ℂ) * (t : ℂ) = 0 by ring,
      Complex.exp_zero]
  rw [hint, setIntegral_const, Complex.real_smul, mul_one, Real.volume_real_Icc_of_le hT, sub_zero]
  simp

/-- For `0 < T`, every complex exponential `expIccZeroLp T ξ` is nonzero in `L²([0, T], ℂ)`. -/
theorem expIccZeroLp_ne_zero {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    expIccZeroLp T ξ ≠ 0 := fun h ↦ by
  have hsq := norm_expIccZeroLp_sq hT.le ξ
  rw [h, norm_zero, zero_pow two_ne_zero] at hsq; linarith

/-- Squared `L²([0, T])` norm of `q` as an interval integral for `0 ≤ T`. -/
theorem norm_lp_iccZero_sq_eq_intervalIntegral {T : ℝ} (hT : 0 ≤ T)
    (q : Lp ℂ 2 (volume.restrict (Set.Icc 0 T))) :
    ‖q‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖q t‖ ^ 2 := by
  have hre := congrArg (RCLike.re (K := ℂ)) (MeasureTheory.L2.inner_def q q)
  rw [← integral_re (MeasureTheory.L2.integrable_inner q q), inner_self_eq_norm_sq] at hre
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc, hre]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (q t))

/-- Almost-everywhere evaluation of a finite linear combination of `expIccZeroLp T (μ i)` on
`[0, T]`. -/
theorem coeFn_sum_expIccZeroLp {ι : Type*} (T : ℝ) (μ : ι → ℝ) (F : Finset ι) (c : ι → ℂ) :
    ((∑ i ∈ F, c i • expIccZeroLp T (μ i) : Lp ℂ 2 (volume.restrict (Set.Icc 0 T))) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Icc 0 T)]
      fun t : ℝ ↦ ∑ i ∈ F, c i * Complex.exp (-Complex.I * (μ i : ℂ) * (t : ℂ)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Icc 0 T))] with t ht; simpa using ht
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • expIccZeroLp T (μ a))
      (∑ i ∈ s, c i • expIccZeroLp T (μ i)), Lp.coeFn_smul (c a) (expIccZeroLp T (μ a)),
      coeFn_expIccZeroLp T (μ a), ih] with t hadd hsmul hexp hih
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hexp, hih]

/-- Interval-integral formula for `‖∑ i ∈ F, c i • expIccZeroLp T (μ i)‖ ^ 2` when `0 ≤ T`. -/
theorem norm_sum_expIccZeroLp_sq_eq_intervalIntegral {ι : Type*} {T : ℝ} (hT : 0 ≤ T)
    (μ : ι → ℝ) (F : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ F, c i • expIccZeroLp T (μ i)‖ ^ 2 =
      ∫ t in (0 : ℝ)..T,
        ‖∑ i ∈ F, c i * Complex.exp (-Complex.I * (μ i : ℂ) * (t : ℂ))‖ ^ 2 := by
  rw [norm_lp_iccZero_sq_eq_intervalIntegral hT, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sum_expIccZeroLp T μ F c] with t ht; rw [ht]

end ExpIccZero

/-! ### Cosine-kernel estimates, separated Bessel bound, and Ingham's theorem -/

section ClassicalIngham

/-- Uniform finite-sum upper synthesis bound on `L²([0, T], ℂ)` for any `δ`-separated real
frequency family (`0 < T`, `0 < δ`): with `L = 2 * T + 4 * π / δ`,
`‖∑ i ∈ F, c i • expIccZeroLp T (μ i)‖ ^ 2 ≤ (4 * √2 * L / π) * ∑ i ∈ F, ‖c i‖ ^ 2`. -/
theorem norm_sum_expIccZeroLp_sq_le_of_sep {ι : Type*} {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    {μ : ι → ℝ} (hsep : ∀ i j : ι, i ≠ j → δ ≤ |μ i - μ j|) (F : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ F, c i • expIccZeroLp T (μ i)‖ ^ 2 ≤
      (4 * √2 * (2 * T + 4 * Real.pi / δ) / Real.pi) * ∑ i ∈ F, ‖c i‖ ^ 2 := by
  have hpi := Real.pi_pos; set L : ℝ := 2 * T + 4 * Real.pi / δ
  have h4 : 0 < 4 * Real.pi / δ := by positivity
  have hL : 2 * Real.pi / δ < L := by
    dsimp [L]; rw [show 4 * Real.pi / δ = 2 * Real.pi / δ + 2 * Real.pi / δ by ring]
    linarith [show 0 < 2 * Real.pi / δ by positivity]
  have hTL : T ≤ L := by dsimp [L]; linarith
  have h2T : 2 * T ≤ L := by dsimp [L]; linarith
  have hcos : ∀ t ∈ Set.Icc (-T / 2) (T / 2), √2 / 2 ≤ Real.cos (Real.pi * t / L) := fun t ht ↦ by
    have ht_abs : |t| ≤ T / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have habs : |Real.pi * t / L| ≤ Real.pi / 4 := by
      rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by linarith : 0 < L)]
      calc Real.pi * |t| / L ≤ Real.pi * (T / 2) / L :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_abs hpi.le) (by linarith)
        _ ≤ Real.pi * (T / 2) / (2 * T) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2T
        _ = Real.pi / 4 := by field_simp [hT.ne']; ring
    have hc := Real.antitoneOn_cos
      ⟨abs_nonneg _, by linarith⟩ ⟨by positivity, by linarith⟩ habs
    rw [Real.cos_abs, Real.cos_pi_div_four] at hc; exact hc
  have hup := ingham_upper_bound_finset_of_cos_le (U := ℂ) (a := 0) (τ := T) (δ := δ) (L := L)
    (c_cos := √2 / 2) (s := fun i ↦ -μ i) F hδ hT hL hTL (by positivity) hcos
    (fun i _ j _ hij ↦ by rw [neg_sub_neg, abs_sub_comm]; exact hsep i j hij) c
  have hconst : 4 * L / (Real.pi * (√2 / 2)) = 4 * √2 * L / Real.pi := by
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrt : √2 ≠ 0 := by positivity
    field_simp [hpi.ne', hrt]; nlinarith [hsq]
  rw [norm_sum_expIccZeroLp_sq_eq_intervalIntegral hT.le]
  refine (le_of_eq ?_).trans (hup.trans_eq (by rw [hconst]))
  rw [zero_add]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring

/-- Any `δ`-separated real frequency family (`0 < T`, `0 < δ`) generates a
`(4 * √2 * (2 * T + 4 * π / δ) / π)`-Bessel family in `L²([0, T], ℂ)`. -/
theorem isBesselFamily_expIccZeroLp_of_sep {ι : Type*} {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    {μ : ι → ℝ} (hsep : ∀ i j : ι, i ≠ j → δ ≤ |μ i - μ j|) :
    InnerProductSpace.IsBesselFamily ℂ (fun i ↦ expIccZeroLp T (μ i))
      (4 * √2 * (2 * T + 4 * Real.pi / δ) / Real.pi) := by
  set B : ℝ := 4 * √2 * (2 * T + 4 * Real.pi / δ) / Real.pi
  have hB_pos : 0 < B := by have := Real.pi_pos; dsimp [B]; positivity
  rw [← Real.sq_sqrt hB_pos.le]
  refine InnerProductSpace.isBesselFamily_of_finset_synthesis_bound fun F c ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact (Real.sqrt_le_sqrt (norm_sum_expIccZeroLp_sq_le_of_sep hT hδ hsep F c)).trans_eq
    (Real.sqrt_mul hB_pos.le _)

/-- Every frequency family with `0 < freqGap μ` admits a uniform positive separation `δ > 0`. -/
theorem exists_pos_sep_of_freqGap_pos {ι : Type*} {μ : ι → ℝ} (hγ : 0 < freqGap μ) :
    ∃ δ > 0, ∀ i j : ι, i ≠ j → δ ≤ |μ i - μ j| := by
  by_cases htop : freqGap μ = ⊤
  · refine ⟨1, zero_lt_one, ofReal_le_freqGap_iff.mp ?_⟩; rw [htop]; exact le_top
  · exact ⟨(freqGap μ).toReal, ENNReal.toReal_pos hγ.ne' htop,
      ofReal_le_freqGap_iff.mp (ENNReal.ofReal_toReal htop).le⟩

/-- Every frequency family with `0 < freqGap μ` generates a Bessel family on `L²([0, T], ℂ)` for
every `0 < T`. -/
theorem exists_isBesselFamily_expIccZeroLp_of_freqGap_pos {ι : Type*} {T : ℝ} (hT : 0 < T)
    {μ : ι → ℝ} (hγ : 0 < freqGap μ) :
    ∃ B > 0, InnerProductSpace.IsBesselFamily ℂ (fun i ↦ expIccZeroLp T (μ i)) B := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_sep_of_freqGap_pos hγ
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨4 * √2 * (2 * T + 4 * Real.pi / δ) / Real.pi, by positivity,
    isBesselFamily_expIccZeroLp_of_sep hT hδ hsep⟩

/-- **Classical Ingham theorem (explicit constant form)**: if `0 < T`, `2 * π < T * γ₀`, and
`γ₀ ≤ |μ i - μ j|` for all `i ≠ j`, then `fun i ↦ expIccZeroLp T (μ i)` is a Riesz sequence in
`L²([0, T], ℂ)` with explicit lower Riesz constant
`(2 * T / π) * (1 - (2 * π / (T * γ₀)) ^ 2)`. -/
theorem exists_isRieszSequence_expIccZeroLp_explicit {ι : Type*} {T γ₀ : ℝ} (hT : 0 < T)
    {μ : ι → ℝ} (hsep : ∀ i j : ι, i ≠ j → γ₀ ≤ |μ i - μ j|) (hgap : 2 * Real.pi < T * γ₀) :
    ∃ B : ℝ, InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expIccZeroLp T (μ i))
      ((2 * T / Real.pi) * (1 - (2 * Real.pi / (T * γ₀)) ^ 2)) B := by
  have hpi := Real.pi_pos
  have hγ₀_pos : 0 < γ₀ := pos_of_mul_pos_right (by linarith) hT.le
  have hT_div : 2 * Real.pi / γ₀ < T := (div_lt_iff₀ hγ₀_pos).mpr hgap
  set A : ℝ := (2 * T / Real.pi) * (1 - (2 * Real.pi / (T * γ₀)) ^ 2)
  set B : ℝ := 4 * √2 * (2 * T + 4 * Real.pi / γ₀) / Real.pi
  have hA_eq : A = inghamIntervalLowerConst T γ₀ := by
    rw [inghamIntervalLowerConst_def]; dsimp [A]; ring
  have hA_pos : 0 < A := hA_eq ▸ inghamIntervalLowerConst_pos hγ₀_pos hT_div
  have hAB : A ≤ B := by
    have hA_le : A ≤ 2 * T / Real.pi :=
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (2 * Real.pi / (T * γ₀))])
        (by positivity)).trans_eq (mul_one _)
    have hrt2_ge : (1 : ℝ) ≤ √2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
    exact hA_le.trans (div_le_div_of_nonneg_right
      (by nlinarith [show 0 ≤ 4 * Real.pi / γ₀ by positivity]) hpi.le)
  refine ⟨B, InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA_pos, hAB, fun F c ↦
    ⟨?_, norm_sum_expIccZeroLp_sq_le_of_sep hT hγ₀_pos hsep F c⟩⟩⟩
  have hlow := ingham_lower_bound_finset_of_sep (U := ℂ) (τ := T) (δ := γ₀) (s := fun i ↦ -μ i)
    0 F hγ₀_pos hT_div
    (fun i _ j _ hij ↦ by rw [neg_sub_neg, abs_sub_comm]; exact hsep i j hij) c
  rw [norm_sum_expIccZeroLp_sq_eq_intervalIntegral hT.le, hA_eq]
  refine hlow.trans_eq ?_
  rw [zero_add]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring

/-- **Classical Ingham theorem (`ℝ≥0∞` frequency-gap form)**: if `0 < T` and
`ENNReal.ofReal (2 * Real.pi) < freqGap μ * ENNReal.ofReal T`, then
`fun i ↦ expIccZeroLp T (μ i)` is a Riesz sequence in `L²([0, T], ℂ)`. -/
theorem exists_isRieszSequence_expIccZeroLp_of_freqGap {ι : Type*} {T : ℝ} (hT : 0 < T)
    {μ : ι → ℝ} (hgap : ENNReal.ofReal (2 * Real.pi) < freqGap μ * ENNReal.ofReal T) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expIccZeroLp T (μ i)) A B := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases htop : freqGap μ = ⊤
  · obtain ⟨B, hr⟩ := exists_isRieszSequence_expIccZeroLp_explicit (γ₀ := 4 * Real.pi / T) hT
      (ofReal_le_freqGap_iff.mp (by rw [htop]; exact le_top))
      (by rw [mul_div_cancel₀ _ hT.ne']; linarith)
    exact ⟨_, B, hr⟩
  · let γ₀ : ℝ := (freqGap μ).toReal
    have hsep : ∀ i j : ι, i ≠ j → γ₀ ≤ |μ i - μ j| :=
      ofReal_le_freqGap_iff.mp (ENNReal.ofReal_toReal htop).le
    have hprod : freqGap μ * ENNReal.ofReal T = ENNReal.ofReal (T * γ₀) := by
      calc freqGap μ * ENNReal.ofReal T
          = ENNReal.ofReal γ₀ * ENNReal.ofReal T := by dsimp [γ₀]; rw [ENNReal.ofReal_toReal htop]
        _ = ENNReal.ofReal (γ₀ * T) := (ENNReal.ofReal_mul' hT.le).symm
        _ = ENNReal.ofReal (T * γ₀) := by rw [mul_comm]
    rw [hprod] at hgap
    have hTγ_pos : 0 < T * γ₀ := by
      by_contra hle; push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hgap; exact not_lt_bot hgap
    obtain ⟨B, hr⟩ := exists_isRieszSequence_expIccZeroLp_explicit hT hsep
      ((ENNReal.ofReal_lt_ofReal_iff hTγ_pos).mp hgap)
    exact ⟨_, B, hr⟩

end ClassicalIngham

end Fourier
