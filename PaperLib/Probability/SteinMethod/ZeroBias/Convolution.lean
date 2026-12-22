module

public import PaperLib.Probability.SteinMethod.ZeroBias.Basic
public import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Finite-Index Convolution and Zero-Bias Mixture Decomposition

Finite-index additive convolution `MeasureTheory.Measure.piConv` of Borel measures on measurable
additive commutative monoids, its structural splitting and homomorphism pushforward properties, and
Goldstein and Reinert's variance-weighted mixture identity for the zero-bias distribution of
independent centered sums.

## Main declarations

* `MeasureTheory.Measure.piConv`: finite-index additive convolution
  `(Measure.pi μ).map (fun x ↦ ∑ i, x i)`.
* `MeasureTheory.Measure.piConv_def`, `MeasureTheory.Measure.isProbabilityMeasure_piConv`,
  `MeasureTheory.Measure.piConv_of_isEmpty`, `MeasureTheory.Measure.piConv_dirac`,
  `MeasureTheory.Measure.piConv_dirac_fin_two`, `MeasureTheory.Measure.piConv_eq_conv_compl`,
  `MeasureTheory.Measure.piConv_const_eq_convolutionPower`,
  `MeasureTheory.Measure.map_piConv_addMonoidHom`: definitional, probability, empty, Dirac witness,
  single-index splitting, constant-family convolution-power, and additive-homomorphism pushforward
  properties.
* `ProbabilityTheory.zeroBiasMeasure_piConv`: variance-weighted mixture decomposition of
  `zeroBiasMeasure (Measure.piConv μ)` for independent centered square-integrable summands.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory.Measure
/-- Finite-index additive convolution `(Measure.pi μ).map (fun x ↦ ∑ i, x i)` of a family
`μ : ι → Measure α` on a measurable additive commutative monoid. Using `[Finite ι]` avoids
`[DecidableEq ι]` in subtype reindexings such as `{j : ι // j ≠ i}`. -/
def piConv {ι α : Type*} [Finite ι] [MeasurableSpace α] [AddCommMonoid α]
    (μ : ι → Measure α) : Measure α :=
  let _ : Fintype ι := Fintype.ofFinite ι; (Measure.pi μ).map (fun x ↦ ∑ i, x i)

/-- Definitional formula for finite-index additive convolution `Measure.piConv` with an explicit
`Fintype` instance. -/
theorem piConv_def {ι α : Type*} [inst : Fintype ι] [MeasurableSpace α] [AddCommMonoid α]
    (μ : ι → Measure α) : piConv μ = (Measure.pi μ).map (fun x ↦ ∑ i, x i) := by
  have h : Fintype.ofFinite ι = inst := Subsingleton.elim _ _
  change (let _ : Fintype ι := Fintype.ofFinite ι; (Measure.pi μ).map (fun x ↦ ∑ i, x i)) = _
  rw [h]

/-- The finite-index convolution of probability measures is a probability measure. -/
instance isProbabilityMeasure_piConv {ι α : Type*} [Finite ι] [MeasurableSpace α]
    [AddCommMonoid α] [MeasurableAdd₂ α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (piConv μ) := by
  cases nonempty_fintype ι; rw [piConv_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

/-- Over an empty index type, `Measure.piConv` is `Measure.dirac 0`. -/
@[simp] theorem piConv_of_isEmpty {ι α : Type*} [Finite ι] [IsEmpty ι] [MeasurableSpace α]
    [AddCommMonoid α] (μ : ι → Measure α) : piConv μ = Measure.dirac 0 := by
  cases nonempty_fintype ι; have h : (fun x : ι → α ↦ ∑ i, x i) = fun _ ↦ 0 := by ext; simp
  rw [piConv_def, Measure.pi_of_empty, h, Measure.map_dirac' measurable_const]

/-- The finite-index convolution of Dirac point masses is the Dirac mass at their sum. -/
theorem piConv_dirac {ι α : Type*} [Fintype ι] [MeasurableSpace α] [AddCommMonoid α]
    [MeasurableAdd₂ α] (a : ι → α) :
    piConv (fun i ↦ Measure.dirac (a i)) = Measure.dirac (∑ i, a i) := by
  have hpi : Measure.pi (fun i ↦ Measure.dirac (a i)) = Measure.dirac a :=
    Measure.pi_eq fun s hs ↦ by
      rw [Measure.dirac_apply' a (MeasurableSet.univ_pi hs)]
      by_cases ha : a ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem ha]
        have hmem : ∀ i : ι, a i ∈ s i := fun i ↦ ha i (Set.mem_univ i)
        simp [Measure.dirac_apply' _ (hs _), hmem]
      · rw [Set.indicator_of_notMem ha]
        simp only [Set.mem_univ_pi, not_forall] at ha
        obtain ⟨i₀, hi₀⟩ := ha
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀])).symm
  rw [piConv_def, hpi, Measure.map_dirac' (by fun_prop)]

/-- Concrete `[Nontrivial]` witness for `Measure.piConv`: convolving two Dirac masses on `ℝ`
indexed by `Fin 2` yields `Measure.dirac (a + b)`. -/
theorem piConv_dirac_fin_two (a b : ℝ) :
    piConv (fun i : Fin 2 ↦ Measure.dirac (![a, b] i)) = Measure.dirac (a + b) := by
  rw [piConv_dirac, Fin.sum_univ_two]
  rfl

private lemma measurePreserving_split_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [AddCommMonoid α] [MeasurableAdd₂ α] (μ : ι → Measure α) [∀ j, SigmaFinite (μ j)] (i : ι) :
    ∃ e : (ι → α) → α × α, MeasurePreserving e (Measure.pi μ)
      ((μ i).prod (piConv (fun j : {j : ι // j ≠ i} ↦ μ j))) ∧
      ∀ x, (e x).1 = x i ∧ ∑ j : ι, x j = (e x).1 + (e x).2 := by
  classical
  let _ : Unique {j : ι // j = i} :=
    { default := ⟨i, rfl⟩, uniq := fun ⟨j, hj⟩ ↦ Subtype.ext hj }
  have mp1 := measurePreserving_piEquivPiSubtypeProd μ (fun j : ι ↦ j = i)
  have mp2 : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : {j : ι // j = i} ↦ α))
      (@Measure.pi {j : ι // j = i} _ (Subtype.fintype fun j ↦ j = i) _ fun j ↦ μ j) (μ i) := by
    convert measurePreserving_piUnique (X := fun _ : {j : ι // j = i} ↦ α)
      (fun j : {j : ι // j = i} ↦ μ j)
  let sumRest : ({j : ι // j ≠ i} → α) → α := fun y ↦ ∑ j, y j
  have mp_rest : MeasurePreserving sumRest (Measure.pi fun j : {j : ι // j ≠ i} ↦ μ j)
      (piConv (fun j : {j : ι // j ≠ i} ↦ μ j)) :=
    ⟨by dsimp only [sumRest]; fun_prop, (piConv_def _).symm⟩
  refine ⟨_, (mp2.prod mp_rest).comp mp1, fun x ↦ ⟨rfl, ?_⟩⟩
  change ∑ j : ι, x j = x i + ∑ j : {j : ι // j ≠ i}, x j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; congr 1
  exact Finset.sum_subtype (Finset.univ.erase i) (fun j ↦ by simp) x

/-- Splitting off index `i` expresses `Measure.piConv μ` as `μ i ∗ Measure.piConv (μ ∘ (↑))`. -/
theorem piConv_eq_conv_compl {ι α : Type*} [Finite ι] [MeasurableSpace α] [AddCommMonoid α]
    [MeasurableAdd₂ α] (μ : ι → Measure α) [∀ j, SigmaFinite (μ j)] (i : ι) :
    piConv μ = μ i ∗ piConv (fun j : {j : ι // j ≠ i} ↦ μ j) := by
  cases nonempty_fintype ι; obtain ⟨e, mpe, he⟩ := measurePreserving_split_pi μ i
  rw [piConv_def, Measure.conv, ← mpe.map_eq, Measure.map_map measurable_add mpe.measurable]
  congr 1; funext x; exact (he x).2

/-- For a constant family of probability measures, `Measure.piConv` agrees with
`Measure.convolutionPower`. -/
theorem piConv_const_eq_convolutionPower {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [AddCommMonoid α] [MeasurableAdd₂ α] (μ : Measure α) [IsProbabilityMeasure μ] :
    piConv (fun _ : ι ↦ μ) = μ.convolutionPower (Fintype.card ι) := by
  rw [piConv_def, map_sum_pi_eq_convolutionPower]

/-- Pushing `Measure.piConv μ` of probability measures forward along a measurable additive monoid
homomorphism maps each factor. -/
theorem map_piConv_addMonoidHom {ι α β : Type*} [Finite ι] [MeasurableSpace α] [MeasurableSpace β]
    [AddCommMonoid α] [AddCommMonoid β] [MeasurableAdd₂ α] [MeasurableAdd₂ β]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (L : α →+ β) (hL : Measurable L) :
    (piConv μ).map L = piConv (fun i ↦ (μ i).map L) := by
  cases nonempty_fintype ι
  have _ : ∀ i, IsProbabilityMeasure ((μ i).map L) := fun i ↦
    ⟨by rw [Measure.map_apply hL MeasurableSet.univ]; simp⟩
  rw [piConv_def, piConv_def, ← Measure.pi_map_pi (fun _ ↦ hL.aemeasurable),
    Measure.map_map hL (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; simp [Function.comp_apply]
end MeasureTheory.Measure

namespace ProbabilityTheory
/-! ### Independent-Sum Zero-Bias Mixture Identity -/
section IndependentSums
private lemma abs_sub_apply_zero_le_of_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ}
    (hB : ∀ x, |deriv f x| ≤ B) (x : ℝ) : |f x - f 0| ≤ max 0 B * |x| := by
  set L : ℝ≥0 := ⟨max 0 B, le_max_left 0 B⟩
  have hlip : LipschitzWith L f := lipschitzWith_of_nnNorm_deriv_le hf.differentiable_one fun w ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact (hB w).trans (le_max_right 0 B)
  have hd := hlip.dist_le_mul x 0; rwa [Real.dist_eq, Real.dist_eq, sub_zero] at hd

private lemma eq_dirac_zero_of_integral_sq_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hv : ∫ x, x ^ 2 ∂μ = 0) : μ = Measure.dirac 0 := by
  have hae : ∀ᵐ x ∂μ, x = 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x : ℝ ↦ sq_nonneg x)
      h2.integrable_sq).mp hv] with x hx using sq_eq_zero_iff.mp hx
  simpa [Measure.map_const] using (Measure.map_congr hae : μ.map id = μ.map fun _ ↦ (0 : ℝ))

private lemma memLp_two_piConv {ι : Type*} [Finite ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h2 : ∀ i, MemLp id 2 (μ i)) :
    MemLp id 2 (Measure.piConv μ) := by
  cases nonempty_fintype ι
  rw [Measure.piConv_def, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  exact (memLp_finsetSum' Finset.univ fun i _ ↦
    (h2 i).comp_measurePreserving (MeasureTheory.measurePreserving_eval μ i)).congr_norm
    (by fun_prop) (ae_of_all _ fun x ↦ by simp)

private lemma integral_id_piConv_eq_zero {ι : Type*} [Finite ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h2 : ∀ i, MemLp id 2 (μ i))
    (hm : ∀ i, ∫ x, x ∂μ i = 0) : ∫ s, s ∂Measure.piConv μ = 0 := by
  cases nonempty_fintype ι
  have hcoord : ∀ i, Integrable (fun x : ι → ℝ ↦ x i) (Measure.pi μ) := fun i ↦
    ((h2 i).comp_measurePreserving (MeasureTheory.measurePreserving_eval μ i)).integrable one_le_two
  rw [Measure.piConv_def, integral_map (by fun_prop) (by fun_prop),
    integral_finsetSum Finset.univ fun i _ ↦ hcoord i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; have hi := hm i
  rwa [← (MeasureTheory.measurePreserving_eval μ i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)] at hi

private lemma integral_sq_piConv {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h2 : ∀ i, MemLp id 2 (μ i))
    (hm : ∀ i, ∫ x, x ∂μ i = 0) : ∫ s, s ^ 2 ∂Measure.piConv μ = ∑ i, ∫ x, x ^ 2 ∂μ i := by
  have hvarS : variance id (Measure.piConv μ) = ∫ s, s ^ 2 ∂Measure.piConv μ := by
    rw [variance_eq_sub (memLp_two_piConv h2)]; simp [integral_id_piConv_eq_zero h2 hm]
  rw [← hvarS, Measure.piConv_def, variance_id_map (by fun_prop)]
  have hindep := iIndepFun_pi (μ := μ) (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  have hcoord : ∀ i, MemLp (fun x : ι → ℝ ↦ x i) 2 (Measure.pi μ) := fun i ↦
    (h2 i).comp_measurePreserving (MeasureTheory.measurePreserving_eval μ i)
  have heq : (fun x : ι → ℝ ↦ ∑ i, x i) = ∑ i : ι, (fun x : ι → ℝ ↦ x i) := by ext x; simp
  rw [heq, IndepFun.variance_sum (fun i _ ↦ hcoord i) (fun i _ j _ hij ↦ hindep.indepFun hij)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvari : variance id (μ i) = ∫ x, x ^ 2 ∂μ i := by rw [variance_eq_sub (h2 i)]; simp [hm i]
  rw [← hvari, ← (MeasureTheory.measurePreserving_eval μ i).map_eq,
    variance_id_map (measurable_pi_apply i).aemeasurable]

/-- **Variance-Weighted Mixture Identity for Independent Centered Sums**: for finitely many
centered square-integrable Borel probability measures `(μ i)_{i : ι}` on `ℝ` with positive total
variance `∑ j, ∫ x, x ^ 2 ∂μ j > 0`, the zero-bias measure of `Measure.piConv μ` is the
variance-weighted mixture of `zeroBiasMeasure (μ i) ∗ Measure.piConv (fun j : {j // j ≠ i} ↦ μ j)`.
-/
theorem zeroBiasMeasure_piConv {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h2 : ∀ i, MemLp id 2 (μ i))
    (hm : ∀ i, ∫ x, x ∂μ i = 0) (hv : 0 < ∑ i, ∫ x, x ^ 2 ∂μ i) :
    zeroBiasMeasure (Measure.piConv μ) =
      ∑ i, ENNReal.ofReal ((∫ x, x ^ 2 ∂μ i) / (∑ j, ∫ x, x ^ 2 ∂μ j)) •
        (zeroBiasMeasure (μ i) ∗ Measure.piConv (fun j : {j : ι // j ≠ i} ↦ μ j)) := by
  classical
  set σsq : ℝ := ∑ j, ∫ x, x ^ 2 ∂μ j
  let νi : ι → Measure ℝ := fun i ↦
    zeroBiasMeasure (μ i) ∗ Measure.piConv (fun j : {j : ι // j ≠ i} ↦ μ j)
  let w : ι → ℝ := fun i ↦ (∫ x, x ^ 2 ∂μ i) / σsq
  let ν : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • νi i
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (integral_nonneg fun x ↦ sq_nonneg x) hv.le
  have hSvar : ∫ s, s ^ 2 ∂Measure.piConv μ = σsq := integral_sq_piConv h2 hm
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩; dsimp only [ν]; simp only [sum_apply]
    have hterm : ∀ i : ι, (ENNReal.ofReal (w i) • νi i) univ = ENNReal.ofReal (w i) := fun i ↦ by
      rw [smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le (integral_nonneg (μ := μ i) fun x : ℝ ↦ sq_nonneg x) with h0 | hpos
      · have hw0 : w i = 0 := by simp [w, ← h0]
        rw [hw0, ENNReal.ofReal_zero, zero_mul]
      · have _ : IsProbabilityMeasure (zeroBiasMeasure (μ i)) :=
          isProbabilityMeasure_zeroBiasMeasure (h2 i) (hm i) hpos
        have _ : IsProbabilityMeasure (νi i) := by dsimp only [νi]; infer_instance
        rw [measure_univ, mul_one]
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn i]
    have hsum_w : ∑ i : ι, w i = 1 := by dsimp only [w]; rw [← Finset.sum_div, div_self hv.ne']
    rw [hsum_w, ENNReal.ofReal_one]
  suffices IsZeroBiasMeasure (Measure.piConv μ) ν from this.eq_zeroBiasMeasure.symm
  rw [isZeroBiasMeasure_iff]
  refine ⟨inferInstance, hν_prob, memLp_two_piConv h2, integral_id_piConv_eq_zero h2 hm,
    hSvar ▸ hv, ?_⟩
  rintro f hf ⟨B, hB⟩; rw [hSvar]
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hmul_f : AEStronglyMeasurable (fun s : ℝ ↦ s * f s) (Measure.piConv μ) :=
    (continuous_id.mul hf.continuous).aestronglyMeasurable
  rw [Measure.piConv_def] at hmul_f ⊢; rw [integral_map (by fun_prop) hmul_f]
  have hcoord2 : ∀ i, MemLp (fun x : ι → ℝ ↦ x i) 2 (Measure.pi μ) := fun i ↦
    (h2 i).comp_measurePreserving (MeasureTheory.measurePreserving_eval μ i)
  have hsum2 : MemLp (fun x : ι → ℝ ↦ ∑ j, x j) 2 (Measure.pi μ) :=
    (memLp_finsetSum' Finset.univ fun j _ ↦ hcoord2 j).congr_norm
      (by fun_prop) (ae_of_all _ fun x ↦ by simp)
  have hfS2 : MemLp (fun x : ι → ℝ ↦ f (∑ j, x j)) 2 (Measure.pi μ) := by
    refine ((memLp_const |f 0|).add (hsum2.norm.const_mul (max 0 B))).mono'
      (hf.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (f (∑ j, x j)) (f 0),
      abs_sub_apply_zero_le_of_deriv_le hf hB (∑ j, x j)]
  have hterm_int : ∀ i : ι, Integrable (fun x : ι → ℝ ↦ x i * f (∑ j, x j)) (Measure.pi μ) :=
    fun i ↦ (hcoord2 i).integrable_mul hfS2
  simp_rw [Finset.sum_mul]; rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  have hdf_νi : ∀ i, Integrable (deriv f) (ENNReal.ofReal (w i) • νi i) := fun i ↦ by
    rcases eq_or_lt_of_le (integral_nonneg (μ := μ i) fun x : ℝ ↦ sq_nonneg x) with h0 | hpos
    · have hw0 : w i = 0 := by simp [w, ← h0]
      simp [hw0]
    · have _ : IsProbabilityMeasure (zeroBiasMeasure (μ i)) :=
        isProbabilityMeasure_zeroBiasMeasure (h2 i) (hm i) hpos
      have _ : IsProbabilityMeasure (νi i) := by dsimp only [νi]; infer_instance
      exact (Integrable.of_bound hdf_cont.aestronglyMeasurable B
        (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hB z)).smul_measure
        ENNReal.ofReal_ne_top
  rw [show ν = ∑ i : ι, ENNReal.ofReal (w i) • νi i from rfl,
    integral_finsetSum_measure fun i _ ↦ hdf_νi i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw_nn i), smul_eq_mul, ← mul_assoc,
    show σsq * w i = ∫ x, x ^ 2 ∂μ i from mul_div_cancel₀ _ hv.ne']
  let ρ_i : Measure ℝ := Measure.piConv (fun j : {j : ι // j ≠ i} ↦ μ j)
  obtain ⟨e, mpe, he⟩ := Measure.measurePreserving_split_pi μ i
  have hp_cont : Continuous (fun p : ℝ × ℝ ↦ p.1 * f (p.1 + p.2)) :=
    continuous_fst.mul (hf.continuous.comp (continuous_fst.add continuous_snd))
  have hsplit_int : ∫ x, x i * f (∑ j, x j) ∂Measure.pi μ =
      ∫ p, p.1 * f (p.1 + p.2) ∂(μ i).prod ρ_i := by
    rw [← mpe.map_eq, integral_map mpe.measurable.aemeasurable hp_cont.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [(he x).2, (he x).1])
  rw [hsplit_int]
  rcases eq_or_lt_of_le (integral_nonneg (μ := μ i) fun x : ℝ ↦ sq_nonneg x) with h0 | hpos
  · rw [← h0, zero_mul, eq_dirac_zero_of_integral_sq_eq_zero (h2 i) h0.symm, Measure.dirac_prod,
      integral_map measurable_prodMk_left.aemeasurable hp_cont.aestronglyMeasurable]; simp
  · have _ : IsProbabilityMeasure (zeroBiasMeasure (μ i)) :=
      isProbabilityMeasure_zeroBiasMeasure (h2 i) (hm i) hpos
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ p.1 * f (p.1 + p.2)) ((μ i).prod ρ_i) := by
      have h1 : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 ((μ i).prod ρ_i) :=
        (h2 i).comp_measurePreserving (measurePreserving_fst (μ := μ i) (ν := ρ_i))
      have h2p : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 ((μ i).prod ρ_i) :=
        (memLp_two_piConv (fun j : {j : ι // j ≠ i} ↦ h2 j.val)).comp_measurePreserving
          (measurePreserving_snd (μ := μ i) (ν := ρ_i))
      have hfg : MemLp (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) 2 ((μ i).prod ρ_i) := by
        refine ((memLp_const |f 0|).add ((h1.add h2p).norm.const_mul (max 0 B))).mono'
          (hf.continuous.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [abs_sub_abs_le_abs_sub (f (p.1 + p.2)) (f 0),
          abs_sub_apply_zero_le_of_deriv_le hf hB (p.1 + p.2)]
      exact h1.integrable_mul hfg
    rw [integral_prod_symm _ hprod_int]
    have hzb_i := (isZeroBiasMeasure_iff.mp
      (isZeroBiasMeasure_zeroBiasMeasure (h2 i) (hm i) hpos)).2.2.2.2.2
    have hinner : ∀ s' : ℝ, ∫ x, x * f (x + s') ∂μ i =
        (∫ x, x ^ 2 ∂μ i) * ∫ y, deriv f (y + s') ∂zeroBiasMeasure (μ i) := fun s' ↦ by
      have hfs_d : ∀ x, HasDerivAt (fun u ↦ f (u + s')) (deriv f (x + s')) x := fun x ↦ by
        simpa [Function.comp_def] using (hf.differentiable_one (x + s')).hasDerivAt.comp x
          ((hasDerivAt_id x).add_const s')
      have hfs_der : deriv (fun u ↦ f (u + s')) = fun x ↦ deriv f (x + s') :=
        funext fun x ↦ (hfs_d x).deriv
      have hfs_c1 : ContDiff ℝ 1 (fun u ↦ f (u + s')) := contDiff_one_iff_deriv.mpr
        ⟨fun x ↦ (hfs_d x).differentiableAt, hfs_der ▸ hdf_cont.comp (by fun_prop)⟩
      simpa only [hfs_der] using hzb_i (fun u ↦ f (u + s')) hfs_c1
        ⟨B, fun x ↦ by rw [hfs_der]; exact hB (x + s')⟩
    simp_rw [hinner, integral_const_mul]; congr 1
    have hdf_prod : Integrable (fun p : ℝ × ℝ ↦ deriv f (p.1 + p.2))
        ((zeroBiasMeasure (μ i)).prod ρ_i) :=
      Integrable.of_bound (hdf_cont.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
        B (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hB (p.1 + p.2))
    rw [← integral_prod_symm _ hdf_prod]; dsimp only [νi, ρ_i]
    rw [Measure.conv, integral_map measurable_add.aemeasurable hdf_cont.aestronglyMeasurable]
end IndependentSums
end ProbabilityTheory
