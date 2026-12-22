module

public import PaperLib.Probability.Percolation.BernoulliProduct

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# Monotone Bernoulli Couplings, the Harris–FKG Inequality, and the Square-Root Trick

Building on `PaperLib.Probability.Percolation.BernoulliProduct`, this module establishes the
two-parameter monotone coupling and positive-correlation inequalities for Bernoulli product
probability measures on Boolean configuration spaces $\iota \to \mathrm{Bool}$:

1. **Monotone two-parameter couplings and stochastic monotonicity**: explicit two-site and product
   couplings `ProbabilityTheory.bernoulliPairCoupling` and
   `ProbabilityTheory.bernoulliMonotoneCoupling`, exact marginals over arbitrary index sets,
   measurability and unit mass of the global order event $\{(\omega, \omega') \mid \omega \le
   \omega'\}$ over countable index sets, and monotonicity of expectations and upper/lower event
   probabilities.
2. **Harris–FKG correlation inequalities and the square-root trick**: finite-volume functional
   Harris inequalities over `[Finite ι]`, countable infinite-volume Harris–FKG correlation
   inequalities via L\'evy's upward martingale convergence theorem, finite-union survival bounds,
   the Cox–Durrett / Harris $k$-th root bound, and nontrivial sharpness witnesses on
   `Fin 2 → Bool`.

## Main declarations

- `ProbabilityTheory.bernoulliPairCoupling`, `ProbabilityTheory.bernoulliMonotoneCoupling`,
  `ProbabilityTheory.measurableSet_le_prod_bool`,
  `ProbabilityTheory.bernoulliMonotoneCoupling_le_eq_one`,
  `ProbabilityTheory.ae_le_bernoulliMonotoneCoupling`,
  `ProbabilityTheory.integral_bernoulliProdMeasure_mono`,
  `ProbabilityTheory.bernoulliProdMeasure_mono_of_isUpperSet`: monotone coupling and stochastic
  monotonicity.
- `ProbabilityTheory.integral_mul_ge_bernoulliProdMeasure_of_monotone`,
  `ProbabilityTheory.bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet`,
  `ProbabilityTheory.prod_one_sub_le_one_sub_bernoulliProdMeasure_biUnion_of_isUpperSet`,
  `ProbabilityTheory.one_sub_rpow_le_sup'_bernoulliProdMeasure_of_isUpperSet`: functional Harris
  inequality, countable Harris–FKG inequality, and the square-root trick.

## References

* Hesam Nikpey, Jungyeol Kim, Xingran Chen, Saswati Sarkar, Shirin Saeedi Bidokhti, *Group
  Testing With Correlation Under Edge-Faulty Graphs*, arXiv:2202.02467 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal

/-! ### Monotone two-parameter coupling and stochastic monotonicity -/

section MonotoneCoupling

/-- Two-site monotone Bernoulli coupling measure on $\mathrm{Bool} \times \mathrm{Bool}$ assigning
mass $a$ to $(\mathrm{true}, \mathrm{true})$, $\max(b - a, 0)$ to $(\mathrm{false}, \mathrm{true})$,
and $1 - b$ to $(\mathrm{false}, \mathrm{false})$. -/
noncomputable def bernoulliPairCoupling (a b : unitInterval) : Measure (Bool × Bool) :=
  (toNNReal a : ℝ≥0∞) • Measure.dirac (true, true) +
    ENNReal.ofReal ((b : ℝ) - (a : ℝ)) • Measure.dirac (false, true) +
    (toNNReal (σ b) : ℝ≥0∞) • Measure.dirac (false, false)

/-- Definitional expansion of `bernoulliPairCoupling`. -/
theorem bernoulliPairCoupling_def (a b : unitInterval) :
    bernoulliPairCoupling a b =
      (toNNReal a : ℝ≥0∞) • Measure.dirac (true, true) +
        ENNReal.ofReal ((b : ℝ) - (a : ℝ)) • Measure.dirac (false, true) +
        (toNNReal (σ b) : ℝ≥0∞) • Measure.dirac (false, false) := rfl

/-- When $a \le b$, `bernoulliPairCoupling a b` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliPairCoupling {a b : unitInterval} (hab : a ≤ b) :
    IsProbabilityMeasure (bernoulliPairCoupling a b) := by
  constructor
  rw [bernoulliPairCoupling_def]
  simp only [add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  rw [ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, coe_toNNReal, coe_toNNReal, coe_symm_eq,
    ← ENNReal.ofReal_add a.property.1 (sub_nonneg.mpr hab'),
    ← ENNReal.ofReal_add (by linarith [a.property.1]) (sub_nonneg.mpr b.property.2)]
  ring_nf
  exact ENNReal.ofReal_one

private lemma map_fst_bernoulliPairCoupling {a b : unitInterval} (hab : a ≤ b) :
    (bernoulliPairCoupling a b).map Prod.fst = bernoulliMeasure true false a := by
  have hprob := isProbabilityMeasure_bernoulliPairCoupling hab
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  refine eq_bernoulliMeasure (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
    (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
  · have hsub : (Set.univ : Set (Bool × Bool)) ⊆ Prod.fst ⁻¹' s := by
      rintro ⟨x, _⟩ _; cases x; exacts [hf, ht]
    rw [Measure.map_apply measurable_fst hs, Set.eq_univ_of_univ_subset hsub, measure_univ]
  · rw [Measure.map_apply measurable_fst hs, bernoulliPairCoupling_def]; simp [ht, hf]
  · rw [Measure.map_apply measurable_fst hs, bernoulliPairCoupling_def]
    have htt : (Prod.fst ⁻¹' s : Set (Bool × Bool)).indicator 1 (true, true) = (0 : ℝ≥0∞) := by
      simp [ht]
    have hft : (Prod.fst ⁻¹' s : Set (Bool × Bool)).indicator 1 (false, true) = (1 : ℝ≥0∞) := by
      simp [hf]
    have hff : (Prod.fst ⁻¹' s : Set (Bool × Bool)).indicator 1 (false, false) = (1 : ℝ≥0∞) := by
      simp [hf]
    simp only [add_apply, smul_apply,
      Measure.dirac_apply' _ (hs.preimage measurable_fst), htt, hft, hff, smul_eq_mul, mul_zero,
      mul_one, zero_add]
    rw [ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, coe_toNNReal, coe_toNNReal, coe_symm_eq,
      coe_symm_eq, ← ENNReal.ofReal_add (sub_nonneg.mpr hab') (sub_nonneg.mpr b.property.2)]
    ring_nf
  · rw [Measure.map_apply measurable_fst hs, bernoulliPairCoupling_def]; simp [ht, hf]

private lemma map_snd_bernoulliPairCoupling {a b : unitInterval} (hab : a ≤ b) :
    (bernoulliPairCoupling a b).map Prod.snd = bernoulliMeasure true false b := by
  have hprob := isProbabilityMeasure_bernoulliPairCoupling hab
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  refine eq_bernoulliMeasure (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
    (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
  · have hsub : (Set.univ : Set (Bool × Bool)) ⊆ Prod.snd ⁻¹' s := by
      rintro ⟨_, y⟩ _; cases y; exacts [hf, ht]
    rw [Measure.map_apply measurable_snd hs, Set.eq_univ_of_univ_subset hsub, measure_univ]
  · rw [Measure.map_apply measurable_snd hs, bernoulliPairCoupling_def]
    have htt : (Prod.snd ⁻¹' s : Set (Bool × Bool)).indicator 1 (true, true) = (1 : ℝ≥0∞) := by
      simp [ht]
    have hft : (Prod.snd ⁻¹' s : Set (Bool × Bool)).indicator 1 (false, true) = (1 : ℝ≥0∞) := by
      simp [ht]
    have hff : (Prod.snd ⁻¹' s : Set (Bool × Bool)).indicator 1 (false, false) = (0 : ℝ≥0∞) := by
      simp [hf]
    simp only [add_apply, smul_apply,
      Measure.dirac_apply' _ (hs.preimage measurable_snd), htt, hft, hff, smul_eq_mul, mul_one,
      mul_zero, add_zero]
    rw [ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, coe_toNNReal, coe_toNNReal,
      ← ENNReal.ofReal_add a.property.1 (sub_nonneg.mpr hab')]
    ring_nf
  · rw [Measure.map_apply measurable_snd hs, bernoulliPairCoupling_def]; simp [ht, hf]
  · rw [Measure.map_apply measurable_snd hs, bernoulliPairCoupling_def]; simp [ht, hf]

/-- The monotone two-site coupling `bernoulliPairCoupling a b` assigns zero mass to the inverted
pair $(\mathrm{true}, \mathrm{false})$. -/
@[simp]
theorem bernoulliPairCoupling_true_false (a b : unitInterval) :
    bernoulliPairCoupling a b {(true, false)} = 0 := by
  simp [bernoulliPairCoupling_def]

/-- Product monotone coupling measure on
$(\iota \to \mathrm{Bool}) \times (\iota \to \mathrm{Bool})$
pushing $\bigotimes_{i \in \iota} \mathrm{bernoulliPairCoupling}(p_i, q_i)$ forward along
$z \mapsto (i \mapsto z_i.1,\, i \mapsto z_i.2)$. -/
noncomputable def bernoulliMonotoneCoupling {ι : Type*} (p q : ι → unitInterval) :
    Measure ((ι → Bool) × (ι → Bool)) :=
  (Measure.infinitePi (fun i ↦ bernoulliPairCoupling (p i) (q i))).map
    (fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2))

/-- Definitional expansion of `bernoulliMonotoneCoupling`. -/
theorem bernoulliMonotoneCoupling_def {ι : Type*} (p q : ι → unitInterval) :
    bernoulliMonotoneCoupling p q =
      (Measure.infinitePi (fun i ↦ bernoulliPairCoupling (p i) (q i))).map
        (fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) := rfl

private lemma measurable_unzipConfig {ι : Type*} :
    Measurable (fun z : ι → Bool × Bool ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) :=
  (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))

/-- Under pointwise dominance $p \le q$, `bernoulliMonotoneCoupling p q` is a probability measure
over any index set $\iota$. -/
theorem isProbabilityMeasure_bernoulliMonotoneCoupling {ι : Type*} {p q : ι → unitInterval}
    (hpq : p ≤ q) :
    IsProbabilityMeasure (bernoulliMonotoneCoupling p q) := by
  have hprob : ∀ i, IsProbabilityMeasure (bernoulliPairCoupling (p i) (q i)) :=
    fun i ↦ isProbabilityMeasure_bernoulliPairCoupling (hpq i)
  rw [bernoulliMonotoneCoupling_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_unzipConfig.aemeasurable).mpr inferInstance

/-- Under $p \le q$, the first marginal of `bernoulliMonotoneCoupling p q` is
`bernoulliProdMeasure p`. -/
theorem map_fst_bernoulliMonotoneCoupling {ι : Type*} {p q : ι → unitInterval} (hpq : p ≤ q) :
    (bernoulliMonotoneCoupling p q).map Prod.fst = bernoulliProdMeasure p := by
  have hprob : ∀ i, IsProbabilityMeasure (bernoulliPairCoupling (p i) (q i)) :=
    fun i ↦ isProbabilityMeasure_bernoulliPairCoupling (hpq i)
  rw [bernoulliMonotoneCoupling_def, bernoulliProdMeasure_def,
    Measure.map_map measurable_fst measurable_unzipConfig]
  have hcomp : Prod.fst ∘ (fun z : ι → Bool × Bool ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) =
      fun z i ↦ (z i).1 := rfl
  rw [hcomp, Measure.infinitePi_map_pi _ (fun _ ↦ measurable_fst)]
  congr with i
  rw [map_fst_bernoulliPairCoupling (hpq i)]

/-- Under $p \le q$, the second marginal of `bernoulliMonotoneCoupling p q` is
`bernoulliProdMeasure q`. -/
theorem map_snd_bernoulliMonotoneCoupling {ι : Type*} {p q : ι → unitInterval} (hpq : p ≤ q) :
    (bernoulliMonotoneCoupling p q).map Prod.snd = bernoulliProdMeasure q := by
  have hprob : ∀ i, IsProbabilityMeasure (bernoulliPairCoupling (p i) (q i)) :=
    fun i ↦ isProbabilityMeasure_bernoulliPairCoupling (hpq i)
  rw [bernoulliMonotoneCoupling_def, bernoulliProdMeasure_def,
    Measure.map_map measurable_snd measurable_unzipConfig]
  have hcomp : Prod.snd ∘ (fun z : ι → Bool × Bool ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) =
      fun z i ↦ (z i).2 := rfl
  rw [hcomp, Measure.infinitePi_map_pi _ (fun _ ↦ measurable_snd)]
  congr with i
  rw [map_snd_bernoulliPairCoupling (hpq i)]

/-- Over an arbitrary index set $\iota$, if $p \le q$ then at each coordinate $i \in \iota$ we have
$z.1(i) \le z.2(i)$ almost everywhere under `bernoulliMonotoneCoupling p q`. -/
theorem ae_le_eval_bernoulliMonotoneCoupling {ι : Type*} {p q : ι → unitInterval}
    (hpq : p ≤ q) (i : ι) :
    ∀ᵐ z ∂bernoulliMonotoneCoupling p q, z.1 i ≤ z.2 i := by
  have hprob : ∀ j, IsProbabilityMeasure (bernoulliPairCoupling (p j) (q j)) :=
    fun j ↦ isProbabilityMeasure_bernoulliPairCoupling (hpq j)
  rw [ae_iff]
  have hset : {z : (ι → Bool) × (ι → Bool) | ¬z.1 i ≤ z.2 i} =
      (fun z : (ι → Bool) × (ι → Bool) ↦ (z.1 i, z.2 i)) ⁻¹' {(true, false)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    cases z.1 i <;> cases z.2 i <;> decide
  have hm_coord : Measurable (fun z : (ι → Bool) × (ι → Bool) ↦ (z.1 i, z.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  rw [hset, bernoulliMonotoneCoupling_def,
    ← Measure.map_apply hm_coord (measurableSet_singleton (true, false)),
    Measure.map_map hm_coord measurable_unzipConfig]
  have hcomp : ((fun z : (ι → Bool) × (ι → Bool) ↦ (z.1 i, z.2 i)) ∘
      fun z : ι → Bool × Bool ↦ (fun j ↦ (z j).1, fun j ↦ (z j).2)) =
      fun z : ι → Bool × Bool ↦ z i := rfl
  rw [hcomp, Measure.infinitePi_map_eval, bernoulliPairCoupling_true_false]

/-- Over a countable index set $\iota$, the global order event
$\{(\omega, \omega') \mid \omega \le \omega'\}$ is measurable in the product $\sigma$-algebra on
$(\iota \to \mathrm{Bool}) \times (\iota \to \mathrm{Bool})$. -/
theorem measurableSet_le_prod_bool (ι : Type*) [Countable ι] :
    MeasurableSet {z : (ι → Bool) × (ι → Bool) | z.1 ≤ z.2} := by
  have heq : {z : (ι → Bool) × (ι → Bool) | z.1 ≤ z.2} =
      ⋂ i : ι, (fun z : (ι → Bool) × (ι → Bool) ↦ (z.1 i, z.2 i)) ⁻¹' {(true, false)}ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff, Prod.mk.injEq, Pi.le_def]
    refine forall_congr' fun i ↦ ?_
    cases z.1 i <;> cases z.2 i <;> decide
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton (true, false)).compl.preimage
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

/-- Over a countable index set $\iota$, if $p \le q$ then `bernoulliMonotoneCoupling p q` is
concentrated on ordered pairs $(\omega, \omega')$ satisfying $\omega \le \omega'$. -/
theorem ae_le_bernoulliMonotoneCoupling {ι : Type*} [Countable ι] {p q : ι → unitInterval}
    (hpq : p ≤ q) :
    ∀ᵐ z ∂bernoulliMonotoneCoupling p q, z.1 ≤ z.2 := by
  filter_upwards [ae_all_iff.mpr (ae_le_eval_bernoulliMonotoneCoupling hpq)] with z hz i using hz i

/-- Over a countable index set $\iota$, if $p \le q$ then `bernoulliMonotoneCoupling p q` assigns
mass $1$ to the global order event $\{(\omega, \omega') \mid \omega \le \omega'\}$. -/
theorem bernoulliMonotoneCoupling_le_eq_one {ι : Type*} [Countable ι] {p q : ι → unitInterval}
    (hpq : p ≤ q) :
    bernoulliMonotoneCoupling p q {z | z.1 ≤ z.2} = 1 := by
  have hprob := isProbabilityMeasure_bernoulliMonotoneCoupling hpq
  have h0 : bernoulliMonotoneCoupling p q {z | z.1 ≤ z.2}ᶜ = 0 :=
    ae_iff.mp (ae_le_bernoulliMonotoneCoupling hpq)
  rw [← compl_compl {z : (ι → Bool) × (ι → Bool) | z.1 ≤ z.2},
    prob_compl_eq_one_sub (measurableSet_le_prod_bool ι).compl, h0, tsub_zero]

/-- **Stochastic monotonicity of expectations**: over a countable index set $\iota$, if $p \le q$
and $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ is monotone and integrable under both
`bernoulliProdMeasure p` and `bernoulliProdMeasure q`, then
$\int f \, d\mathbb{P}_p \le \int f \, d\mathbb{P}_q$. -/
theorem integral_bernoulliProdMeasure_mono {ι : Type*} [Countable ι] {p q : ι → unitInterval}
    (hpq : p ≤ q) {f : (ι → Bool) → ℝ} (hf : Monotone f)
    (hfp : Integrable f (bernoulliProdMeasure p))
    (hfq : Integrable f (bernoulliProdMeasure q)) :
    ∫ ω, f ω ∂bernoulliProdMeasure p ≤ ∫ ω, f ω ∂bernoulliProdMeasure q := by
  have hp_eq := (map_fst_bernoulliMonotoneCoupling hpq).symm
  have hq_eq := (map_snd_bernoulliMonotoneCoupling hpq).symm
  have hfp' : Integrable (fun z : (ι → Bool) × (ι → Bool) ↦ f z.1)
      (bernoulliMonotoneCoupling p q) :=
    (integrable_map_measure (hp_eq ▸ hfp.aestronglyMeasurable) measurable_fst.aemeasurable).mp
      (hp_eq ▸ hfp)
  have hfq' : Integrable (fun z : (ι → Bool) × (ι → Bool) ↦ f z.2)
      (bernoulliMonotoneCoupling p q) :=
    (integrable_map_measure (hq_eq ▸ hfq.aestronglyMeasurable) measurable_snd.aemeasurable).mp
      (hq_eq ▸ hfq)
  have hp_int : ∫ ω, f ω ∂bernoulliProdMeasure p =
      ∫ z, f z.1 ∂bernoulliMonotoneCoupling p q := by
    conv_lhs => rw [hp_eq]
    exact integral_map measurable_fst.aemeasurable (hp_eq ▸ hfp.aestronglyMeasurable)
  have hq_int : ∫ ω, f ω ∂bernoulliProdMeasure q =
      ∫ z, f z.2 ∂bernoulliMonotoneCoupling p q := by
    conv_lhs => rw [hq_eq]
    exact integral_map measurable_snd.aemeasurable (hq_eq ▸ hfq.aestronglyMeasurable)
  rw [hp_int, hq_int]
  exact integral_mono_ae hfp' hfq' ((ae_le_bernoulliMonotoneCoupling hpq).mono fun _ hz ↦ hf hz)

/-- **Stochastic antitonicity of expectations**: over a countable index set $\iota$, if $p \le q$
and $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ is antitone and integrable under both
`bernoulliProdMeasure p` and `bernoulliProdMeasure q`, then
$\int f \, d\mathbb{P}_q \le \int f \, d\mathbb{P}_p$. -/
theorem integral_bernoulliProdMeasure_anti {ι : Type*} [Countable ι] {p q : ι → unitInterval}
    (hpq : p ≤ q) {f : (ι → Bool) → ℝ} (hf : Antitone f)
    (hfp : Integrable f (bernoulliProdMeasure p))
    (hfq : Integrable f (bernoulliProdMeasure q)) :
    ∫ ω, f ω ∂bernoulliProdMeasure q ≤ ∫ ω, f ω ∂bernoulliProdMeasure p := by
  have h := integral_bernoulliProdMeasure_mono hpq hf.neg hfp.neg hfq.neg
  simp only [integral_neg] at h
  linarith

private lemma monotone_indicator_one_of_isUpperSet {ι : Type*} {A : Set (ι → Bool)}
    (hA : IsUpperSet A) : Monotone (A.indicator (1 : (ι → Bool) → ℝ)) := by
  intro ω ω' hle
  by_cases hω : ω ∈ A
  · simp [hω, hA hle hω]
  · by_cases hω' : ω' ∈ A <;> simp [hω, hω']

/-- **Stochastic monotonicity for increasing events** (`ℝ`-valued). -/
theorem bernoulliProdMeasure_real_mono_of_isUpperSet {ι : Type*} [Countable ι]
    {p q : ι → unitInterval} (hpq : p ≤ q) {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (hmA : MeasurableSet A) :
    (bernoulliProdMeasure p).real A ≤ (bernoulliProdMeasure q).real A := by
  have hle := integral_bernoulliProdMeasure_mono hpq (monotone_indicator_one_of_isUpperSet hA)
    ((integrable_const 1).indicator hmA) ((integrable_const 1).indicator hmA)
  rwa [integral_indicator_one hmA, integral_indicator_one hmA] at hle

/-- **Stochastic monotonicity for increasing events** (`ℝ≥0∞`-valued). -/
theorem bernoulliProdMeasure_mono_of_isUpperSet {ι : Type*} [Countable ι]
    {p q : ι → unitInterval} (hpq : p ≤ q) {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (hmA : MeasurableSet A) :
    bernoulliProdMeasure p A ≤ bernoulliProdMeasure q A := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  exact bernoulliProdMeasure_real_mono_of_isUpperSet hpq hA hmA

/-- Homogeneous `ℝ`-valued stochastic monotonicity for increasing events. -/
theorem bernoulliHomMeasure_real_mono_of_isUpperSet {ι : Type*} [Countable ι]
    {p q : unitInterval} (hpq : p ≤ q) {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (hmA : MeasurableSet A) :
    (bernoulliHomMeasure ι p).real A ≤ (bernoulliHomMeasure ι q).real A :=
  bernoulliProdMeasure_real_mono_of_isUpperSet (fun _ ↦ hpq) hA hmA

/-- Homogeneous `ℝ≥0∞`-valued stochastic monotonicity for increasing events. -/
theorem bernoulliHomMeasure_mono_of_isUpperSet {ι : Type*} [Countable ι]
    {p q : unitInterval} (hpq : p ≤ q) {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (hmA : MeasurableSet A) :
    bernoulliHomMeasure ι p A ≤ bernoulliHomMeasure ι q A :=
  bernoulliProdMeasure_mono_of_isUpperSet (fun _ ↦ hpq) hA hmA

/-- **Stochastic antitonicity for decreasing events** (`ℝ`-valued). -/
theorem bernoulliProdMeasure_real_anti_of_isLowerSet {ι : Type*} [Countable ι]
    {p q : ι → unitInterval} (hpq : p ≤ q) {A : Set (ι → Bool)} (hA : IsLowerSet A)
    (hmA : MeasurableSet A) :
    (bernoulliProdMeasure q).real A ≤ (bernoulliProdMeasure p).real A := by
  have hle := bernoulliProdMeasure_real_mono_of_isUpperSet hpq hA.compl hmA.compl
  rw [probReal_compl_eq_one_sub hmA, probReal_compl_eq_one_sub hmA] at hle
  linarith

/-- **Stochastic antitonicity for decreasing events** (`ℝ≥0∞`-valued). -/
theorem bernoulliProdMeasure_anti_of_isLowerSet {ι : Type*} [Countable ι]
    {p q : ι → unitInterval} (hpq : p ≤ q) {A : Set (ι → Bool)} (hA : IsLowerSet A)
    (hmA : MeasurableSet A) :
    bernoulliProdMeasure q A ≤ bernoulliProdMeasure p A := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  exact bernoulliProdMeasure_real_anti_of_isLowerSet hpq hA hmA

end MonotoneCoupling

/-! ### Harris–FKG correlation inequality and the square-root trick -/

section HarrisFKG

private lemma bernoulliMeasure_cov_of_monotone (p : unitInterval) {u v : Bool → ℝ}
    (hu : Monotone u) (hv : Monotone v) :
    (∫ b, u b ∂bernoulliMeasure true false p) * (∫ b, v b ∂bernoulliMeasure true false p) ≤
      ∫ b, u b * v b ∂bernoulliMeasure true false p := by
  rw [integral_bernoulliMeasure, integral_bernoulliMeasure, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  have hp0 : 0 ≤ (p : ℝ) := p.property.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
  have huv : 0 ≤ (u true - u false) * (v true - v false) :=
    mul_nonneg (sub_nonneg.mpr (hu (by decide))) (sub_nonneg.mpr (hv (by decide)))
  have hdiff : ((p : ℝ) * (u true * v true) + (1 - (p : ℝ)) * (u false * v false)) -
      ((p : ℝ) * u true + (1 - (p : ℝ)) * u false) *
        ((p : ℝ) * v true + (1 - (p : ℝ)) * v false) =
      (p : ℝ) * (1 - (p : ℝ)) * ((u true - u false) * (v true - v false)) := by ring
  linarith [mul_nonneg (mul_nonneg hp0 hp1) huv]

private lemma integral_mul_ge_bernoulliProdMeasure_fin (n : ℕ) :
    ∀ (p : Fin n → unitInterval) {f g : (Fin n → Bool) → ℝ},
      Monotone f → Monotone g →
      (∫ ω, f ω ∂bernoulliProdMeasure p) * (∫ ω, g ω ∂bernoulliProdMeasure p) ≤
        ∫ ω, f ω * g ω ∂bernoulliProdMeasure p := by
  induction n with
  | zero =>
    intro p f g _ _
    have hp : p = 0 := Subsingleton.elim _ _
    subst hp
    rw [bernoulliProdMeasure_zero, integral_dirac, integral_dirac, integral_dirac]
  | succ n ih =>
    intro p f g hf hg
    let pHead : unitInterval := p 0
    let pTail : Fin n → unitInterval := fun i ↦ p i.succ
    let μOpt : Option (Fin n) → Measure Bool :=
      fun o ↦ bernoulliMeasure true false (Option.elim o pHead pTail)
    let splitFin : (Fin (n + 1) → Bool) → Bool × (Fin n → Bool) :=
      fun ω ↦ (ω 0, fun i ↦ ω i.succ)
    let joinFin : Bool × (Fin n → Bool) → (Fin (n + 1) → Bool) :=
      fun z ↦ Fin.cases z.1 (fun i ↦ z.2 i)
    have hsplit_meas : Measurable splitFin :=
      (measurable_pi_apply 0).prodMk (Measurable.of_eval fun i ↦ measurable_pi_apply i.succ)
    have hjoin_meas : Measurable joinFin := measurable_of_countable _
    have hjoin_split : joinFin ∘ splitFin = id := by
      ext ω j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [joinFin, splitFin]
    have hmap_split : (bernoulliProdMeasure p).map splitFin =
        (bernoulliMeasure true false pHead).prod (bernoulliProdMeasure pTail) := by
      have heq_p : bernoulliProdMeasure p =
          (Measure.infinitePi μOpt).map
            (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (finSuccEquiv n).symm) := by
        rw [bernoulliProdMeasure_def]
        refine (Measure.infinitePi_map_piCongrLeft
          (fun j ↦ bernoulliMeasure true false (p j)) (finSuccEquiv n).symm).symm.trans ?_
        congr 2 with o
        cases o <;> simp [μOpt, pHead, pTail]
      rw [heq_p, Measure.map_map hsplit_meas (MeasurableEquiv.measurable _)]
      have hcomp : splitFin ∘ MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (finSuccEquiv n).symm =
          fun x : Option (Fin n) → Bool ↦ (x none, fun i ↦ x (some i)) := by
        ext x <;> simp [splitFin, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      rw [hcomp, TauCeti.MeasureTheory.Measure.infinitePi_map_none_some, bernoulliProdMeasure_def]
      rfl
    have hmap_join :
        ((bernoulliMeasure true false pHead).prod (bernoulliProdMeasure pTail)).map joinFin =
          bernoulliProdMeasure p := by
      rw [← hmap_split, Measure.map_map hjoin_meas hsplit_meas, hjoin_split, Measure.map_id]
    have hjoin_mono : ∀ {a b : Bool} {x y : Fin n → Bool},
        a ≤ b → x ≤ y → joinFin (a, x) ≤ joinFin (b, y) := by
      intro a b x y hab hxy j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simpa [joinFin] using hab
      · simpa [joinFin] using hxy i
    have hint_eq : ∀ h : (Fin (n + 1) → Bool) → ℝ,
        ∫ ω, h ω ∂bernoulliProdMeasure p =
          ∫ b, (∫ x, h (joinFin (b, x)) ∂bernoulliProdMeasure pTail)
            ∂bernoulliMeasure true false pHead := by
      intro h
      rw [← hmap_join,
        integral_map hjoin_meas.aemeasurable Integrable.of_finite.aestronglyMeasurable,
        integral_prod _ Integrable.of_finite]
    let F : Bool → ℝ := fun b ↦ ∫ x, f (joinFin (b, x)) ∂bernoulliProdMeasure pTail
    let G : Bool → ℝ := fun b ↦ ∫ x, g (joinFin (b, x)) ∂bernoulliProdMeasure pTail
    have hF_mono : Monotone F := fun a b hab ↦
      integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ hf (hjoin_mono hab le_rfl)
    have hG_mono : Monotone G := fun a b hab ↦
      integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ hg (hjoin_mono hab le_rfl)
    calc
      (∫ ω, f ω ∂bernoulliProdMeasure p) * (∫ ω, g ω ∂bernoulliProdMeasure p)
        = (∫ b, F b ∂bernoulliMeasure true false pHead) *
            (∫ b, G b ∂bernoulliMeasure true false pHead) := by rw [hint_eq f, hint_eq g]
      _ ≤ ∫ b, F b * G b ∂bernoulliMeasure true false pHead :=
          bernoulliMeasure_cov_of_monotone pHead hF_mono hG_mono
      _ ≤ ∫ b, (∫ x, f (joinFin (b, x)) * g (joinFin (b, x)) ∂bernoulliProdMeasure pTail)
            ∂bernoulliMeasure true false pHead :=
          integral_mono Integrable.of_finite Integrable.of_finite fun b ↦
            ih pTail (fun _ _ hxy ↦ hf (hjoin_mono le_rfl hxy))
              (fun _ _ hxy ↦ hg (hjoin_mono le_rfl hxy))
      _ = ∫ ω, f ω * g ω ∂bernoulliProdMeasure p := (hint_eq (fun ω ↦ f ω * g ω)).symm

/-- **Finite-volume functional Harris inequality**: for a finite index type $\iota$, parameter
profile $p : \iota \to [0, 1]$, and monotone observables $f, g : (\iota \to \mathrm{Bool}) \to
\mathbb{R}$, $(\int f \, d\mathbb{P}_p)(\int g \, d\mathbb{P}_p) \le \int fg \, d\mathbb{P}_p$. -/
theorem integral_mul_ge_bernoulliProdMeasure_of_monotone {ι : Type*} [Finite ι]
    (p : ι → unitInterval) {f g : (ι → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∫ ω, f ω ∂bernoulliProdMeasure p) * (∫ ω, g ω ∂bernoulliProdMeasure p) ≤
      ∫ ω, f ω * g ω ∂bernoulliProdMeasure p := by
  cases nonempty_fintype ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let em : (Fin (Fintype.card ι) → Bool) ≃ᵐ (ι → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
  have hmap : (bernoulliProdMeasure (fun k ↦ p (e k))).map em = bernoulliProdMeasure p :=
    map_piCongrLeft_bernoulliProdMeasure p e
  have hem_mono : Monotone em := fun x y hxy i ↦ by
    simpa [em, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using hxy (e.symm i)
  have hint : ∀ h : (ι → Bool) → ℝ,
      ∫ ω, h ω ∂bernoulliProdMeasure p =
        ∫ z, h (em z) ∂bernoulliProdMeasure (fun k ↦ p (e k)) := fun h ↦ by
    rw [← hmap, integral_map em.measurable.aemeasurable Integrable.of_finite.aestronglyMeasurable]
  rw [hint f, hint g, hint (fun ω ↦ f ω * g ω)]
  exact integral_mul_ge_bernoulliProdMeasure_fin (Fintype.card ι) (fun k ↦ p (e k))
    (hf.comp hem_mono) (hg.comp hem_mono)

/-- **Finite-volume functional Harris inequality for antitone observables**. -/
theorem integral_mul_ge_bernoulliProdMeasure_of_antitone {ι : Type*} [Finite ι]
    (p : ι → unitInterval) {f g : (ι → Bool) → ℝ} (hf : Antitone f) (hg : Antitone g) :
    (∫ ω, f ω ∂bernoulliProdMeasure p) * (∫ ω, g ω ∂bernoulliProdMeasure p) ≤
      ∫ ω, f ω * g ω ∂bernoulliProdMeasure p := by
  have h := integral_mul_ge_bernoulliProdMeasure_of_monotone p hf.neg hg.neg
  simpa only [integral_neg, neg_mul_neg] using h

/-- **Finite-volume negative correlation inequality** for monotone and antitone observables. -/
theorem integral_mul_le_bernoulliProdMeasure_of_monotone_of_antitone {ι : Type*} [Finite ι]
    (p : ι → unitInterval) {f g : (ι → Bool) → ℝ} (hf : Monotone f) (hg : Antitone g) :
    ∫ ω, f ω * g ω ∂bernoulliProdMeasure p ≤
      (∫ ω, f ω ∂bernoulliProdMeasure p) * (∫ ω, g ω ∂bernoulliProdMeasure p) := by
  have h := integral_mul_ge_bernoulliProdMeasure_of_monotone p hf hg.neg
  simp only [mul_neg, integral_neg] at h
  linarith

private noncomputable def natSplice (n : ℕ) (x : Fin n → Bool) (y : ℕ → Bool) : ℕ → Bool :=
  fun k ↦ if hk : k < n then x ⟨k, hk⟩ else y (k - n)

private lemma measurable_natSplice (n : ℕ) :
    Measurable (fun z : (Fin n → Bool) × (ℕ → Bool) ↦ natSplice n z.1 z.2) := by
  refine Measurable.of_eval fun k ↦ ?_
  by_cases hk : k < n
  · have heq : (fun z : (Fin n → Bool) × (ℕ → Bool) ↦ natSplice n z.1 z.2 k) =
        fun z ↦ z.1 ⟨k, hk⟩ := by ext z; simp [natSplice, hk]
    rw [heq]; exact (measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_fst
  · have heq : (fun z : (Fin n → Bool) × (ℕ → Bool) ↦ natSplice n z.1 z.2 k) =
        fun z ↦ z.2 (k - n) := by ext z; simp [natSplice, hk]
    rw [heq]; exact (measurable_pi_apply (k - n)).comp measurable_snd

private lemma natSplice_mono (n : ℕ) {x x' : Fin n → Bool} {y y' : ℕ → Bool}
    (hx : x ≤ x') (hy : y ≤ y') : natSplice n x y ≤ natSplice n x' y' := by
  intro k
  by_cases hk : k < n
  · simpa [natSplice, hk] using hx ⟨k, hk⟩
  · simpa [natSplice, hk] using hy (k - n)

private lemma map_prefix_shift_bernoulliProdMeasure (p : ℕ → unitInterval) (n : ℕ) :
    (bernoulliProdMeasure p).map
        (fun ω : ℕ → Bool ↦ (fun i : Fin n ↦ ω i, fun m : ℕ ↦ ω (n + m))) =
      (bernoulliProdMeasure (fun i : Fin n ↦ p i)).prod
        (bernoulliProdMeasure (fun m : ℕ ↦ p (n + m))) := by
  rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def, bernoulliProdMeasure_def]
  have hdisj : Disjoint (Set.range (fun i : Fin n ↦ (i : ℕ))) (Set.range (fun m : ℕ ↦ n + m)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨m, hm⟩
    exact (lt_of_lt_of_le i.isLt (Nat.le_add_right n m)).ne hm.symm
  rw [TauCeti.Probability.infinitePi_map_pair_comp _ (add_right_injective n) hdisj,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]

private lemma integrable_natSplice_slice (p : ℕ → unitInterval) (n : ℕ) {f : (ℕ → Bool) → ℝ}
    (hf : Measurable f) (hf_bdd : ∀ ω, |f ω| ≤ 1) (x : Fin n → Bool) :
    Integrable (fun y ↦ f (natSplice n x y)) (bernoulliProdMeasure (fun m ↦ p (n + m))) := by
  have hm : Measurable (fun y ↦ f (natSplice n x y)) :=
    hf.comp ((measurable_natSplice n).comp (measurable_const.prodMk measurable_id))
  exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hf_bdd _)

private lemma norm_integral_natSplice_le_one (p : ℕ → unitInterval) (n : ℕ) {f : (ℕ → Bool) → ℝ}
    (hf : Measurable f) (hf_bdd : ∀ ω, |f ω| ≤ 1) (x : Fin n → Bool) :
    |∫ y, f (natSplice n x y) ∂bernoulliProdMeasure (fun m ↦ p (n + m))| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ y, f (natSplice n x y) ∂bernoulliProdMeasure (fun m ↦ p (n + m))‖
      ≤ ∫ y, ‖f (natSplice n x y)‖ ∂bernoulliProdMeasure (fun m ↦ p (n + m)) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _, (1 : ℝ) ∂bernoulliProdMeasure (fun m ↦ p (n + m)) :=
        integral_mono (integrable_natSplice_slice p n hf hf_bdd x).norm (integrable_const 1)
          fun y ↦ by simpa only [Real.norm_eq_abs] using hf_bdd _
    _ = 1 := by simp

private lemma condExp_natPrefix_ae_eq (p : ℕ → unitInterval) (n : ℕ) {f : (ℕ → Bool) → ℝ}
    (hf : Measurable f) (hf_bdd : ∀ ω, |f ω| ≤ 1) :
    (bernoulliProdMeasure p)[f |
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ fun i : Fin n ↦ ω i) MeasurableSpace.pi] =ᵐ[
        bernoulliProdMeasure p]
      fun ω ↦ ∫ y, f (natSplice n (fun i : Fin n ↦ ω i) y)
        ∂bernoulliProdMeasure (fun m : ℕ ↦ p (n + m)) := by
  let πn : (ℕ → Bool) → (Fin n → Bool) := fun ω i ↦ ω i
  let τn : (ℕ → Bool) → (ℕ → Bool) := fun ω m ↦ ω (n + m)
  have hπn : Measurable πn := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hmn_le : MeasurableSpace.comap πn MeasurableSpace.pi ≤ MeasurableSpace.pi := hπn.comap_le
  let μTail := bernoulliProdMeasure (fun m : ℕ ↦ p (n + m))
  let μHead := bernoulliProdMeasure (fun i : Fin n ↦ p i)
  let gHead : (Fin n → Bool) → ℝ := fun x ↦ ∫ y, f (natSplice n x y) ∂μTail
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap πn MeasurableSpace.pi]
      (fun ω ↦ gHead (πn ω)) :=
    (measurable_of_countable gHead).stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl)
  have hf_int : Integrable f (bernoulliProdMeasure p) :=
    Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hf_bdd ω)
  have hg_int : Integrable (fun ω ↦ gHead (πn ω)) (bernoulliProdMeasure p) :=
    Integrable.of_bound (hg_meas.mono hmn_le).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        simpa only [Real.norm_eq_abs] using norm_integral_natSplice_le_one p n hf hf_bdd (πn ω))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmn_le hf_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_meas.aestronglyMeasurable).symm
  obtain ⟨S, hS, rfl⟩ := hs
  have hsplice_id : ∀ ω : ℕ → Bool, natSplice n (πn ω) (τn ω) = ω := by
    intro ω; ext k
    by_cases hk : k < n
    · simp [natSplice, πn, hk]
    · simp [natSplice, τn, hk, Nat.add_sub_of_le (le_of_not_gt hk)]
  have hpair_meas : Measurable (fun ω : ℕ → Bool ↦ (πn ω, τn ω)) :=
    hπn.prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (n + m))
  have hmap_pair : (bernoulliProdMeasure p).map (fun ω ↦ (πn ω, τn ω)) = μHead.prod μTail :=
    map_prefix_shift_bernoulliProdMeasure p n
  have hmap_head : (bernoulliProdMeasure p).map πn = μHead := by
    dsimp only [μHead]
    rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
  have hF_meas : Measurable (fun z : (Fin n → Bool) × (ℕ → Bool) ↦
      (S.indicator (1 : (Fin n → Bool) → ℝ) z.1) * f (natSplice n z.1 z.2)) :=
    ((measurable_one.indicator hS).comp measurable_fst).mul (hf.comp (measurable_natSplice n))
  have hF_int : Integrable (fun z : (Fin n → Bool) × (ℕ → Bool) ↦
      (S.indicator (1 : (Fin n → Bool) → ℝ) z.1) * f (natSplice n z.1 z.2))
      (μHead.prod μTail) := by
    refine Integrable.of_bound hF_meas.stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z.1 ∈ S
    · simp only [Set.indicator_of_mem hz, Pi.one_apply, one_mul, Real.norm_eq_abs]
      exact hf_bdd _
    · simp [hz]
  calc
    ∫ ω in πn ⁻¹' S, gHead (πn ω) ∂bernoulliProdMeasure p
      = ∫ ω, S.indicator gHead (πn ω) ∂bernoulliProdMeasure p := by
        rw [← integral_indicator (hπn hS)]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        by_cases hω : πn ω ∈ S <;> simp [hω]
    _ = ∫ x, S.indicator gHead x ∂μHead := by
        rw [← hmap_head, integral_map hπn.aemeasurable
          (by rw [hmap_head]; exact Integrable.of_finite.aestronglyMeasurable)]
    _ = ∫ x, ∫ y, S.indicator (1 : (Fin n → Bool) → ℝ) x * f (natSplice n x y) ∂μTail ∂μHead := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ S <;> simp [hx, gHead]
    _ = ∫ z, S.indicator (1 : (Fin n → Bool) → ℝ) z.1 * f (natSplice n z.1 z.2)
          ∂μHead.prod μTail := (integral_prod _ hF_int).symm
    _ = ∫ ω, S.indicator (1 : (Fin n → Bool) → ℝ) (πn ω) * f (natSplice n (πn ω) (τn ω))
          ∂bernoulliProdMeasure p := by
        rw [← hmap_pair, integral_map hpair_meas.aemeasurable
          (by rw [hmap_pair]; exact hF_int.aestronglyMeasurable)]
    _ = ∫ ω in πn ⁻¹' S, f ω ∂bernoulliProdMeasure p := by
        rw [← integral_indicator (hπn hS)]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [hsplice_id ω]
        by_cases hω : πn ω ∈ S <;> simp [hω]

private lemma bernoulliProdMeasure_nat_real_mul_le_inter_of_isUpperSet
    (p : ℕ → unitInterval) {A B : Set (ℕ → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (bernoulliProdMeasure p).real A * (bernoulliProdMeasure p).real B ≤
      (bernoulliProdMeasure p).real (A ∩ B) := by
  let f : (ℕ → Bool) → ℝ := A.indicator 1
  let g : (ℕ → Bool) → ℝ := B.indicator 1
  have hf_meas : Measurable f := measurable_one.indicator hmA
  have hg_meas : Measurable g := measurable_one.indicator hmB
  have hf_bdd : ∀ ω, |f ω| ≤ 1 := fun ω ↦ by by_cases hω : ω ∈ A <;> simp [f, hω]
  have hg_bdd : ∀ ω, |g ω| ≤ 1 := fun ω ↦ by by_cases hω : ω ∈ B <;> simp [g, hω]
  let πn : ∀ n : ℕ, (ℕ → Bool) → (Fin n → Bool) := fun n ω i ↦ ω i
  let ℱ : Filtration ℕ MeasurableSpace.pi :=
    { seq := fun n ↦ MeasurableSpace.comap (πn n) MeasurableSpace.pi
      mono' := fun m n hmn ↦ by
        change MeasurableSpace.comap (πn m) MeasurableSpace.pi ≤
          MeasurableSpace.comap (πn n) MeasurableSpace.pi
        have hcomp : πn m = (fun (x : Fin n →
          Bool) (i : Fin m) ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)
            ∘ πn n := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (Measurable.of_eval fun i ↦ measurable_pi_apply _).comap_le
      le' := fun n ↦
        (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ)).comap_le }
  have hsup_eq : (⨆ n, ℱ n) = MeasurableSpace.pi := by
    refine le_antisymm (iSup_le fun n ↦ ℱ.le n) (iSup_le fun k ↦ ?_)
    have hcomp : (fun ω : ℕ → Bool ↦ ω k) =
        (fun x : Fin (k + 1) → Bool ↦ x ⟨k, Nat.lt_succ_self k⟩) ∘ πn (k + 1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le).trans
      (le_iSup (fun n ↦ ℱ n) (k + 1))
  have hf_int : Integrable f (bernoulliProdMeasure p) := (integrable_const 1).indicator hmA
  have hg_int : Integrable g (bernoulliProdMeasure p) := (integrable_const 1).indicator hmB
  have hftend := hf_int.tendsto_ae_condExp (ℱ := ℱ)
    (by rw [hsup_eq]; exact hf_meas.stronglyMeasurable)
  have hgtend := hg_int.tendsto_ae_condExp (ℱ := ℱ)
    (by rw [hsup_eq]; exact hg_meas.stronglyMeasurable)
  let Fn : ∀ n : ℕ, (Fin n → Bool) → ℝ :=
    fun n x ↦ ∫ y, f (natSplice n x y) ∂bernoulliProdMeasure (fun m ↦ p (n + m))
  let Gn : ∀ n : ℕ, (Fin n → Bool) → ℝ :=
    fun n x ↦ ∫ y, g (natSplice n x y) ∂bernoulliProdMeasure (fun m ↦ p (n + m))
  have hFn_ae : ∀ n, (bernoulliProdMeasure p)[f | ℱ n] =ᵐ[bernoulliProdMeasure p]
      fun ω ↦ Fn n (πn n ω) := fun n ↦ condExp_natPrefix_ae_eq p n hf_meas hf_bdd
  have hGn_ae : ∀ n, (bernoulliProdMeasure p)[g | ℱ n] =ᵐ[bernoulliProdMeasure p]
      fun ω ↦ Gn n (πn n ω) := fun n ↦ condExp_natPrefix_ae_eq p n hg_meas hg_bdd
  have hstep : ∀ n : ℕ,
      (∫ ω, f ω ∂bernoulliProdMeasure p) * (∫ ω, g ω ∂bernoulliProdMeasure p) ≤
        ∫ ω, Fn n (πn n ω) * Gn n (πn n ω) ∂bernoulliProdMeasure p := by
    intro n
    have hπ_meas : Measurable (πn n) := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
    have hmap_head : (bernoulliProdMeasure p).map (πn n) =
        bernoulliProdMeasure (fun i : Fin n ↦ p i) := by
      rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def]
      exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
    have hintF : ∫ ω, f ω ∂bernoulliProdMeasure p =
        ∫ x, Fn n x ∂bernoulliProdMeasure (fun i : Fin n ↦ p i) := by
      rw [← integral_condExp (ℱ.le n), integral_congr_ae (hFn_ae n), ← hmap_head,
        integral_map hπ_meas.aemeasurable
          (by rw [hmap_head]; exact Integrable.of_finite.aestronglyMeasurable)]
    have hintG : ∫ ω, g ω ∂bernoulliProdMeasure p =
        ∫ x, Gn n x ∂bernoulliProdMeasure (fun i : Fin n ↦ p i) := by
      rw [← integral_condExp (ℱ.le n), integral_congr_ae (hGn_ae n), ← hmap_head,
        integral_map hπ_meas.aemeasurable
          (by rw [hmap_head]; exact Integrable.of_finite.aestronglyMeasurable)]
    have hintFG : ∫ ω, Fn n (πn n ω) * Gn n (πn n ω) ∂bernoulliProdMeasure p =
        ∫ x, Fn n x * Gn n x ∂bernoulliProdMeasure (fun i : Fin n ↦ p i) := by
      rw [← hmap_head, integral_map hπ_meas.aemeasurable
        (by rw [hmap_head]; exact Integrable.of_finite.aestronglyMeasurable)]
    rw [hintF, hintG, hintFG]
    refine integral_mul_ge_bernoulliProdMeasure_of_monotone (fun i : Fin n ↦ p i)
      (fun x x' hxx' ↦ integral_mono (integrable_natSplice_slice p n hf_meas hf_bdd x)
        (integrable_natSplice_slice p n hf_meas hf_bdd x')
        fun y ↦ monotone_indicator_one_of_isUpperSet hA (natSplice_mono n hxx' le_rfl))
      (fun x x' hxx' ↦ integral_mono (integrable_natSplice_slice p n hg_meas hg_bdd x)
        (integrable_natSplice_slice p n hg_meas hg_bdd x')
        fun y ↦ monotone_indicator_one_of_isUpperSet hB (natSplice_mono n hxx' le_rfl))
  have hprod_tend : ∀ᵐ ω ∂bernoulliProdMeasure p,
      Filter.Tendsto (fun n ↦ Fn n (πn n ω) * Gn n (πn n ω))
        Filter.atTop (nhds (f ω * g ω)) := by
    filter_upwards [ae_all_iff.mpr hFn_ae, ae_all_iff.mpr hGn_ae, hftend, hgtend] with
      ω hFω hGω hft hgt
    exact (hft.congr hFω).mul (hgt.congr hGω)
  have hint_tend : Filter.Tendsto
      (fun n ↦ ∫ ω, Fn n (πn n ω) * Gn n (πn n ω) ∂bernoulliProdMeasure p)
      Filter.atTop (nhds (∫ ω, f ω * g ω ∂bernoulliProdMeasure p)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ?_) (integrable_const 1) (fun n ↦ ae_of_all _ fun ω ↦ ?_) hprod_tend
    · have hπ_meas : Measurable (πn n) := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
      exact (((measurable_of_countable (Fn n)).comp hπ_meas).mul
        ((measurable_of_countable (Gn n)).comp hπ_meas)).stronglyMeasurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 := norm_integral_natSplice_le_one p n hf_meas hf_bdd (πn n ω)
      have h2 := norm_integral_natSplice_le_one p n hg_meas hg_bdd (πn n ω)
      nlinarith [abs_nonneg (Fn n (πn n ω)), abs_nonneg (Gn n (πn n ω))]
  have hlim_le := ge_of_tendsto hint_tend (Filter.Eventually.of_forall hstep)
  rwa [integral_indicator_one hmA, integral_indicator_one hmB,
    ← Pi.mul_def, ← Set.inter_indicator_one, integral_indicator_one (hmA.inter hmB)] at hlim_le

/-- **Harris–FKG inequality** (`ℝ`-valued): over any countable index set $\iota$, two measurable
increasing (upper-set) events $A, B \subseteq (\iota \to \mathrm{Bool})$ satisfy
$\mathbb{P}_p(A) \, \mathbb{P}_p(B) \le \mathbb{P}_p(A \cap B)$. -/
theorem bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet {ι : Type*} [Countable ι]
    (p : ι → unitInterval) {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (bernoulliProdMeasure p).real A * (bernoulliProdMeasure p).real B ≤
      (bernoulliProdMeasure p).real (A ∩ B) := by
  classical
  obtain hfin | hinf := finite_or_infinite ι
  · have h := integral_mul_ge_bernoulliProdMeasure_of_monotone p
      (monotone_indicator_one_of_isUpperSet hA) (monotone_indicator_one_of_isUpperSet hB)
    rwa [integral_indicator_one hmA, integral_indicator_one hmB,
      ← Pi.mul_def, ← Set.inter_indicator_one, integral_indicator_one (hmA.inter hmB)] at h
  · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
    let em : (ℕ → Bool) ≃ᵐ (ι → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
    have hmap : (bernoulliProdMeasure (fun n ↦ p (e n))).map em = bernoulliProdMeasure p :=
      map_piCongrLeft_bernoulliProdMeasure p e
    have hem_mono : Monotone em := fun x y hxy i ↦ by
      simpa [em, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using hxy (e.symm i)
    have hreal : ∀ S : Set (ι → Bool), MeasurableSet S →
        (bernoulliProdMeasure p).real S =
          (bernoulliProdMeasure (fun n ↦ p (e n))).real (em ⁻¹' S) := fun S hmS ↦ by
      rw [← hmap, map_measureReal_apply em.measurable hmS]
    rw [hreal A hmA, hreal B hmB, hreal (A ∩ B) (hmA.inter hmB), Set.preimage_inter]
    exact bernoulliProdMeasure_nat_real_mul_le_inter_of_isUpperSet (fun n ↦ p (e n))
      (hA.preimage hem_mono) (hB.preimage hem_mono)
      (hmA.preimage em.measurable) (hmB.preimage em.measurable)

/-- **Harris–FKG inequality** (`ℝ≥0∞`-valued) for measurable increasing events over a countable
index set. -/
theorem bernoulliProdMeasure_mul_le_inter_of_isUpperSet {ι : Type*} [Countable ι]
    (p : ι → unitInterval) {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    bernoulliProdMeasure p A * bernoulliProdMeasure p B ≤ bernoulliProdMeasure p (A ∩ B) := by
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_ne_top _ _), ENNReal.toReal_mul]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet p hA hB hmA hmB

/-- **Harris–FKG inequality for decreasing events** (`ℝ`-valued): over a countable index set,
two measurable lower-set events are positively correlated under `bernoulliProdMeasure p`. -/
theorem bernoulliProdMeasure_real_mul_le_inter_of_isLowerSet {ι : Type*} [Countable ι]
    (p : ι → unitInterval) {A B : Set (ι → Bool)} (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (bernoulliProdMeasure p).real A * (bernoulliProdMeasure p).real B ≤
      (bernoulliProdMeasure p).real (A ∩ B) := by
  have hflip := map_flipConfig_bernoulliProdMeasure (fun i ↦ unitInterval.symm (p i))
  have hsymm : (fun i ↦ unitInterval.symm (unitInterval.symm (p i))) = p := by ext i; simp
  rw [hsymm] at hflip
  have hreal : ∀ S : Set (ι → Bool), MeasurableSet S →
      (bernoulliProdMeasure p).real S =
        (bernoulliProdMeasure (fun i ↦ unitInterval.symm (p i))).real (flipConfig ⁻¹' S) :=
    fun S hmS ↦ by
      rw [← hflip, map_measureReal_apply measurable_flipConfig hmS]
  rw [hreal A hmA, hreal B hmB, hreal (A ∩ B) (hmA.inter hmB), Set.preimage_inter]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet _
    (isUpperSet_preimage_flipConfig.mpr hA) (isUpperSet_preimage_flipConfig.mpr hB)
    (hmA.preimage measurable_flipConfig) (hmB.preimage measurable_flipConfig)

/-- **Harris–FKG negative correlation inequality** (`ℝ`-valued): over a countable index set, a
measurable upper-set event $A$ and a measurable lower-set event $B$ satisfy
$\mathbb{P}_p(A \cap B) \le \mathbb{P}_p(A) \, \mathbb{P}_p(B)$. -/
theorem bernoulliProdMeasure_real_inter_le_mul_of_isUpperSet_of_isLowerSet {ι : Type*}
    [Countable ι] (p : ι → unitInterval) {A B : Set (ι → Bool)} (hA : IsUpperSet A)
    (hB : IsLowerSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (bernoulliProdMeasure p).real (A ∩ B) ≤
      (bernoulliProdMeasure p).real A * (bernoulliProdMeasure p).real B := by
  have hpos := bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet p hA hB.compl hmA hmB.compl
  have hpart : (bernoulliProdMeasure p).real (A ∩ B) + (bernoulliProdMeasure p).real (A \ B) =
      (bernoulliProdMeasure p).real A := measureReal_inter_add_sdiff hmB
  rw [Set.sdiff_eq] at hpart
  rw [probReal_compl_eq_one_sub hmB] at hpos
  linarith

/-- **Harris–FKG inequality for decreasing events** (`ℝ≥0∞`-valued) over a countable index set. -/
theorem bernoulliProdMeasure_mul_le_inter_of_isLowerSet {ι : Type*} [Countable ι]
    (p : ι → unitInterval) {A B : Set (ι → Bool)} (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    bernoulliProdMeasure p A * bernoulliProdMeasure p B ≤ bernoulliProdMeasure p (A ∩ B) := by
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_ne_top _ _), ENNReal.toReal_mul]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isLowerSet p hA hB hmA hmB

/-- **Harris–FKG negative correlation inequality** (`ℝ≥0∞`-valued) over a countable index set. -/
theorem bernoulliProdMeasure_inter_le_mul_of_isUpperSet_of_isLowerSet {ι : Type*}
    [Countable ι] (p : ι → unitInterval) {A B : Set (ι → Bool)} (hA : IsUpperSet A)
    (hB : IsLowerSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    bernoulliProdMeasure p (A ∩ B) ≤ bernoulliProdMeasure p A * bernoulliProdMeasure p B := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  exact bernoulliProdMeasure_real_inter_le_mul_of_isUpperSet_of_isLowerSet p hA hB hmA hmB

/-- **Finite-family FKG survival inequality**: for a countable index set $\iota$, a finite index
set $s : \mathrm{Finset}\;\alpha$, and measurable increasing events $A_j$ ($j \in s$),
$\prod_{j \in s} (1 - \mathbb{P}_p(A_j)) \le 1 - \mathbb{P}_p(\bigcup_{j \in s} A_j)$. -/
theorem prod_one_sub_le_one_sub_bernoulliProdMeasure_biUnion_of_isUpperSet {ι α : Type*}
    [Countable ι] (p : ι → unitInterval) (s : Finset α) {A : α → Set (ι → Bool)}
    (hA : ∀ j ∈ s, IsUpperSet (A j)) (hmA : ∀ j ∈ s, MeasurableSet (A j)) :
    ∏ j ∈ s, (1 - (bernoulliProdMeasure p).real (A j)) ≤
      1 - (bernoulliProdMeasure p).real (⋃ j ∈ s, A j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hA_a : IsUpperSet (A a) := hA a (Finset.mem_insert_self a t)
    have hmA_a : MeasurableSet (A a) := hmA a (Finset.mem_insert_self a t)
    have hA_t : ∀ j ∈ t, IsUpperSet (A j) := fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    have hmA_t : ∀ j ∈ t, MeasurableSet (A j) := fun j hj ↦ hmA j (Finset.mem_insert_of_mem hj)
    let U : Set (ι → Bool) := ⋃ j ∈ t, A j
    have hU_upper : IsUpperSet U := isUpperSet_iUnion₂ fun j hj ↦ hA_t j hj
    have hU_meas : MeasurableSet U := t.measurableSet_biUnion hmA_t
    have hfkg := bernoulliProdMeasure_real_mul_le_inter_of_isLowerSet p
      hA_a.compl hU_upper.compl hmA_a.compl hU_meas.compl
    have hnonneg : 0 ≤ 1 - (bernoulliProdMeasure p).real (A a) :=
      sub_nonneg.mpr measureReal_le_one
    rw [Finset.prod_insert hat, Finset.set_biUnion_insert]
    calc
      (1 - (bernoulliProdMeasure p).real (A a)) *
          ∏ j ∈ t, (1 - (bernoulliProdMeasure p).real (A j))
        ≤ (1 - (bernoulliProdMeasure p).real (A a)) * (1 - (bernoulliProdMeasure p).real U) :=
          mul_le_mul_of_nonneg_left (ih hA_t hmA_t) hnonneg
      _ = (bernoulliProdMeasure p).real (A a)ᶜ * (bernoulliProdMeasure p).real Uᶜ := by
          rw [probReal_compl_eq_one_sub hmA_a, probReal_compl_eq_one_sub hU_meas]
      _ ≤ (bernoulliProdMeasure p).real ((A a)ᶜ ∩ Uᶜ) := hfkg
      _ = 1 - (bernoulliProdMeasure p).real (A a ∪ U) := by
          rw [← Set.compl_union, probReal_compl_eq_one_sub (hmA_a.union hU_meas)]

/-- **Harris / Cox–Durrett square-root trick**: for a countable index set $\iota$ and a nonempty
finite family $s : \mathrm{Finset}\;\alpha$ of measurable increasing events $A_j$ ($j \in s$),
$1 - (1 - \mathbb{P}_p(\bigcup_{j \in s} A_j))^{1/|s|} \le \max_{j \in s} \mathbb{P}_p(A_j)$. -/
theorem one_sub_rpow_le_sup'_bernoulliProdMeasure_of_isUpperSet {ι α : Type*}
    [Countable ι] (p : ι → unitInterval) {s : Finset α} (hs : s.Nonempty)
    {A : α → Set (ι → Bool)} (hA : ∀ j ∈ s, IsUpperSet (A j))
    (hmA : ∀ j ∈ s, MeasurableSet (A j)) :
    1 - (1 - (bernoulliProdMeasure p).real (⋃ j ∈ s, A j)) ^ ((1 : ℝ) / s.card) ≤
      s.sup' hs (fun j ↦ (bernoulliProdMeasure p).real (A j)) := by
  let M : ℝ := s.sup' hs (fun j ↦ (bernoulliProdMeasure p).real (A j))
  have hM_le_one : M ≤ 1 := Finset.sup'_le hs _ fun _ _ ↦ measureReal_le_one
  have h1M_nonneg : 0 ≤ 1 - M := sub_nonneg.mpr hM_le_one
  have hpow_le_prod : (1 - M) ^ s.card ≤ ∏ j ∈ s, (1 - (bernoulliProdMeasure p).real (A j)) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ h1M_nonneg) fun j hj ↦
      sub_le_sub_left (Finset.le_sup' (fun k ↦ (bernoulliProdMeasure p).real (A k)) hj) 1
  have hle : (1 - M) ^ s.card ≤ 1 - (bernoulliProdMeasure p).real (⋃ j ∈ s, A j) :=
    hpow_le_prod.trans
      (prod_one_sub_le_one_sub_bernoulliProdMeasure_biUnion_of_isUpperSet p s hA hmA)
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hrpow := Real.rpow_le_rpow (pow_nonneg h1M_nonneg s.card) hle
    (div_nonneg zero_le_one hcard_pos.le)
  rw [← Real.rpow_natCast (1 - M) s.card, ← Real.rpow_mul h1M_nonneg,
    mul_one_div_cancel hcard_pos.ne', Real.rpow_one] at hrpow
  linarith

end HarrisFKG

/-! ### Non-vacuity and sharpness witnesses on `Fin 2 → Bool` -/

section NonVacuityWitnesses

/-- Concrete positive FKG witness on the nontrivial Boolean square `Fin 2 → Bool`: at uniform
density $p = 1/2$, the nontrivial increasing events $A = \{\omega \mid \omega_0 \land \omega_1\}$
and $B = \{\omega \mid \omega_0\}$ satisfy strict positive correlation
$\mathbb{P}_{1/2}(A) \, \mathbb{P}_{1/2}(B) < \mathbb{P}_{1/2}(A \cap B)$. -/
theorem exists_nontrivial_strict_fkg_witness :
    ∃ (p : Fin 2 → unitInterval) (A B : Set (Fin 2 → Bool)),
      IsUpperSet A ∧ IsUpperSet B ∧ MeasurableSet A ∧ MeasurableSet B ∧
      (bernoulliProdMeasure p).real A * (bernoulliProdMeasure p).real B <
        (bernoulliProdMeasure p).real (A ∩ B) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let A : Set (Fin 2 → Bool) := {ω | ω 0 = true ∧ ω 1 = true}
  let B : Set (Fin 2 → Bool) := {ω | ω 0 = true}
  refine ⟨p, A, B, ?_, ?_, Set.Countable.measurableSet (Set.to_countable A),
    Set.Countable.measurableSet (Set.to_countable B), ?_⟩
  · intro ω ω' hle ⟨h0, h1⟩
    exact ⟨Bool.eq_true_of_true_le (h0 ▸ hle 0), Bool.eq_true_of_true_le (h1 ▸ hle 1)⟩
  · intro ω ω' hle h0
    exact Bool.eq_true_of_true_le (h0 ▸ hle 0)
  · have hB : (bernoulliProdMeasure p).real B = 1 / 2 := by
      simp [B, p, half]
    have hA_sing : A = {fun _ ↦ true} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two]
    have hAB : A ∩ B = A := Set.inter_eq_left.mpr fun ω hω ↦ hω.1
    have hA : (bernoulliProdMeasure p).real A = 1 / 4 := by
      rw [hA_sing, bernoulliProdMeasure_real_singleton]
      norm_num [p, half]
    rw [hAB, hA, hB]
    norm_num

/-- Concrete negative witness on `Fin 2 → Bool`: positive correlation fails when one event is not
an upper set (taking $A = \{\omega \mid \omega_0 = \mathrm{true}\}$ and
$C = \{\omega \mid \omega_0 = \mathrm{false}\}$ at $p = 1/2$). -/
theorem exists_nontrivial_non_upperSet_neg_corr_witness :
    ∃ (p : Fin 2 → unitInterval) (A C : Set (Fin 2 → Bool)),
      IsUpperSet A ∧ ¬IsUpperSet C ∧ MeasurableSet A ∧ MeasurableSet C ∧
      (bernoulliProdMeasure p).real (A ∩ C) <
        (bernoulliProdMeasure p).real A * (bernoulliProdMeasure p).real C := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let A : Set (Fin 2 → Bool) := {ω | ω 0 = true}
  let C : Set (Fin 2 → Bool) := {ω | ω 0 = false}
  refine ⟨p, A, C, ?_, ?_, Set.Countable.measurableSet (Set.to_countable A),
    Set.Countable.measurableSet (Set.to_countable C), ?_⟩
  · intro ω ω' hle h0
    exact Bool.eq_true_of_true_le (h0 ▸ hle 0)
  · intro hC
    have hle : (fun _ : Fin 2 ↦ false) ≤ (fun _ : Fin 2 ↦ true) := fun _ ↦ Bool.false_le _
    have hmem : (fun _ : Fin 2 ↦ true) ∈ C := hC hle rfl
    simp [C] at hmem
  · have hA : (bernoulliProdMeasure p).real A = 1 / 2 := by
      simp [A, p, half]
    have hC : (bernoulliProdMeasure p).real C = 1 / 2 := by
      rw [show C = {ω : Fin 2 → Bool | ω 0 = false} from rfl, bernoulliProdMeasure_real_eval_false]
      norm_num [p, half]
    have hAC : A ∩ C = ∅ := by ext ω; simp [A, C]
    rw [hAC, measureReal_empty, hA, hC]
    norm_num

end NonVacuityWitnesses

end ProbabilityTheory
