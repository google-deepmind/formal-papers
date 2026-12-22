module
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
public import PaperLib.Statistics.Resampling.Bootstrap
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic
public import TauCeti.Probability.Distributions.Mixture.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Measure.PiWithDensity
/-!
# Variational and Product-of-Gaussians Bounds for Mixture Relative Entropy
Analytical bounds and centroid identities for `InformationTheory.klDiv` on finite mixtures
(`TauCeti.Probability.finiteMixtureMeasure`), uniform mixtures (`InformationTheory.uniformMixture`
and `ProbabilityTheory.uniformStdSimplex`), and Gaussian mixtures
(`TauCeti.Probability.gaussianMixtureMeasure`).

## References

* Milad Sefidgaran, Abdellatif Zaidi, Piotr Krasnowski, *Generalization Guarantees for
  Representation Learning via Data-Dependent Gaussian Mixture Priors*, arXiv:2502.15540 (2025)
  (source licensed under CC BY 4.0).
-/
public section
open Convexity MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal
namespace InformationTheory

/-! ### Empirical average-KL centroid optimality (mixture barycenter) -/
section UniformMixtureBarycenter
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]
/-- Bridge identifying `uniformMixture Finset.univ P` with `finiteMixtureMeasure` at
`ProbabilityTheory.uniformStdSimplex ι`. -/
theorem uniformMixture_univ_eq_finiteMixtureMeasure [Nonempty ι] (P : ι → Measure X) :
    uniformMixture Finset.univ P = finiteMixtureMeasure (uniformStdSimplex ι) P := by
  rw [uniformMixture_def, Finset.card_univ, finiteMixtureMeasure_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [uniformStdSimplex_weights,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]

/-- **Empirical average-KL centroid identity (`ℝ≥0∞` form)** on `uniformMixture Finset.univ P`. -/
theorem sum_klDiv_uniformMixture_univ_add_card_mul [Nonempty ι] (P : ι → Measure X)
    [hP : ∀ i, IsProbabilityMeasure (P i)] (Q : Measure X) [IsProbabilityMeasure Q] :
    ∑ i : ι, klDiv (P i) (uniformMixture Finset.univ P) +
      (Fintype.card ι : ℝ≥0∞) * klDiv (uniformMixture Finset.univ P) Q =
      ∑ i : ι, klDiv (P i) Q := by
  have havg := avg_klDiv_uniformMixture_ennreal_add_eq (I := Finset.univ) Finset.univ_nonempty
    (Q := P) (fun k _ ↦ hP k) (ν := Q)
  rw [Finset.card_univ] at havg
  have hc0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hctop : (Fintype.card ι : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hmul := congrArg ((Fintype.card ι : ℝ≥0∞) * ·) havg
  rwa [mul_add, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul] at hmul

/-- **Empirical average-KL centroid optimality (`ℝ≥0∞` form)** on `uniformMixture Finset.univ P`. -/
theorem sum_klDiv_uniformMixture_univ_le [Nonempty ι] (P : ι → Measure X)
    [∀ i, IsProbabilityMeasure (P i)] (Q : Measure X) [IsProbabilityMeasure Q] :
    ∑ i : ι, klDiv (P i) (uniformMixture Finset.univ P) ≤ ∑ i : ι, klDiv (P i) Q :=
  sum_klDiv_uniformMixture_univ_add_card_mul P Q ▸ le_self_add

/-- **Unique attainment of the empirical average-KL centroid (`ℝ≥0∞` form)**. -/
theorem sum_klDiv_uniformMixture_univ_eq_iff [Nonempty ι] (P : ι → Measure X)
    [hP : ∀ i, IsProbabilityMeasure (P i)] (Q : Measure X) [IsProbabilityMeasure Q] :
    ∑ i : ι, klDiv (P i) (uniformMixture Finset.univ P) = ∑ i : ι, klDiv (P i) Q ↔
      Q = uniformMixture Finset.univ P := by
  have : IsProbabilityMeasure (uniformMixture Finset.univ P) :=
    isProbabilityMeasure_uniformMixture Finset.univ_nonempty fun i _ ↦ hP i
  have hsum_ne : ∑ i : ι, klDiv (P i) (uniformMixture Finset.univ P) ≠ ∞ :=
    (ENNReal.sum_lt_top.mpr fun i _ ↦ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (klDiv_uniformMixture_self_le (Finset.mem_univ i) fun j _ ↦ hP j)).lt_top).ne
  have hc0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← sum_klDiv_uniformMixture_univ_add_card_mul P Q]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have h0 : (Fintype.card ι : ℝ≥0∞) * klDiv (uniformMixture Finset.univ P) Q = 0 :=
    (ENNReal.add_right_inj hsum_ne).mp (by simpa using h.symm)
  exact (klDiv_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hc0)).symm

/-- **Empirical average-KL centroid identity (`ℝ` form)** when `∀ i, klDiv (P i) Q ≠ ∞`. -/
theorem sum_toReal_klDiv_uniformMixture_univ_add_card_mul [Nonempty ι] (P : ι → Measure X)
    [hP : ∀ i, IsProbabilityMeasure (P i)] {Q : Measure X} [IsProbabilityMeasure Q]
    (hfin : ∀ i : ι, klDiv (P i) Q ≠ ∞) :
    ∑ i : ι, (klDiv (P i) (uniformMixture Finset.univ P)).toReal +
      (Fintype.card ι : ℝ) * (klDiv (uniformMixture Finset.univ P) Q).toReal =
      ∑ i : ι, (klDiv (P i) Q).toReal := by
  have hbar := (klDiv_uniformMixture_left_ne_top_iff Finset.univ_nonempty (Q := P)
    (fun j _ ↦ hP j)).mpr fun i _ ↦ hfin i
  have hself (i : ι) : klDiv (P i) (uniformMixture Finset.univ P) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (klDiv_uniformMixture_self_le (Finset.mem_univ i) fun j _ ↦ hP j)
  have hsum₁ : ∑ i : ι, klDiv (P i) (uniformMixture Finset.univ P) ≠ ∞ :=
    (ENNReal.sum_lt_top.mpr fun i _ ↦ (hself i).lt_top).ne
  have hmul_ne := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card ι)) hbar
  have h := congrArg ENNReal.toReal (sum_klDiv_uniformMixture_univ_add_card_mul P Q)
  rwa [ENNReal.toReal_add hsum₁ hmul_ne, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ hself i, ENNReal.toReal_sum fun i _ ↦ hfin i] at h

/-- **Empirical average-KL centroid optimality (`ℝ` form)** when `∀ i, klDiv (P i) Q ≠ ∞`. -/
theorem sum_toReal_klDiv_uniformMixture_univ_le [Nonempty ι] (P : ι → Measure X)
    [hP : ∀ i, IsProbabilityMeasure (P i)] {Q : Measure X} [IsProbabilityMeasure Q]
    (hfin : ∀ i : ι, klDiv (P i) Q ≠ ∞) :
    ∑ i : ι, (klDiv (P i) (uniformMixture Finset.univ P)).toReal ≤
      ∑ i : ι, (klDiv (P i) Q).toReal := by
  have : IsProbabilityMeasure (uniformMixture Finset.univ P) :=
    isProbabilityMeasure_uniformMixture Finset.univ_nonempty fun i _ ↦ hP i
  linarith [sum_toReal_klDiv_uniformMixture_univ_add_card_mul P hfin,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      (ENNReal.toReal_nonneg (a := klDiv (uniformMixture Finset.univ P) Q))]

/-- **Unique attainment of the empirical average-KL centroid (`ℝ` form)**. -/
theorem sum_toReal_klDiv_uniformMixture_univ_eq_iff [Nonempty ι] (P : ι → Measure X)
    [hP : ∀ i, IsProbabilityMeasure (P i)] {Q : Measure X} [IsProbabilityMeasure Q]
    (hfin : ∀ i : ι, klDiv (P i) Q ≠ ∞) :
    ∑ i : ι, (klDiv (P i) (uniformMixture Finset.univ P)).toReal =
      ∑ i : ι, (klDiv (P i) Q).toReal ↔ Q = uniformMixture Finset.univ P := by
  have : IsProbabilityMeasure (uniformMixture Finset.univ P) :=
    isProbabilityMeasure_uniformMixture Finset.univ_nonempty fun i _ ↦ hP i
  have hbar := (klDiv_uniformMixture_left_ne_top_iff Finset.univ_nonempty (Q := P)
    (fun j _ ↦ hP j)).mpr fun i _ ↦ hfin i
  have hc_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hident := sum_toReal_klDiv_uniformMixture_univ_add_card_mul P hfin
  have htr : (klDiv (uniformMixture Finset.univ P) Q).toReal = 0 := (mul_eq_zero.mp (by linarith :
    (Fintype.card ι : ℝ) * (klDiv (uniformMixture Finset.univ P) Q).toReal = 0)).resolve_left
      hc_pos.ne'
  exact (klDiv_eq_zero_iff.mp (by rw [← ENNReal.ofReal_toReal hbar, htr, ENNReal.ofReal_zero])).symm
end UniformMixtureBarycenter
/-! ### Hershey–Olsen / Durrieu–Thiran–Kelly variational upper bound -/
section MixtureVariationalBound
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]
private lemma categoricalMeasure_eq_withDensity [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {γ α : StdSimplex ℝ≥0 ι} (hsupp : ∀ m : ι, 0 < γ.weights m → 0 < α.weights m) :
    categoricalMeasure γ =
      (categoricalMeasure α).withDensity fun m ↦ (γ.weights m : ℝ≥0∞) / (α.weights m : ℝ≥0∞) := by
  refine Measure.ext_of_singleton fun m ↦ ?_
  rw [categoricalMeasure_singleton, withDensity_apply _ (measurableSet_singleton m),
    ← lintegral_indicator (measurableSet_singleton m), lintegral_fintype,
    Finset.sum_eq_single m (fun k _ hkm ↦ by simp [indicator_of_notMem (mem_singleton_iff.not.mpr
      hkm)]) (fun hm ↦ absurd (Finset.mem_univ m) hm),
    indicator_of_mem (mem_singleton m), categoricalMeasure_singleton]
  by_cases hγ0 : γ.weights m = 0; · simp [hγ0]
  · exact (ENNReal.div_mul_cancel
      (ENNReal.coe_ne_zero.mpr (hsupp m (pos_iff_ne_zero.mpr hγ0)).ne') ENNReal.coe_ne_top).symm

private lemma klDiv_categoricalMeasure_ne_top_iff [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (γ α : StdSimplex ℝ≥0 ι) : klDiv (categoricalMeasure γ) (categoricalMeasure α) ≠ ∞ ↔
      ∀ m : ι, 0 < γ.weights m → 0 < α.weights m := by
  rw [klDiv_ne_top_iff]; refine ⟨fun ⟨hac, _⟩ m hm ↦ ?_, fun hsupp ↦ ⟨?_, Integrable.of_finite⟩⟩
  · by_contra hα
    have hγ0 := hac (by simp [categoricalMeasure_singleton, nonpos_iff_eq_zero.mp (not_lt.mp hα)] :
      categoricalMeasure α {m} = 0)
    rw [categoricalMeasure_singleton, ENNReal.coe_eq_zero] at hγ0; exact hm.ne' hγ0
  · rw [categoricalMeasure_eq_withDensity hsupp]; exact withDensity_absolutelyContinuous _ _

private lemma toReal_klDiv_categoricalMeasure [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {γ α : StdSimplex ℝ≥0 ι} (hsupp : ∀ m : ι, 0 < γ.weights m → 0 < α.weights m) :
    (klDiv (categoricalMeasure γ) (categoricalMeasure α)).toReal =
      ∑ m : ι, (γ.weights m : ℝ) * log ((γ.weights m : ℝ) / (α.weights m : ℝ)) := by
  have hac : categoricalMeasure γ ≪ categoricalMeasure α :=
    categoricalMeasure_eq_withDensity hsupp ▸ withDensity_absolutelyContinuous _ _
  have hrn : (categoricalMeasure γ).rnDeriv (categoricalMeasure α) =ᵐ[categoricalMeasure α]
      fun m ↦ (γ.weights m : ℝ≥0∞) / (α.weights m : ℝ≥0∞) :=
    (categoricalMeasure_eq_withDensity hsupp).symm ▸ Measure.rnDeriv_withDensity
      (categoricalMeasure α)
      (measurable_of_countable fun m : ι ↦ (γ.weights m : ℝ≥0∞) / (α.weights m : ℝ≥0∞))
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_categoricalMeasure]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; simp only [smul_eq_mul]
  by_cases hγ0 : γ.weights m = 0; · simp [hγ0]
  · have hα_pos : 0 < α.weights m := hsupp m (pos_iff_ne_zero.mpr hγ0)
    have hrn_m : (categoricalMeasure γ).rnDeriv (categoricalMeasure α) m =
        (γ.weights m : ℝ≥0∞) / (α.weights m : ℝ≥0∞) := by
      by_contra hne
      have h0 := measure_mono_null (fun x hx ↦ mem_singleton_iff.mp hx ▸ hne) hrn
      rw [categoricalMeasure_singleton, ENNReal.coe_eq_zero] at h0; exact hα_pos.ne' h0
    dsimp only [llr_def]; rw [hrn_m, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- **Hershey–Olsen / Durrieu–Thiran–Kelly variational upper bound (`ℝ≥0∞` form)**. -/
theorem klDiv_finiteMixtureMeasure_le [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P : Measure X) [IsProbabilityMeasure P] (α γ : StdSimplex ℝ≥0 ι) (Q : ι → Measure X)
    [∀ m, IsProbabilityMeasure (Q m)] : klDiv P (finiteMixtureMeasure α Q) ≤
      klDiv (categoricalMeasure γ) (categoricalMeasure α) +
        ∑ m : ι, (γ.weights m : ℝ≥0∞) * klDiv P (Q m) := by
  let κ₁ : Kernel ι X := Kernel.const ι P
  let κ₂ : Kernel ι X := Kernel.ofFunOfCountable Q
  have : IsMarkovKernel κ₂ := ⟨fun m ↦ by dsimp [κ₂, Kernel.ofFunOfCountable]; infer_instance⟩
  have hsnd₁ : (categoricalMeasure γ ⊗ₘ κ₁).map Prod.snd = P := by
    change (categoricalMeasure γ ⊗ₘ κ₁).snd = P; rw [Measure.compProd_const, Measure.snd_prod]
  have hsnd₂ : (categoricalMeasure α ⊗ₘ κ₂).map Prod.snd = finiteMixtureMeasure α Q := by
    change (categoricalMeasure α ⊗ₘ κ₂).snd = _
    rw [Measure.snd_compProd, finiteMixtureMeasure_eq_bind]; rfl
  calc klDiv P (finiteMixtureMeasure α Q)
      ≤ klDiv (categoricalMeasure γ ⊗ₘ κ₁) (categoricalMeasure α ⊗ₘ κ₂) := by
        rw [← hsnd₁, ← hsnd₂]; exact klDiv_map_le _ _ measurable_snd
    _ = klDiv (categoricalMeasure γ) (categoricalMeasure α) +
          ∑ m : ι, (γ.weights m : ℝ≥0∞) * klDiv P (Q m) := by
        rw [TauCeti.klDiv_compProd_eq_add_lintegral, lintegral_fintype]; congr 1
        exact Finset.sum_congr rfl fun m _ ↦ by rw [categoricalMeasure_singleton, mul_comm]; rfl

/-- Finiteness of `klDiv P (finiteMixtureMeasure α Q)` under support-wise finiteness. -/
theorem klDiv_finiteMixtureMeasure_ne_top (P : Measure X) [IsProbabilityMeasure P]
    {α γ : StdSimplex ℝ≥0 ι} {Q : ι → Measure X} [∀ m, IsProbabilityMeasure (Q m)]
    (hfin : ∀ m : ι, 0 < γ.weights m → 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞) :
    klDiv P (finiteMixtureMeasure α Q) ≠ ∞ := by
  let _ : MeasurableSpace ι := ⊤; have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hcat := (klDiv_categoricalMeasure_ne_top_iff γ α).mpr fun m hm ↦ (hfin m hm).1
  have hsum : ∑ m : ι, (γ.weights m : ℝ≥0∞) * klDiv P (Q m) ≠ ∞ :=
    (ENNReal.sum_lt_top.mpr fun m _ ↦ by
      by_cases hγ0 : γ.weights m = 0; · simp [hγ0]
      · exact (ENNReal.mul_ne_top ENNReal.coe_ne_top
          (hfin m (pos_iff_ne_zero.mpr hγ0)).2).lt_top).ne
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hcat, hsum⟩)
    (klDiv_finiteMixtureMeasure_le P α γ Q)

/-- Finiteness of `klDiv P (finiteMixtureMeasure α Q)` from one finite positive-weight component. -/
theorem klDiv_finiteMixtureMeasure_ne_top_of_exists (P : Measure X) [IsProbabilityMeasure P]
    {α : StdSimplex ℝ≥0 ι} {Q : ι → Measure X} [∀ m, IsProbabilityMeasure (Q m)]
    (hex : ∃ m : ι, 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞) :
    klDiv P (finiteMixtureMeasure α Q) ≠ ∞ := by
  classical
  obtain ⟨m₀, hm₀, hfin₀⟩ := hex
  refine klDiv_finiteMixtureMeasure_ne_top P (γ := StdSimplex.single m₀) fun m hm ↦ ?_
  rw [StdSimplex.weights_single, Finsupp.single_apply] at hm
  split_ifs at hm with h; · subst h; exact ⟨hm₀, hfin₀⟩
  · exact absurd hm (lt_irrefl 0)

/-- **Hershey–Olsen / Durrieu–Thiran–Kelly variational upper bound (`ℝ` form)**. -/
theorem toReal_klDiv_finiteMixtureMeasure_le (P : Measure X) [IsProbabilityMeasure P]
    {α γ : StdSimplex ℝ≥0 ι} {Q : ι → Measure X} [∀ m, IsProbabilityMeasure (Q m)]
    (hfin : ∀ m : ι, 0 < γ.weights m → 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞) :
    (klDiv P (finiteMixtureMeasure α Q)).toReal ≤ ∑ m : ι, (γ.weights m : ℝ) *
      ((klDiv P (Q m)).toReal - log ((α.weights m : ℝ) / (γ.weights m : ℝ))) := by
  let _ : MeasurableSpace ι := ⊤; have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hcat := (klDiv_categoricalMeasure_ne_top_iff γ α).mpr fun m hm ↦ (hfin m hm).1
  have hterm (m : ι) : (γ.weights m : ℝ≥0∞) * klDiv P (Q m) ≠ ∞ := by
    by_cases hγ0 : γ.weights m = 0; · simp [hγ0]
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin m (pos_iff_ne_zero.mpr hγ0)).2
  have hsum : ∑ m : ι, (γ.weights m : ℝ≥0∞) * klDiv P (Q m) ≠ ∞ :=
    (ENNReal.sum_lt_top.mpr fun m _ ↦ (hterm m).lt_top).ne
  have hmono := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hcat, hsum⟩)
    (klDiv_finiteMixtureMeasure_le P α γ Q)
  rw [ENNReal.toReal_add hcat hsum, toReal_klDiv_categoricalMeasure fun m hm ↦ (hfin m hm).1,
    ENNReal.toReal_sum fun m _ ↦ hterm m, ← Finset.sum_add_distrib] at hmono
  refine hmono.trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
  by_cases hγ0 : γ.weights m = 0; · simp [hγ0]
  · rw [ENNReal.toReal_mul, ENNReal.coe_toReal, show log ((γ.weights m : ℝ) / (α.weights m : ℝ)) =
      -log ((α.weights m : ℝ) / (γ.weights m : ℝ)) by rw [← inv_div, log_inv]]; ring

/-- Optimal variational responsibility weights proportional to `α_m * exp (-D(P ‖ Q_m))`. -/
noncomputable def klVariationalResp (P : Measure X) (α : StdSimplex ℝ≥0 ι) (Q : ι → Measure X) :
    StdSimplex ℝ≥0 ι := by
  classical
  let u (m : ι) : ℝ≥0 := α.weights m *
    if klDiv P (Q m) = ∞ then 0 else Real.toNNReal (exp (-(klDiv P (Q m)).toReal))
  exact if hZ : (∑ k : ι, u k) = 0 then α else
    ⟨Finsupp.equivFunOnFinite.symm fun m ↦ u m / ∑ k : ι, u k, fun _ ↦ by simp, by
      rw [Finsupp.sum_fintype _ _ (by simp)]; simp only [Finsupp.coe_equivFunOnFinite_symm,
        div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hZ⟩

/-- Definitional unfolding of `klVariationalResp`. -/
theorem klVariationalResp_def (P : Measure X) (α : StdSimplex ℝ≥0 ι) (Q : ι → Measure X) :
    klVariationalResp P α Q = by
      classical
      let u (m : ι) : ℝ≥0 := α.weights m *
        if klDiv P (Q m) = ∞ then 0 else Real.toNNReal (exp (-(klDiv P (Q m)).toReal))
      exact if hZ : (∑ k : ι, u k) = 0 then α else
        ⟨Finsupp.equivFunOnFinite.symm fun m ↦ u m / ∑ k : ι, u k, fun _ ↦ by simp, by
          rw [Finsupp.sum_fintype _ _ (by simp)]; simp only [Finsupp.coe_equivFunOnFinite_symm,
            div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hZ⟩ := by rfl

private lemma sum_klVariationalUnnorm_pos {P : Measure X} {α : StdSimplex ℝ≥0 ι} {Q : ι → Measure X}
    (hex : ∃ m : ι, 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞) : 0 < ∑ m : ι,
      (α.weights m : ℝ) * (if klDiv P (Q m) = ∞ then 0 else exp (-(klDiv P (Q m)).toReal)) := by
  obtain ⟨m₀, hm₀, hfin₀⟩ := hex
  refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> positivity))
    ⟨m₀, Finset.mem_univ m₀, ?_⟩
  simp only [hfin₀, ↓reduceIte]; exact mul_pos (NNReal.coe_pos.mpr hm₀) (exp_pos _)

/-- Real evaluation of `klVariationalResp P α Q` when a positive-weight component is finite. -/
theorem weights_klVariationalResp_coe_apply {P : Measure X} {α : StdSimplex ℝ≥0 ι}
    {Q : ι → Measure X} (hex : ∃ m : ι, 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞) (m : ι) :
    ((klVariationalResp P α Q).weights m : ℝ) = (α.weights m : ℝ) *
      (if klDiv P (Q m) = ∞ then 0 else exp (-(klDiv P (Q m)).toReal)) / ∑ k : ι,
        (α.weights k : ℝ) * (if klDiv P (Q k) = ∞ then 0 else exp (-(klDiv P (Q k)).toReal)) := by
  classical
  let u (k : ι) : ℝ≥0 := α.weights k *
    if klDiv P (Q k) = ∞ then 0 else Real.toNNReal (exp (-(klDiv P (Q k)).toReal))
  have hu (k : ι) : (u k : ℝ) = (α.weights k : ℝ) *
      (if klDiv P (Q k) = ∞ then 0 else exp (-(klDiv P (Q k)).toReal)) := by
    dsimp [u]; split_ifs <;> simp [(exp_pos _).le]
  have hZ : (∑ k : ι, u k) ≠ 0 := NNReal.coe_ne_zero.mp
    (by rw [NNReal.coe_sum]; simpa only [hu] using (sum_klVariationalUnnorm_pos hex).ne')
  have hw : (klVariationalResp P α Q).weights m = u m / ∑ k : ι, u k := by
    rw [klVariationalResp_def]; dsimp only; rw [dite_eq_right hZ]; simp [u]
  rw [hw, NNReal.coe_div, NNReal.coe_sum, hu]; simp only [hu]

/-- Clean real evaluation of `klVariationalResp P α Q` when all `klDiv P (Q m) ≠ ∞`. -/
theorem weights_klVariationalResp_coe_apply_of_ne_top {P : Measure X} {α : StdSimplex ℝ≥0 ι}
    {Q : ι → Measure X} (hfin : ∀ m : ι, klDiv P (Q m) ≠ ∞) (m : ι) :
    ((klVariationalResp P α Q).weights m : ℝ) = (α.weights m : ℝ) * exp (-(klDiv P (Q m)).toReal) /
      ∑ k : ι, (α.weights k : ℝ) * exp (-(klDiv P (Q k)).toReal) := by
  obtain ⟨m₀, hm₀⟩ := α.support_weights_nonempty
  simpa [hfin] using weights_klVariationalResp_coe_apply
    ⟨m₀, pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm₀), hfin m₀⟩ m

/-- Support characterization of `klVariationalResp P α Q`. -/
theorem weights_klVariationalResp_pos_iff {P : Measure X} {α : StdSimplex ℝ≥0 ι} {Q : ι → Measure X}
    (hex : ∃ m : ι, 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞) (m : ι) :
    0 < (klVariationalResp P α Q).weights m ↔ 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞ := by
  rw [← NNReal.coe_pos, weights_klVariationalResp_coe_apply hex m,
    div_pos_iff_of_pos_right (sum_klVariationalUnnorm_pos hex)]
  by_cases htop : klDiv P (Q m) = ∞ <;> simp [htop, mul_pos_iff_of_pos_right (exp_pos _)]

/-- Constant component families leave `klVariationalResp` equal to the prior weights `α`. -/
@[simp] theorem klVariationalResp_const (P Q₀ : Measure X) (α : StdSimplex ℝ≥0 ι) :
    klVariationalResp P α (fun _ ↦ Q₀) = α := by
  classical
  by_cases htop : klDiv P Q₀ = ∞
  · rw [klVariationalResp_def]; dsimp only; split_ifs with hZ
    · rfl
    · simp at hZ
  · obtain ⟨m₀, hm₀⟩ := α.support_weights_nonempty
    have hex : ∃ m : ι, 0 < α.weights m ∧ klDiv P Q₀ ≠ ∞ :=
      ⟨m₀, pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm₀), htop⟩
    refine StdSimplex.ext (Finsupp.ext fun m ↦ NNReal.eq ?_)
    rw [weights_klVariationalResp_coe_apply hex m]
    have hsum : (∑ k : ι, (α.weights k : ℝ)) = 1 := by exact_mod_cast α.total_of_fintype
    simp only [htop, ↓reduceIte, ← Finset.sum_mul, hsum, one_mul,
      mul_div_cancel_right₀ _ (exp_pos _).ne']

private lemma variational_objective_eq_neg_log_add {P : Measure X} {α γ : StdSimplex ℝ≥0 ι}
    {Q : ι → Measure X} (hfin : ∀ m : ι, 0 < γ.weights m → 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞) :
    (∃ m : ι, 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞) ∧
      (∀ m : ι, 0 < γ.weights m → 0 < (klVariationalResp P α Q).weights m) ∧
      ∑ m : ι, (γ.weights m : ℝ) * ((klDiv P (Q m)).toReal -
        log ((α.weights m : ℝ) / (γ.weights m : ℝ))) = -log (∑ m : ι, (α.weights m : ℝ) *
          (if klDiv P (Q m) = ∞ then 0 else exp (-(klDiv P (Q m)).toReal))) + ∑ m : ι,
            (γ.weights m : ℝ) * log ((γ.weights m : ℝ) / ((klVariationalResp P α Q).weights m : ℝ))
  := by
  obtain ⟨m₀, hm₀⟩ := γ.support_weights_nonempty
  have hex : ∃ m : ι, 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞ :=
    ⟨m₀, hfin m₀ (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm₀))⟩
  set Z := ∑ k : ι, (α.weights k : ℝ) *
    (if klDiv P (Q k) = ∞ then 0 else exp (-(klDiv P (Q k)).toReal))
  have hZ_pos : 0 < Z := sum_klVariationalUnnorm_pos hex
  have hsupp_star (m : ι) (hm : 0 < γ.weights m) : 0 < (klVariationalResp P α Q).weights m :=
    (weights_klVariationalResp_pos_iff hex m).mpr (hfin m hm)
  refine ⟨hex, hsupp_star, ?_⟩
  have hsum_one : ∑ m : ι, (γ.weights m : ℝ) = 1 := by exact_mod_cast γ.total_of_fintype
  rw [show -log Z = ∑ m : ι, (γ.weights m : ℝ) * (-log Z) by
    rw [← Finset.sum_mul, hsum_one, one_mul], ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hγ0 : γ.weights m = 0; · simp [hγ0]
  · have hγm : 0 < γ.weights m := pos_iff_ne_zero.mpr hγ0
    obtain ⟨hαm, hklm⟩ := hfin m hγm
    have hγ_r : 0 < (γ.weights m : ℝ) := NNReal.coe_pos.mpr hγm
    have hα_r : 0 < (α.weights m : ℝ) := NNReal.coe_pos.mpr hαm
    have hstar_eq : ((klVariationalResp P α Q).weights m : ℝ) =
        (α.weights m : ℝ) * exp (-(klDiv P (Q m)).toReal) / Z := by
      simpa only [hklm, ↓reduceIte] using weights_klVariationalResp_coe_apply hex m
    rw [log_div hγ_r.ne' (NNReal.coe_pos.mpr (hsupp_star m hγm)).ne', hstar_eq,
      log_div (mul_pos hα_r (exp_pos _)).ne' hZ_pos.ne', log_mul hα_r.ne' (exp_pos _).ne',
      log_exp, log_div hα_r.ne' hγ_r.ne']; ring

/-- Evaluating the Hershey–Olsen variational objective at `γ = klVariationalResp P α Q`. -/
theorem sum_mul_klVariationalResp_eq_neg_log {P : Measure X} {α : StdSimplex ℝ≥0 ι}
    {Q : ι → Measure X} (hex : ∃ m : ι, 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞) :
    ∑ m : ι, ((klVariationalResp P α Q).weights m : ℝ) * ((klDiv P (Q m)).toReal -
      log ((α.weights m : ℝ) / ((klVariationalResp P α Q).weights m : ℝ))) = -log (∑ m : ι,
        (α.weights m : ℝ) * (if klDiv P (Q m) = ∞ then 0 else exp (-(klDiv P (Q m)).toReal))) := by
  obtain ⟨_, _, hdecomp⟩ := variational_objective_eq_neg_log_add
    (fun m hm ↦ (weights_klVariationalResp_pos_iff hex m).mp hm)
  have h0 : ∑ m : ι, ((klVariationalResp P α Q).weights m : ℝ) *
      log (((klVariationalResp P α Q).weights m : ℝ) /
        ((klVariationalResp P α Q).weights m : ℝ)) = 0 := Finset.sum_eq_zero fun m _ ↦ by
    by_cases hm : ((klVariationalResp P α Q).weights m : ℝ) = 0 <;> simp [hm]
  linarith

/-- Clean LogSumExp evaluation at `γ = klVariationalResp P α Q` when `∀ m, klDiv P (Q m) ≠ ∞`. -/
theorem sum_mul_klVariationalResp_eq_neg_log_of_ne_top {P : Measure X} {α : StdSimplex ℝ≥0 ι}
    {Q : ι → Measure X} (hfin : ∀ m : ι, klDiv P (Q m) ≠ ∞) :
    ∑ m : ι, ((klVariationalResp P α Q).weights m : ℝ) * ((klDiv P (Q m)).toReal -
      log ((α.weights m : ℝ) / ((klVariationalResp P α Q).weights m : ℝ))) =
      -log (∑ m : ι, (α.weights m : ℝ) * exp (-(klDiv P (Q m)).toReal)) := by
  obtain ⟨m₀, hm₀⟩ := α.support_weights_nonempty
  simpa [hfin] using sum_mul_klVariationalResp_eq_neg_log
    ⟨m₀, pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm₀), hfin m₀⟩

/-- **Global optimality of `klVariationalResp`** over all `γ` with finite variational objective. -/
theorem neg_log_sum_exp_le_variational_bound {P : Measure X} {α γ : StdSimplex ℝ≥0 ι}
    {Q : ι → Measure X} (hfin : ∀ m : ι, 0 < γ.weights m → 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞) :
    -log (∑ m : ι, (α.weights m : ℝ) *
        (if klDiv P (Q m) = ∞ then 0 else exp (-(klDiv P (Q m)).toReal))) ≤ ∑ m : ι,
      (γ.weights m : ℝ) * ((klDiv P (Q m)).toReal - log ((α.weights m : ℝ) / (γ.weights m : ℝ))) :=
  by let _ : MeasurableSpace ι := ⊤; have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
     obtain ⟨_, hsupp_star, hdecomp⟩ := variational_objective_eq_neg_log_add hfin
     rw [hdecomp, ← toReal_klDiv_categoricalMeasure hsupp_star]
     linarith [ENNReal.toReal_nonneg (a := klDiv (categoricalMeasure γ)
       (categoricalMeasure (klVariationalResp P α Q)))]

/-- **Unique global minimizer characterization of `klVariationalResp`**. -/
theorem variational_bound_eq_neg_log_sum_exp_iff {P : Measure X} {α γ : StdSimplex ℝ≥0 ι}
    {Q : ι → Measure X} (hfin : ∀ m : ι, 0 < γ.weights m → 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞) :
    ∑ m : ι, (γ.weights m : ℝ) *
        ((klDiv P (Q m)).toReal - log ((α.weights m : ℝ) / (γ.weights m : ℝ))) = -log (∑ m : ι,
      (α.weights m : ℝ) * (if klDiv P (Q m) = ∞ then 0 else exp (-(klDiv P (Q m)).toReal))) ↔
      γ = klVariationalResp P α Q := by
  let _ : MeasurableSpace ι := ⊤; have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  obtain ⟨hex, hsupp_star, hdecomp⟩ := variational_objective_eq_neg_log_add hfin
  refine ⟨fun heq ↦ ?_, fun hγ ↦ by subst hγ; exact sum_mul_klVariationalResp_eq_neg_log hex⟩
  rw [hdecomp, ← toReal_klDiv_categoricalMeasure hsupp_star] at heq
  have hne := (klDiv_categoricalMeasure_ne_top_iff γ _).mpr hsupp_star
  have htr0 : (klDiv (categoricalMeasure γ)
      (categoricalMeasure (klVariationalResp P α Q))).toReal = 0 := by linarith
  have hcat := klDiv_eq_zero_iff.mp (by rw [← ENNReal.ofReal_toReal hne, htr0, ENNReal.ofReal_zero])
  refine StdSimplex.ext (Finsupp.ext fun m ↦ ?_)
  simpa only [categoricalMeasure_singleton, ENNReal.coe_inj] using
    congrArg (fun μ : Measure ι ↦ μ {m}) hcat

/-- **Collapsed LogSumExp variational upper bound (general form)**. -/
theorem toReal_klDiv_finiteMixtureMeasure_le_neg_log_ite (P : Measure X) [IsProbabilityMeasure P]
    {α : StdSimplex ℝ≥0 ι} {Q : ι → Measure X} [∀ m, IsProbabilityMeasure (Q m)]
    (hex : ∃ m : ι, 0 < α.weights m ∧ klDiv P (Q m) ≠ ∞) :
    (klDiv P (finiteMixtureMeasure α Q)).toReal ≤ -log (∑ m : ι,
      (α.weights m : ℝ) * (if klDiv P (Q m) = ∞ then 0 else exp (-(klDiv P (Q m)).toReal))) :=
  (toReal_klDiv_finiteMixtureMeasure_le P
    (fun m hm ↦ (weights_klVariationalResp_pos_iff hex m).mp hm)).trans_eq
    (sum_mul_klVariationalResp_eq_neg_log hex)

/-- **Collapsed LogSumExp variational upper bound (finite-component form)**. -/
theorem toReal_klDiv_finiteMixtureMeasure_le_neg_log (P : Measure X) [IsProbabilityMeasure P]
    (α : StdSimplex ℝ≥0 ι) {Q : ι → Measure X} [∀ m, IsProbabilityMeasure (Q m)]
    (hfin : ∀ m : ι, klDiv P (Q m) ≠ ∞) : (klDiv P (finiteMixtureMeasure α Q)).toReal ≤
      -log (∑ m : ι, (α.weights m : ℝ) * exp (-(klDiv P (Q m)).toReal)) := by
  obtain ⟨m₀, hm₀⟩ := α.support_weights_nonempty
  simpa [hfin] using toReal_klDiv_finiteMixtureMeasure_le_neg_log_ite P
    ⟨m₀, pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm₀), hfin m₀⟩
end MixtureVariationalBound
/-! ### Bromiley's Gaussian product integral and Durrieu–Thiran–Kelly lower bound -/
section GaussianProductLowerBound
/-- Bromiley's closed-form univariate Gaussian product scaling factor. -/
noncomputable def gaussianProductIntegral1D (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) : ℝ :=
  (sqrt (2 * π * ((v₁ : ℝ) + v₂)))⁻¹ * exp (-(m₁ - m₂) ^ 2 / (2 * ((v₁ : ℝ) + v₂)))

/-- Definitional unfolding of `gaussianProductIntegral1D`. -/
theorem gaussianProductIntegral1D_def (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    gaussianProductIntegral1D m₁ m₂ v₁ v₂ =
      (sqrt (2 * π * ((v₁ : ℝ) + v₂)))⁻¹ * exp (-(m₁ - m₂) ^ 2 / (2 * ((v₁ : ℝ) + v₂))) := by rfl

/-- Identification of `gaussianProductIntegral1D` with `gaussianPDFReal m₂ (v₁ + v₂) m₁`. -/
theorem gaussianProductIntegral1D_eq_gaussianPDFReal (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    gaussianProductIntegral1D m₁ m₂ v₁ v₂ = gaussianPDFReal m₂ (v₁ + v₂) m₁ := by
  rw [gaussianProductIntegral1D_def, gaussianPDFReal_def, NNReal.coe_add]

/-- Symmetry of `gaussianProductIntegral1D`. -/
theorem gaussianProductIntegral1D_comm (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    gaussianProductIntegral1D m₁ m₂ v₁ v₂ = gaussianProductIntegral1D m₂ m₁ v₂ v₁ := by
  rw [gaussianProductIntegral1D_def, gaussianProductIntegral1D_def, add_comm (v₁ : ℝ),
    show -(m₁ - m₂) ^ 2 = -(m₂ - m₁) ^ 2 by ring]

/-- Nonnegativity of `gaussianProductIntegral1D`. -/
theorem gaussianProductIntegral1D_nonneg (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    0 ≤ gaussianProductIntegral1D m₁ m₂ v₁ v₂ :=
  gaussianProductIntegral1D_eq_gaussianPDFReal m₁ m₂ v₁ v₂ ▸ gaussianPDFReal_nonneg _ _ _

/-- Vanishing of `gaussianProductIntegral1D` at `v₁ = v₂ = 0`. -/
@[simp] theorem gaussianProductIntegral1D_zero_zero (m₁ m₂ : ℝ) :
    gaussianProductIntegral1D m₁ m₂ 0 0 = 0 := by
  simp [gaussianProductIntegral1D_def]

/-- Strict positivity of `gaussianProductIntegral1D` when `0 < (v₁ : ℝ) + v₂`. -/
theorem gaussianProductIntegral1D_pos (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv : 0 < (v₁ : ℝ) + v₂) :
    0 < gaussianProductIntegral1D m₁ m₂ v₁ v₂ := by rw [gaussianProductIntegral1D_def]; positivity

/-- **Bromiley's pointwise product identity for two univariate Gaussian densities**. -/
theorem gaussianPDFReal_mul_gaussianPDFReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ ≠ 0) (x : ℝ) : gaussianPDFReal m₁ v₁ x * gaussianPDFReal m₂ v₂ x =
      gaussianProductIntegral1D m₁ m₂ v₁ v₂ *
        gaussianPDFReal (((v₂ : ℝ) * m₁ + (v₁ : ℝ) * m₂) / ((v₁ : ℝ) + v₂))
          (v₁ * v₂ / (v₁ + v₂)) x := by
  have hs₁ : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hs₂ : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hsum : (0 : ℝ) < (v₁ : ℝ) + v₂ := add_pos hs₁ hs₂
  rw [gaussianPDFReal_def, gaussianPDFReal_def, gaussianProductIntegral1D_def, gaussianPDFReal_def]
  dsimp only; rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, mul_mul_mul_comm,
    mul_mul_mul_comm _ (exp _), ← mul_inv, ← mul_inv, ← sqrt_mul (by positivity),
    ← sqrt_mul (by positivity), ← exp_add, ← exp_add]
  congr 1; · congr 2; field_simp [hsum.ne']
  · congr 1; field_simp [hs₁.ne', hs₂.ne', hsum.ne']; ring

/-- **Bromiley's 1D Gaussian product integral (Lebesgue form)**. -/
theorem integral_gaussianPDFReal_mul_gaussianPDFReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ ≠ 0) : ∫ x : ℝ, gaussianPDFReal m₁ v₁ x * gaussianPDFReal m₂ v₂ x =
      gaussianProductIntegral1D m₁ m₂ v₁ v₂ := by
  have hv_pos : 0 < v₁ + v₂ := add_pos_of_pos_of_nonneg (pos_iff_ne_zero.mpr hv₁) (zero_le : 0 ≤ v₂)
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal m₁ m₂ hv₁ hv₂]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _
    (div_ne_zero (mul_ne_zero hv₁ hv₂) hv_pos.ne'), mul_one]

/-- **Bromiley's 1D Gaussian product integral (`gaussianReal` expectation form)**. -/
theorem integral_gaussianPDFReal_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ ≠ 0) : ∫ x : ℝ, gaussianPDFReal m₂ v₂ x ∂gaussianReal m₁ v₁ =
      gaussianProductIntegral1D m₁ m₂ v₁ v₂ := by
  rw [integral_gaussianReal_eq_integral_smul hv₁]
  simpa only [smul_eq_mul] using integral_gaussianPDFReal_mul_gaussianPDFReal m₁ m₂ hv₁ hv₂
section DiagProduct
variable {d ι : Type*} [Fintype d] [Fintype ι]
/-- Closed-form product integral for two `d`-dimensional diagonal Gaussian densities. -/
noncomputable def diagGaussianProductIntegral (m₁ m₂ : d → ℝ) (v₁ v₂ : d → ℝ≥0) : ℝ :=
  ∏ j : d, gaussianProductIntegral1D (m₁ j) (m₂ j) (v₁ j) (v₂ j)

/-- Definitional unfolding of `diagGaussianProductIntegral`. -/
theorem diagGaussianProductIntegral_def (m₁ m₂ : d → ℝ) (v₁ v₂ : d → ℝ≥0) :
    diagGaussianProductIntegral m₁ m₂ v₁ v₂ =
      ∏ j : d, gaussianProductIntegral1D (m₁ j) (m₂ j) (v₁ j) (v₂ j) := by rfl

/-- Symmetry of `diagGaussianProductIntegral`. -/
theorem diagGaussianProductIntegral_comm (m₁ m₂ : d → ℝ) (v₁ v₂ : d → ℝ≥0) :
    diagGaussianProductIntegral m₁ m₂ v₁ v₂ = diagGaussianProductIntegral m₂ m₁ v₂ v₁ := by
  simp_rw [diagGaussianProductIntegral_def, gaussianProductIntegral1D_comm]

/-- Empty coordinate index simplifies `diagGaussianProductIntegral` to `1`. -/
@[simp] theorem diagGaussianProductIntegral_of_isEmpty [IsEmpty d] (m₁ m₂ : d → ℝ)
    (v₁ v₂ : d → ℝ≥0) : diagGaussianProductIntegral m₁ m₂ v₁ v₂ = 1 := by
  simp [diagGaussianProductIntegral_def]

/-- Vanishing of `diagGaussianProductIntegral` at `v₁ = v₂ = 0` on nonempty index sets. -/
@[simp] theorem diagGaussianProductIntegral_zero_zero [Nonempty d] (m₁ m₂ : d → ℝ) :
    diagGaussianProductIntegral m₁ m₂ 0 0 = 0 := by
  simp [diagGaussianProductIntegral_def]

/-- Nonnegativity of `diagGaussianProductIntegral`. -/
theorem diagGaussianProductIntegral_nonneg (m₁ m₂ : d → ℝ) (v₁ v₂ : d → ℝ≥0) :
    0 ≤ diagGaussianProductIntegral m₁ m₂ v₁ v₂ :=
  Finset.prod_nonneg fun j _ ↦ gaussianProductIntegral1D_nonneg (m₁ j) (m₂ j) (v₁ j) (v₂ j)

/-- Strict positivity of `diagGaussianProductIntegral` when `∀ j, 0 < (v₁ j : ℝ) + v₂ j`. -/
theorem diagGaussianProductIntegral_pos (m₁ m₂ : d → ℝ) {v₁ v₂ : d → ℝ≥0}
    (hv : ∀ j : d, 0 < (v₁ j : ℝ) + v₂ j) : 0 < diagGaussianProductIntegral m₁ m₂ v₁ v₂ :=
  Finset.prod_pos fun j _ ↦ gaussianProductIntegral1D_pos (m₁ j) (m₂ j) (hv j)

private lemma prod_sqrt_eq {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ j ∈ s, 0 ≤ f j) :
    ∏ j ∈ s, sqrt (f j) = sqrt (∏ j ∈ s, f j) := by
  classical induction s using Finset.induction_on with | empty => simp | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, ih fun j hj ↦
      hf j (Finset.mem_insert_of_mem hj), ← sqrt_mul (hf a (Finset.mem_insert_self a t))]

/-- Combined exponential-over-product-root form of `diagGaussianProductIntegral`. -/
theorem diagGaussianProductIntegral_eq_exp_div_sqrt (m₁ m₂ : d → ℝ) {v₁ v₂ : d → ℝ≥0}
    (hv : ∀ j : d, 0 < (v₁ j : ℝ) + v₂ j) : diagGaussianProductIntegral m₁ m₂ v₁ v₂ =
      exp (-∑ j : d, (m₁ j - m₂ j) ^ 2 / (2 * ((v₁ j : ℝ) + v₂ j))) /
        sqrt (∏ j : d, (2 * π * ((v₁ j : ℝ) + v₂ j))) := by
  rw [diagGaussianProductIntegral_def]; simp_rw [gaussianProductIntegral1D_def]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    prod_sqrt_eq _ _ fun j _ ↦ (mul_pos two_pi_pos (hv j)).le, ← exp_sum, div_eq_inv_mul]
  congr 2; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ neg_div _ _

/-- **Bromiley's `d`-dimensional diagonal Gaussian product integral**. -/
theorem integral_prod_gaussianPDFReal_pi_gaussianReal (m₁ m₂ : d → ℝ) {v₁ v₂ : d → ℝ≥0}
    (hv₁ : ∀ j : d, v₁ j ≠ 0) (hv₂ : ∀ j : d, v₂ j ≠ 0) :
    ∫ x : d → ℝ, (∏ j : d, gaussianPDFReal (m₂ j) (v₂ j) (x j))
      ∂(Measure.pi fun j ↦ gaussianReal (m₁ j) (v₁ j)) = diagGaussianProductIntegral m₁ m₂ v₁ v₂ :=
  by rw [integral_fintype_prod_eq_prod (f := fun j y ↦ gaussianPDFReal (m₂ j) (v₂ j) y)
       (μ := fun j ↦ gaussianReal (m₁ j) (v₁ j)), diagGaussianProductIntegral_def]
     exact Finset.prod_congr rfl fun j _ ↦ integral_gaussianPDFReal_gaussianReal _ _ (hv₁ j) (hv₂ j)

private lemma integrable_sum_and_integral {X α : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) {f : α → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical induction s using Finset.induction_on with | empty => simp | insert a t hat ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a t); simp_rw [Finset.sum_insert hat]
    exact ⟨ha_int.add ht_int, (integral_add ha_int ht_int).trans (congrArg _ ht_eq)⟩

private lemma lintegral_sum_eq {X α : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset α)
    {f : α → X → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical induction s using Finset.induction_on with | empty => simp | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]; rw [lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma pi_gaussianReal_eq_volume_withDensity (m : d → ℝ) {v : d → ℝ≥0}
    (hv : ∀ j : d, v j ≠ 0) : (Measure.pi fun j : d ↦ gaussianReal (m j) (v j)) =
      (volume : Measure (d → ℝ)).withDensity
        fun x ↦ ENNReal.ofReal (∏ j : d, gaussianPDFReal (m j) (v j) (x j)) := by
  have h1 (j : d) : volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal (m j) (v j) y)) =
      gaussianReal (m j) (v j) := by rw [gaussianReal_of_var_ne_zero (m j) (hv j), gaussianPDF_def]
  have (j : d) : IsProbabilityMeasure
      (volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal (m j) (v j) y)) :=
    h1 j ▸ inferInstance
  change Measure.pi (fun j : d ↦ gaussianReal (m j) (v j)) =
    (Measure.pi fun _ : d ↦ (volume : Measure ℝ)).withDensity _
  rw [funext fun j ↦ (h1 j).symm, TauCeti.pi_withDensity (fun _ : d ↦ (volume : Measure ℝ))
    fun j ↦ (measurable_gaussianPDFReal (m j) (v j)).ennreal_ofReal]
  exact withDensity_congr_ae (ae_of_all _ fun x ↦
    (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ gaussianPDFReal_nonneg (m j) (v j) (x j)).symm)

private lemma finiteMixture_withDensity_eq {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (α : StdSimplex ℝ≥0 ι) {f : ι → X → ℝ} (hf_meas : ∀ m : ι, Measurable (f m))
    (hf_nn : ∀ m x, 0 ≤ f m x) : finiteMixtureMeasure α
      (fun m ↦ ν.withDensity fun x ↦ ENNReal.ofReal (f m x)) =
      ν.withDensity fun x ↦ ENNReal.ofReal (∑ m : ι, (α.weights m : ℝ) * f m x) := by
  ext s hs; rw [finiteMixtureMeasure_def, _root_.sum_apply, withDensity_apply _ hs]
  have hpt (x : X) : ENNReal.ofReal (∑ m : ι, (α.weights m : ℝ) * f m x) =
      ∑ m : ι, (α.weights m : ℝ≥0∞) * ENNReal.ofReal (f m x) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ mul_nonneg (NNReal.coe_nonneg _) (hf_nn m x)]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  simp_rw [hpt]; rw [lintegral_sum_eq (ν.restrict s) Finset.univ
    fun m _ ↦ ((hf_meas m).ennreal_ofReal).const_mul _]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_apply, smul_eq_mul, withDensity_apply _ hs,
    lintegral_const_mul _ (hf_meas m).ennreal_ofReal]

private lemma integrable_and_integral_log_prod_gaussianPDFReal (m_p : d → ℝ) {v_p : d → ℝ≥0}
    (hv_p : ∀ j : d, v_p j ≠ 0) :
    Integrable (fun x : d → ℝ ↦ log (∏ j : d, gaussianPDFReal (m_p j) (v_p j) (x j)))
        (Measure.pi fun j : d ↦ gaussianReal (m_p j) (v_p j)) ∧
      (∫ x : d → ℝ, log (∏ j : d, gaussianPDFReal (m_p j) (v_p j) (x j))
        ∂(Measure.pi fun j : d ↦ gaussianReal (m_p j) (v_p j))) =
        -(1 / 2 : ℝ) * log ((2 * π * exp 1) ^ Fintype.card d * ∏ j : d, (v_p j : ℝ)) := by
  set P := Measure.pi fun j : d ↦ gaussianReal (m_p j) (v_p j)
  have hlog_eq (x : d → ℝ) : log (∏ j : d, gaussianPDFReal (m_p j) (v_p j) (x j)) =
      ∑ j : d, (-(1 / 2 : ℝ) * log (2 * π * (v_p j : ℝ)) - (x j - m_p j) ^ 2 / (2 * (v_p j : ℝ))) :=
    by rw [log_prod fun j _ ↦ (gaussianPDFReal_pos (m_p j) (v_p j) (x j) (hv_p j)).ne']
       refine Finset.sum_congr rfl fun j _ ↦ ?_
       have hvj : (0 : ℝ) < v_p j := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv_p j))
       rw [gaussianPDFReal_def]; dsimp only
       rw [log_mul (by positivity) (exp_pos _).ne', log_inv, log_sqrt (by positivity), log_exp]
       ring
  have h1d (j : d) : Integrable (fun y : ℝ ↦ -(1 / 2 : ℝ) * log (2 * π * (v_p j : ℝ)) -
      (y - m_p j) ^ 2 / (2 * (v_p j : ℝ))) (gaussianReal (m_p j) (v_p j)) :=
    (integrable_const _).sub
      ((integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) (m_p j)).div_const _)
  obtain ⟨hint, heq⟩ := integrable_sum_and_integral (μ := P) Finset.univ fun j _ ↦
    integrable_comp_eval (μ := fun i ↦ gaussianReal (m_p i) (v_p i)) (h1d j)
  simp_rw [← hlog_eq] at hint heq; refine ⟨hint, heq.trans ?_⟩
  have hval (j : d) : ∫ x : d → ℝ, (-(1 / 2 : ℝ) * log (2 * π * (v_p j : ℝ)) -
      (x j - m_p j) ^ 2 / (2 * (v_p j : ℝ))) ∂P =
      -(1 / 2 : ℝ) * log (2 * π * exp 1 * (v_p j : ℝ)) := by
    have hvj : (0 : ℝ) < v_p j := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv_p j))
    rw [integral_comp_eval (μ := fun i ↦ gaussianReal (m_p i) (v_p i)) (h1d j).aestronglyMeasurable,
      integral_sub (integrable_const _)
        ((integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) (m_p j)).div_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div,
      integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) (m_p j),
      integral_id_gaussianReal, variance_id_gaussianReal, sub_self, sq, mul_zero, add_zero,
      div_mul_eq_div_div_swap, div_self hvj.ne',
      show 2 * π * exp 1 * (v_p j : ℝ) = (2 * π * (v_p j : ℝ)) * exp 1 by ring,
      log_mul (by positivity) (exp_pos 1).ne', log_exp]; ring
  simp_rw [hval, ← Finset.mul_sum]; congr 1
  rw [← log_prod fun j _ ↦ by
    have : (0 : ℝ) < v_p j := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv_p j)); positivity,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

private lemma integral_log_le_log_integral {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {q : X → ℝ} (hq_pos : ∀ x, 0 < q x) (hq_int : Integrable q P)
    (hlog_int : Integrable (fun x ↦ log (q x)) P) : ∫ x, log (q x) ∂P ≤ log (∫ x, q x ∂P) := by
  set M := ∫ x, q x ∂P
  have hM_pos : 0 < M := by
    have hsupp : Function.support q = univ := eq_univ_of_forall fun x ↦ (hq_pos x).ne'
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hq_pos x).le) hq_int, hsupp]; simp
  have hpt (x : X) : log (q x) ≤ (log M - 1) + q x / M := by
    have h := log_le_sub_one_of_pos (div_pos (hq_pos x) hM_pos)
    rw [log_div (hq_pos x).ne' hM_pos.ne'] at h; linarith
  have hmono : ∫ x, log (q x) ∂P ≤ ∫ x, ((log M - 1) + q x / M) ∂P :=
    integral_mono hlog_int ((integrable_const (log M - 1)).add (hq_int.div_const M)) hpt
  rw [integral_add (integrable_const _) (hq_int.div_const M), integral_const, integral_div,
    probReal_univ, smul_eq_mul, one_mul, div_self hM_pos.ne'] at hmono; linarith

/-- Finiteness of KL divergence from a diagonal Gaussian to a diagonal Gaussian mixture. -/
theorem klDiv_pi_gaussianReal_finiteMixtureMeasure_ne_top (m_p : d → ℝ) {v_p : d → ℝ≥0}
    (hv_p : ∀ j : d, v_p j ≠ 0) (α : StdSimplex ℝ≥0 ι) (m_q : ι → d → ℝ) {v_q : ι → d → ℝ≥0}
    (hv_q : ∀ m j, v_q m j ≠ 0) : klDiv (Measure.pi fun j : d ↦ gaussianReal (m_p j) (v_p j))
      (finiteMixtureMeasure α (fun m ↦ Measure.pi fun j : d ↦ gaussianReal (m_q m j) (v_q m j))) ≠
      ∞ := klDiv_finiteMixtureMeasure_ne_top (γ := α) _ fun m hm ↦
    ⟨hm, klDiv_pi_gaussianReal_ne_top m_p (m_q m) hv_p (hv_q m)⟩

/-- **Durrieu–Thiran–Kelly product-of-Gaussians lower bound** for diagonal Gaussian mixtures. -/
theorem neg_half_log_sub_log_le_toReal_klDiv_pi_gaussianReal_finiteMixtureMeasure (m_p : d → ℝ)
    {v_p : d → ℝ≥0} (hv_p : ∀ j : d, v_p j ≠ 0) (α : StdSimplex ℝ≥0 ι) (m_q : ι → d → ℝ)
    {v_q : ι → d → ℝ≥0} (hv_q : ∀ m j, v_q m j ≠ 0) :
    -(1 / 2 : ℝ) * log ((2 * π * exp 1) ^ Fintype.card d * ∏ j : d, (v_p j : ℝ)) -
      log (∑ m : ι, (α.weights m : ℝ) * diagGaussianProductIntegral m_p (m_q m) v_p (v_q m)) ≤
      (klDiv (Measure.pi fun j : d ↦ gaussianReal (m_p j) (v_p j))
        (finiteMixtureMeasure α
          (fun m ↦ Measure.pi fun j : d ↦ gaussianReal (m_q m j) (v_q m j)))).toReal := by
  set P := Measure.pi fun j : d ↦ gaussianReal (m_p j) (v_p j)
  set Q := finiteMixtureMeasure α (fun m ↦ Measure.pi fun j : d ↦ gaussianReal (m_q m j) (v_q m j))
  let p (x : d → ℝ) : ℝ := ∏ j : d, gaussianPDFReal (m_p j) (v_p j) (x j)
  let q_m (m : ι) (x : d → ℝ) : ℝ := ∏ j : d, gaussianPDFReal (m_q m j) (v_q m j) (x j)
  let q (x : d → ℝ) : ℝ := ∑ m : ι, (α.weights m : ℝ) * q_m m x
  have hp_pos (x : d → ℝ) : 0 < p x :=
    Finset.prod_pos fun j _ ↦ gaussianPDFReal_pos (m_p j) (v_p j) (x j) (hv_p j)
  have hqm_pos (m : ι) (x : d → ℝ) : 0 < q_m m x :=
    Finset.prod_pos fun j _ ↦ gaussianPDFReal_pos (m_q m j) (v_q m j) (x j) (hv_q m j)
  obtain ⟨m₀, hm₀⟩ := α.support_weights_nonempty
  have hq_pos (x : d → ℝ) : 0 < q x :=
    Finset.sum_pos' (fun m _ ↦ mul_nonneg (NNReal.coe_nonneg _) (hqm_pos m x).le) ⟨m₀,
      Finset.mem_univ m₀, mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp hm₀))) (hqm_pos m₀ x)⟩
  have hp_meas : Measurable p := Finset.measurable_prod _ fun j _ ↦
    (measurable_gaussianPDFReal (m_p j) (v_p j)).comp (measurable_pi_apply j)
  have hqm_meas (m : ι) : Measurable (q_m m) := Finset.measurable_prod _ fun j _ ↦
    (measurable_gaussianPDFReal (m_q m j) (v_q m j)).comp (measurable_pi_apply j)
  have hq_meas : Measurable q := Finset.measurable_sum _ fun m _ ↦ (hqm_meas m).const_mul _
  have hP_wd : P = (volume : Measure (d → ℝ)).withDensity fun x ↦ ENNReal.ofReal (p x) :=
    pi_gaussianReal_eq_volume_withDensity m_p hv_p
  have hQ_wd : Q = (volume : Measure (d → ℝ)).withDensity fun x ↦ ENNReal.ofReal (q x) := by
    change finiteMixtureMeasure α _ = _
    rw [funext fun m ↦ pi_gaussianReal_eq_volume_withDensity (m_q m) (hv_q m)]
    exact finiteMixture_withDensity_eq volume α hqm_meas fun m x ↦ (hqm_pos m x).le
  obtain ⟨hPQ, hint_llr⟩ := klDiv_ne_top_iff.mp
    (klDiv_pi_gaussianReal_finiteMixtureMeasure_ne_top m_p hv_p α m_q hv_q)
  have hP_vol : P ≪ (volume : Measure (d → ℝ)) := hP_wd ▸ withDensity_absolutelyContinuous _ _
  have hQ_vol : Q ≪ (volume : Measure (d → ℝ)) := hQ_wd ▸ withDensity_absolutelyContinuous _ _
  have hvol_Q : (volume : Measure (d → ℝ)) ≪ Q := hQ_wd ▸ withDensity_absolutelyContinuous'
    hq_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hq_pos x)).ne')
  have hllr_ae : llr P Q =ᵐ[P] fun x ↦ log (p x) - log (q x) := by
    filter_upwards [hP_vol.ae_le (hvol_Q.ae_le (Measure.rnDeriv_eq_div hP_vol hQ_vol)),
      hP_vol.ae_le (hP_wd ▸ Measure.rnDeriv_withDensity volume hp_meas.ennreal_ofReal),
      hP_vol.ae_le (hQ_wd ▸ Measure.rnDeriv_withDensity volume hq_meas.ennreal_ofReal)]
      with x hx hp_x hq_x
    dsimp only [llr_def]; rw [hx, hp_x, hq_x, ENNReal.toReal_div, ENNReal.toReal_ofReal
      (hp_pos x).le, ENNReal.toReal_ofReal (hq_pos x).le, log_div (hp_pos x).ne' (hq_pos x).ne']
  obtain ⟨hint_log_p, hval_log_p⟩ := integrable_and_integral_log_prod_gaussianPDFReal m_p hv_p
  have hint_log_q : Integrable (fun x ↦ log (q x)) P :=
    (hint_log_p.sub (hint_llr.congr hllr_ae)).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply, p]; ring)
  have hqm_int (m : ι) : Integrable (q_m m) P := by
    refine Integrable.of_bound (hqm_meas m).aestronglyMeasurable
      (∏ j : d, (sqrt (2 * π * (v_q m j : ℝ)))⁻¹) (ae_of_all _ fun x ↦ ?_)
    rw [norm_of_nonneg (hqm_pos m x).le]
    refine Finset.prod_le_prod₀ (fun j _ ↦ gaussianPDFReal_nonneg _ _ _) fun j _ ↦ ?_
    rw [gaussianPDFReal_def]; dsimp only
    refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ?_)
    have : (0 : ℝ) < v_q m j := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv_q m j))
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  obtain ⟨hq_int, hq_sum⟩ := integrable_sum_and_integral (μ := P) Finset.univ fun m _ ↦
    (hqm_int m).const_mul (α.weights m : ℝ)
  have hq_integral : ∫ x, q x ∂P =
      ∑ m : ι, (α.weights m : ℝ) * diagGaussianProductIntegral m_p (m_q m) v_p (v_q m) :=
    hq_sum.trans (Finset.sum_congr rfl fun m _ ↦ by rw [integral_const_mul,
      integral_prod_gaussianPDFReal_pi_gaussianReal m_p (m_q m) hv_p (hv_q m)])
  have hjensen := hq_integral ▸ integral_log_le_log_integral hq_pos hq_int hint_log_q
  rw [toReal_klDiv_of_measure_eq hPQ (by simp), integral_congr_ae hllr_ae,
    integral_sub hint_log_p hint_log_q, hval_log_p]; linarith

private lemma gaussianMixtureMeasure_eq_finiteMixtureMeasure (α : StdSimplex ℝ≥0 ι)
    (m_q : ι → ℝ) (v_q : ι → ℝ≥0) : gaussianMixtureMeasure α m_q v_q =
      finiteMixtureMeasure α fun m ↦ gaussianReal (m_q m) (v_q m) := by
  rw [gaussianMixtureMeasure_def, finiteMixtureMeasure_def]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  have : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map ν e
  exact le_antisymm (klDiv_map_le μ ν e.measurable) (by
    simpa [Measure.map_map e.symm.measurable e.measurable] using
      klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable)

/-- Finiteness of `klDiv (gaussianReal m_p v_p) (gaussianMixtureMeasure α m_q v_q)`. -/
theorem klDiv_gaussianReal_gaussianMixtureMeasure_ne_top (m_p : ℝ) {v_p : ℝ≥0} (hv_p : v_p ≠ 0)
    (α : StdSimplex ℝ≥0 ι) (m_q : ι → ℝ) {v_q : ι → ℝ≥0} (hv_q : ∀ m : ι, v_q m ≠ 0) :
    klDiv (gaussianReal m_p v_p) (gaussianMixtureMeasure α m_q v_q) ≠ ∞ := by
  rw [gaussianMixtureMeasure_eq_finiteMixtureMeasure]
  exact klDiv_finiteMixtureMeasure_ne_top (γ := α) _ fun m hm ↦
    ⟨hm, klDiv_gaussianReal_ne_top hv_p (hv_q m)⟩

/-- **Univariate Durrieu–Thiran–Kelly lower bound** against `gaussianMixtureMeasure`. -/
theorem neg_half_log_sub_log_le_toReal_klDiv_gaussianMixtureMeasure (m_p : ℝ) {v_p : ℝ≥0}
    (hv_p : v_p ≠ 0) (α : StdSimplex ℝ≥0 ι) (m_q : ι → ℝ) {v_q : ι → ℝ≥0}
    (hv_q : ∀ m : ι, v_q m ≠ 0) : -(1 / 2 : ℝ) * log (2 * π * exp 1 * (v_p : ℝ)) -
      log (∑ m : ι, (α.weights m : ℝ) * gaussianProductIntegral1D m_p (m_q m) v_p (v_q m)) ≤
      (klDiv (gaussianReal m_p v_p) (gaussianMixtureMeasure α m_q v_q)).toReal := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have h1 (μ : Measure ℝ) [IsProbabilityMeasure μ] : (Measure.pi fun _ : Fin 1 ↦ μ).map e = μ := by
    simpa [e] using (measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0).map_eq
  have hmix_map : (finiteMixtureMeasure α
      (fun m ↦ Measure.pi fun _ : Fin 1 ↦ gaussianReal (m_q m) (v_q m))).map e =
      gaussianMixtureMeasure α m_q v_q := by
    ext s hs; rw [Measure.map_apply e.measurable hs, finiteMixtureMeasure_def, _root_.sum_apply,
      gaussianMixtureMeasure_def, _root_.sum_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← Measure.map_apply e.measurable hs, h1]
  have hdtk := neg_half_log_sub_log_le_toReal_klDiv_pi_gaussianReal_finiteMixtureMeasure
    (d := Fin 1) (fun _ ↦ m_p) (v_p := fun _ ↦ v_p) (fun _ ↦ hv_p) α
    (fun m _ ↦ m_q m) (v_q := fun m _ ↦ v_q m) (fun m _ ↦ hv_q m)
  rw [← klDiv_map_measurableEquiv _ _ e, h1, hmix_map, Fintype.card_fin, pow_one,
    Fin.prod_univ_one] at hdtk; simpa [diagGaussianProductIntegral_def] using hdtk

/-- **Univariate collapsed LogSumExp variational upper bound** against `gaussianMixtureMeasure`. -/
theorem toReal_klDiv_gaussianMixtureMeasure_le_neg_log (m_p : ℝ) {v_p : ℝ≥0} (hv_p : v_p ≠ 0)
    (α : StdSimplex ℝ≥0 ι) (m_q : ι → ℝ) {v_q : ι → ℝ≥0} (hv_q : ∀ m : ι, v_q m ≠ 0) :
    (klDiv (gaussianReal m_p v_p) (gaussianMixtureMeasure α m_q v_q)).toReal ≤
      -log (∑ m : ι, (α.weights m : ℝ) *
        exp (-(klDiv (gaussianReal m_p v_p) (gaussianReal (m_q m) (v_q m))).toReal)) := by
  rw [gaussianMixtureMeasure_eq_finiteMixtureMeasure]
  exact toReal_klDiv_finiteMixtureMeasure_le_neg_log (gaussianReal m_p v_p) α
    fun m ↦ klDiv_gaussianReal_ne_top hv_p (hv_q m)
end DiagProduct
end GaussianProductLowerBound
/-! ### Concrete non-vacuity and strict-gap witness -/
/-- Non-vacuity and strict-gap witness for `gaussianReal 0 1` against the bimodal mixture
`Q = gaussianMixtureMeasure (uniformStdSimplex Bool) (±1) 1`. -/
theorem standardNormal_bimodalGaussianMixture_bounds :
    let Q := gaussianMixtureMeasure (uniformStdSimplex Bool)
      (fun b : Bool ↦ if b then (1 : ℝ) else -1) (fun _ : Bool ↦ (1 : ℝ≥0))
    0 < (1 / 2 : ℝ) * log 2 - 1 / 4 ∧
      (1 / 2 : ℝ) * log 2 - 1 / 4 ≤ (klDiv (gaussianReal 0 1) Q).toReal ∧
      (klDiv (gaussianReal 0 1) Q).toReal ≤ 1 / 2 ∧ (1 / 2 : ℝ) * log 2 - 1 / 4 < 1 / 2 := by
  intro Q; have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_gt : (1 / 2 : ℝ) < log 2 := by
    have hlt := log_lt_log (by norm_num) (by linarith [add_one_lt_exp (by norm_num :
      (-1 / 2 : ℝ) ≠ 0)] : (1 / 2 : ℝ) < exp (-1 / 2))
    rw [one_div, log_inv, log_exp] at hlt; linarith
  have hdtk := neg_half_log_sub_log_le_toReal_klDiv_gaussianMixtureMeasure 0
    (one_ne_zero : (1 : ℝ≥0) ≠ 0) (uniformStdSimplex Bool) (fun b ↦ if b then 1 else -1)
    (v_q := fun _ ↦ 1) fun _ ↦ one_ne_zero
  have hvar := toReal_klDiv_gaussianMixtureMeasure_le_neg_log 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    (uniformStdSimplex Bool) (fun b ↦ if b then 1 else -1) (v_q := fun _ ↦ 1) fun _ ↦ one_ne_zero
  have hsqrt4 : sqrt (4 * π) = 2 * sqrt π := by
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hprod_sum : ∑ b : Bool, ((uniformStdSimplex Bool).weights b : ℝ) *
      gaussianProductIntegral1D 0 (if b then (1 : ℝ) else -1) 1 1 =
      (2 * sqrt π)⁻¹ * exp (-1 / 4 : ℝ) := by
    rw [Fintype.sum_bool]; simp only [uniformStdSimplex_weights, Fintype.card_bool,
      NNReal.coe_inv, gaussianProductIntegral1D_def, NNReal.coe_one, ↓reduceIte, Bool.false_eq_true]
    push_cast; rw [show (2 : ℝ) * π * (1 + 1) = 4 * π by ring, hsqrt4]; norm_num; ring
  have hlow_eval : -(1 / 2 : ℝ) * log (2 * π * exp 1 * ((1 : ℝ≥0) : ℝ)) -
      log (∑ b : Bool, ((uniformStdSimplex Bool).weights b : ℝ) *
        gaussianProductIntegral1D 0 (if b then (1 : ℝ) else -1) 1 1) =
      (1 / 2 : ℝ) * log 2 - 1 / 4 := by
    rw [hprod_sum, NNReal.coe_one, mul_one, log_mul (by positivity) (exp_pos 1).ne',
      log_mul two_ne_zero pi_ne_zero, log_exp, log_mul (by positivity) (exp_pos _).ne', log_inv,
      log_mul two_ne_zero (sqrt_pos.mpr pi_pos).ne', log_sqrt pi_pos.le, log_exp]; ring
  have hvar_eval : -log (∑ b : Bool, ((uniformStdSimplex Bool).weights b : ℝ) *
      exp (-(klDiv (gaussianReal 0 1)
        (gaussianReal (if b then (1 : ℝ) else -1) 1)).toReal)) = (1 / 2 : ℝ) := by
    rw [Fintype.sum_bool]; simp only [uniformStdSimplex_weights, Fintype.card_bool,
      NNReal.coe_inv, ↓reduceIte, Bool.false_eq_true, toReal_klDiv_gaussianReal_same_var _ _
        (one_ne_zero : (1 : ℝ≥0) ≠ 0), NNReal.coe_one]; push_cast
    have hexp_sum : (2 : ℝ)⁻¹ * exp (-((0 - 1) ^ 2 / (2 * 1))) +
        (2 : ℝ)⁻¹ * exp (-((0 - -1) ^ 2 / (2 * 1))) = exp (-1 / 2 : ℝ) := by norm_num; ring
    rw [hexp_sum, log_exp]; norm_num
  exact ⟨by linarith, hlow_eval ▸ hdtk, hvar.trans_eq hvar_eval, by linarith⟩
end InformationTheory
