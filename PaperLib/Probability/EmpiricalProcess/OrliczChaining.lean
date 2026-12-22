module

public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Algebra.Order.Chebyshev

/-!
# Packing-Entropy Chaining and Uniform Empirical Log-Mixture $L^q$ Bounds

Multiscale dyadic $\psi_2$-Orlicz packing-entropy chaining for sub-Gaussian increment processes,
empirical Rademacher $L^q$ packing-entropy bounds for arbitrary bounded classes, uniform empirical
log-mixture $L^q$ discrepancy bounds, and `[Nontrivial]` separation witnesses.

## Main declarations

- `ProbabilityTheory.packingEntropyIntegral`, `ProbabilityTheory.orliczDudleyConst`,
  `ProbabilityTheory.uniformLogMixtureConst`,
  `ProbabilityTheory.mul_sqrt_log_two_le_packingEntropyIntegral`,
  `ProbabilityTheory.packingEntropyIntegral_insert_le`,
  `ProbabilityTheory.IsSubgaussianIncrementProcess.eLuxemburgNorm_sup'_abs_sub_le`,
  `ProbabilityTheory.IsSubgaussianIncrementProcess.orliczPsiNorm_sup'_abs_sub_le`,
  `ProbabilityTheory.rpow_absEmpiricalRademacherMoment_le_packingEntropyIntegral`.
- `ProbabilityTheory.rpow_integral_empiricalSupDiscrepancy_log_mixture_le`,
  `ProbabilityTheory.rpow_integral_empiricalSupDiscrepancy_log_mixture_le_of_bound`,
  `ProbabilityTheory.exists_nontrivial_packingEntropyIntegral_separation`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

private abbrev rPair {κ : Type*} [Fintype κ] (ε : κ → ℤˣ) (v : κ → ℝ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i

private lemma univ_pi_units_eq {κ : Type*} [Fintype κ] (d₁ d₂ : DecidableEq κ) :
    @Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₁ _ _) =
      @Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₂ _ _) := by
  ext; simp

private lemma absEmpRadMom_eq {α κ : Type*} [Fintype κ] [DecidableEq κ] (q : ℝ)
    (ℱ : Set (α → ℝ)) (x : κ → α) :
    absEmpiricalRademacherMoment q ℱ x =
      𝔼 ε : κ → ℤˣ, (sSup ((fun f : α → ℝ ↦ |rPair ε (f ∘ x)|) '' ℱ)) ^ q := by
  rw [absEmpiricalRademacherMoment_def, univ_pi_units_eq (Classical.decEq κ) ‹DecidableEq κ›]; rfl

private lemma measurable_sup'_finset {β ι : Type*} [MeasurableSpace β] (S : Finset ι)
    (hS : S.Nonempty) (g : ι → β → ℝ) (hg : ∀ j ∈ S, Measurable (g j)) :
    Measurable (fun x ↦ S.sup' hS fun j ↦ g j x) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a s _ hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact (hg a (Finset.mem_cons_self a s)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

/-! ### 3. Packing-Entropy Integral and Sub-Gaussian $\psi_2$-Orlicz Chaining -/

section PackingEntropyChaining

/-- Packing-entropy integral $J_{\mathrm{pack}}(D, S, d) =
\int_{(0, D]} \sqrt{\log(1 + D_{\mathbb{N}}(\varepsilon, S, d))}\,d\varepsilon$. -/
def packingEntropyIntegral {T : Type*} [PseudoMetricSpace T] (D : ℝ) (S : Set T) : ℝ :=
  ∫ ε in Ioc 0 D, √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ)))

/-- Definitional expansion of `packingEntropyIntegral`. -/
lemma packingEntropyIntegral_def {T : Type*} [PseudoMetricSpace T] (D : ℝ) (S : Set T) :
    packingEntropyIntegral D S =
      ∫ ε in Ioc 0 D,
        √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ))) := rfl

/-- Universal Orlicz packing-chaining constant $C_{\psi_2} = 24 \sqrt{5 / \log 2}$. -/
def orliczDudleyConst : ℝ := 24 * √(5 / Real.log 2)

/-- Strict positivity of `orliczDudleyConst`. -/
theorem orliczDudleyConst_pos : 0 < orliczDudleyConst :=
  mul_pos (by norm_num) (Real.sqrt_pos.2 (div_pos (by norm_num) (Real.log_pos one_lt_two)))

/-- Universal uniform log-mixture $L^q$ constant $C_{\mathrm{mix}} = 8 \sqrt{2}\, C_{\psi_2}$. -/
def uniformLogMixtureConst : ℝ := 8 * √2 * orliczDudleyConst

/-- Strict positivity of `uniformLogMixtureConst`. -/
theorem uniformLogMixtureConst_pos : 0 < uniformLogMixtureConst :=
  mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 zero_lt_two)) orliczDudleyConst_pos

private lemma packingNumber_mono_set {T : Type*} [PseudoMetricSpace T] {ε : ℝ≥0} {A B : Set T}
    (h : A ⊆ B) : Metric.packingNumber ε A ≤ Metric.packingNumber ε B := by
  simp only [Metric.packingNumber, iSup_le_iff]
  exact fun C hCA hsep ↦ hsep.encard_le_packingNumber (hCA.trans h)

private lemma packingNumber_anti {T : Type*} [PseudoMetricSpace T] {ε δ : ℝ≥0} (h : ε ≤ δ)
    (A : Set T) : Metric.packingNumber δ A ≤ Metric.packingNumber ε A := by
  simp only [Metric.packingNumber, iSup_le_iff]
  intro C hCA hsep
  have hsep' : Metric.IsSeparated ε C := fun x hx y hy hne ↦
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 h) (hsep hx hy hne)
  exact hsep'.encard_le_packingNumber hCA

private lemma packingNumber_insert_le {T : Type*} [PseudoMetricSpace T] (ε : ℝ≥0) (t₀ : T)
    (S : Set T) : Metric.packingNumber ε (insert t₀ S) ≤ Metric.packingNumber ε S + 1 := by
  simp only [Metric.packingNumber, iSup_le_iff]
  intro C hC hsep
  have hsub : C ⊆ insert t₀ (C \ {t₀}) := fun x hx ↦ by
    by_cases h : x = t₀
    · subst h; exact mem_insert _ _
    · exact mem_insert_of_mem t₀ ⟨hx, h⟩
  have hdiff : C \ {t₀} ⊆ S := fun x ⟨hxC, hne⟩ ↦
    (mem_insert_iff.1 (hC hxC)).resolve_left hne
  have hsep' : Metric.IsSeparated ε (C \ {t₀}) := hsep.mono sdiff_subset
  exact (encard_le_encard hsub).trans ((encard_insert_le (C \ {t₀}) t₀).trans
    (add_le_add (hsep'.encard_le_packingNumber hdiff) le_rfl))

private lemma packingNumber_image_isometry {T T' : Type*} [PseudoMetricSpace T]
    [PseudoMetricSpace T'] {φ : T → T'} (hφ : Isometry φ) {S : Set T} (hinj : InjOn φ S)
    (ε : ℝ≥0) : Metric.packingNumber ε (φ '' S) = Metric.packingNumber ε S := by
  refine le_antisymm ?_ ?_
  · simp only [Metric.packingNumber, iSup_le_iff]
    intro C hC hsep
    have hex : ∀ x : C, ∃ y ∈ S, φ y = x := fun x ↦ by simpa using hC x.property
    choose g hgS hg using hex
    have hsep' : Metric.IsSeparated ε (range g) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
      have hxy : (x : T') ≠ (y : T') := fun h ↦ hne (congrArg g (Subtype.ext h))
      rw [← hφ.edist_eq, hg x, hg y]
      exact hsep x.property y.property hxy
    have himg : φ '' range g = C := by
      ext z; simp only [mem_image, mem_range]
      exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; rw [hg x]; exact x.property,
        fun hz ↦ ⟨g ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩, hg ⟨z, hz⟩⟩⟩
    have hrg : range g ⊆ S := range_subset_iff.2 hgS
    have hcard : C.encard = (range g).encard :=
      (congrArg Set.encard himg.symm).trans (hinj.mono hrg).encard_image
    rw [hcard]; exact hsep'.encard_le_packingNumber hrg
  · simp only [Metric.packingNumber, iSup_le_iff]
    intro C hC hsep
    have hsep' : Metric.IsSeparated ε (φ '' C) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      rw [hφ.edist_eq]; exact hsep hx hy (fun h ↦ hne (congrArg φ h))
    rw [← (hinj.mono hC).encard_image]
    exact hsep'.encard_le_packingNumber (image_mono hC)

private lemma packingNumber_ne_top_of_finite {T : Type*} [PseudoMetricSpace T] {S : Set T}
    (hS : S.Finite) (ε : ℝ≥0) : Metric.packingNumber ε S ≠ ⊤ :=
  ((Metric.packingNumber_le_encard_self S).trans_lt (encard_lt_top_iff.2 hS)).ne

private lemma antitone_packingNumber_toNat_of_finite {T : Type*} [PseudoMetricSpace T] {S : Set T}
    (hS : S.Finite) : Antitone (fun ε : ℝ ↦ (Metric.packingNumber (Real.toNNReal ε) S).toNat) :=
  fun _ _ hle ↦ ENat.toNat_le_toNat (packingNumber_anti (Real.toNNReal_le_toNNReal hle) S)
    (packingNumber_ne_top_of_finite hS _)

private lemma integrableOn_packingEntropyIntegrand_of_finite {T : Type*} [PseudoMetricSpace T]
    {S : Set T} (hS : S.Finite) (D : ℝ) :
    IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ))))
      (Ioc 0 D) := by
  have hanti : Antitone (fun ε : ℝ ↦
      √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ)))) :=
    fun _ _ hab ↦ Real.sqrt_le_sqrt (Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.add_le_add_left (antitone_packingNumber_toNat_of_finite hS hab) 1))
  have hbd : ∀ ε : ℝ, √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ))) ≤
      √(Real.log (1 + (S.encard.toNat : ℝ))) := fun ε ↦
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by
      have hle : (Metric.packingNumber (Real.toNNReal ε) S).toNat ≤ S.encard.toNat :=
        ENat.toNat_le_toNat (Metric.packingNumber_le_encard_self S) (encard_lt_top_iff.2 hS).ne
      exact_mod_cast Nat.add_le_add_left hle 1))
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono'
    hanti.measurable.aestronglyMeasurable
    (ae_of_all _ fun ε ↦ (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (hbd ε))

/-- `packingEntropyIntegral` of the empty set is `0`. -/
@[simp, grind =] theorem packingEntropyIntegral_empty {T : Type*} [PseudoMetricSpace T] (D : ℝ) :
    packingEntropyIntegral D (∅ : Set T) = 0 := by simp [packingEntropyIntegral_def]

/-- `packingEntropyIntegral D S` vanishes whenever $D \le 0$. -/
@[simp] theorem packingEntropyIntegral_of_nonpos {T : Type*} [PseudoMetricSpace T] {D : ℝ}
    (hD : D ≤ 0) (S : Set T) : packingEntropyIntegral D S = 0 := by
  rw [packingEntropyIntegral_def, Ioc_eq_empty (not_lt.2 hD), Measure.restrict_empty,
    integral_zero_measure]

/-- `packingEntropyIntegral D S` is unconditionally nonnegative. -/
theorem packingEntropyIntegral_nonneg {T : Type*} [PseudoMetricSpace T] (D : ℝ) (S : Set T) :
    0 ≤ packingEntropyIntegral D S := integral_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- Set monotonicity of `packingEntropyIntegral` under finiteness and integrability on $B$. -/
theorem packingEntropyIntegral_mono_set {T : Type*} [PseudoMetricSpace T] {D : ℝ} {A B : Set T}
    (hAB : A ⊆ B)
    (hfin : ∀ ε ∈ Ioc 0 D, Metric.packingNumber (Real.toNNReal ε) B ≠ ⊤)
    (hintA : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) A).toNat : ℝ))))
      (Ioc 0 D))
    (hintB : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) B).toNat : ℝ))))
      (Ioc 0 D)) :
    packingEntropyIntegral D A ≤ packingEntropyIntegral D B :=
  setIntegral_mono_on hintA hintB measurableSet_Ioc fun ε hε ↦
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by
      exact_mod_cast Nat.add_le_add_left
        (ENat.toNat_le_toNat (packingNumber_mono_set hAB) (hfin ε hε)) 1))

/-- Isometric invariance of `packingEntropyIntegral` under an injective isometry on $S$. -/
theorem packingEntropyIntegral_image_isometry {T T' : Type*} [PseudoMetricSpace T]
    [PseudoMetricSpace T'] {φ : T → T'} (hφ : Isometry φ) {S : Set T} (hinj : InjOn φ S)
    (D : ℝ) : packingEntropyIntegral D (φ '' S) = packingEntropyIntegral D S := by
  simp_rw [packingEntropyIntegral_def, packingNumber_image_isometry hφ hinj]

/-- Lower bound $D \sqrt{\log 2} \le J_{\mathrm{pack}}(D, S, d)$ for nonempty finite-packing $S$. -/
theorem mul_sqrt_log_two_le_packingEntropyIntegral {T : Type*} [PseudoMetricSpace T] {D : ℝ}
    (hD : 0 ≤ D) {S : Set T} (hS : S.Nonempty)
    (hfin : ∀ ε ∈ Ioc 0 D, Metric.packingNumber (Real.toNNReal ε) S ≠ ⊤)
    (hint : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ))))
      (Ioc 0 D)) :
    D * √(Real.log 2) ≤ packingEntropyIntegral D S := by
  have hconst : D * √(Real.log 2) = ∫ _ in Ioc 0 D, √(Real.log 2) := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hD, sub_zero, smul_eq_mul]
  rw [hconst, packingEntropyIntegral_def]
  refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint
    measurableSet_Ioc fun ε hε ↦ Real.sqrt_le_sqrt (Real.log_le_log zero_lt_two ?_)
  have hpos : 0 < (Metric.packingNumber (Real.toNNReal ε) S).toNat :=
    ENat.toNat_pos (Metric.packingNumber_pos_iff.2 hS).ne' (hfin ε hε)
  have h1 : (1 : ℝ) ≤ ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ) := by
    exact_mod_cast hpos
  linarith

private lemma packingEntropyIntegrand_insert_le {T : Type*} [PseudoMetricSpace T] {S : Set T}
    (hS : S.Nonempty) (t₀ : T) {ε : ℝ}
    (hfin_s : Metric.packingNumber (Real.toNNReal ε) S ≠ ⊤) :
    √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) (insert t₀ S)).toNat : ℝ))) ≤
      √2 * √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ))) := by
  have hadd_ne : Metric.packingNumber (Real.toNNReal ε) S + 1 ≠ ⊤ :=
    (ENat.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hfin_s, ENat.one_lt_top⟩).ne
  have hle_nat : (Metric.packingNumber (Real.toNNReal ε) (insert t₀ S)).toNat ≤
      (Metric.packingNumber (Real.toNNReal ε) S).toNat + 1 := by
    have h1 := ENat.toNat_le_toNat (packingNumber_insert_le (Real.toNNReal ε) t₀ S) hadd_ne
    rwa [ENat.toNat_add hfin_s ENat.one_ne_top, ENat.toNat_one] at h1
  have hpos : 1 ≤ (Metric.packingNumber (Real.toNNReal ε) S).toNat :=
    ENat.toNat_pos (Metric.packingNumber_pos_iff.2 hS).ne' hfin_s
  set d : ℝ := ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ)
  have hd1 : 1 ≤ d := by dsimp only [d]; exact_mod_cast hpos
  have hcast : ((Metric.packingNumber (Real.toNNReal ε) (insert t₀ S)).toNat : ℝ) ≤ d + 1 := by
    dsimp only [d]; exact_mod_cast hle_nat
  have hlog : Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) (insert t₀ S)).toNat : ℝ)) ≤
      2 * Real.log (1 + d) := by
    calc Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) (insert t₀ S)).toNat : ℝ))
      _ ≤ Real.log ((1 + d) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log (1 + d) := by rw [Real.log_pow]; norm_num
  rw [← Real.sqrt_mul zero_le_two]
  exact Real.sqrt_le_sqrt hlog

private lemma integrableOn_packingEntropyIntegrand_insert {T : Type*} [PseudoMetricSpace T] {D : ℝ}
    {S : Set T} (hS : S.Nonempty) (t₀ : T)
    (hfin : ∀ ε ∈ Ioc 0 D, Metric.packingNumber (Real.toNNReal ε) S ≠ ⊤)
    (hintS : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ))))
      (Ioc 0 D)) :
    IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (1 +
        ((Metric.packingNumber (Real.toNNReal ε) (insert t₀ S)).toNat : ℝ)))) (Ioc 0 D) := by
  let f : ℝ → ℝ := fun ε ↦ √(Real.log (1 +
    (((Metric.packingNumber (Real.toNNReal ε) (insert t₀ S) : ℕ∞) : ℝ≥0∞).toReal)))
  have hanti_enn : Antitone (fun ε : ℝ ↦
      ((Metric.packingNumber (Real.toNNReal ε) (insert t₀ S) : ℕ∞) : ℝ≥0∞)) :=
    fun _ _ hab ↦ ENat.toENNReal_le.2 (packingNumber_anti (Real.toNNReal_le_toNNReal hab) _)
  have hf_meas : Measurable f :=
    Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp
      (measurable_const.add (ENNReal.measurable_toReal.comp hanti_enn.measurable)))
  have hae_eq : (fun ε : ℝ ↦ √(Real.log (1 +
      ((Metric.packingNumber (Real.toNNReal ε) (insert t₀ S)).toNat : ℝ))))
      =ᵐ[volume.restrict (Ioc 0 D)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
    have hfin_ins : Metric.packingNumber (Real.toNNReal ε) (insert t₀ S) ≠ ⊤ :=
      ((packingNumber_insert_le _ t₀ S).trans_lt
        (ENat.add_lt_top.2 ⟨lt_top_iff_ne_top.2 (hfin ε hε), ENat.one_lt_top⟩)).ne
    dsimp only [f]
    have hcoe : (((Metric.packingNumber (Real.toNNReal ε) (insert t₀ S) : ℕ∞) : ℝ≥0∞)).toReal =
        ((Metric.packingNumber (Real.toNNReal ε) (insert t₀ S)).toNat : ℝ) := by
      conv_lhs => rw [← ENat.natCast_toNat hfin_ins]
      rw [ENat.toENNReal_coe, ENNReal.toReal_natCast]
    rw [hcoe]
  refine (hintS.const_mul √2).mono' (hf_meas.aestronglyMeasurable.congr hae_eq.symm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ε hε
  exact (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le
    (packingEntropyIntegrand_insert_le hS t₀ (hfin ε hε))

/-- Adding one point multiplies `packingEntropyIntegral` by at most $\sqrt{2}$. -/
theorem packingEntropyIntegral_insert_le {T : Type*} [PseudoMetricSpace T] {D : ℝ}
    {S : Set T} (hS : S.Nonempty) (t₀ : T)
    (hfin : ∀ ε ∈ Ioc 0 D, Metric.packingNumber (Real.toNNReal ε) S ≠ ⊤)
    (hintS : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (1 + ((Metric.packingNumber (Real.toNNReal ε) S).toNat : ℝ))))
      (Ioc 0 D)) :
    packingEntropyIntegral D (insert t₀ S) ≤ √2 * packingEntropyIntegral D S := by
  rw [packingEntropyIntegral_def, packingEntropyIntegral_def, ← integral_const_mul]
  exact setIntegral_mono_on (integrableOn_packingEntropyIntegrand_insert hS t₀ hfin hintS)
    (hintS.const_mul √2) measurableSet_Ioc fun ε hε ↦
      packingEntropyIntegrand_insert_le hS t₀ (hfin ε hε)

private lemma dyadic_sum_le_two_mul_integral {D : ℝ} (hD : 0 < D) (K : ℕ) {g : ℝ → ℝ}
    (hanti : Antitone g) (hnn : ∀ x, 0 ≤ g x) (hint : IntegrableOn g (Ioc 0 D)) :
    (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * g (D / 2 ^ k)) ≤ 2 * ∫ ε in Ioc 0 D, g ε := by
  let I : ℕ → Set ℝ := fun k ↦ Ioc (D / 2 ^ (k + 1)) (D / 2 ^ k)
  have hsub : ∀ k ∈ Finset.Icc 1 K, I k ⊆ Ioc 0 D := fun k hk ε hε ↦ by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Icc.1 hk).1
    exact ⟨lt_trans (by positivity) hε.1,
      hε.2.trans ((div_le_div_of_nonneg_left hD.le zero_lt_two hpow).trans (by linarith))⟩
  have hterm : ∀ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * g (D / 2 ^ k) ≤ 2 * ∫ ε in I k, g ε := by
    intro k hk
    have hle_end : D / 2 ^ (k + 1) ≤ D / 2 ^ k := div_le_div_of_nonneg_left hD.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k))
    have hconst_le : ∫ _ in I k, g (D / 2 ^ k) ≤ ∫ ε in I k, g ε :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint.mono_set (hsub k hk)) measurableSet_Ioc fun ε hε ↦ hanti hε.2
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hle_end, smul_eq_mul] at hconst_le
    rw [show D / 2 ^ k * g (D / 2 ^ k) =
      2 * ((D / 2 ^ k - D / 2 ^ (k + 1)) * g (D / 2 ^ k)) by rw [pow_succ]; ring]
    exact mul_le_mul_of_nonneg_left hconst_le zero_le_two
  have hdisj : ((Finset.Icc 1 K : Set ℕ)).Pairwise (Function.onFun Disjoint I) := by
    intro k₁ _ k₂ _ hne
    have haux : ∀ m n : ℕ, m < n → Disjoint (I m) (I n) := fun m n hmn ↦
      Set.disjoint_left.2 fun x hxm hxn ↦ by
        have hbd : D / 2 ^ n ≤ D / 2 ^ (m + 1) := div_le_div_of_nonneg_left hD.le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hmn))
        linarith [hxm.1, hxn.2]
    exact (lt_or_gt_of_ne hne).elim (haux k₁ k₂) fun hgt ↦ (haux k₂ k₁ hgt).symm
  calc (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * g (D / 2 ^ k))
    _ ≤ 2 * ∑ k ∈ Finset.Icc 1 K, ∫ ε in I k, g ε :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    _ = 2 * ∫ ε in ⋃ k ∈ Finset.Icc 1 K, I k, g ε := by
        rw [integral_biUnion_finset (Finset.Icc 1 K) (fun _ _ ↦ measurableSet_Ioc) hdisj
          (fun k hk ↦ hint.mono_set (hsub k hk))]
    _ ≤ 2 * ∫ ε in Ioc 0 D, g ε := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hint (ae_of_all _ hnn) (iUnion₂_subset hsub).eventuallySubset)
        zero_le_two

private lemma sum_Icc_div_two_pow_le (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (k : ℝ) / 2 ^ k) ≤ 2 := by
  have heq : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (k : ℝ) / 2 ^ k) = 2 - (n + 2 : ℝ) / 2 ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, Nat.cast_succ, pow_succ]
      ring
  rw [heq K]; linarith [show (0 : ℝ) ≤ (K + 2 : ℝ) / 2 ^ K by positivity]

private lemma exists_packing_dyadic_nets {T : Type*} [PseudoMetricSpace T] {S : Finset T}
    (hS : S.Nonempty) {t₀ : T} (ht₀ : t₀ ∈ S) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D) :
    ∃ (P : ℕ → Finset (T × T)) (proj : ℕ → T → T),
      (∀ t, proj 0 t = t₀) ∧ (∀ k, ∀ t ∈ S, proj k t ∈ S ∧ dist t (proj k t) ≤ D / 2 ^ k) ∧
      (∀ k, ∀ t ∈ S, (proj k t, proj (k - 1) t) ∈ P k) ∧
      (∀ k, 1 ≤ k → ∀ p ∈ P k, dist p.1 p.2 ≤ 3 * (D / 2 ^ k)) ∧ (∀ k, (P k).Nonempty) ∧
      (∀ k, 1 ≤ k → (P k).card ≤
        ((Metric.packingNumber (Real.toNNReal (D / 2 ^ k)) (S : Set T)).toNat) ^ 2) := by
  classical
  let r : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (D / 2 ^ k)
  have hfin : ∀ k, Metric.packingNumber (r k) (S : Set T) ≠ ⊤ := fun k ↦
    packingNumber_ne_top_of_finite S.finite_toSet (r k)
  let Cset : ℕ → Set T := fun k ↦ Metric.maximalSeparatedSet (r k) (S : Set T)
  have hC_sub : ∀ k, Cset k ⊆ (S : Set T) := fun k ↦ Metric.maximalSeparatedSet_subset
  have hC_fin : ∀ k, (Cset k).Finite := fun k ↦ S.finite_toSet.subset (hC_sub k)
  let C_pos : ℕ → Finset T := fun m ↦ (hC_fin (m + 1)).toFinset
  have hC_card : ∀ m, (C_pos m).card = (Metric.packingNumber (r (m + 1)) (S : Set T)).toNat := by
    intro m
    have henc : (Cset (m + 1)).encard = Metric.packingNumber (r (m + 1)) (S : Set T) :=
      Metric.encard_maximalSeparatedSet (hfin (m + 1))
    rw [← (hC_fin (m + 1)).coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at henc
    exact (ENat.toNat_natCast (C_pos m).card).symm.trans (congrArg ENat.toNat henc)
  have hhex : ∀ m (t : T), ∃ c : T, t ∈ S → c ∈ C_pos m ∧ dist t c ≤ (r (m + 1) : ℝ) := by
    intro m t
    by_cases ht : t ∈ S
    · have hcov := Metric.isCover_maximalSeparatedSet (hfin (m + 1))
      obtain ⟨c, hc, htc⟩ := mem_iUnion₂.1 (hcov.subset_iUnion_closedBall ht)
      exact ⟨c, fun _ ↦ ⟨(hC_fin (m + 1)).mem_toFinset.2 hc, Metric.mem_closedBall.1 htc⟩⟩
    · exact ⟨t₀, fun h ↦ False.elim (ht h)⟩
  choose proj_pos hproj_pos using hhex
  let C : ℕ → Finset T := fun k ↦ Nat.casesOn k {t₀} C_pos
  let proj : ℕ → T → T := fun k ↦ Nat.casesOn k (fun _ ↦ t₀) proj_pos
  have hproj_mem : ∀ k, ∀ t ∈ S, proj k t ∈ C k ∧ proj k t ∈ S ∧ dist t (proj k t) ≤ D / 2 ^ k := by
    intro k t ht; cases k with
    | zero => exact ⟨Finset.mem_singleton_self t₀, ht₀, by simpa [proj] using hdiam t ht t₀ ht₀⟩
    | succ m =>
      obtain ⟨hm, hd⟩ := hproj_pos m t ht
      have hmS : proj_pos m t ∈ S :=
        Finset.mem_coe.1 (hC_sub (m + 1) ((hC_fin (m + 1)).mem_toFinset.1 hm))
      exact ⟨hm, hmS, hd.trans_eq (Real.coe_toNNReal _ (by positivity))⟩
  let P : ℕ → Finset (T × T) := fun k ↦ S.image (fun t ↦ (proj k t, proj (k - 1) t))
  have hlink : ∀ k, 1 ≤ k → ∀ p ∈ P k, dist p.1 p.2 ≤ 3 * (D / 2 ^ k) := by
    intro k hk1 p hp; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
    have hscale : D / 2 ^ (k - 1) = 2 * (D / 2 ^ k) := by
      conv_rhs => rw [(Nat.sub_add_cancel hk1).symm, pow_succ]
      ring
    linarith [dist_triangle_left (proj k t) (proj (k - 1) t) t,
      (hproj_mem k t ht).2.2, (hproj_mem (k - 1) t ht).2.2, hscale]
  refine ⟨P, proj, fun _ ↦ rfl, fun k t ht ↦ ⟨(hproj_mem k t ht).2.1, (hproj_mem k t ht).2.2⟩,
    fun k t ht ↦ Finset.mem_image_of_mem _ ht, hlink, fun _ ↦ hS.image _, fun k hk1 ↦ ?_⟩
  let Dk : ℕ := (Metric.packingNumber (r k) (S : Set T)).toNat
  have hDk_pos : 1 ≤ Dk :=
    ENat.toNat_pos (Metric.packingNumber_pos_iff.2 (Finset.coe_nonempty.2 hS)).ne' (hfin k)
  have hCk_eq : (C k).card = Dk := by cases k with | zero => omega | succ m => exact hC_card m
  have hCprev : (C (k - 1)).card ≤ Dk := by
    cases k with
    | zero => omega
    | succ m => cases m with
      | zero => simpa [C] using hDk_pos
      | succ j =>
        rw [show j + 1 + 1 - 1 = j + 1 by omega, hC_card j]
        exact antitone_packingNumber_toNat_of_finite S.finite_toSet
          (div_le_div_of_nonneg_left hD.le (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ (j + 1))))
  have hP_sub : P k ⊆ C k ×ˢ C (k - 1) := fun p hp ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_product.2 ⟨(hproj_mem k t ht).1, (hproj_mem (k - 1) t ht).1⟩
  exact ((Finset.card_le_card hP_sub).trans_eq (by rw [Finset.card_product, hCk_eq])).trans
    ((Nat.mul_le_mul_left Dk hCprev).trans_eq (sq Dk).symm)

private lemma telescope_chaining_abs {T Ω : Type*} (X : T → Ω → ℝ) (proj : ℕ → T → T) (K : ℕ)
    (t : T) (ω : Ω) :
    X t ω - X (proj 0 t) ω =
      (∑ k ∈ Finset.Icc 1 K, (X (proj k t) ω - X (proj (k - 1) t) ω)) +
        (X t ω - X (proj K t) ω) := by
  have hsum : (∑ k ∈ Finset.Icc 1 K, (X (proj k t) ω - X (proj (k - 1) t) ω)) =
      ∑ j ∈ Finset.range K, (X (proj (j + 1) t) ω - X (proj j t) ω) :=
    Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])
  rw [hsum, Finset.sum_range_sub (fun j ↦ X (proj j t) ω) K]; ring

private lemma sum_Icc_pow_le_two_mul (K : ℕ) {q0 : ℝ} (hq0_nn : 0 ≤ q0) (hq0_le : q0 ≤ 1 / 2) :
    (∑ k ∈ Finset.Icc 1 K, q0 ^ k) ≤ 2 * q0 := by
  have hsum_eq : (∑ k ∈ Finset.Icc 1 K, q0 ^ k) = q0 * ∑ j ∈ Finset.range K, q0 ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by have := Finset.mem_Icc.1 hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := Finset.mem_Icc.1 hk₁; have := Finset.mem_Icc.1 hk₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.2 ⟨Nat.succ_pos j, Finset.mem_range.1 hj⟩,
        Nat.add_sub_cancel j 1⟩)
      (fun k hk ↦ by rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.1 hk).1])
  have hgeom_sum : (∑ j ∈ Finset.range K, q0 ^ j) ≤ 2 := by
    have hgs := geom_sum_mul q0 K
    have h1mq : (1 / 2 : ℝ) ≤ 1 - q0 := by linarith
    have hpos_pow : 0 ≤ q0 ^ K := pow_nonneg hq0_nn K
    nlinarith
  rw [hsum_eq]; nlinarith

namespace IsSubgaussianIncrementProcess

/-- **Extended $\psi_2$-Orlicz packing-entropy chaining bound** for finite sub-Gaussian increment
processes on $(T, d)$ of diameter $\le D$. -/
theorem eLuxemburgNorm_sup'_abs_sub_le {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) {S : Finset T} (hS : S.Nonempty) {t₀ : T}
    (ht₀ : t₀ ∈ S) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2)
      (fun ω ↦ S.sup' hS (fun t ↦ |X t ω - X t₀ ω|)) μ ≤
      ENNReal.ofReal (orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (S : Set T)) := by
  let M (ω : Ω) : ℝ := S.sup' hS (fun t ↦ |X t ω - X t₀ ω|)
  have hM_meas : Measurable M := measurable_sup'_finset S hS _ fun t _ ↦
    continuous_abs.measurable.comp ((hX.measurable t).sub (hX.measurable t₀))
  have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦
    (abs_nonneg _).trans (Finset.le_sup' (fun t ↦ |X t ω - X t₀ ω|) ht₀)
  have hzero_case : (∀ t ∈ S, (σ * nnDist t t₀) ^ 2 = 0) →
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2) M μ ≤
        ENNReal.ofReal (orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (S : Set T)) := by
    intro h0
    have hae : ∀ᵐ ω ∂μ, M ω = 0 := by
      have hall : ∀ᵐ ω ∂μ, ∀ t ∈ S, X t ω - X t₀ ω = 0 :=
        (Finset.eventually_all S).2 fun t ht ↦ by
          have hs := hX.hasSubgaussianMGF_sub t t₀
          rw [h0 t ht] at hs
          exact hs.ae_eq_zero_of_hasSubgaussianMGF_zero
      filter_upwards [hall] with ω hω
      exact le_antisymm (Finset.sup'_le hS _ fun t ht ↦ by simp [hω t ht]) (hM_nn ω)
    have hnorm0 : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) M μ = 0 :=
      (MeasureTheory.eLuxemburgNorm_eq_zero_iff (isYoungFunction_expPowerYoung (by norm_num))
        hM_meas.aestronglyMeasurable).2 (hae.mono fun ω hω ↦ by simp [hω])
    rw [hnorm0]; exact zero_le
  by_cases hσ0 : σ = 0
  · exact hzero_case fun t _ ↦ by simp [hσ0]
  have hσ_pos : 0 < σ := pos_iff_ne_zero.2 hσ0
  have hσ_r : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ_pos
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · exact hzero_case fun t ht ↦ by
      have hd0 : dist t t₀ = 0 := le_antisymm (hdiam t ht t₀ ht₀) dist_nonneg
      have hn0 : nnDist t t₀ = 0 := NNReal.eq (by simpa [coe_nnDist] using hd0)
      simp [hn0]
  by_cases hflat : ∀ s ∈ S, ∀ t ∈ S, dist s t = 0
  · exact hzero_case fun t ht ↦ by
      have hn0 : nnDist t t₀ = 0 := NNReal.eq (by simpa [coe_nnDist] using hflat t ht t₀ ht₀)
      simp [hn0]
  push Not at hflat
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, ∀ t ∈ S, 0 < dist s t → δ ≤ dist s t := by
    classical
    let posPairs : Finset (T × T) := (S ×ˢ S).filter (fun p ↦ 0 < dist p.1 p.2)
    have hpos_ne : posPairs.Nonempty := by
      obtain ⟨s, hs, t, ht, hne⟩ := hflat
      exact ⟨(s, t), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, ht⟩,
        lt_of_le_of_ne dist_nonneg (Ne.symm hne)⟩⟩
    exact ⟨posPairs.inf' hpos_ne (fun p ↦ dist p.1 p.2),
      (Finset.lt_inf'_iff hpos_ne).2 fun p hp ↦ (Finset.mem_filter.1 hp).2,
      fun s hs t ht hlt ↦ Finset.inf'_le (s := posPairs) (b := (s, t))
        (fun p : T × T ↦ dist p.1 p.2)
        (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, ht⟩, hlt⟩)⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hex_δ
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hD_pos)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let K : ℕ := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  have hDK_lt : D / 2 ^ K < δ := by
    have hpow_le : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ K₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left K₀ 1)
    have hlt := lt_of_le_of_lt hpow_le hK₀
    rw [one_div, inv_pow, lt_div_iff₀ hD_pos, mul_comm, ← div_eq_mul_inv] at hlt
    exact hlt
  obtain ⟨P, proj, hproj0, hproj_mem, hproj_in, hlink, hP_ne, hP_card⟩ :=
    exists_packing_dyadic_nets hS ht₀ hD_pos hdiam
  have hrem_zero : ∀ᵐ ω ∂μ, ∀ t ∈ S, X t ω - X (proj K t) ω = 0 :=
    (Finset.eventually_all S).2 fun t ht ↦ by
      obtain ⟨hprojS, hdK⟩ := hproj_mem K t ht
      have hd0 : dist t (proj K t) = 0 := by
        by_contra hne
        linarith [hδ_le t ht (proj K t) hprojS (lt_of_le_of_ne dist_nonneg (Ne.symm hne))]
      have hn0 : nnDist t (proj K t) = 0 := NNReal.eq (by simpa [coe_nnDist] using hd0)
      have hs := hX.hasSubgaussianMGF_sub t (proj K t)
      rw [hn0, mul_zero, zero_pow two_ne_zero] at hs
      exact hs.ae_eq_zero_of_hasSubgaussianMGF_zero
  let Dk (k : ℕ) : ℕ := (Metric.packingNumber (Real.toNNReal (D / 2 ^ k)) (S : Set T)).toNat
  let r (k : ℕ) : ℝ := 3 * √2 * (σ : ℝ) * (D / 2 ^ k) *
    (√(2 * Real.log (1 + (Dk k : ℝ))) + √((k : ℝ) * Real.log 2))
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ by dsimp only [r]; positivity
  set J : ℝ := packingEntropyIntegral D (S : Set T)
  have hJ_lo : D * √(Real.log 2) ≤ J := mul_sqrt_log_two_le_packingEntropyIntegral hD
    (Finset.coe_nonempty.2 hS) (fun ε _ ↦ packingNumber_ne_top_of_finite S.finite_toSet _)
    (integrableOn_packingEntropyIntegrand_of_finite S.finite_toSet D)
  have hJ_pos : 0 < J :=
    lt_of_lt_of_le (mul_pos hD_pos (Real.sqrt_pos.2 (Real.log_pos one_lt_two))) hJ_lo
  set R : ℝ := 24 * (σ : ℝ) * J
  have hR_pos : 0 < R := by positivity
  have hsum_r_le : (∑ k ∈ Finset.Icc 1 K, r k) ≤ R := by
    have hdy := dyadic_sum_le_two_mul_integral hD_pos K
      (g := fun ε ↦ √(Real.log (1 +
        ((Metric.packingNumber (Real.toNNReal ε) (S : Set T)).toNat : ℝ))))
      (fun _ _ hab ↦ Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by
        exact_mod_cast Nat.add_le_add_left
          (antitone_packingNumber_toNat_of_finite S.finite_toSet hab) 1)))
      (fun _ ↦ Real.sqrt_nonneg _)
      (integrableOn_packingEntropyIntegrand_of_finite S.finite_toSet D)
    rw [← packingEntropyIntegral_def] at hdy
    have hsplit : (∑ k ∈ Finset.Icc 1 K, r k) =
        6 * (σ : ℝ) * (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * √(Real.log (1 + (Dk k : ℝ)))) +
        3 * √2 * (σ : ℝ) * (D * √(Real.log 2)) *
          (∑ k ∈ Finset.Icc 1 K, √(k : ℝ) / 2 ^ k) := by
      simp only [r, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.sqrt_mul zero_le_two]
        have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
        linear_combination 3 * (σ : ℝ) * (D / 2 ^ k) * √(Real.log (1 + (Dk k : ℝ))) * hsq2
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.sqrt_mul (Nat.cast_nonneg k)]; ring
    have hsqrt_sum : (∑ k ∈ Finset.Icc 1 K, √(k : ℝ) / 2 ^ k) ≤ 2 :=
      (Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_right (by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
        rw [Real.sqrt_le_left (by positivity)]; nlinarith) (by positivity)).trans
        (sum_Icc_div_two_pow_le K)
    have hterm1 : 6 * (σ : ℝ) * (∑ k ∈ Finset.Icc 1 K, (D / 2 ^ k) * √(Real.log (1 + (Dk k : ℝ)))) ≤
        12 * (σ : ℝ) * J := by
      have := mul_le_mul_of_nonneg_left hdy (by positivity : (0 : ℝ) ≤ 6 * (σ : ℝ))
      linarith
    have hterm2 : 3 * √2 * (σ : ℝ) * (D * √(Real.log 2)) *
        (∑ k ∈ Finset.Icc 1 K, √(k : ℝ) / 2 ^ k) ≤ 6 * √2 * (σ : ℝ) * J := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_sum
        (by positivity : (0 : ℝ) ≤ 3 * √2 * (σ : ℝ) * (D * √(Real.log 2)))
      have h2 := mul_le_mul_of_nonneg_left hJ_lo (by positivity : (0 : ℝ) ≤ 6 * √2 * (σ : ℝ))
      linarith
    have hrt2 : √2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    rw [hsplit]
    nlinarith [mul_pos hσ_r hJ_pos]
  set s : ℝ := R / √(Real.log 2)
  have hs_pos : 0 < s := div_pos hR_pos (Real.sqrt_pos.2 (Real.log_pos one_lt_two))
  have htail : ∀ t : ℝ, 0 ≤ t →
      μ {ω | t ≤ ‖M ω‖} ≤ ENNReal.ofReal (4 * Real.exp (-((t / s) ^ 2))) := fun t ht ↦ by
    have hset_eq : {ω | t ≤ ‖M ω‖} = {ω | t ≤ M ω} := by
      ext ω; simp only [mem_ofPred_eq, Real.norm_of_nonneg (hM_nn ω)]
    rw [hset_eq]
    have hreal_bound : μ.real {ω | t ≤ M ω} ≤ 4 * Real.exp (-((t / s) ^ 2)) := by
      set u : ℝ := t / R
      have hu0 : 0 ≤ u := div_nonneg ht hR_pos.le
      have hts : (t / s) ^ 2 = Real.log 2 * u ^ 2 := by
        dsimp only [s, u]
        rw [div_div_eq_mul_div, div_pow, mul_pow, div_pow,
          Real.sq_sqrt (Real.log_nonneg one_le_two)]
        ring
      rw [hts]
      by_cases hu1 : u < 1
      · have hle1 : μ.real {ω | t ≤ M ω} ≤ 1 :=
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        have hexp : 1 / 2 ≤ Real.exp (-(Real.log 2 * u ^ 2)) := by
          have h1 : -Real.log 2 ≤ -(Real.log 2 * u ^ 2) := by
            have : u ^ 2 ≤ 1 := by nlinarith
            nlinarith [Real.log_pos one_lt_two]
          calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
                rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
            _ ≤ Real.exp (-(Real.log 2 * u ^ 2)) := Real.exp_le_exp.2 h1
        linarith
      · push Not at hu1
        have hu_sq : 1 ≤ u ^ 2 := by nlinarith
        have hae_sub : ∀ᵐ ω ∂μ, ω ∈ {ω | t ≤ M ω} →
            ω ∈ ⋃ k ∈ Finset.Icc 1 K,
              {ω | u * r k ≤ (P k).sup' (hP_ne k) (fun p ↦ |X p.1 ω - X p.2 ω|)} := by
          filter_upwards [hrem_zero] with ω hrem hω
          have hM_le : M ω ≤ ∑ k ∈ Finset.Icc 1 K,
              (P k).sup' (hP_ne k) (fun p ↦ |X p.1 ω - X p.2 ω|) :=
            Finset.sup'_le hS _ fun x hx ↦ by
              rw [← hproj0 x, telescope_chaining_abs X proj K x ω, hrem x hx, add_zero]
              exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
                Finset.le_sup' (s := P k) (fun p : T × T ↦ |X p.1 ω - X p.2 ω|) (hproj_in k x hx))
          have hsum_le : ∑ k ∈ Finset.Icc 1 K, u * r k ≤
              ∑ k ∈ Finset.Icc 1 K, (P k).sup' (hP_ne k) (fun p ↦ |X p.1 ω - X p.2 ω|) := by
            rw [← Finset.mul_sum]
            have ht_eq : t = u * R := by dsimp only [u]; field_simp [hR_pos.ne']
            exact (mul_le_mul_of_nonneg_left hsum_r_le hu0).trans (ht_eq ▸ hω.trans hM_le)
          by_contra hnot
          simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
          have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.2 hK1) hnot
          linarith
        have hmeas_le : μ.real {ω | t ≤ M ω} ≤
            ∑ k ∈ Finset.Icc 1 K, μ.real {ω | u * r k ≤
              (P k).sup' (hP_ne k) (fun p ↦ |X p.1 ω - X p.2 ω|)} :=
          (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)).trans
            (measureReal_biUnion_finset_le _ _)
        have hstep_k : ∀ k ∈ Finset.Icc 1 K,
            μ.real {ω | u * r k ≤ (P k).sup' (hP_ne k) (fun p ↦ |X p.1 ω - X p.2 ω|)} ≤
              2 * Real.exp (-(Real.log 2 * u ^ 2)) ^ k := fun k hk ↦ by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
          let ck : ℝ≥0 := (σ * Real.toNNReal (3 * (D / 2 ^ k))) ^ 2
          have hck_pos : 0 < ck := pow_pos (mul_pos hσ_pos
            (Real.toNNReal_pos.2 (by positivity))) 2
          have hP_subg : ∀ p ∈ P k, HasSubgaussianMGF (fun ω ↦ X p.1 ω - X p.2 ω) ck μ :=
            fun p hp ↦ (hX.hasSubgaussianMGF_sub p.1 p.2).mono (pow_le_pow_left
              (mul_le_mul_of_nonneg_left (by
                rw [← NNReal.coe_le_coe, coe_nnDist, Real.coe_toNNReal _ (by positivity)]
                exact hlink k hk1 p hp) (zero_le : (0 : ℝ≥0) ≤ σ)) 2)
          have hbd := measure_sup'_abs_ge_le_of_hasSubgaussianMGF (hP_ne k) hP_subg hck_pos
            (mul_nonneg hu0 (hr_nn k))
          have hcard_le : ((P k).card : ℝ) ≤ (1 + (Dk k : ℝ)) ^ 2 := by
            have hc : ((P k).card : ℝ) ≤ (Dk k : ℝ) ^ 2 := by
              have hnat : (P k).card ≤ (Dk k) ^ 2 := hP_card k hk1
              exact_mod_cast hnat
            nlinarith [Nat.cast_nonneg (α := ℝ) (Dk k)]
          have h2ck : 2 * (ck : ℝ) = (3 * √2 * (σ : ℝ) * (D / 2 ^ k)) ^ 2 := by
            dsimp only [ck]; push_cast
            rw [Real.coe_toNNReal _ (by positivity), mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
              Real.sq_sqrt zero_le_two]; ring
          have harg : u ^ 2 * (2 * Real.log (1 + (Dk k : ℝ)) + (k : ℝ) * Real.log 2) ≤
              (u * r k) ^ 2 / (2 * (ck : ℝ)) := by
            rw [h2ck]
            have hden : 0 < 3 * √2 * (σ : ℝ) * (D / 2 ^ k) := by positivity
            have hfrac : (u * r k) ^ 2 / (3 * √2 * (σ : ℝ) * (D / 2 ^ k)) ^ 2 =
                u ^ 2 * (√(2 * Real.log (1 + (Dk k : ℝ))) + √((k : ℝ) * Real.log 2)) ^ 2 := by
              dsimp only [r]; field_simp [hden.ne']
            rw [hfrac]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
            have h1 : 0 ≤ 2 * Real.log (1 + (Dk k : ℝ)) :=
              mul_nonneg zero_le_two
                (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Dk k)]))
            have h2 : 0 ≤ (k : ℝ) * Real.log 2 := by positivity
            nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2,
              Real.sqrt_nonneg (2 * Real.log (1 + (Dk k : ℝ))),
              Real.sqrt_nonneg ((k : ℝ) * Real.log 2)]
          have hexp_le : Real.exp (-(u * r k) ^ 2 / (2 * (ck : ℝ))) ≤
              ((1 + (Dk k : ℝ)) ^ 2)⁻¹ * Real.exp (-(Real.log 2 * u ^ 2)) ^ k := by
            have hneg : -(u * r k) ^ 2 / (2 * (ck : ℝ)) ≤
                -(2 * Real.log (1 + (Dk k : ℝ))) + (k : ℝ) * (-(Real.log 2 * u ^ 2)) := by
              have hlog_nn : 0 ≤ Real.log (1 + (Dk k : ℝ)) :=
                Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Dk k)])
              rw [neg_div]
              nlinarith
            refine (Real.exp_le_exp.2 hneg).trans_eq ?_
            rw [Real.exp_add, Real.exp_neg, exp_natCast_mul, show 2 * Real.log (1 + (Dk k : ℝ)) =
              Real.log ((1 + (Dk k : ℝ)) ^ 2) by rw [Real.log_pow]; norm_num,
              Real.exp_log (by positivity)]
          have hpos_d : 0 < (1 + (Dk k : ℝ)) ^ 2 := by positivity
          calc μ.real {ω | u * r k ≤ (P k).sup' (hP_ne k) (fun p ↦ |X p.1 ω - X p.2 ω|)}
            _ ≤ 2 * ((P k).card : ℝ) * Real.exp (-(u * r k) ^ 2 / (2 * (ck : ℝ))) := hbd
            _ ≤ 2 * (1 + (Dk k : ℝ)) ^ 2 *
                  (((1 + (Dk k : ℝ)) ^ 2)⁻¹ * Real.exp (-(Real.log 2 * u ^ 2)) ^ k) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hcard_le zero_le_two) hexp_le
                  (Real.exp_nonneg _) (by positivity)
            _ = 2 * Real.exp (-(Real.log 2 * u ^ 2)) ^ k := by
                rw [mul_assoc, mul_inv_cancel_left₀ hpos_d.ne']
        have hq0_le : Real.exp (-(Real.log 2 * u ^ 2)) ≤ 1 / 2 := by
          calc Real.exp (-(Real.log 2 * u ^ 2)) ≤ Real.exp (-Real.log 2) :=
                Real.exp_le_exp.2 (by nlinarith [Real.log_pos one_lt_two])
            _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
        have hgeom := sum_Icc_pow_le_two_mul K (Real.exp_nonneg _) hq0_le
        calc μ.real {ω | t ≤ M ω}
          _ ≤ ∑ k ∈ Finset.Icc 1 K, 2 * Real.exp (-(Real.log 2 * u ^ 2)) ^ k :=
              hmeas_le.trans (Finset.sum_le_sum hstep_k)
          _ = 2 * ∑ k ∈ Finset.Icc 1 K, Real.exp (-(Real.log 2 * u ^ 2)) ^ k :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ 4 * Real.exp (-(Real.log 2 * u ^ 2)) := by linarith
    rw [← ofReal_measureReal (measure_ne_top μ {ω | t ≤ M ω})]
    exact ENNReal.ofReal_le_ofReal hreal_bound
  have horl := eLuxemburgNorm_expPowerYoung_two_le_of_tail hM_meas.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 4) hs_pos htail
  refine horl.trans_eq (congrArg ENNReal.ofReal ?_)
  dsimp only [orliczDudleyConst, s, R]
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num; ring

/-- **Real-valued $\psi_2$-Orlicz packing-entropy chaining bound** for finite sub-Gaussian
increment processes. -/
theorem orliczPsiNorm_sup'_abs_sub_le {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : T → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) {S : Finset T} (hS : S.Nonempty) {t₀ : T}
    (ht₀ : t₀ ∈ S) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ s ∈ S, ∀ t ∈ S, dist s t ≤ D) :
    orliczPsiNorm 2 (fun ω ↦ S.sup' hS (fun t ↦ |X t ω - X t₀ ω|)) μ ≤
      orliczDudleyConst * (σ : ℝ) * packingEntropyIntegral D (S : Set T) := by
  rw [orliczPsiNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hX.eLuxemburgNorm_sup'_abs_sub_le hS ht₀ hD hdiam)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg orliczDudleyConst_pos.le σ.coe_nonneg)
        (packingEntropyIntegral_nonneg D _)))

end IsSubgaussianIncrementProcess

private lemma abs_rPair_le_empiricalL2Dist {α κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → α) (h : α → ℝ) (ε : κ → ℤˣ) :
    |rPair ε (h ∘ x)| ≤ empiricalL2Dist x h 0 := by
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hsq : |rPair ε (h ∘ x)| ^ 2 ≤ empiricalL2Dist x h 0 ^ 2 := by
    rw [empiricalL2Dist_sq, empiricalExpectation_def, rPair, sq_abs, mul_pow, inv_pow]
    have hcs : (∑ i : κ, ((ε i : ℤ) : ℝ) * h (x i)) ^ 2 ≤
        (Fintype.card κ : ℝ) * ∑ i : κ, (((ε i : ℤ) : ℝ) * h (x i)) ^ 2 := by
      simpa using _root_.sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : κ ↦ ((ε i : ℤ) : ℝ) * h (x i))
    have hsum_eq : (∑ i : κ, (((ε i : ℤ) : ℝ) * h (x i)) ^ 2) =
        ∑ i : κ, (h (x i) - (0 : α → ℝ) (x i)) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rcases Int.units_eq_one_or (ε i) with h1 | h1 <;> simp [h1]
    rw [hsum_eq] at hcs
    have h1 := mul_le_mul_of_nonneg_left hcs
      (by positivity : (0 : ℝ) ≤ ((Fintype.card κ : ℝ) ^ 2)⁻¹)
    refine h1.trans_eq ?_
    field_simp [hcard.ne']
  exact le_of_sq_le_sq hsq (empiricalL2Dist_nonneg x h 0)

/-- **Empirical Rademacher $L^q$ packing-entropy bound** for arbitrary nonempty bounded classes
($q > 0$). -/
theorem rpow_absEmpiricalRademacherMoment_le_packingEntropyIntegral {α κ : Type*} [Fintype κ]
    [Nonempty κ] (x : κ → α) {q D : ℝ} (hq : 0 < q) (hD : 0 ≤ D) {ℋ : Set (α → ℝ)}
    (hℋ : ℋ.Nonempty) (hbd0 : ∀ h ∈ ℋ, empiricalL2Dist x h 0 ≤ D)
    (hdiam : ∀ h₁ ∈ ℋ, ∀ h₂ ∈ ℋ, empiricalL2Dist x h₁ h₂ ≤ D)
    (hfin : ∀ ε ∈ Ioc 0 D, Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℋ) ≠ ⊤)
    (hint : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (1 +
        ((Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℋ)).toNat : ℝ))))
      (Ioc 0 D)) :
    (absEmpiricalRademacherMoment q ℋ x) ^ (1 / q) ≤
      (2 ^ (1 / q) * √2 * orliczDudleyConst / √(Fintype.card κ : ℝ)) *
        Real.Gamma (q / 2 + 1) ^ (1 / q) *
        packingEntropyIntegral D (toEmpiricalL2 x '' ℋ) := by
  let _ := Classical.decEq κ
  let _ := Classical.decEq (α → ℝ)
  set B : ℝ := (2 ^ (1 / q) * √2 * orliczDudleyConst / √(Fintype.card κ : ℝ)) *
    Real.Gamma (q / 2 + 1) ^ (1 / q) * packingEntropyIntegral D (toEmpiricalL2 x '' ℋ)
  have hB_nn : 0 ≤ B := by
    have hgam : 0 < Real.Gamma (q / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.sqrt_nonneg 2))
      orliczDudleyConst_pos.le) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hgam.le _)) (packingEntropyIntegral_nonneg D _)
  suffices hpow : absEmpiricalRademacherMoment q ℋ x ≤ B ^ q by
    refine (Real.rpow_le_rpow (absEmpiricalRademacherMoment_nonneg q ℋ x) hpow
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul hB_nn, mul_one_div_cancel hq.ne', Real.rpow_one]
  have hbdd_r : ∀ ε : κ → ℤˣ, BddAbove ((fun h : α → ℝ ↦ |rPair ε (h ∘ x)|) '' ℋ) := fun ε ↦
    ⟨D, by rintro _ ⟨h, hh, rfl⟩; exact (abs_rPair_le_empiricalL2Dist x h ε).trans (hbd0 h hh)⟩
  rw [absEmpRadMom_eq]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : κ → ℤˣ, ∃ h ∈ ℋ,
      (sSup ((fun f : α → ℝ ↦ |rPair ε (f ∘ x)|) '' ℋ)) ^ q - η <
        |rPair ε (h ∘ x)| ^ q := fun ε ↦ by
    set Sε : ℝ := sSup ((fun f : α → ℝ ↦ |rPair ε (f ∘ x)|) '' ℋ)
    have hSε_nn : 0 ≤ Sε := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
    by_cases h0 : Sε = 0
    · obtain ⟨h₀, hh₀⟩ := hℋ
      refine ⟨h₀, hh₀, ?_⟩
      rw [h0, Real.zero_rpow hq.ne', zero_sub]
      linarith [Real.rpow_nonneg (abs_nonneg (rPair ε (h₀ ∘ x))) q]
    · have hSε_pos : 0 < Sε := lt_of_le_of_ne hSε_nn (Ne.symm h0)
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1
        ((continuous_rpow_const hq.le).continuousAt (x := Sε)) η hη
      obtain ⟨_, ⟨h, hh, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (hℋ.image _)
        (max_lt (by linarith : Sε - δ / 2 < Sε) hSε_pos)
      refine ⟨h, hh, ?_⟩
      have hle : |rPair ε (h ∘ x)| ≤ Sε := le_csSup (hbdd_r ε) (mem_image_of_mem _ hh)
      have hdist : dist (|rPair ε (h ∘ x)|) Sε < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hle)]
        linarith [le_max_left (Sε - δ / 2) 0]
      have hdp := hclose hdist
      rw [Real.dist_eq] at hdp; linarith [(abs_lt.1 hdp).1]
  choose f hf_mem hf_lt using hex
  let F : Finset (α → ℝ) := insert 0 (Finset.univ.image f)
  have h0F : (0 : α → ℝ) ∈ F := Finset.mem_insert_self 0 _
  have hF_ne : F.Nonempty := ⟨0, h0F⟩
  let S : Finset (EmpiricalL2 x) := F.map (toEmpiricalL2 x).toEmbedding
  have hS_ne : S.Nonempty := hF_ne.map
  have h0S : (0 : EmpiricalL2 x) ∈ S := Finset.mem_map.2 ⟨0, h0F, rfl⟩
  have hF_diam : ∀ u ∈ F, ∀ v ∈ F, empiricalL2Dist x u v ≤ D := by
    intro u hu v hv
    rcases Finset.mem_insert.1 hu with rfl | hu' <;> rcases Finset.mem_insert.1 hv with rfl | hv'
    · simpa using hD
    · obtain ⟨δ, _, rfl⟩ := Finset.mem_image.1 hv'
      rw [empiricalL2Dist_comm]; exact hbd0 _ (hf_mem δ)
    · obtain ⟨δ, _, rfl⟩ := Finset.mem_image.1 hu'
      exact hbd0 _ (hf_mem δ)
    · obtain ⟨δ₁, _, rfl⟩ := Finset.mem_image.1 hu'
      obtain ⟨δ₂, _, rfl⟩ := Finset.mem_image.1 hv'
      exact hdiam _ (hf_mem δ₁) _ (hf_mem δ₂)
  let μrad : Measure (κ → ℝ) := Measure.pi (fun _ : κ ↦ TauCeti.Probability.rademacherMeasure)
  let Z : EmpiricalL2 x → (κ → ℝ) → ℝ :=
    fun u ↦ normalizedRademacherProcess x ((toEmpiricalL2 x).symm u)
  have hZ : IsSubgaussianIncrementProcess Z 1 μrad :=
    isSubgaussianIncrementProcess_normalizedRademacherProcess x
  have hS_diam : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ D := by
    intro u hu v hv
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_map.1 hv
    exact hF_diam g₁ hg₁ g₂ hg₂
  have horl := hZ.eLuxemburgNorm_sup'_abs_sub_le hS_ne h0S hD hS_diam
  rw [NNReal.coe_one, mul_one] at horl
  have hmeas_sup : Measurable (fun ω ↦ S.sup' hS_ne (fun u ↦ |Z u ω - Z 0 ω|)) :=
    measurable_sup'_finset S hS_ne _ fun u _ ↦
      continuous_abs.measurable.comp ((hZ.measurable u).sub (hZ.measurable 0))
  have hmom := (rpow_integral_norm_rpow_le_mul_orliczPsiNorm_two hmeas_sup.aestronglyMeasurable
    hq (lt_top_iff_ne_top.1 (horl.trans_lt ENNReal.ofReal_lt_top))).2
  have horl_real : orliczPsiNorm 2 (fun ω ↦ S.sup' hS_ne (fun u ↦ |Z u ω - Z 0 ω|)) μrad ≤
      orliczDudleyConst * packingEntropyIntegral D (S : Set (EmpiricalL2 x)) := by
    simpa [NNReal.coe_one, mul_one] using hZ.orliczPsiNorm_sup'_abs_sub_le hS_ne h0S hD hS_diam
  have hS_sub : (S : Set (EmpiricalL2 x)) ⊆ insert 0 (toEmpiricalL2 x '' ℋ) := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hu)
    rcases Finset.mem_insert.1 hg with rfl | hg'
    · exact mem_insert 0 _
    · obtain ⟨δ, _, rfl⟩ := Finset.mem_image.1 hg'
      exact mem_insert_of_mem 0 (mem_image_of_mem _ (hf_mem δ))
  have hint_ins := integrableOn_packingEntropyIntegrand_insert (hℋ.image _) 0 hfin hint
  have hJ_le : packingEntropyIntegral D (S : Set (EmpiricalL2 x)) ≤
      √2 * packingEntropyIntegral D (toEmpiricalL2 x '' ℋ) :=
    (packingEntropyIntegral_mono_set hS_sub (fun ε hε ↦ ((packingNumber_insert_le _ 0 _).trans_lt
      (ENat.add_lt_top.2 ⟨lt_top_iff_ne_top.2 (hfin ε hε), ENat.one_lt_top⟩)).ne)
      (integrableOn_packingEntropyIntegrand_of_finite S.finite_toSet D) hint_ins).trans
      (packingEntropyIntegral_insert_le (hℋ.image _) 0 hfin hint)
  have hnorm_eq : (∫ ω, ‖S.sup' hS_ne (fun u ↦ |Z u ω - Z 0 ω|)‖ ^ q ∂μrad) =
      𝔼 ε : κ → ℤˣ, (F.sup' hF_ne (fun g ↦ |normalizedRademacherProcess x g
        (fun i ↦ ((ε i : ℤ) : ℝ))|)) ^ q := by
    have hbr := integral_pi_rademacherMeasure_eq_expect (κ := κ)
      (fun ω ↦ ‖S.sup' hS_ne (fun u ↦ |Z u ω - Z 0 ω|)‖ ^ q)
    dsimp only at hbr
    rw [hbr]
    refine Finset.expect_congr rfl fun ε _ ↦ ?_
    have hsup_eq : S.sup' hS_ne (fun u ↦ |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) -
        Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))|) =
        F.sup' hF_ne (fun g ↦ |normalizedRademacherProcess x g (fun i ↦ ((ε i : ℤ) : ℝ))|) :=
      le_antisymm (Finset.sup'_le hS_ne _ fun u hu ↦ by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hu
        simpa only [Z, toEmpiricalL2_symm_zero, normalizedRademacherProcess_zero, sub_zero,
          Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using
          Finset.le_sup' (fun g' ↦ |normalizedRademacherProcess x g' (fun i ↦ ((ε i : ℤ) : ℝ))|) hg)
        (Finset.sup'_le hF_ne _ fun g hg ↦ by
          simpa only [Z, toEmpiricalL2_symm_zero, normalizedRademacherProcess_zero, sub_zero,
            Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using Finset.le_sup' (s := S)
            (fun u ↦ |Z u (fun i ↦ ((ε i : ℤ) : ℝ)) - Z 0 (fun i ↦ ((ε i : ℤ) : ℝ))|)
            (Finset.mem_map.2 ⟨g, hg, rfl⟩))
    have hnn_f : 0 ≤ F.sup' hF_ne (fun g ↦ |normalizedRademacherProcess x g
        (fun i ↦ ((ε i : ℤ) : ℝ))|) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun g ↦ |normalizedRademacherProcess x g
        (fun i ↦ ((ε i : ℤ) : ℝ))|) h0F)
    rw [hsup_eq, Real.norm_of_nonneg hnn_f]
  have hmom_F : (𝔼 ε : κ → ℤˣ, (F.sup' hF_ne (fun g ↦ |rPair ε (g ∘ x)|)) ^ q) ≤ B ^ q := by
    have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
    have hscale_rad : ∀ (g : α → ℝ) (ε : κ → ℤˣ),
        |rPair ε (g ∘ x)| = (√(Fintype.card κ : ℝ))⁻¹ *
          |normalizedRademacherProcess x g (fun i ↦ ((ε i : ℤ) : ℝ))| := fun g ε ↦ by
      rw [normalizedRademacherProcess_def, rPair, abs_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.2 hcard_pos.le),
        abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hcard_pos.le]
      rfl
    have hbase : (𝔼 ε : κ → ℤˣ, (F.sup' hF_ne (fun g ↦ |normalizedRademacherProcess x g
        (fun i ↦ ((ε i : ℤ) : ℝ))|)) ^ q) ^ (1 / q) ≤
        2 ^ (1 / q) * Real.Gamma (q / 2 + 1) ^ (1 / q) *
          (orliczDudleyConst * (√2 * packingEntropyIntegral D (toEmpiricalL2 x '' ℋ))) := by
      rw [← hnorm_eq]
      exact hmom.trans (mul_le_mul_of_nonneg_left
        (horl_real.trans (mul_le_mul_of_nonneg_left hJ_le orliczDudleyConst_pos.le))
        (mul_nonneg (Real.rpow_nonneg zero_le_two _)
          (Real.rpow_nonneg (Real.Gamma_pos_of_pos (by positivity)).le _)))
    have hpow_base : (𝔼 ε : κ → ℤˣ, (F.sup' hF_ne (fun g ↦ |normalizedRademacherProcess x g
        (fun i ↦ ((ε i : ℤ) : ℝ))|)) ^ q) ≤
        (2 ^ (1 / q) * Real.Gamma (q / 2 + 1) ^ (1 / q) *
          (orliczDudleyConst * (√2 * packingEntropyIntegral D (toEmpiricalL2 x '' ℋ)))) ^ q := by
      have hnn_e : 0 ≤ 𝔼 ε : κ → ℤˣ, (F.sup' hF_ne (fun g ↦ |normalizedRademacherProcess x g
          (fun i ↦ ((ε i : ℤ) : ℝ))|)) ^ q :=
        Finset.expect_nonneg fun _ _ ↦ Real.rpow_nonneg (le_trans (abs_nonneg _)
          (Finset.le_sup' (fun g ↦ |normalizedRademacherProcess x g _|) h0F)) q
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hnn_e _) hbase hq.le
      rwa [← Real.rpow_mul hnn_e, one_div_mul_cancel hq.ne', Real.rpow_one] at h1
    have hfactor : (𝔼 ε : κ → ℤˣ, (F.sup' hF_ne (fun g ↦ |rPair ε (g ∘ x)|)) ^ q) =
        ((√(Fintype.card κ : ℝ))⁻¹) ^ q *
          𝔼 ε : κ → ℤˣ, (F.sup' hF_ne (fun g ↦ |normalizedRademacherProcess x g
            (fun i ↦ ((ε i : ℤ) : ℝ))|)) ^ q := by
      rw [Finset.mul_expect]; refine Finset.expect_congr rfl fun ε _ ↦ ?_
      have hnn_sup : 0 ≤ F.sup' hF_ne (fun g ↦ |normalizedRademacherProcess x g
          (fun i ↦ ((ε i : ℤ) : ℝ))|) :=
        le_trans (abs_nonneg _) (Finset.le_sup' (fun g ↦ |normalizedRademacherProcess x g _|) h0F)
      rw [← Real.mul_rpow (inv_nonneg.2 (Real.sqrt_nonneg _)) hnn_sup]
      congr 1
      rw [Finset.mul₀_sup' (inv_nonneg.2 (Real.sqrt_nonneg _)) _ F hF_ne]
      exact Finset.sup'_congr hF_ne rfl fun g _ ↦ hscale_rad g ε
    rw [hfactor]
    refine (mul_le_mul_of_nonneg_left hpow_base (Real.rpow_nonneg (by positivity) q)).trans_eq ?_
    rw [← Real.mul_rpow (by positivity) (by
      have hgam : 0 < Real.Gamma (q / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hgam.le _))
        (mul_nonneg orliczDudleyConst_pos.le
          (mul_nonneg (Real.sqrt_nonneg 2) (packingEntropyIntegral_nonneg D _))))]
    congr 1; dsimp only [B]; ring
  have hlhs : (𝔼 ε : κ → ℤˣ, (sSup ((fun h : α → ℝ ↦ |rPair ε (h ∘ x)|) '' ℋ)) ^ q) - η ≤
      𝔼 ε : κ → ℤˣ, (F.sup' hF_ne (fun g ↦ |rPair ε (g ∘ x)|)) ^ q := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (κ → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib]
    refine Finset.expect_le_expect fun ε _ ↦ (hf_lt ε).le.trans (Real.rpow_le_rpow (abs_nonneg _)
      (Finset.le_sup' (fun g : α → ℝ ↦ |rPair ε (g ∘ x)|)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ ε)))) hq.le)
  linarith

end PackingEntropyChaining

/-! ### 4. Uniform Empirical Log-Mixture $L^q$ Bounds and Separation Witnesses -/

section UniformLogMixtureAndWitnesses

private lemma empiricalL2Dist_shifted_le {α κ : Type*} [Fintype κ] (x : κ → α)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f g : α → ℝ}
    (hf : ∀ y, a ≤ f y ∧ f y ≤ b) (hg : ∀ y, a ≤ g y ∧ g y ≤ b) :
    empiricalL2Dist x (fun y ↦ f y - a) 0 ≤ b ∧
      empiricalL2Dist x (fun y ↦ f y - a) (fun y ↦ g y - a) ≤ b := by
  have hb0 : 0 ≤ b := le_trans ha.le hab
  have haux : ∀ u : α → ℝ, (∀ y, |u y| ≤ b) → empiricalL2Dist x u 0 ≤ b := fun u hu ↦ by
    rw [empiricalL2Dist_def, Real.sqrt_le_left hb0]
    have hle : empiricalExpectation x (fun y ↦ (u y - (0 : α → ℝ) y) ^ 2) ≤
        empiricalExpectation x (fun _ ↦ b ^ 2) :=
      empiricalExpectation_mono fun i ↦ by
        simp only [Pi.zero_apply, sub_zero]
        rw [← sq_abs (u (x i))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu (x i)) 2
    rcases isEmpty_or_nonempty κ with _ | _
    · simp only [Pi.zero_apply, sub_zero, empiricalExpectation_of_isEmpty]; positivity
    · simpa [empiricalExpectation_const] using hle
  refine ⟨haux (fun y ↦ f y - a) fun y ↦
      abs_le.2 ⟨by linarith [(hf y).1], by linarith [(hf y).2]⟩, ?_⟩
  have heq : empiricalL2Dist x (fun y ↦ f y - a) (fun y ↦ g y - a) =
      empiricalL2Dist x (fun y ↦ f y - g y) 0 := by
    rw [empiricalL2Dist_def, empiricalL2Dist_def]; congr 2; ext y; simp
  rw [heq]
  exact haux (fun y ↦ f y - g y) fun y ↦
    abs_le.2 ⟨by linarith [(hf y).1, (hg y).2], by linarith [(hf y).2, (hg y).1]⟩

private lemma log_mixture_setup {α Θ κ : Type*} [MeasurableSpace α] [MeasurableSpace Θ]
    [Nonempty Θ] [Fintype κ] [Nonempty κ] (F : Measure α) [IsProbabilityMeasure F]
    {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hq : 1 ≤ q) (ϕ : Θ → α → ℝ)
    (hϕ_lo : ∀ θ y, a ≤ ϕ θ y) (hϕ_hi : ∀ θ y, ϕ θ y ≤ b) {𝒢 : Set (α → ℝ)}
    (h𝒢_sub : 𝒢 ⊆ probabilityMixtureClass ϕ) (h𝒢_count : 𝒢.Countable)
    (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g)
    (hfin : ∀ (x : κ → α) (ε : ℝ), ε ∈ Ioc 0 b →
      Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' range ϕ) ≠ ⊤)
    (hint_pack : ∀ x : κ → α, IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (1 +
        ((Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' range ϕ)).toNat : ℝ))))
      (Ioc 0 b)) :
    let ℱ : Set (α → ℝ) := (fun g y ↦ shiftedLogProfile a (g y - a)) '' 𝒢
    let μ : Measure (κ → α) := Measure.pi (fun _ : κ ↦ F)
    let C : ℝ := (2 ^ (1 / q) * √2 * orliczDudleyConst / √(Fintype.card κ : ℝ)) *
      Real.Gamma (q / 2 + 1) ^ (1 / q)
    (0 ≤ C) ∧ Integrable (absEmpiricalRademacherMoment q ℱ) μ ∧
      (∫ x, (empiricalSupDiscrepancy F ((fun g y ↦ Real.log (g y)) '' 𝒢) x) ^ q ∂μ ≤
        (a⁻¹) ^ q * 2 ^ q * ∫ x, absEmpiricalRademacherMoment q ℱ x ∂μ) ∧
      (∀ x : κ → α, absEmpiricalRademacherMoment q ℱ x ≤
        2 * (C * packingEntropyIntegral b (toEmpiricalL2 x '' range ϕ)) ^ q) := by
  intro ℱ μ C
  have hq0 : 0 < q := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  let ϕa : Θ → α → ℝ := fun θ y ↦ ϕ θ y - a
  let 𝒢a : Set (α → ℝ) := (fun g y ↦ g y - a) '' 𝒢
  have h𝒢_bds : ∀ g ∈ 𝒢, ∀ y, a ≤ g y ∧ g y ≤ b := fun g hg y ↦
    bounds_of_mem_probabilityMixtureClass hϕ_lo hϕ_hi (h𝒢_sub hg) y
  have h𝒢_log_int : ∀ g ∈ 𝒢, Integrable (fun y ↦ Real.log (g y)) F := fun g hg ↦ by
    refine Integrable.of_bound ((h𝒢_meas g hg).log).aestronglyMeasurable
      (max |Real.log a| |Real.log b|) (ae_of_all F fun y ↦ ?_)
    have hlo := Real.log_le_log ha (h𝒢_bds g hg y).1
    have hhi := Real.log_le_log (lt_of_lt_of_le ha (h𝒢_bds g hg y).1) (h𝒢_bds g hg y).2
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log a), le_max_left |Real.log a| |Real.log b|],
      by linarith [le_abs_self (Real.log b), le_max_right |Real.log a| |Real.log b|]⟩
  have hφ_cont : Continuous (shiftedLogProfile a) :=
    continuous_iff_continuousAt.2 fun u ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ⟨ε, hε, fun v hv ↦ by
      rw [Real.dist_eq] at hv ⊢; exact (abs_shiftedLogProfile_sub_le ha v u).trans_lt hv⟩
  have hℱ_meas : ∀ f ∈ ℱ, Measurable f := by
    rintro _ ⟨g, hg, rfl⟩; exact hφ_cont.measurable.comp ((h𝒢_meas g hg).sub measurable_const)
  have hℱ_bdd : ∀ f ∈ ℱ, ∀ y, |f y| ≤ b := by
    rintro _ ⟨g, hg, rfl⟩ y
    have h1 := abs_shiftedLogProfile_sub_le ha (g y - a) 0
    simp only [shiftedLogProfile_zero, sub_zero] at h1
    exact h1.trans (abs_le.2 ⟨by linarith [(h𝒢_bds g hg y).1], by linarith [(h𝒢_bds g hg y).2]⟩)
  have h𝒢a_sub : 𝒢a ⊆ probabilityMixtureClass ϕa := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨Q, hQ, hintQ, hrepQ⟩ := h𝒢_sub hg
    exact ⟨Q, hQ, fun y ↦ (hintQ y).sub (integrable_const a), fun y ↦ by
      dsimp only [ϕa]
      rw [hrepQ y, integral_sub (hintQ y) (integrable_const a), integral_const, probReal_univ,
        one_smul]⟩
  have hC_nn : 0 ≤ C := mul_nonneg (div_nonneg (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.sqrt_nonneg 2))
    orliczDudleyConst_pos.le) (Real.sqrt_nonneg _))
    (Real.rpow_nonneg (Real.Gamma_pos_of_pos (by positivity)).le _)
  have hlog_eq : ∫ x, (empiricalSupDiscrepancy F ((fun g y ↦ Real.log (g y)) '' 𝒢) x) ^ q ∂μ =
      (a⁻¹) ^ q * ∫ x, (empiricalSupDiscrepancy F ℱ x) ^ q ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [empiricalSupDiscrepancy_log_eq_shiftedLogProfile F ha (fun g hg y ↦ (h𝒢_bds g hg y).1)
      h𝒢_log_int x, Real.mul_rpow (inv_nonneg.2 ha.le) (empiricalSupDiscrepancy_nonneg F ℱ x)]
  have hsym := integral_empiricalSupDiscrepancy_rpow_le (κ := κ) F hq hb0.le
    (h𝒢_count.image _) hℱ_meas hℱ_bdd
  refine ⟨hC_nn,
    integrable_absEmpiricalRademacherMoment_of_bdd (κ := κ) F hq0.le hb0.le
      (h𝒢_count.image _) hℱ_meas hℱ_bdd,
    ?_, fun x ↦ ?_⟩
  · rw [hlog_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsym (Real.rpow_nonneg (inv_nonneg.2 ha.le) q)
  · have hℱ_eq : ℱ = (fun u y ↦ shiftedLogProfile a (u y)) '' 𝒢a := by ext h; simp [ℱ, 𝒢a]
    have hbdd_Ga : ∃ C', ∀ u ∈ 𝒢a, ∀ i : κ, |u (x i)| ≤ C' := ⟨b, by
      rintro _ ⟨g, hg, rfl⟩ i
      exact abs_le.2 ⟨by linarith [(h𝒢_bds g hg (x i)).1], by linarith [(h𝒢_bds g hg (x i)).2]⟩⟩
    have hbdd_mix : ∃ C', ∀ u ∈ probabilityMixtureClass ϕa, ∀ i : κ, |u (x i)| ≤ C' :=
      ⟨b, fun u hu i ↦ by
        have hbds := bounds_of_mem_probabilityMixtureClass (a := 0) (b := b)
          (fun θ y ↦ sub_nonneg.2 (hϕ_lo θ y)) (fun θ y ↦ by linarith [hϕ_hi θ y]) hu (x i)
        exact abs_le.2 ⟨by linarith, by linarith⟩⟩
    have hbdd_ϕa : ∃ C', ∀ θ : Θ, ∀ i : κ, |ϕa θ (x i)| ≤ C' :=
      ⟨b, fun θ i ↦ abs_le.2 ⟨by linarith [hϕ_lo θ (x i)], by linarith [hϕ_hi θ (x i)]⟩⟩
    have hcontr : absEmpiricalRademacherMoment q ℱ x ≤
        2 * absEmpiricalRademacherMoment q (range ϕa) x := by
      rw [hℱ_eq]
      have h1 := absEmpiricalRademacherMoment_comp_lipschitz_le hbdd_Ga hq zero_le_one
        (shiftedLogProfile a) (fun u v ↦ by simpa using abs_shiftedLogProfile_sub_le ha u v)
        (shiftedLogProfile_zero a)
      rw [Real.one_rpow, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((absEmpiricalRademacherMoment_mono hq0.le h𝒢a_sub hbdd_mix).trans
          (absEmpiricalRademacherMoment_probabilityMixtureClass_le hq0.le ϕa x hbdd_ϕa))
        zero_le_two)
    have hiso : Isometry (fun u : EmpiricalL2 x ↦ u - toEmpiricalL2 x (fun _ ↦ a)) :=
      Isometry.of_dist_eq fun u v ↦ empiricalL2Dist_sub_right x _ _ _
    have himg_eq : toEmpiricalL2 x '' range ϕa =
        (fun u : EmpiricalL2 x ↦ u - toEmpiricalL2 x (fun _ ↦ a)) ''
          (toEmpiricalL2 x '' range ϕ) := by
      ext u; simp only [mem_image, mem_range]
      exact ⟨by rintro ⟨_, ⟨θ, rfl⟩, rfl⟩; exact ⟨toEmpiricalL2 x (ϕ θ), ⟨ϕ θ, ⟨θ, rfl⟩, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨_, ⟨θ, rfl⟩, rfl⟩, rfl⟩; exact ⟨ϕa θ, ⟨θ, rfl⟩, rfl⟩⟩
    have hpack_eq : ∀ ε : ℝ,
        Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' range ϕa) =
          Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' range ϕ) := fun ε ↦ by
      rw [himg_eq]; exact packingNumber_image_isometry hiso sub_left_injective.injOn _
    have hJ_eq : packingEntropyIntegral b (toEmpiricalL2 x '' range ϕa) =
        packingEntropyIntegral b (toEmpiricalL2 x '' range ϕ) := by
      simp_rw [packingEntropyIntegral_def, hpack_eq]
    have hch := rpow_absEmpiricalRademacherMoment_le_packingEntropyIntegral x hq0 hb0.le
      (range_nonempty ϕa)
      (by rintro _ ⟨θ, rfl⟩
          exact (empiricalL2Dist_shifted_le x ha hab (fun y ↦ ⟨hϕ_lo θ y, hϕ_hi θ y⟩)
            (fun y ↦ ⟨hϕ_lo θ y, hϕ_hi θ y⟩)).1)
      (by rintro _ ⟨θ₁, rfl⟩ _ ⟨θ₂, rfl⟩
          exact (empiricalL2Dist_shifted_le x ha hab (fun y ↦ ⟨hϕ_lo θ₁ y, hϕ_hi θ₁ y⟩)
            (fun y ↦ ⟨hϕ_lo θ₂ y, hϕ_hi θ₂ y⟩)).2)
      (fun ε hε ↦ by rw [hpack_eq]; exact hfin x ε hε)
      (by simpa only [hpack_eq] using hint_pack x)
    rw [hJ_eq] at hch
    have hnn := absEmpiricalRademacherMoment_nonneg q (range ϕa) x
    have hch_q : absEmpiricalRademacherMoment q (range ϕa) x ≤
        (C * packingEntropyIntegral b (toEmpiricalL2 x '' range ϕ)) ^ q := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hch hq0.le
      rwa [← Real.rpow_mul hnn, one_div_mul_cancel hq0.ne', Real.rpow_one] at h1
    exact hcontr.trans (mul_le_mul_of_nonneg_left hch_q zero_le_two)

private lemma log_mixture_const_fold {a q n : ℝ} (ha : 0 < a) (hq : 1 ≤ q) (hn : 0 ≤ n) :
    a⁻¹ * 2 * (2 ^ (1 / q) * ((2 ^ (1 / q) * √2 * orliczDudleyConst / n) *
        Real.Gamma (q / 2 + 1) ^ (1 / q))) ≤
      (uniformLogMixtureConst / (a * n)) * Real.Gamma (q / 2 + 1) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have h2_le : (2 : ℝ) ^ (1 / q) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_one hq0).2 hq)).trans_eq (Real.rpow_one 2)
  have hfac : (2 : ℝ) * (2 : ℝ) ^ (1 / q) * (2 : ℝ) ^ (1 / q) ≤ 8 := by
    nlinarith [Real.rpow_nonneg zero_le_two (1 / q)]
  have hrest : 0 ≤ a⁻¹ * (√2 * orliczDudleyConst / n) * Real.Gamma (q / 2 + 1) ^ (1 / q) :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 ha.le)
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) orliczDudleyConst_pos.le) hn))
      (Real.rpow_nonneg (Real.Gamma_pos_of_pos (by positivity)).le _)
  have h1 := mul_le_mul_of_nonneg_right hfac hrest
  dsimp only [uniformLogMixtureConst]
  have hl : (2 : ℝ) * 2 ^ (1 / q) * 2 ^ (1 / q) *
      (a⁻¹ * (√2 * orliczDudleyConst / n) * Real.Gamma (q / 2 + 1) ^ (1 / q)) =
      a⁻¹ * 2 * (2 ^ (1 / q) * ((2 ^ (1 / q) * √2 * orliczDudleyConst / n) *
        Real.Gamma (q / 2 + 1) ^ (1 / q))) := by ring
  have hr : 8 * (a⁻¹ * (√2 * orliczDudleyConst / n) * Real.Gamma (q / 2 + 1) ^ (1 / q)) =
      8 * √2 * orliczDudleyConst / (a * n) * Real.Gamma (q / 2 + 1) ^ (1 / q) := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  linarith

/-- **Uniform empirical log-mixture $L^q$ bound** ($q \ge 1$) with $L^q(F^{\otimes \kappa})$
packing-entropy integral right-hand side. -/
theorem rpow_integral_empiricalSupDiscrepancy_log_mixture_le {α Θ κ : Type*} [MeasurableSpace α]
    [MeasurableSpace Θ] [Nonempty Θ] [Fintype κ] [Nonempty κ] (F : Measure α)
    [IsProbabilityMeasure F] {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hq : 1 ≤ q)
    (ϕ : Θ → α → ℝ) (hϕ_lo : ∀ θ y, a ≤ ϕ θ y) (hϕ_hi : ∀ θ y, ϕ θ y ≤ b)
    {𝒢 : Set (α → ℝ)} (h𝒢_sub : 𝒢 ⊆ probabilityMixtureClass ϕ) (h𝒢_count : 𝒢.Countable)
    (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g)
    (hfin : ∀ (x : κ → α) (ε : ℝ), ε ∈ Ioc 0 b →
      Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' range ϕ) ≠ ⊤)
    (hint_pack : ∀ x : κ → α, IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (1 +
        ((Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' range ϕ)).toNat : ℝ))))
      (Ioc 0 b))
    (hint_J : Integrable (fun x : κ → α ↦
      packingEntropyIntegral b (toEmpiricalL2 x '' range ϕ) ^ q)
      (Measure.pi fun _ : κ ↦ F)) :
    (∫ x : κ → α,
      (empiricalSupDiscrepancy F ((fun g y ↦ Real.log (g y)) '' 𝒢) x) ^ q
        ∂Measure.pi (fun _ : κ ↦ F)) ^ (1 / q) ≤
      (uniformLogMixtureConst / (a * √(Fintype.card κ : ℝ))) *
        Real.Gamma (q / 2 + 1) ^ (1 / q) *
        (∫ x : κ → α,
          packingEntropyIntegral b (toEmpiricalL2 x '' range ϕ) ^ q
            ∂Measure.pi (fun _ : κ ↦ F)) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨hC_nn, hint_rad, hsym_full, hpt_x⟩ := log_mixture_setup F ha hab hq ϕ hϕ_lo hϕ_hi
    h𝒢_sub h𝒢_count h𝒢_meas hfin hint_pack
  set C : ℝ := (2 ^ (1 / q) * √2 * orliczDudleyConst / √(Fintype.card κ : ℝ)) *
    Real.Gamma (q / 2 + 1) ^ (1 / q)
  have hint_rhs : Integrable (fun x : κ → α ↦
      2 * (C * packingEntropyIntegral b (toEmpiricalL2 x '' range ϕ)) ^ q)
      (Measure.pi fun _ : κ ↦ F) := by
    have heq : (fun x : κ → α ↦
          2 * (C * packingEntropyIntegral b (toEmpiricalL2 x '' range ϕ)) ^ q) =
        fun x ↦ (2 * C ^ q) * packingEntropyIntegral b (toEmpiricalL2 x '' range ϕ) ^ q :=
      funext fun x ↦ by rw [Real.mul_rpow hC_nn (packingEntropyIntegral_nonneg b _), mul_assoc]
    rw [heq]; exact hint_J.const_mul (2 * C ^ q)
  have hint_bound : ∫ x, absEmpiricalRademacherMoment q
      ((fun g y ↦ shiftedLogProfile a (g y - a)) '' 𝒢) x ∂(Measure.pi fun _ : κ ↦ F) ≤
      (2 * C ^ q) * ∫ x, packingEntropyIntegral b (toEmpiricalL2 x '' range ϕ) ^ q
        ∂(Measure.pi fun _ : κ ↦ F) := by
    refine (integral_mono hint_rad hint_rhs hpt_x).trans_eq ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Real.mul_rpow hC_nn (packingEntropyIntegral_nonneg b _), mul_assoc]
  have hfull_q : ∫ x, (empiricalSupDiscrepancy F ((fun g y ↦ Real.log (g y)) '' 𝒢) x) ^ q
        ∂(Measure.pi fun _ : κ ↦ F) ≤
      ((a⁻¹) ^ q * 2 ^ q * (2 * C ^ q)) *
        ∫ x, packingEntropyIntegral b (toEmpiricalL2 x '' range ϕ) ^ q
          ∂(Measure.pi fun _ : κ ↦ F) :=
    (hsym_full.trans (mul_le_mul_of_nonneg_left hint_bound (by positivity))).trans_eq (by ring)
  have hnn_lhs : 0 ≤ ∫ x, (empiricalSupDiscrepancy F ((fun g y ↦ Real.log (g y)) '' 𝒢) x) ^ q
      ∂(Measure.pi fun _ : κ ↦ F) :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (empiricalSupDiscrepancy_nonneg F _ x) q
  have hnn_J : 0 ≤ ∫ x, packingEntropyIntegral b (toEmpiricalL2 x '' range ϕ) ^ q
      ∂(Measure.pi fun _ : κ ↦ F) :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (packingEntropyIntegral_nonneg b _) q
  have hpow1 := Real.rpow_le_rpow hnn_lhs hfull_q (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [Real.mul_rpow (by positivity) hnn_J, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow zero_le_two (by positivity),
    ← Real.rpow_mul (inv_nonneg.2 ha.le), ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hC_nn,
    mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one] at hpow1
  exact hpow1.trans (mul_le_mul_of_nonneg_right
    (log_mixture_const_fold ha hq (Real.sqrt_nonneg _)) (Real.rpow_nonneg hnn_J _))

/-- Uniform packing-entropy envelope specialization of
`rpow_integral_empiricalSupDiscrepancy_log_mixture_le`: when
$J_{\mathrm{pack}}(b, H_\phi, d_{2, x}) \le J_0$ for all $x$, no integrability hypothesis on
$J_{\mathrm{pack}}^q$ is needed. -/
theorem rpow_integral_empiricalSupDiscrepancy_log_mixture_le_of_bound {α Θ κ : Type*}
    [MeasurableSpace α] [MeasurableSpace Θ] [Nonempty Θ] [Fintype κ] [Nonempty κ]
    (F : Measure α) [IsProbabilityMeasure F] {a b q J₀ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hq : 1 ≤ q) (hJ₀ : 0 ≤ J₀) (ϕ : Θ → α → ℝ) (hϕ_lo : ∀ θ y, a ≤ ϕ θ y)
    (hϕ_hi : ∀ θ y, ϕ θ y ≤ b) {𝒢 : Set (α → ℝ)} (h𝒢_sub : 𝒢 ⊆ probabilityMixtureClass ϕ)
    (h𝒢_count : 𝒢.Countable) (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g)
    (hfin : ∀ (x : κ → α) (ε : ℝ), ε ∈ Ioc 0 b →
      Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' range ϕ) ≠ ⊤)
    (hint_pack : ∀ x : κ → α, IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (1 +
        ((Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' range ϕ)).toNat : ℝ))))
      (Ioc 0 b))
    (hJ_le : ∀ x : κ → α, packingEntropyIntegral b (toEmpiricalL2 x '' range ϕ) ≤ J₀) :
    (∫ x : κ → α,
      (empiricalSupDiscrepancy F ((fun g y ↦ Real.log (g y)) '' 𝒢) x) ^ q
        ∂Measure.pi (fun _ : κ ↦ F)) ^ (1 / q) ≤
      (uniformLogMixtureConst / (a * √(Fintype.card κ : ℝ))) *
        Real.Gamma (q / 2 + 1) ^ (1 / q) * J₀ := by
  have hq0 : 0 < q := by linarith
  obtain ⟨hC_nn, hint_rad, hsym_full, hpt_x⟩ := log_mixture_setup F ha hab hq ϕ hϕ_lo hϕ_hi
    h𝒢_sub h𝒢_count h𝒢_meas hfin hint_pack
  set C : ℝ := (2 ^ (1 / q) * √2 * orliczDudleyConst / √(Fintype.card κ : ℝ)) *
    Real.Gamma (q / 2 + 1) ^ (1 / q)
  have hint_bound : ∫ x, absEmpiricalRademacherMoment q
      ((fun g y ↦ shiftedLogProfile a (g y - a)) '' 𝒢) x ∂(Measure.pi fun _ : κ ↦ F) ≤
      2 * (C * J₀) ^ q :=
    (integral_mono hint_rad (integrable_const _) fun x ↦ (hpt_x x).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (mul_nonneg hC_nn (packingEntropyIntegral_nonneg b _))
        (mul_le_mul_of_nonneg_left (hJ_le x) hC_nn) hq0.le) zero_le_two)).trans_eq (by simp)
  have hfull_q : ∫ x, (empiricalSupDiscrepancy F ((fun g y ↦ Real.log (g y)) '' 𝒢) x) ^ q
        ∂(Measure.pi fun _ : κ ↦ F) ≤
      (a⁻¹) ^ q * 2 ^ q * (2 * (C * J₀) ^ q) :=
    hsym_full.trans (mul_le_mul_of_nonneg_left hint_bound (by positivity))
  have hnn_lhs : 0 ≤ ∫ x, (empiricalSupDiscrepancy F ((fun g y ↦ Real.log (g y)) '' 𝒢) x) ^ q
      ∂(Measure.pi fun _ : κ ↦ F) :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (empiricalSupDiscrepancy_nonneg F _ x) q
  have hpow1 := Real.rpow_le_rpow hnn_lhs hfull_q (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul (inv_nonneg.2 ha.le),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (mul_nonneg hC_nn hJ₀),
    mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one] at hpow1
  refine hpow1.trans ?_
  calc a⁻¹ * 2 * (2 ^ (1 / q) * (C * J₀))
    _ = (a⁻¹ * 2 * (2 ^ (1 / q) * C)) * J₀ := by ring
    _ ≤ ((uniformLogMixtureConst / (a * √(Fintype.card κ : ℝ))) *
          Real.Gamma (q / 2 + 1) ^ (1 / q)) * J₀ :=
        mul_le_mul_of_nonneg_right (log_mixture_const_fold ha hq (Real.sqrt_nonneg _)) hJ₀

/-- Positive and negative separation witnesses for `packingEntropyIntegral`, `orliczDudleyConst`,
and `uniformLogMixtureConst`: a non-degenerate two-function class on `Bool` has strictly positive
packing-entropy integral $\ge \sqrt{\log 2}$, whereas $\mathbb{N} \subseteq \mathbb{R}$ has
infinite packing number at radius $1/2$. -/
theorem exists_nontrivial_packingEntropyIntegral_separation :
    Nontrivial Bool ∧ 0 < orliczDudleyConst ∧ 0 < uniformLogMixtureConst ∧
      (∃ ℋ : Set (Bool → ℝ), ℋ.Nonempty ∧ ℋ.Finite ∧
        √(Real.log 2) ≤ packingEntropyIntegral 1 (toEmpiricalL2 (id : Bool → Bool) '' ℋ)) ∧
      (∃ S : Set ℝ, S.Nonempty ∧ Metric.packingNumber (Real.toNNReal (1 / 2)) S = ⊤) := by
  refine ⟨inferInstance, orliczDudleyConst_pos, uniformLogMixtureConst_pos, ?_, ?_⟩
  · let ℋ : Set (Bool → ℝ) := {0, fun b ↦ if b then 1 else 0}
    let S : Set (EmpiricalL2 (id : Bool → Bool)) := toEmpiricalL2 (id : Bool → Bool) '' ℋ
    have hℋ_ne : ℋ.Nonempty := ⟨0, mem_insert _ _⟩
    have hℋ_fin : ℋ.Finite := (finite_singleton _).insert _
    have hS_ne : S.Nonempty := hℋ_ne.image _
    have hS_fin : S.Finite := hℋ_fin.image _
    refine ⟨ℋ, hℋ_ne, hℋ_fin, ?_⟩
    have hlo := mul_sqrt_log_two_le_packingEntropyIntegral (D := (1 : ℝ)) zero_le_one hS_ne
      (fun ε _ ↦ packingNumber_ne_top_of_finite hS_fin _)
      (integrableOn_packingEntropyIntegrand_of_finite hS_fin 1)
    rwa [one_mul] at hlo
  · refine ⟨range ((↑) : ℕ → ℝ), ⟨0, 0, Nat.cast_zero⟩, eq_top_iff.2 ?_⟩
    have hsep : Metric.IsSeparated (Real.toNNReal (1 / 2)) (range ((↑) : ℕ → ℝ)) := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
      have hmn : m ≠ n := fun h ↦ hne (congrArg Nat.cast h)
      rw [edist_dist, Real.dist_eq]
      have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by
        rcases lt_or_gt_of_ne hmn with h | h
        · have hlt : (m : ℝ) < n := Nat.cast_lt.2 h
          rw [abs_of_neg (sub_neg.2 hlt), neg_sub]
          have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
          linarith
        · have hgt : (n : ℝ) < m := Nat.cast_lt.2 h
          rw [abs_of_pos (sub_pos.2 hgt)]
          have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
          linarith
      calc (Real.toNNReal (1 / 2) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := rfl
        _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
        _ ≤ ENNReal.ofReal |(m : ℝ) - n| := ENNReal.ofReal_le_ofReal h1
    have hinf : (range ((↑) : ℕ → ℝ)).Infinite := infinite_range_of_injective Nat.cast_injective
    rw [← encard_eq_top_iff.2 hinf]
    exact hsep.encard_le_packingNumber subset_rfl

end UniformLogMixtureAndWitnesses

end ProbabilityTheory
