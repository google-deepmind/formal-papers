module

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.Finite

import Mathlib.Analysis.Convex.Function
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Strict Zero Characterization and Joint Convexity of $f$-Divergences

This module establishes the measure-theoretic zero characterization and mixture convexity properties
for Csiszár / Ali–Silvey $f$-divergences `InformationTheory.fDiv` on arbitrary measurable spaces:

1. **Strict zero characterization**: when a convex generator $f : (0, \infty) \to \mathbb{R}$ with
   $f(1) = 0$ admits a strict supporting line at $1$ (`HasStrictSupportingLineAtOne f`),
   $D_f(\mu \Vert \nu) = 0$ for probability measures $\mu, \nu$ holds if and only if $\mu = \nu$.
2. **Joint and marginal convexity**: for probability measures $\mu_1, \mu_2, \nu_1, \nu_2$ and
   convex weights $a, b \in \mathbb{R}_{\ge 0}$ with $a + b = 1$,
   $D_f(a \mu_1 + b \mu_2 \Vert a \nu_1 + b \nu_2) \le a D_f(\mu_1 \Vert \nu_1) +
   b D_f(\mu_2 \Vert \nu_2)$, yielding convexity in each argument as immediate corollaries as well
   as finite-mixture convexity.
3. **Concrete witnesses**: strict mixture gap and sharpness of the strict-supporting-line condition
   on `Bool`.

## Main declarations

* `InformationTheory.fDiv_eq_zero_iff`: equality $D_f(\mu \Vert \nu) = 0 \iff \mu = \nu$ under
  `HasStrictSupportingLineAtOne f`.
* `InformationTheory.fDiv_smul_add_smul_le_add`: joint convexity of `fDiv` in $(\mu, \nu)$.
* `InformationTheory.fDiv_mix_left_le`, `InformationTheory.fDiv_mix_right_le`: convexity of `fDiv`
  in its first and second arguments separately.
* `InformationTheory.fDiv_finset_sum_le`: finite-mixture joint convexity of `fDiv`.
* `InformationTheory.exists_bool_fDiv_mix_strict_lt`,
  `InformationTheory.exists_bool_fDiv_flat_zero_of_ne`: concrete witnesses on `Bool`.

## References

* David Müller, Emerson Melo, Ruben Schlotter, *A Distributionally Robust Random Utility Model*,
  arXiv:2303.05888 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace InformationTheory

/-! ### Strict zero characterization on general measurable spaces -/

section ZeroCharacterization

/-- **Strict zero characterization for $f$-divergences**: for any convex generator `f` on
`(0, ∞)` with `f 1 = 0` admitting a strict supporting line at `1` (`HasStrictSupportingLineAtOne f`)
and any probability measures `μ, ν` on an arbitrary measurable space, `fDiv f μ ν = 0` if and only
if `μ = ν`. -/
theorem fDiv_eq_zero_iff {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hstrict : HasStrictSupportingLineAtOne f)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fDiv f μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ fDiv_self hf1 ν⟩
  have hμν : μ ≪ ν := by
    by_contra hnac
    rw [fDiv_of_not_ac f hnac] at h0
    exact ENNReal.top_ne_zero h0
  obtain ⟨a, ha⟩ := hstrict
  have ha_le : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ by
    rcases eq_or_ne t 1 with rfl | ht1
    · simp [hf1]
    · exact (ha t ht ht1).le
  have hm : Measurable (fun x ↦ fDivShifted f a (μ.rnDeriv ν x).toReal) :=
    (measurable_fDivShifted hf a).comp (μ.measurable_rnDeriv ν).ennreal_toReal
  rw [fDiv_eq_lintegral_of_subgrad hf hf1 ha_le hμν, lintegral_eq_zero_iff hm] at h0
  have h0_pos : 0 < fDivShifted f a 0 := by
    rw [fDivShifted_of_nonpos f a le_rfl]
    exact (ENNReal.ofReal_pos.2 (sub_pos.mpr (ha (1 / 2) (by norm_num) (by norm_num)))).trans_le
      (le_iSup (fun s : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (f s - a * (s - 1)))
        ⟨1 / 2, by norm_num, by norm_num⟩)
  have hrn_eq_one : μ.rnDeriv ν =ᵐ[ν] 1 := by
    filter_upwards [h0, μ.rnDeriv_lt_top ν] with x hx htop
    have hr_pos : 0 < (μ.rnDeriv ν x).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg fun hr0 ↦ by
        rw [← hr0] at hx; rw [hx] at h0_pos; exact lt_irrefl 0 h0_pos
    rw [fDivShifted_of_pos f a hr_pos] at hx
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, sub_nonpos] at hx
    have hr1 : (μ.rnDeriv ν x).toReal = 1 := by
      by_contra hne
      exact not_lt_of_ge hx (ha _ hr_pos hne)
    exact (ENNReal.toReal_eq_one_iff (μ.rnDeriv ν x)).1 hr1
  exact (Measure.withDensity_rnDeriv_eq μ ν hμν).symm.trans
    ((withDensity_congr_ae hrn_eq_one).trans withDensity_one)

end ZeroCharacterization

/-! ### Joint and marginal convexity of $f$-divergences -/

section JointConvexity

private lemma ac_left_of_nnreal_smul_add {α : Type*} [MeasurableSpace α]
    {ν₁ ν₂ : Measure α} {a b : ℝ≥0} (ha : a ≠ 0) :
    ν₁ ≪ a • ν₁ + b • ν₂ :=
  (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 ha)).trans
    (Measure.absolutelyContinuous_of_le fun _ ↦ by
      rw [add_apply, Measure.coe_nnreal_smul]; exact le_self_add)

private lemma ac_right_of_nnreal_smul_add {α : Type*} [MeasurableSpace α]
    {ν₁ ν₂ : Measure α} {a b : ℝ≥0} (hb : b ≠ 0) :
    ν₂ ≪ a • ν₁ + b • ν₂ :=
  add_comm (a • ν₁) (b • ν₂) ▸ ac_left_of_nnreal_smul_add hb

private lemma rnDeriv_smul_add_toReal_ae {α : Type*} [MeasurableSpace α]
    (ν₁ ν₂ : Measure α) [SigmaFinite ν₁] [SigmaFinite ν₂] (a b : ℝ≥0) :
    let ρ := a • ν₁ + b • ν₂
    ∀ᵐ x ∂ρ, (a : ℝ) * (ν₁.rnDeriv ρ x).toReal + b * (ν₂.rnDeriv ρ x).toReal = 1 := by
  intro ρ
  filter_upwards [Measure.rnDeriv_add' (a • ν₁) (b • ν₂) ρ,
    Measure.rnDeriv_smul_left' ν₁ ρ a, Measure.rnDeriv_smul_left' ν₂ ρ b, ρ.rnDeriv_self,
    Measure.rnDeriv_lt_top ν₁ ρ, Measure.rnDeriv_lt_top ν₂ ρ] with x hadd hν₁ hν₂ hself h1lt h2lt
  simp only [Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hadd hν₁ hν₂
  simp only [Measure.coe_nnreal_smul] at hadd hν₁ hν₂
  have h1 : (a : ℝ≥0∞) * ν₁.rnDeriv ρ x + (b : ℝ≥0∞) * ν₂.rnDeriv ρ x = 1 := by
    rw [← hν₁, ← hν₂, ← hadd]; simpa only [ρ, Measure.coe_nnreal_smul] using hself
  have h1' := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top h1lt.ne)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top h2lt.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ENNReal.toReal_one] at h1'

private lemma convex_fDiv_mix_weights {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {a b r₁ r₂ v₁ v₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv : a * v₁ + b * v₂ = 1) :
    fDivIntegrand f (a * (r₁ * v₁) + b * (r₂ * v₂)) ≤
      ENNReal.ofReal (a * v₁) * fDivIntegrand f r₁ +
        ENNReal.ofReal (b * v₂) * fDivIntegrand f r₂ := by
  have hsub := fDivShifted_convexOn_Ici hf hf1 (fun t ht ↦ fDivSubgrad_spec hf hf1 ht) hr₁ hr₂
    (mul_nonneg ha hv₁) (mul_nonneg hb hv₂) hv
  rw [mul_assoc a v₁ r₁, mul_comm v₁ r₁, mul_assoc b v₂ r₂, mul_comm v₂ r₂] at hsub
  simpa only [fDivIntegrand_def] using hsub

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [Finset.sum_insert hi, add_apply, ih]

/-- **Joint convexity of $f$-divergences**: for any convex generator `f` on `(0, ∞)` with
`f 1 = 0`, probability measures `μ₁, μ₂, ν₁, ν₂` on an arbitrary measurable space, and
nonnegative weights `a, b` with `a + b = 1`,
`fDiv f (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂) ≤ a * fDiv f μ₁ ν₁ + b * fDiv f μ₂ ν₂`. -/
theorem fDiv_smul_add_smul_le_add {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ₁ μ₂ ν₁ ν₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {a b : ℝ≥0} (hab : a + b = 1) :
    fDiv f (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂) ≤
      (a : ℝ≥0∞) * fDiv f μ₁ ν₁ + (b : ℝ≥0∞) * fDiv f μ₂ ν₂ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [show b = 1 by simpa using hab]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [show a = 1 by simpa using hab]
  by_cases hμν₁ : μ₁ ≪ ν₁; swap
  · rw [fDiv_of_not_ac f hμν₁, ENNReal.mul_top (ENNReal.coe_ne_zero.2 ha), top_add]; exact le_top
  by_cases hμν₂ : μ₂ ≪ ν₂; swap
  · rw [fDiv_of_not_ac f hμν₂, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hb), add_top]; exact le_top
  set ρ : Measure α := a • ν₁ + b • ν₂
  set σ : Measure α := a • μ₁ + b • μ₂
  have hν₁ρ : ν₁ ≪ ρ := ac_left_of_nnreal_smul_add ha
  have hν₂ρ : ν₂ ≪ ρ := ac_right_of_nnreal_smul_add hb
  have hσρ : σ ≪ ρ :=
    ((hμν₁.trans hν₁ρ).smul_left a).add_left ((hμν₂.trans hν₂ρ).smul_left b)
  have h_ae : ∀ᵐ x ∂ρ,
      fDivIntegrand f (σ.rnDeriv ρ x).toReal ≤
        (a : ℝ≥0∞) * (ν₁.rnDeriv ρ x * fDivIntegrand f (μ₁.rnDeriv ν₁ x).toReal) +
          (b : ℝ≥0∞) * (ν₂.rnDeriv ρ x * fDivIntegrand f (μ₂.rnDeriv ν₂ x).toReal) := by
    filter_upwards [Measure.rnDeriv_add' (a • μ₁) (b • μ₂) ρ,
      Measure.rnDeriv_smul_left' μ₁ ρ a, Measure.rnDeriv_smul_left' μ₂ ρ b,
      Measure.rnDeriv_mul_rnDeriv (κ := ρ) hμν₁, Measure.rnDeriv_mul_rnDeriv (κ := ρ) hμν₂,
      rnDeriv_smul_add_toReal_ae ν₁ ν₂ a b, Measure.rnDeriv_lt_top ν₁ ρ,
      Measure.rnDeriv_lt_top ν₂ ρ, Measure.rnDeriv_lt_top μ₁ ρ, Measure.rnDeriv_lt_top μ₂ ρ] with
      x hμ_add hμ₁_smul hμ₂_smul hchain₁ hchain₂ hv_sum h1lt h2lt hu1lt hu2lt
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, ENNReal.smul_def, smul_eq_mul]
      at hμ_add hμ₁_smul hμ₂_smul hchain₁ hchain₂
    simp only [Measure.coe_nnreal_smul] at hμ_add hμ₁_smul hμ₂_smul
    have hmix : (σ.rnDeriv ρ x).toReal =
        (a : ℝ) * ((μ₁.rnDeriv ν₁ x).toReal * (ν₁.rnDeriv ρ x).toReal) +
          (b : ℝ) * ((μ₂.rnDeriv ν₂ x).toReal * (ν₂.rnDeriv ρ x).toReal) := by
      dsimp only [σ]
      rw [hμ_add, hμ₁_smul, hμ₂_smul,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hu1lt.ne)
          (ENNReal.mul_ne_top ENNReal.coe_ne_top hu2lt.ne),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
        ← hchain₁, ← hchain₂, ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hpt := convex_fDiv_mix_weights hf hf1 a.coe_nonneg b.coe_nonneg
      (r₁ := (μ₁.rnDeriv ν₁ x).toReal) (r₂ := (μ₂.rnDeriv ν₂ x).toReal)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      hv_sum
    refine (hmix ▸ hpt).trans_eq ?_
    rw [ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal h1lt.ne, ENNReal.ofReal_toReal h2lt.ne, mul_assoc, mul_assoc]
  rw [fDiv_of_ac f hσρ, fDiv_of_ac f hμν₁, fDiv_of_ac f hμν₂]
  have hm1 : Measurable (fun x ↦ fDivIntegrand f (μ₁.rnDeriv ν₁ x).toReal) :=
    (measurable_fDivIntegrand hf).comp (μ₁.measurable_rnDeriv ν₁).ennreal_toReal
  have hm2 : Measurable (fun x ↦ fDivIntegrand f (μ₂.rnDeriv ν₂ x).toReal) :=
    (measurable_fDivIntegrand hf).comp (μ₂.measurable_rnDeriv ν₂).ennreal_toReal
  have hm1_mul : Measurable (fun x ↦ ν₁.rnDeriv ρ x * fDivIntegrand f (μ₁.rnDeriv ν₁ x).toReal) :=
    (ν₁.measurable_rnDeriv ρ).mul hm1
  have hm2_mul : Measurable (fun x ↦ ν₂.rnDeriv ρ x * fDivIntegrand f (μ₂.rnDeriv ν₂ x).toReal) :=
    (ν₂.measurable_rnDeriv ρ).mul hm2
  refine (lintegral_mono_ae h_ae).trans_eq ?_
  rw [lintegral_add_left (hm1_mul.const_mul _),
    lintegral_const_mul _ hm1_mul, lintegral_const_mul _ hm2_mul,
    lintegral_rnDeriv_mul hν₁ρ hm1.aemeasurable, lintegral_rnDeriv_mul hν₂ρ hm2.aemeasurable]

/-- **Convexity of $f$-divergence in the first argument**: for probability measures `μ₁, μ₂, ν`
and weights `a + b = 1`, `fDiv f (a • μ₁ + b • μ₂) ν ≤ a * fDiv f μ₁ ν + b * fDiv f μ₂ ν`. -/
theorem fDiv_mix_left_le {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ₁ μ₂ ν : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν] {a b : ℝ≥0} (hab : a + b = 1) :
    fDiv f (a • μ₁ + b • μ₂) ν ≤ (a : ℝ≥0∞) * fDiv f μ₁ ν + (b : ℝ≥0∞) * fDiv f μ₂ ν := by
  simpa only [← add_smul, hab, one_smul] using
    fDiv_smul_add_smul_le_add hf hf1 μ₁ μ₂ ν ν hab

/-- **Convexity of $f$-divergence in the second argument**: for probability measures `μ, ν₁, ν₂`
and weights `a + b = 1`, `fDiv f μ (a • ν₁ + b • ν₂) ≤ a * fDiv f μ ν₁ + b * fDiv f μ ν₂`. -/
theorem fDiv_mix_right_le {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ ν₁ ν₂ : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] {a b : ℝ≥0} (hab : a + b = 1) :
    fDiv f μ (a • ν₁ + b • ν₂) ≤ (a : ℝ≥0∞) * fDiv f μ ν₁ + (b : ℝ≥0∞) * fDiv f μ ν₂ := by
  simpa only [← add_smul, hab, one_smul] using
    fDiv_smul_add_smul_le_add hf hf1 μ μ ν₁ ν₂ hab

/-- **Finite-mixture joint convexity of $f$-divergences**: for a finite index set `s`, nonnegative
weights `w` summing to `1`, and families of probability measures `μ, ν : ι → Measure α`,
`fDiv f (∑ i ∈ s, w i • μ i) (∑ i ∈ s, w i • ν i) ≤ ∑ i ∈ s, w i * fDiv f (μ i) (ν i)`. -/
theorem fDiv_finset_sum_le {α ι : Type*} [MeasurableSpace α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {s : Finset ι} {w : ι → ℝ≥0} (hw : ∑ i ∈ s, w i = 1)
    {μ ν : ι → Measure α} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    fDiv f (∑ i ∈ s, w i • μ i) (∑ i ∈ s, w i • ν i) ≤ ∑ i ∈ s, w i * fDiv f (μ i) (ν i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hw
  | insert i₀ J hi₀ ih =>
    rw [Finset.sum_insert hi₀] at hw ⊢
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀]
    set t : ℝ≥0 := ∑ j ∈ J, w j
    rcases eq_or_ne t 0 with ht0 | ht_ne
    · have hwJ : ∀ j ∈ J, w j = 0 := Finset.sum_eq_zero_iff.1 ht0
      rw [show w i₀ = 1 by simpa [t, ht0] using hw, one_smul, one_smul, ENNReal.coe_one, one_mul,
        Finset.sum_eq_zero fun j hj ↦ by simp [hwJ j hj],
        Finset.sum_eq_zero fun j hj ↦ by simp [hwJ j hj],
        Finset.sum_eq_zero fun j hj ↦ by simp [hwJ j hj], add_zero, add_zero, add_zero]
    · let w' : ι → ℝ≥0 := fun j ↦ w j / t
      have hw' : ∑ j ∈ J, w' j = 1 := by dsimp [w']; rw [← Finset.sum_div, div_self ht_ne]
      have hsmul_eq (g : ι → Measure α) :
          ∑ j ∈ J, w j • g j = t • ∑ j ∈ J, w' j • g j := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_cancel₀ _ ht_ne]
      have hprob : ∀ (g : ι → Measure α), [∀ i, IsProbabilityMeasure (g i)] →
          IsProbabilityMeasure (∑ j ∈ J, w' j • g j) := fun g _ ↦ by
        refine ⟨?_⟩
        rw [measure_finset_sum_apply]
        simp only [Measure.coe_nnreal_smul_apply, measure_univ, mul_one]
        exact_mod_cast hw'
      have _ := hprob μ
      have _ := hprob ν
      rw [hsmul_eq μ, hsmul_eq ν]
      refine (fDiv_smul_add_smul_le_add hf hf1 (μ i₀) (∑ j ∈ J, w' j • μ j)
        (ν i₀) (∑ j ∈ J, w' j • ν j) hw).trans
        ((add_le_add_right (mul_le_mul_right (ih hw') _) _).trans_eq ?_)
      congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ _ ht_ne]

end JointConvexity

/-! ### Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private lemma convexOn_sub_one_sq : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
  have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
    (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
  simp only [smul_eq_mul] at h ⊢
  rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h

/-- **Strict mixture witness on `Bool`**: for `μ₁ = Ber(1/4)`, `μ₂ = Ber(3/4)`, and
`ν = Ber(1/2)` with `f(t) = (t - 1) ^ 2`, their equal-weight mixture satisfies
`fDiv f ((1/2 : ℝ≥0) • μ₁ + (1/2 : ℝ≥0) • μ₂) ν = 0 < 1/4 = 1/2 * fDiv f μ₁ ν + 1/2 * fDiv f μ₂ ν`.
-/
theorem exists_bool_fDiv_mix_strict_lt :
    ∃ (μ₁ μ₂ ν : Measure Bool), IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      IsProbabilityMeasure ν ∧
      fDiv (fun t : ℝ ↦ (t - 1) ^ 2) ((1 / 2 : ℝ≥0) • μ₁ + (1 / 2 : ℝ≥0) • μ₂) ν <
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) * fDiv (fun t : ℝ ↦ (t - 1) ^ 2) μ₁ ν +
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) * fDiv (fun t : ℝ ↦ (t - 1) ^ 2) μ₂ ν := by
  let p₁ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let p₂ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ₁ : Measure Bool := bernoulliMeasure true false p₁
  let μ₂ : Measure Bool := bernoulliMeasure true false p₂
  let ν : Measure Bool := bernoulliMeasure true false q
  have hmix : (1 / 2 : ℝ≥0) • μ₁ + (1 / 2 : ℝ≥0) • μ₂ = ν := by
    refine Measure.ext_iff_singleton.2 fun b ↦ ?_
    rw [add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
      ← ofReal_measureReal, ← ofReal_measureReal, ← ofReal_measureReal,
      bernoulliMeasure_real_apply p₁ (measurableSet_singleton b),
      bernoulliMeasure_real_apply p₂ (measurableSet_singleton b),
      bernoulliMeasure_real_apply q (measurableSet_singleton b)]
    have h12 : (((1 / 2 : ℝ≥0) : ℝ≥0∞)) = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_coe_nnreal]; norm_num
    rw [h12, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    cases b <;> norm_num [p₁, p₂, q]
  have hdiv1_pos : 0 < fDiv (fun t : ℝ ↦ (t - 1) ^ 2) μ₁ ν := by
    by_contra hle
    have h0 : fDiv (fun t : ℝ ↦ (t - 1) ^ 2) μ₁ ν = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hle)
    have hstr : HasStrictSupportingLineAtOne (fun t : ℝ ↦ (t - 1) ^ 2) :=
      ⟨0, fun t _ ht1 ↦ by simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr ht1)⟩
    have heq := (fDiv_eq_zero_iff convexOn_sub_one_sq (by simp) hstr μ₁ ν).1 h0
    have htrue := congrArg (fun m : Measure Bool ↦ m.real {true}) heq
    simp [μ₁, ν, p₁, q] at htrue
  refine ⟨μ₁, μ₂, ν, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [hmix, fDiv_self (by simp)]
  exact lt_of_lt_of_le (ENNReal.mul_pos (by simp) hdiv1_pos.ne') le_self_add

/-- **Sharpness of `HasStrictSupportingLineAtOne` on `Bool`**: for the convex generator
`f(t) = max 0 (|t - 1| - 1 / 2)` (with `f 1 = 0`, lacking a strict supporting line at `1`),
`μ = Ber(3/8)` and `ν = Ber(1/2)` satisfy `μ ≠ ν` yet `fDiv f μ ν = 0`. -/
theorem exists_bool_fDiv_flat_zero_of_ne :
    let f : ℝ → ℝ := fun t ↦ max 0 (|t - 1| - 1 / 2)
    ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ ¬ HasStrictSupportingLineAtOne f ∧
      ∃ (μ ν : Measure Bool), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        μ ≠ ν ∧ fDiv f μ ν = 0 := by
  let f : ℝ → ℝ := fun t ↦ max 0 (|t - 1| - 1 / 2)
  have hcvx_abs : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ |t - 1| - 1 / 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : |u * x + v * y - 1| ≤ u * |x - 1| + v * |y - 1| := by
      rw [show u * x + v * y - 1 = u * (x - 1) + v * (y - 1) by linarith]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
    linarith
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f := (convexOn_const 0 (convex_Ioi 0)).sup hcvx_abs
  have hf1 : f 1 = 0 := by simp [f]
  have hno_strict : ¬ HasStrictSupportingLineAtOne f := by
    rintro ⟨a, ha⟩
    have h1 := ha (3 / 4) (by norm_num) (by norm_num)
    have h2 := ha (5 / 4) (by norm_num) (by norm_num)
    have hval1 : f (3 / 4) = 0 := by simp [f]; norm_num
    have hval2 : f (5 / 4) = 0 := by simp [f]; norm_num
    linarith
  let p : unitInterval := ⟨3 / 8, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false p
  let ν : Measure Bool := bernoulliMeasure true false q
  have hν_pos : ∀ b : Bool, 0 < ν {b} := fun b ↦ by
    rw [← ofReal_measureReal, bernoulliMeasure_real_apply q (measurableSet_singleton b),
      ENNReal.ofReal_pos]
    cases b <;> norm_num [q]
  have hμν : μ ≪ ν := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦
    (hν_pos b).ne'
  have hcont : Continuous f := by fun_prop
  have hrn_real (b : Bool) : (μ.rnDeriv ν b).toReal = μ.real {b} / ν.real {b} := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hν_pos b).ne' (measure_ne_top ν {b}),
      ENNReal.toReal_div]; rfl
  have hfdiv0 : fDiv f μ ν = 0 := by
    rw [fDiv_eq_lintegral_of_nonneg hcvx hf1 (fun _ _ ↦ le_max_left 0 _)
      ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hμν,
      lintegral_fintype, Fintype.sum_bool]
    have hf_false : f (μ.rnDeriv ν false).toReal = 0 := by
      rw [hrn_real false]; simp [μ, ν, p, q, f]; norm_num
    have hf_true : f (μ.rnDeriv ν true).toReal = 0 := by
      rw [hrn_real true]; simp [μ, ν, p, q, f]; norm_num
    simp [hf_false, hf_true]
  have hne : μ ≠ ν := fun h ↦ by
    have ht := congrArg (fun m : Measure Bool ↦ m.real {true}) h
    simp [μ, ν, p, q] at ht
    norm_num at ht
  exact ⟨hcvx, hf1, hno_strict, μ, ν, inferInstance, inferInstance, hne, hfdiv0⟩

end Witnesses

end InformationTheory
