module

public import PaperLib.Analysis.VariableLebesgue.DomainVarLp
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.VariableLebesgue.DomainClarkson
import TauCeti.Analysis.Convex.Uniform.Basic

/-!
# Hölder's Inequality, Uniform Convexity, and Reflexivity of `VarLp`

Hölder's inequality, modular–norm comparison estimates, conjugate power bounds for
$|f|^{p(\cdot)-1}$ in $L^{p'(\cdot)}(E)$, dominated convergence, Clarkson uniform convexity,
reflexivity, and continuous dual pairings for variable exponent Lebesgue spaces $L^{p(\cdot)}(E)$
on subsets $E \subseteq \mathbb{R}^n$.

## Main declarations

- `MeasureTheory.VariableLebesgue.lintegral_mul_le_domLpNorm`,
  `MeasureTheory.VariableLebesgue.integrable_mul_of_memDomVarLp`,
  `MeasureTheory.VariableLebesgue.abs_integral_mul_le_domLpNorm`: variable exponent Hölder
  inequality on $E$.
- `MeasureTheory.VariableLebesgue.domModular_div_norm_eq_one`,
  `MeasureTheory.VariableLebesgue.domModular_le_domLpNorm_rpow_of_le_one`,
  `MeasureTheory.VariableLebesgue.domLpNorm_rpow_le_domModular_of_one_le`,
  `MeasureTheory.VariableLebesgue.domModular_le_domLpNorm_rpow_of_one_le`,
  `MeasureTheory.VariableLebesgue.domLpNorm_rpow_le_domModular_of_le_one`,
  `MeasureTheory.VariableLebesgue.domModular_rpow_sub_one_eq`,
  `MeasureTheory.VariableLebesgue.memDomVarLp_rpow_sub_one_iff`,
  `MeasureTheory.VariableLebesgue.domLpNorm_rpow_sub_one_le`,
  `MeasureTheory.VariableLebesgue.le_domLpNorm_rpow_sub_one`: normalized modular, modular–norm
  power comparison, and conjugate power equivalence.
- `MeasureTheory.VariableLebesgue.tendsto_domModular_of_dominated_convergence`,
  `MeasureTheory.VariableLebesgue.tendsto_domLpNorm_of_dominated_convergence`: Lebesgue dominated
  convergence in `VarLp p E`.
- `MeasureTheory.VariableLebesgue.uniformConvexSpace_varLp`,
  `MeasureTheory.VariableLebesgue.surjective_inclusionInDoubleDual_varLp`,
  `MeasureTheory.VariableLebesgue.varLpDualPairing`,
  `MeasureTheory.VariableLebesgue.norm_varLpDualPairing_le`: uniform convexity, reflexivity, and
  continuous dual pairing of `VarLp p E`.

## References

* David Cruz-Uribe, Michael Penrod, Scott Rodney, *Poincaré Inequalities and Neumann Problems
  for the Variable Exponent Setting*, arXiv:2108.09514 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory.VariableLebesgue

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section HolderAndPowerBounds

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {E : Set (EuclideanSpace ℝ (Fin n))}

private lemma restrict_inter_eq_mk {q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq : AEMeasurable q (volume.restrict E)) {S : Set ℝ≥0∞} (hS : MeasurableSet S) :
    volume.restrict (E ∩ q ⁻¹' S) = (volume.restrict E).restrict (hq.mk q ⁻¹' S) := by
  have hmk_meas : MeasurableSet (hq.mk q ⁻¹' S) := hS.preimage hq.measurable_mk
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hq.ae_eq_mk)
  rw [Measure.restrict_restrict hmk_meas]
  refine Measure.restrict_congr_set ?_
  change ∀ᵐ x ∂volume, x ∈ E ∩ q ⁻¹' S ↔ x ∈ hq.mk q ⁻¹' S ∩ E
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) ((Measure.restrict_apply hN_meas).symm.trans hN_zero)
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage] at hx ⊢
  by_contra hxN
  have h1 : q x = hq.mk q x := not_not.mp (fun h ↦ hxN ⟨hN_sub h, by tauto⟩)
  exact hx (by simp [h1, and_comm])

private lemma ae_domInfSet_eq_top {q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq : AEMeasurable q (volume.restrict E)) :
    ∀ᵐ x ∂(volume.restrict (domInfSet q E)), q x = ⊤ := by
  rw [show domInfSet q E = E ∩ q ⁻¹' {⊤} from rfl,
    restrict_inter_eq_mk hq (measurableSet_singleton ⊤)]
  have hmk_meas : MeasurableSet (hq.mk q ⁻¹' {⊤}) :=
    (measurableSet_singleton (⊤ : ℝ≥0∞)).preimage hq.measurable_mk
  have h1 : ∀ᵐ x ∂ ((volume.restrict E).restrict (hq.mk q ⁻¹' {⊤})), hq.mk q x = ⊤ :=
    ae_restrict_mem hmk_meas
  have h2 : q =ᵐ[(volume.restrict E).restrict (hq.mk q ⁻¹' {⊤})] hq.mk q :=
    hq.ae_eq_mk.filter_mono (ae_mono Measure.restrict_le_self)
  filter_upwards [h1, h2] with x hx1 hx2
  exact hx2.trans hx1

private lemma lintegral_mul_unit_le (hp : IsDomExponent E p)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict E))
    (hmodf : domModular p E f ≤ 1) (hmodg : domModular (ennConj ∘ p) E g ≤ 1) :
    (∫⁻ x in E, ENNReal.ofReal |f x * g x|) ≤ 4 := by
  have hp_meas : AEMeasurable p (volume.restrict E) := hp.1
  have hp'_meas : AEMeasurable (ennConj ∘ p) (volume.restrict E) := hp.ennConj.1
  have hsplit_E :
      (∫⁻ x in E, ENNReal.ofReal |f x * g x|) =
        (∫⁻ x in domFinSet p E, ENNReal.ofReal |f x * g x|) +
          ∫⁻ x in domInfSet p E, ENNReal.ofReal |f x * g x| := by
    conv_lhs => rw [← restrict_domFinSet_add_restrict_domInfSet hp_meas]
    rw [lintegral_add_measure]
  rw [hsplit_E]
  have hf_essInf : ∀ᵐ x ∂(volume.restrict (domInfSet p E)), ENNReal.ofReal |f x| ≤ 1 :=
    (ENNReal.ae_le_essSup _).mono fun _ hx ↦ hx.trans (le_add_self.trans hmodf)
  have hg_essInf : ∀ᵐ x ∂(volume.restrict (domInfSet (ennConj ∘ p) E)),
      ENNReal.ofReal |g x| ≤ 1 :=
    (ENNReal.ae_le_essSup _).mono fun _ hx ↦ hx.trans (le_add_self.trans hmodg)
  have hI_le : (∫⁻ x in domInfSet p E, ENNReal.ofReal |f x * g x|) ≤ 1 := by
    have hae : (fun x ↦ ENNReal.ofReal |f x * g x|) ≤ᵐ[volume.restrict (domInfSet p E)]
        fun x ↦ ENNReal.ofReal |g x| ^ ((ennConj ∘ p) x).toReal := by
      filter_upwards [hf_essInf, ae_domInfSet_eq_top hp_meas] with x hfx htop
      rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      have hp'1 : ((ennConj ∘ p) x).toReal = 1 := by
        simp [Function.comp_apply, htop, ennConj_top]
      rw [hp'1, ENNReal.rpow_one]
      calc ENNReal.ofReal |f x| * ENNReal.ofReal |g x|
          ≤ 1 * ENNReal.ofReal |g x| := by gcongr
        _ = ENNReal.ofReal |g x| := one_mul _
    have hsub : domInfSet p E ⊆ domFinSet (ennConj ∘ p) E := fun x ⟨hxE, htop⟩ ↦
      ⟨hxE, by simp [Function.comp_apply, htop, ennConj_top]⟩
    calc (∫⁻ x in domInfSet p E, ENNReal.ofReal |f x * g x|)
        ≤ ∫⁻ x in domInfSet p E, ENNReal.ofReal |g x| ^ ((ennConj ∘ p) x).toReal :=
          lintegral_mono_ae hae
      _ ≤ ∫⁻ x in domFinSet (ennConj ∘ p) E,
            ENNReal.ofReal |g x| ^ ((ennConj ∘ p) x).toReal :=
          lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
      _ ≤ 1 := le_self_add.trans hmodg
  have hp'_fin : AEMeasurable (ennConj ∘ p) (volume.restrict (domFinSet p E)) :=
    hp'_meas.mono_measure (Measure.restrict_mono domFinSet_subset le_rfl)
  have hF_split : (∫⁻ x in domFinSet p E, ENNReal.ofReal |f x * g x|) =
      (∫⁻ x in domFinSet (ennConj ∘ p) (domFinSet p E), ENNReal.ofReal |f x * g x|) +
        (∫⁻ x in domInfSet (ennConj ∘ p) (domFinSet p E), ENNReal.ofReal |f x * g x|) := by
    conv_lhs => rw [← restrict_domFinSet_add_restrict_domInfSet hp'_fin]
    rw [lintegral_add_measure]
  have hFI_le :
      (∫⁻ x in domInfSet (ennConj ∘ p) (domFinSet p E), ENNReal.ofReal |f x * g x|) ≤ 1 := by
    have hsubI : domInfSet (ennConj ∘ p) (domFinSet p E) ⊆ domInfSet (ennConj ∘ p) E :=
      fun _ ⟨⟨hxE, _⟩, htop⟩ ↦ ⟨hxE, htop⟩
    have hg2 : ∀ᵐ x ∂(volume.restrict (domInfSet (ennConj ∘ p) (domFinSet p E))),
        ENNReal.ofReal |g x| ≤ 1 :=
      hg_essInf.filter_mono (ae_mono (Measure.restrict_mono hsubI le_rfl))
    have hae : (fun x ↦ ENNReal.ofReal |f x * g x|) ≤ᵐ[
        volume.restrict (domInfSet (ennConj ∘ p) (domFinSet p E))]
        fun x ↦ ENNReal.ofReal |f x| ^ (p x).toReal := by
      filter_upwards [hg2, ae_domInfSet_eq_top hp'_fin, hp.2.filter_mono
        (ae_mono (Measure.restrict_mono (domInfSet_subset.trans domFinSet_subset) le_rfl))]
        with x hgx htop hx1
      rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      have hp1 : p x = 1 := by
        have h' : ennConj (p x) = ⊤ := htop
        rw [← ennConj_ennConj hx1, h', ennConj_top]
      rw [hp1, ENNReal.toReal_one, ENNReal.rpow_one]
      calc ENNReal.ofReal |f x| * ENNReal.ofReal |g x|
          ≤ ENNReal.ofReal |f x| * 1 := by gcongr
        _ = ENNReal.ofReal |f x| := mul_one _
    calc (∫⁻ x in domInfSet (ennConj ∘ p) (domFinSet p E), ENNReal.ofReal |f x * g x|)
        ≤ ∫⁻ x in domInfSet (ennConj ∘ p) (domFinSet p E),
            ENNReal.ofReal |f x| ^ (p x).toReal := lintegral_mono_ae hae
      _ ≤ ∫⁻ x in domFinSet p E, ENNReal.ofReal |f x| ^ (p x).toReal :=
          lintegral_mono' (Measure.restrict_mono domInfSet_subset le_rfl) le_rfl
      _ ≤ 1 := le_self_add.trans hmodf
  have hFF_le :
      (∫⁻ x in domFinSet (ennConj ∘ p) (domFinSet p E), ENNReal.ofReal |f x * g x|) ≤ 2 := by
    have hsubF : domFinSet (ennConj ∘ p) (domFinSet p E) ⊆ domFinSet (ennConj ∘ p) E :=
      fun _ ⟨⟨hxE, _⟩, hntop⟩ ↦ ⟨hxE, hntop⟩
    have hae : (fun x ↦ ENNReal.ofReal |f x * g x|) ≤ᵐ[
        volume.restrict (domFinSet (ennConj ∘ p) (domFinSet p E))]
        fun x ↦ ENNReal.ofReal |f x| ^ (p x).toReal +
          ENNReal.ofReal |g x| ^ ((ennConj ∘ p) x).toReal := by
      filter_upwards [ae_lt_top_domFinSet hp'_fin,
        (ae_lt_top_domFinSet hp_meas).filter_mono
          (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl)),
        hp.2.filter_mono
          (ae_mono (Measure.restrict_mono (domFinSet_subset.trans domFinSet_subset) le_rfl))]
        with x hp'top hptop hx1
      have hp_gt1 : 1 < p x := ennConj_lt_top_iff.mp hp'top
      have hconj := holderConjugate_toReal_ennConj hp_gt1 hptop
      have hyoung := Real.young_inequality_of_nonneg (abs_nonneg (f x)) (abs_nonneg (g x)) hconj
      have h1 : |f x| ^ (p x).toReal / (p x).toReal ≤ |f x| ^ (p x).toReal :=
        div_le_self (Real.rpow_nonneg (abs_nonneg _) _) hconj.lt.le
      have h2 : |g x| ^ ((ennConj ∘ p) x).toReal / ((ennConj ∘ p) x).toReal ≤
          |g x| ^ ((ennConj ∘ p) x).toReal :=
        div_le_self (Real.rpow_nonneg (abs_nonneg _) _) hconj.symm.lt.le
      have hsum : |f x * g x| ≤
          |f x| ^ (p x).toReal + |g x| ^ ((ennConj ∘ p) x).toReal := by
        rw [abs_mul]
        exact hyoung.trans (add_le_add h1 h2)
      calc ENNReal.ofReal |f x * g x|
          ≤ ENNReal.ofReal (|f x| ^ (p x).toReal + |g x| ^ ((ennConj ∘ p) x).toReal) :=
            ENNReal.ofReal_le_ofReal hsum
        _ = ENNReal.ofReal |f x| ^ (p x).toReal +
              ENNReal.ofReal |g x| ^ ((ennConj ∘ p) x).toReal := by
            rw [ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
                (Real.rpow_nonneg (abs_nonneg _) _),
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
    have hF_meas : AEMeasurable (fun x ↦ ENNReal.ofReal |f x| ^ (p x).toReal)
        (volume.restrict (domFinSet (ennConj ∘ p) (domFinSet p E))) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (hf.mono_measure (Measure.restrict_mono (domFinSet_subset.trans domFinSet_subset)
          le_rfl)).norm.aemeasurable).pow
        (hp_meas.mono_measure (Measure.restrict_mono (domFinSet_subset.trans domFinSet_subset)
          le_rfl)).ennreal_toReal
    calc (∫⁻ x in domFinSet (ennConj ∘ p) (domFinSet p E), ENNReal.ofReal |f x * g x|)
        ≤ ∫⁻ x in domFinSet (ennConj ∘ p) (domFinSet p E),
            (ENNReal.ofReal |f x| ^ (p x).toReal +
              ENNReal.ofReal |g x| ^ ((ennConj ∘ p) x).toReal) :=
          lintegral_mono_ae hae
      _ = (∫⁻ x in domFinSet (ennConj ∘ p) (domFinSet p E),
              ENNReal.ofReal |f x| ^ (p x).toReal) +
            (∫⁻ x in domFinSet (ennConj ∘ p) (domFinSet p E),
              ENNReal.ofReal |g x| ^ ((ennConj ∘ p) x).toReal) :=
          lintegral_add_left' hF_meas _
      _ ≤ (∫⁻ x in domFinSet p E, ENNReal.ofReal |f x| ^ (p x).toReal) +
            (∫⁻ x in domFinSet (ennConj ∘ p) E,
              ENNReal.ofReal |g x| ^ ((ennConj ∘ p) x).toReal) :=
          add_le_add
            (lintegral_mono' (Measure.restrict_mono domFinSet_subset le_rfl) le_rfl)
            (lintegral_mono' (Measure.restrict_mono hsubF le_rfl) le_rfl)
      _ ≤ 1 + 1 := add_le_add (le_self_add.trans hmodf) (le_self_add.trans hmodg)
      _ = 2 := by norm_num
  calc (∫⁻ x in domFinSet p E, ENNReal.ofReal |f x * g x|) +
        (∫⁻ x in domInfSet p E, ENNReal.ofReal |f x * g x|)
      = ((∫⁻ x in domFinSet (ennConj ∘ p) (domFinSet p E), ENNReal.ofReal |f x * g x|) +
          (∫⁻ x in domInfSet (ennConj ∘ p) (domFinSet p E), ENNReal.ofReal |f x * g x|)) +
          (∫⁻ x in domInfSet p E, ENNReal.ofReal |f x * g x|) := by rw [hF_split]
    _ ≤ (2 + 1) + 1 := add_le_add (add_le_add hFF_le hFI_le) hI_le
    _ = 4 := by norm_num

/-- **Variable exponent Hölder's inequality** on `E`: for any `IsDomExponent E p` and
a.e. strongly measurable functions `f, g : ℝ^n → ℝ`,
`∫⁻ x in E, ENNReal.ofReal |f x * g x| ≤ 4 * domLpNorm p E f * domLpNorm (ennConj ∘ p) E g`. -/
theorem lintegral_mul_le_domLpNorm (hp : IsDomExponent E p)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict E))
    (hg : AEStronglyMeasurable g (volume.restrict E)) :
    (∫⁻ x in E, ENNReal.ofReal |f x * g x|) ≤
      4 * domLpNorm p E f * domLpNorm (ennConj ∘ p) E g := by
  set af := domLpNorm p E f
  set ag := domLpNorm (ennConj ∘ p) E g
  rcases eq_or_lt_of_le (bot_le : 0 ≤ af) with haf0 | haf_pos
  · have haef : f =ᵐ[volume.restrict E] 0 := (domLpNorm_eq_zero_iff hp hf).mp haf0.symm
    have hae_prod : (fun x ↦ ENNReal.ofReal |f x * g x|) =ᵐ[volume.restrict E] fun _ ↦ 0 :=
      haef.mono fun x hx ↦ by simp [hx]
    rw [lintegral_congr_ae hae_prod, lintegral_zero, ← haf0]
    simp
  rcases eq_or_lt_of_le (bot_le : 0 ≤ ag) with hag0 | hag_pos
  · have haeg : g =ᵐ[volume.restrict E] 0 :=
      (domLpNorm_eq_zero_iff hp.ennConj hg).mp hag0.symm
    have hae_prod : (fun x ↦ ENNReal.ofReal |f x * g x|) =ᵐ[volume.restrict E] fun _ ↦ 0 :=
      haeg.mono fun x hx ↦ by simp [hx]
    rw [lintegral_congr_ae hae_prod, lintegral_zero, ← hag0]
    simp
  rcases eq_or_lt_of_le (le_top : af ≤ ⊤) with haftop | haf_fin
  · rw [haftop, ENNReal.mul_top (by positivity), ENNReal.top_mul hag_pos.ne']
    exact le_top
  rcases eq_or_lt_of_le (le_top : ag ≤ ⊤) with hagtop | hag_fin
  · rw [hagtop, ENNReal.mul_top (ENNReal.mul_pos (by positivity) haf_pos.ne').ne']
    exact le_top
  set rf : ℝ := af.toReal
  set rg : ℝ := ag.toReal
  have hrf : 0 < rf := ENNReal.toReal_pos haf_pos.ne' haf_fin.ne
  have hrg : 0 < rg := ENNReal.toReal_pos hag_pos.ne' hag_fin.ne
  have hf_div : AEStronglyMeasurable (fun x ↦ f x / rf) (volume.restrict E) :=
    (hf.const_mul rf⁻¹).congr (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)
  have hg_div : AEStronglyMeasurable (fun x ↦ g x / rg) (volume.restrict E) :=
    (hg.const_mul rg⁻¹).congr (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)
  have hunit := lintegral_mul_unit_le hp hf_div
    (domModular_div_norm_le_one hp hf haf_pos haf_fin)
    (domModular_div_norm_le_one hp.ennConj hg hag_pos hag_fin)
  have hscale : (∫⁻ x in E, ENNReal.ofReal |f x * g x|) =
      ENNReal.ofReal (rf * rg) * ∫⁻ x in E, ENNReal.ofReal |(f x / rf) * (g x / rg)| := by
    have hpt : ∀ x, ENNReal.ofReal |f x * g x| =
        ENNReal.ofReal (rf * rg) * ENNReal.ofReal |(f x / rf) * (g x / rg)| := fun x ↦ by
      rw [← ENNReal.ofReal_mul (mul_nonneg hrf.le hrg.le)]
      congr 1
      calc |f x * g x|
          = (rf * rg) * (|f x * g x| / (rf * rg)) := by
              rw [mul_div_cancel₀ _ (mul_pos hrf hrg).ne']
        _ = (rf * rg) * |(f x * g x) / (rf * rg)| := by
              rw [abs_div, abs_of_pos (mul_pos hrf hrg)]
        _ = (rf * rg) * |(f x / rf) * (g x / rg)| := by
              congr 1; rw [div_mul_div_comm]
    simp_rw [hpt]
    exact lintegral_const_mul'' _ (ENNReal.measurable_ofReal.comp_aemeasurable
      (hf_div.mul hg_div).norm.aemeasurable)
  calc (∫⁻ x in E, ENNReal.ofReal |f x * g x|)
      = ENNReal.ofReal (rf * rg) * ∫⁻ x in E, ENNReal.ofReal |(f x / rf) * (g x / rg)| := hscale
    _ ≤ ENNReal.ofReal (rf * rg) * 4 := by gcongr
    _ = 4 * af * ag := by
        rw [ENNReal.ofReal_mul hrf.le, ENNReal.ofReal_toReal haf_fin.ne,
          ENNReal.ofReal_toReal hag_fin.ne]
        ring

/-- **Variable exponent Hölder integrability**: if `f ∈ L^{p(·)}(E)` and
`g ∈ L^{p'(·)}(E)`, then `x ↦ f x * g x` is Bochner integrable on `E`. -/
theorem integrable_mul_of_memDomVarLp (hp : IsDomExponent E p)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemDomVarLp p E f) (hg : MemDomVarLp (ennConj ∘ p) E g) :
    Integrable (fun x ↦ f x * g x) (volume.restrict E) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  change ∫⁻ x in E, ‖f x * g x‖ₑ < ⊤
  have hle := lintegral_mul_le_domLpNorm hp hf.1 hg.1
  have hpt : (fun x ↦ ‖f x * g x‖ₑ) = fun x ↦ ENNReal.ofReal |f x * g x| :=
    funext fun x ↦ Real.eNorm_eq_ofReal_abs _
  rw [hpt]
  exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hf.2) hg.2)

/-- **Variable exponent Hölder integral inequality** on `E`:
`|∫ x in E, f x * g x| ≤ 4 * (domLpNorm p E f).toReal * (domLpNorm (ennConj ∘ p) E g).toReal`. -/
theorem abs_integral_mul_le_domLpNorm (hp : IsDomExponent E p)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemDomVarLp p E f) (hg : MemDomVarLp (ennConj ∘ p) E g) :
    |∫ x in E, f x * g x| ≤
      4 * (domLpNorm p E f).toReal * (domLpNorm (ennConj ∘ p) E g).toReal := by
  have hle := lintegral_mul_le_domLpNorm hp hf.1 hg.1
  have h_enorm : (∫⁻ x in E, ‖f x * g x‖ₑ) ≤
      ENNReal.ofReal (4 * (domLpNorm p E f).toReal * (domLpNorm (ennConj ∘ p) E g).toReal) := by
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    have hpt' : (fun x ↦ ‖f x * g x‖ₑ) = fun x ↦ ENNReal.ofReal |f x * g x| :=
      funext fun x ↦ Real.eNorm_eq_ofReal_abs _
    rw [hpt', ENNReal.ofReal_mul (mul_nonneg zero_le_four ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul zero_le_four, ← h4,
      ENNReal.ofReal_toReal hf.2.ne, ENNReal.ofReal_toReal hg.2.ne]
    exact hle
  have h_norm : ‖∫ x in E, f x * g x‖ ≤
      4 * (domLpNorm p E f).toReal * (domLpNorm (ennConj ∘ p) E g).toReal := by
    have hint_eq : (∫ x in E, ‖f x * g x‖) = (∫⁻ x in E, ‖f x * g x‖ₑ).toReal := by
      simpa using integral_norm_eq_lintegral_eNorm (hf.1.mul hg.1)
    calc ‖∫ x in E, f x * g x‖
        ≤ ∫ x in E, ‖f x * g x‖ := norm_integral_le_integral_norm _
      _ = (∫⁻ x in E, ‖f x * g x‖ₑ).toReal := hint_eq
      _ ≤ (ENNReal.ofReal
            (4 * (domLpNorm p E f).toReal * (domLpNorm (ennConj ∘ p) E g).toReal)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enorm
      _ = 4 * (domLpNorm p E f).toReal * (domLpNorm (ennConj ∘ p) E g).toReal :=
          ENNReal.toReal_ofReal (by positivity)
  simpa [Real.norm_eq_abs] using h_norm

private lemma ae_restrict_eq_zero_of_measure_zero {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) {E : Set α} (hE : μ E = 0) (f : α → β) [Zero β] :
    f =ᵐ[μ.restrict E] 0 := by
  rw [Measure.restrict_eq_zero.mpr hE]
  simp [Filter.EventuallyEq]

private lemma domEssInf_le_domEssSup (hE : volume E ≠ 0) :
    domEssInf p E ≤ domEssSup p E := by
  have hμ : volume.restrict E ≠ 0 := mt Measure.restrict_eq_zero.mp hE
  have : NeZero (volume.restrict E) := ⟨hμ⟩
  have hae : ∀ᵐ x ∂(volume.restrict E), domEssInf p E ≤ domEssSup p E := by
    filter_upwards [ae_essInf_le (f := p), ENNReal.ae_le_essSup p] with x h1 h2
    exact h1.trans h2
  exact hae.exists.choose_spec

private lemma le_of_ennreal_le_ennreal {p_min p_max : ℝ} (hE : volume E ≠ 0)
    (hp_min1 : 1 ≤ p_min)
    (hinf_le : ENNReal.ofReal p_min ≤ domEssInf p E)
    (hsup_le : domEssSup p E ≤ ENNReal.ofReal p_max) :
    p_min ≤ p_max := by
  have hchain : ENNReal.ofReal p_min ≤ ENNReal.ofReal p_max :=
    hinf_le.trans ((domEssInf_le_domEssSup hE).trans hsup_le)
  have hp_max0 : 0 ≤ p_max := by
    by_contra! hneg
    have hsup0 : ENNReal.ofReal p_max = 0 := ENNReal.ofReal_eq_zero.mpr hneg.le
    rw [hsup0] at hchain
    have h10 : (1 : ℝ≥0∞) ≤ 0 :=
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp_min1).trans hchain
    exact not_lt_of_ge h10 zero_lt_one
  exact (ENNReal.ofReal_le_ofReal_iff hp_max0).mp hchain

/-- When `domEssSup p E < ⊤`, scaling `f` between `r₀` and `r` scales
`domModular p E` by at most `max ((r₀ / r) ^ p_min) ((r₀ / r) ^ p_max)`. -/
lemma domModular_div_le_mul_of_domEssSup_lt_top (hp : IsDomExponent E p)
    (hsup : domEssSup p E < ⊤) {p_min p_max : ℝ} (hp_min1 : 1 ≤ p_min)
    (hinf_le : ENNReal.ofReal p_min ≤ domEssInf p E)
    (hsup_le : domEssSup p E ≤ ENNReal.ofReal p_max)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    domModular p E (fun x ↦ f x / r) ≤
      ENNReal.ofReal (max ((r₀ / r) ^ p_min) ((r₀ / r) ^ p_max)) *
        domModular p E (fun x ↦ f x / r₀) := by
  by_cases hE : volume E = 0
  · have hμF : volume.restrict (domFinSet p E) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_mono_null domFinSet_subset hE)
    have hμI : volume.restrict (domInfSet p E) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_mono_null domInfSet_subset hE)
    simp [domModular_def, domModularENNReal_def, hμF, hμI]
  have hinf_fin : domEssInf p E < ⊤ := (domEssInf_le_domEssSup hE).trans_lt hsup
  have hp_min0 : 0 ≤ p_min := zero_le_one.trans hp_min1
  have hp_max0 : 0 ≤ p_max := hp_min0.trans (le_of_ennreal_le_ennreal hE hp_min1 hinf_le hsup_le)
  have hp_min_ae : ∀ᵐ x ∂(volume.restrict E), p_min ≤ (p x).toReal := by
    filter_upwards [ae_domEssInf_le_toReal hsup] with x hx
    exact (ENNReal.toReal_ofReal hp_min0).symm.trans_le
      ((ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hinf_fin.ne).mpr hinf_le |>.trans hx)
  have hp_max_ae : ∀ᵐ x ∂(volume.restrict E), (p x).toReal ≤ p_max := by
    filter_upwards [ae_toReal_le_domEssSup hsup] with x hx
    exact hx.trans
      ((ENNReal.toReal_le_toReal hsup.ne ENNReal.ofReal_ne_top).mpr hsup_le |>.trans_eq
        (ENNReal.toReal_ofReal hp_max0))
  rw [domModular_eq_lintegral_of_domEssSup_lt_top hp.1 hsup,
    domModular_eq_lintegral_of_domEssSup_lt_top hp.1 hsup,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hp_min_ae.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl)),
    hp_max_ae.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))]
    with x hx_min hx_max
  set c : ℝ := r₀ / r
  have hc : 0 < c := div_pos hr₀ hr
  have hq0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
  have hdiv : |f x / r| = c * |f x / r₀| := by
    rw [abs_div (f x) r, abs_of_pos hr, abs_div (f x) r₀, abs_of_pos hr₀]
    calc |f x| / r
        = (|f x| / r) * (r₀ / r₀) := by rw [div_self hr₀.ne', mul_one]
      _ = (r₀ / r) * (|f x| / r₀) := by ring
  have hpow : c ^ (p x).toReal ≤ max (c ^ p_min) (c ^ p_max) := by
    rcases le_or_gt c 1 with hc1 | hc1
    · exact (Real.rpow_le_rpow_of_exponent_ge hc hc1 hx_min).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hc1.le hx_max).trans (le_max_right _ _)
  rw [hdiv, ENNReal.ofReal_mul hc.le, ENNReal.mul_rpow_of_nonneg _ _ hq0,
    ENNReal.ofReal_rpow_of_nonneg hc.le hq0]
  gcongr

/-- **Normalized modular identity**: when `domEssSup p E < ⊤`, for every nontrivial
`f ∈ L^{p(·)}(E)` (`0 < domLpNorm p E f < ⊤`), `domModular p E (fun x ↦ f x / ‖f‖) = 1`. -/
theorem domModular_div_norm_eq_one (hp : IsDomExponent E p) (hsup : domEssSup p E < ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E))
    (hpos : 0 < domLpNorm p E f) (hfin : domLpNorm p E f < ⊤) :
    domModular p E (fun x ↦ f x / (domLpNorm p E f).toReal) = 1 := by
  set r₀ : ℝ := (domLpNorm p E f).toReal
  have hr₀ : 0 < r₀ := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hle1 : domModular p E (fun x ↦ f x / r₀) ≤ 1 :=
    domModular_div_norm_le_one hp hf hpos hfin
  refine le_antisymm hle1 ?_
  by_contra! hlt
  set M : ℝ := max 1 (domEssSup p E).toReal
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hinf_le : ENNReal.ofReal 1 ≤ domEssInf p E := by
    rw [ENNReal.ofReal_one, domEssInf_def]
    exact le_essInf_of_ae_le _ hp.2
  have hsup_le : domEssSup p E ≤ ENNReal.ofReal M := by
    calc domEssSup p E
        = ENNReal.ofReal (domEssSup p E).toReal := (ENNReal.ofReal_toReal hsup.ne).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (le_max_right 1 _)
  set m : ℝ≥0∞ := domModular p E (fun x ↦ f x / r₀)
  rcases eq_or_lt_of_le (bot_le : 0 ≤ m) with hm0 | hm_pos
  · have h_half := domModular_div_le_mul_of_domEssSup_lt_top hp hsup le_rfl hinf_le hsup_le
      f hr₀ (half_pos hr₀)
    have hm_zero : domModular p E (fun x ↦ f x / r₀) = 0 := hm0.symm
    rw [hm_zero, mul_zero] at h_half
    have hnorm_half : domLpNorm p E f ≤ ENNReal.ofReal (r₀ / 2) :=
      domLpNorm_le_of_domModular_le_one (half_pos hr₀) (h_half.trans zero_le_one)
    have hlt_norm : ENNReal.ofReal (r₀ / 2) < domLpNorm p E f := by
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (by linarith)
    exact not_lt_of_ge hnorm_half hlt_norm
  · have hm_lt_top : m < ⊤ := hlt.trans ENNReal.one_lt_top
    have hm_real_pos : 0 < m.toReal := ENNReal.toReal_pos hm_pos.ne' hm_lt_top.ne
    have hm_real_lt : m.toReal < 1 := by
      have h1_eq : ENNReal.ofReal m.toReal = m := ENNReal.ofReal_toReal hm_lt_top.ne
      rw [← h1_eq, ← ENNReal.ofReal_one] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hlt
    set gap : ℝ := (1 - m.toReal) / 2
    have hgap0 : 0 < gap := by dsimp only [gap]; linarith
    have htarget_lt : m.toReal + gap < 1 := by dsimp only [gap]; linarith
    set c_pow : ℝ := 1 + gap / m.toReal
    have hc_pow : 1 < c_pow := lt_add_of_pos_right 1 (div_pos hgap0 hm_real_pos)
    set t : ℝ := c_pow ^ (-M⁻¹)
    have ht0 : 0 < t := Real.rpow_pos_of_pos (zero_lt_one.trans hc_pow) _
    have ht1 : t < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hc_pow (neg_neg_iff_pos.mpr (inv_pos.mpr hM0))
    set r : ℝ := t * r₀
    have hr0 : 0 < r := mul_pos ht0 hr₀
    have h_scale := domModular_div_le_mul_of_domEssSup_lt_top hp hsup le_rfl hinf_le hsup_le
      f hr₀ hr0
    have h_ratio : r₀ / r = t⁻¹ := by
      dsimp only [r]
      field_simp [hr₀.ne', ht0.ne']
    have htinv1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht1.le
    have htinvM : (t⁻¹) ^ M = c_pow := by
      dsimp only [t]
      rw [← Real.rpow_neg (zero_lt_one.trans hc_pow).le, neg_neg,
        ← Real.rpow_mul (zero_lt_one.trans hc_pow).le, inv_mul_cancel₀ hM0.ne',
        Real.rpow_one]
    have hmax_eq : max ((r₀ / r) ^ (1 : ℝ)) ((r₀ / r) ^ M) = c_pow := by
      have h1le : (t⁻¹ : ℝ) ^ (1 : ℝ) ≤ (t⁻¹ : ℝ) ^ M :=
        Real.rpow_le_rpow_of_exponent_le htinv1 hM1
      rw [h_ratio, max_eq_right h1le, htinvM]
    rw [hmax_eq] at h_scale
    have h_le_one : domModular p E (fun x ↦ f x / r) ≤ 1 := by
      calc domModular p E (fun x ↦ f x / r)
          ≤ ENNReal.ofReal c_pow * m := h_scale
        _ = ENNReal.ofReal (c_pow * m.toReal) := by
            conv_lhs => rw [← ENNReal.ofReal_toReal hm_lt_top.ne]
            rw [← ENNReal.ofReal_mul (zero_lt_one.trans hc_pow).le]
        _ = ENNReal.ofReal (m.toReal + gap) := by
            congr 1; dsimp only [c_pow]; rw [add_mul, one_mul, div_mul_cancel₀ _ hm_real_pos.ne']
        _ ≤ 1 := ENNReal.ofReal_le_one.mpr htarget_lt.le
    have hnorm_le : domLpNorm p E f ≤ ENNReal.ofReal r :=
      domLpNorm_le_of_domModular_le_one hr0 h_le_one
    have hr_lt : ENNReal.ofReal r < domLpNorm p E f := by
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (mul_lt_of_lt_one_left hr₀ ht1)
    exact not_lt_of_ge hnorm_le hr_lt

private lemma domModular_le_rpow_of_le (hp : IsDomExponent E p) (hsup : domEssSup p E < ⊤)
    {p_min p_max : ℝ} (hp_min1 : 1 ≤ p_min) (hp_max_ge : p_min ≤ p_max)
    (hinf_le : ENNReal.ofReal p_min ≤ domEssInf p E)
    (hsup_le : domEssSup p E ≤ ENNReal.ofReal p_max)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E))
    (hfin : domLpNorm p E f < ⊤) :
    domModular p E f ≤
        ENNReal.ofReal ((domLpNorm p E f).toReal ^
          (if domLpNorm p E f ≤ 1 then p_min else p_max)) ∧
      ENNReal.ofReal ((domLpNorm p E f).toReal ^
          (if domLpNorm p E f ≤ 1 then p_max else p_min)) ≤
        domModular p E f := by
  have hp_min0 : 0 < p_min := zero_lt_one.trans_le hp_min1
  have hp_max0 : 0 < p_max := hp_min0.trans_le hp_max_ge
  rcases eq_or_lt_of_le (bot_le : 0 ≤ domLpNorm p E f) with h0 | hpos
  · have hae : f =ᵐ[volume.restrict E] 0 := (domLpNorm_eq_zero_iff hp hf).mp h0.symm
    rw [domModular_congr_ae hae, domModular_zero hp, ← h0]
    simp [hp_max0.ne']
  · set r₀ : ℝ := (domLpNorm p E f).toReal
    have hr₀ : 0 < r₀ := ENNReal.toReal_pos hpos.ne' hfin.ne
    have hf1 : (fun x ↦ f x / (1 : ℝ)) = f := by ext x; simp
    have hnorm1 : domModular p E (fun x ↦ f x / r₀) = 1 :=
      domModular_div_norm_eq_one hp hsup hf hpos hfin
    split_ifs with hle1
    · have hr₀1 : r₀ ≤ 1 :=
        (ENNReal.toReal_le_toReal hfin.ne ENNReal.one_ne_top).mpr hle1 |>.trans_eq
          ENNReal.toReal_one
      have hs_up := domModular_div_le_mul_of_domEssSup_lt_top hp hsup hp_min1 hinf_le hsup_le
        f hr₀ one_pos
      have hmax_up : max ((r₀ / 1) ^ p_min) ((r₀ / 1) ^ p_max) = r₀ ^ p_min := by
        rw [div_one, max_eq_left (Real.rpow_le_rpow_of_exponent_ge hr₀ hr₀1 hp_max_ge)]
      rw [hf1, hmax_up, hnorm1, mul_one] at hs_up
      have hs_lo := domModular_div_le_mul_of_domEssSup_lt_top hp hsup hp_min1 hinf_le hsup_le
        f one_pos hr₀
      have h1inv : 1 ≤ r₀⁻¹ := (one_le_inv₀ hr₀).mpr hr₀1
      have hmax_lo : max ((1 / r₀) ^ p_min) ((1 / r₀) ^ p_max) = (r₀⁻¹) ^ p_max := by
        simp only [one_div]
        exact max_eq_right (Real.rpow_le_rpow_of_exponent_le h1inv hp_max_ge)
      rw [hf1, hmax_lo, hnorm1] at hs_lo
      have h_mul : 1 * ENNReal.ofReal (r₀ ^ p_max) ≤
          ENNReal.ofReal ((r₀⁻¹) ^ p_max) * domModular p E f * ENNReal.ofReal (r₀ ^ p_max) := by
        gcongr
      rw [one_mul, mul_right_comm,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hr₀.le) _),
        ← Real.mul_rpow (inv_nonneg.mpr hr₀.le) hr₀.le, inv_mul_cancel₀ hr₀.ne',
        Real.one_rpow, ENNReal.ofReal_one, one_mul] at h_mul
      exact ⟨hs_up, h_mul⟩
    · have hone_le : 1 ≤ domLpNorm p E f := not_le.mp hle1 |>.le
      have h1r₀ : 1 ≤ r₀ :=
        (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin.ne).mpr hone_le |>.trans_eq'
          ENNReal.toReal_one.symm
      have hs_up := domModular_div_le_mul_of_domEssSup_lt_top hp hsup hp_min1 hinf_le hsup_le
        f hr₀ one_pos
      have hmax_up : max ((r₀ / 1) ^ p_min) ((r₀ / 1) ^ p_max) = r₀ ^ p_max := by
        rw [div_one, max_eq_right (Real.rpow_le_rpow_of_exponent_le h1r₀ hp_max_ge)]
      rw [hf1, hmax_up, hnorm1, mul_one] at hs_up
      have hs_lo := domModular_div_le_mul_of_domEssSup_lt_top hp hsup hp_min1 hinf_le hsup_le
        f one_pos hr₀
      have hinv1 : r₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1r₀
      have hmax_lo : max ((1 / r₀) ^ p_min) ((1 / r₀) ^ p_max) = (r₀⁻¹) ^ p_min := by
        simp only [one_div]
        exact max_eq_left (Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hr₀) hinv1 hp_max_ge)
      rw [hf1, hmax_lo, hnorm1] at hs_lo
      have h_mul : 1 * ENNReal.ofReal (r₀ ^ p_min) ≤
          ENNReal.ofReal ((r₀⁻¹) ^ p_min) * domModular p E f * ENNReal.ofReal (r₀ ^ p_min) := by
        gcongr
      rw [one_mul, mul_right_comm,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hr₀.le) _),
        ← Real.mul_rpow (inv_nonneg.mpr hr₀.le) hr₀.le, inv_mul_cancel₀ hr₀.ne',
        Real.one_rpow, ENNReal.ofReal_one, one_mul] at h_mul
      exact ⟨hs_up, h_mul⟩

/-- **Modular–norm power upper bound when `‖f‖ ≤ 1`**:
`domModular p E f ≤ ENNReal.ofReal ((domLpNorm p E f).toReal ^ p_min)`. -/
theorem domModular_le_domLpNorm_rpow_of_le_one (hp : IsDomExponent E p)
    (hsup : domEssSup p E < ⊤) {p_min p_max : ℝ} (hp_min1 : 1 ≤ p_min)
    (hinf_le : ENNReal.ofReal p_min ≤ domEssInf p E)
    (hsup_le : domEssSup p E ≤ ENNReal.ofReal p_max)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E))
    (hnorm_le : domLpNorm p E f ≤ 1) :
    domModular p E f ≤ ENNReal.ofReal ((domLpNorm p E f).toReal ^ p_min) := by
  by_cases hE : volume E = 0
  · have hae : f =ᵐ[volume.restrict E] 0 := ae_restrict_eq_zero_of_measure_zero volume hE f
    have h0 : domLpNorm p E f = 0 := (domLpNorm_eq_zero_iff hp hf).mpr hae
    rw [domModular_congr_ae hae, domModular_zero hp, h0, ENNReal.toReal_zero,
      Real.zero_rpow (zero_lt_one.trans_le hp_min1).ne', ENNReal.ofReal_zero]
  have hp_max_ge := le_of_ennreal_le_ennreal hE hp_min1 hinf_le hsup_le
  have h_pair := (domModular_le_rpow_of_le hp hsup hp_min1 hp_max_ge hinf_le hsup_le hf
    (hnorm_le.trans_lt ENNReal.one_lt_top)).1
  rwa [ite_eq_left hnorm_le] at h_pair

/-- **Modular–norm power lower bound when `1 ≤ ‖f‖`**:
`ENNReal.ofReal ((domLpNorm p E f).toReal ^ p_min) ≤ domModular p E f`. -/
theorem domLpNorm_rpow_le_domModular_of_one_le (hp : IsDomExponent E p)
    (hsup : domEssSup p E < ⊤) {p_min p_max : ℝ} (hp_min1 : 1 ≤ p_min)
    (hinf_le : ENNReal.ofReal p_min ≤ domEssInf p E)
    (hsup_le : domEssSup p E ≤ ENNReal.ofReal p_max)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E))
    (hone_le : 1 ≤ domLpNorm p E f) (hfin : domLpNorm p E f < ⊤) :
    ENNReal.ofReal ((domLpNorm p E f).toReal ^ p_min) ≤ domModular p E f := by
  by_cases hE : volume E = 0
  · have h0 : domLpNorm p E f = 0 :=
      (domLpNorm_eq_zero_iff hp hf).mpr (ae_restrict_eq_zero_of_measure_zero volume hE f)
    rw [h0] at hone_le
    exact absurd hone_le (by norm_num)
  have hp_max_ge := le_of_ennreal_le_ennreal hE hp_min1 hinf_le hsup_le
  rcases eq_or_lt_of_le hone_le with heq1 | hgt1
  · have h_pair := (domModular_le_rpow_of_le hp hsup hp_min1 hp_max_ge hinf_le hsup_le hf hfin).2
    rw [← heq1] at h_pair ⊢
    simpa using h_pair
  · have h_pair := (domModular_le_rpow_of_le hp hsup hp_min1 hp_max_ge hinf_le hsup_le hf hfin).2
    rwa [ite_eq_right (not_le.mpr hgt1)] at h_pair

/-- **Modular–norm power upper bound when `1 ≤ ‖f‖`**:
`domModular p E f ≤ ENNReal.ofReal ((domLpNorm p E f).toReal ^ p_max)`. -/
theorem domModular_le_domLpNorm_rpow_of_one_le (hp : IsDomExponent E p)
    (hsup : domEssSup p E < ⊤) {p_min p_max : ℝ} (hp_min1 : 1 ≤ p_min)
    (hinf_le : ENNReal.ofReal p_min ≤ domEssInf p E)
    (hsup_le : domEssSup p E ≤ ENNReal.ofReal p_max)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E))
    (hone_le : 1 ≤ domLpNorm p E f) (hfin : domLpNorm p E f < ⊤) :
    domModular p E f ≤ ENNReal.ofReal ((domLpNorm p E f).toReal ^ p_max) := by
  by_cases hE : volume E = 0
  · have h0 : domLpNorm p E f = 0 :=
      (domLpNorm_eq_zero_iff hp hf).mpr (ae_restrict_eq_zero_of_measure_zero volume hE f)
    rw [h0] at hone_le
    exact absurd hone_le (by norm_num)
  have hp_max_ge := le_of_ennreal_le_ennreal hE hp_min1 hinf_le hsup_le
  rcases eq_or_lt_of_le hone_le with heq1 | hgt1
  · have h_pair := (domModular_le_rpow_of_le hp hsup hp_min1 hp_max_ge hinf_le hsup_le hf hfin).1
    rw [← heq1] at h_pair ⊢
    simpa using h_pair
  · have h_pair := (domModular_le_rpow_of_le hp hsup hp_min1 hp_max_ge hinf_le hsup_le hf hfin).1
    rwa [ite_eq_right (not_le.mpr hgt1)] at h_pair

/-- **Modular–norm power lower bound when `‖f‖ ≤ 1`**:
`ENNReal.ofReal ((domLpNorm p E f).toReal ^ p_max) ≤ domModular p E f`. -/
theorem domLpNorm_rpow_le_domModular_of_le_one (hp : IsDomExponent E p)
    (hsup : domEssSup p E < ⊤) {p_min p_max : ℝ} (hp_min1 : 1 ≤ p_min)
    (hp_max_ge : p_min ≤ p_max)
    (hinf_le : ENNReal.ofReal p_min ≤ domEssInf p E)
    (hsup_le : domEssSup p E ≤ ENNReal.ofReal p_max)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E))
    (hnorm_le : domLpNorm p E f ≤ 1) :
    ENNReal.ofReal ((domLpNorm p E f).toReal ^ p_max) ≤ domModular p E f := by
  have h_pair := (domModular_le_rpow_of_le hp hsup hp_min1 hp_max_ge hinf_le hsup_le hf
    (hnorm_le.trans_lt ENNReal.one_lt_top)).2
  rwa [ite_eq_left hnorm_le] at h_pair

/-- **Exact modular identity for `|f| ^ (p - 1)`**: when `1 < domEssInf p E` and
`domEssSup p E < ⊤`,
`domModular (ennConj ∘ p) E (fun x ↦ |f x| ^ ((p x).toReal - 1)) = domModular p E f`. -/
theorem domModular_rpow_sub_one_eq (hp : IsDomExponent E p)
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    domModular (ennConj ∘ p) E (fun x ↦ |f x| ^ ((p x).toReal - 1)) = domModular p E f := by
  have hsup' : domEssSup (ennConj ∘ p) E < ⊤ := domEssSup_ennConj_lt_top hinf
  rw [domModular_eq_lintegral_of_domEssSup_lt_top hp.1 hsup,
    domModular_eq_lintegral_of_domEssSup_lt_top hp.ennConj.1 hsup']
  have hsplit1 := restrict_domFinSet_add_restrict_domInfSet hp.ennConj.1
  rw [restrict_domInfSet_eq_zero_of_domEssSup_lt_top hp.ennConj.1 hsup', add_zero] at hsplit1
  have hsplit2 := restrict_domFinSet_add_restrict_domInfSet hp.1
  rw [restrict_domInfSet_eq_zero_of_domEssSup_lt_top hp.1 hsup, add_zero] at hsplit2
  rw [hsplit1, hsplit2]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_essInf_le (f := p), ENNReal.ae_le_essSup p] with x hx_inf hx_sup
  have hp_gt1 : 1 < p x := hinf.trans_le hx_inf
  have hp_lt_top : p x < ⊤ := hx_sup.trans_lt hsup
  have hpow_mul : ((p x).toReal - 1) * ((ennConj ∘ p) x).toReal = (p x).toReal := by
    have h1 := mul_sub_one_toReal_ennConj hp_gt1 hp_lt_top
    rw [Function.comp_apply]
    linarith
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f x)) _),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg (f x)) _)
      ENNReal.toReal_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) ENNReal.toReal_nonneg,
    ← Real.rpow_mul (abs_nonneg (f x)), hpow_mul]

/-- **Conjugate power membership equivalence**: for `1 < domEssInf p E ≤ domEssSup p E < ⊤`
and a.e. strongly measurable `f`, `|f| ^ (p - 1) ∈ L^{p'(·)}(E) ↔ f ∈ L^{p(·)}(E)`. -/
theorem memDomVarLp_rpow_sub_one_iff (hp : IsDomExponent E p)
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E)) :
    MemDomVarLp (ennConj ∘ p) E (fun x ↦ |f x| ^ ((p x).toReal - 1)) ↔ MemDomVarLp p E f := by
  have hg_meas : AEStronglyMeasurable (fun x ↦ |f x| ^ ((p x).toReal - 1))
      (volume.restrict E) := by
    have hsub : AEMeasurable (fun x ↦ (p x).toReal - 1) (volume.restrict E) :=
      hp.1.ennreal_toReal.sub aemeasurable_const
    exact (hf.norm.aemeasurable.pow hsub).aestronglyMeasurable
  have hsup' : domEssSup (ennConj ∘ p) E < ⊤ := domEssSup_ennConj_lt_top hinf
  have heq : domModular (ennConj ∘ p) E (fun x ↦ |f x| ^ ((p x).toReal - 1)) = domModular p E f :=
    domModular_rpow_sub_one_eq hp hinf hsup f
  have h_mod_lt_top_iff : ∀ {q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞},
      IsDomExponent E q → domEssSup q E < ⊤ →
      ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ}, AEStronglyMeasurable h (volume.restrict E) →
      (domLpNorm q E h < ⊤ ↔ domModular q E h < ⊤) := by
    intro q hq hqsup h hh
    have hinfq : ENNReal.ofReal 1 ≤ domEssInf q E := by
      rw [ENNReal.ofReal_one, domEssInf_def]
      exact le_essInf_of_ae_le _ hq.2
    have hsupq : domEssSup q E ≤ ENNReal.ofReal (domEssSup q E).toReal :=
      (ENNReal.ofReal_toReal hqsup.ne).ge
    refine ⟨fun hnorm ↦ ?_, fun hmod ↦ ?_⟩
    · rcases le_or_gt (domLpNorm q E h) 1 with hle1 | hgt1
      · exact (domModular_le_domLpNorm_rpow_of_le_one hq hqsup le_rfl hinfq hsupq hh
          hle1).trans_lt ENNReal.ofReal_lt_top
      · exact (domModular_le_domLpNorm_rpow_of_one_le hq hqsup le_rfl hinfq hsupq hh hgt1.le
          hnorm).trans_lt ENNReal.ofReal_lt_top
    · rcases le_or_gt (domModular q E h) 1 with hle1 | hgt1
      · exact ((domLpNorm_le_one_iff_domModular_le_one hq hh).mpr hle1).trans_lt ENNReal.one_lt_top
      · set M : ℝ := max 1 (domEssSup q E).toReal
        have hM1 : 1 ≤ M := le_max_left 1 _
        have hsupM : domEssSup q E ≤ ENNReal.ofReal M :=
          (ENNReal.ofReal_toReal hqsup.ne).symm.trans_le
            (ENNReal.ofReal_le_ofReal (le_max_right 1 _))
        have hr_real : 1 ≤ (domModular q E h).toReal :=
          (ENNReal.toReal_le_toReal ENNReal.one_ne_top hmod.ne).mpr hgt1.le |>.trans_eq'
            ENNReal.toReal_one.symm
        set r : ℝ := (domModular q E h).toReal
        have hr_pos : 0 < r := zero_lt_one.trans_le hr_real
        have h_scale := domModular_div_le_mul_of_domEssSup_lt_top hq hqsup le_rfl hinfq hsupM
          h one_pos hr_pos
        have h1r : (1 : ℝ) / r ≤ 1 := div_le_one_of_le₀ hr_real hr_pos.le
        have hmax_eq :
            max (((1 : ℝ) / r) ^ (1 : ℝ)) (((1 : ℝ) / r) ^ M) = ((1 : ℝ) / r) ^ (1 : ℝ) :=
          max_eq_left (Real.rpow_le_rpow_of_exponent_ge (one_div_pos.mpr hr_pos) h1r hM1)
        have hh1 : (fun x ↦ h x / (1 : ℝ)) = h := by ext x; simp
        rw [hh1, hmax_eq, Real.rpow_one, one_div, ← ENNReal.ofReal_toReal hmod.ne,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne', ENNReal.ofReal_one] at h_scale
        exact (domLpNorm_le_of_domModular_le_one hr_pos h_scale).trans_lt ENNReal.ofReal_lt_top
  have hfin_iff : domLpNorm (ennConj ∘ p) E (fun x ↦ |f x| ^ ((p x).toReal - 1)) < ⊤ ↔
      domLpNorm p E f < ⊤ := by
    rw [h_mod_lt_top_iff hp.ennConj hsup' hg_meas, heq, h_mod_lt_top_iff hp hsup hf]
  exact ⟨fun hg_mem ↦ ⟨hf, hfin_iff.mp hg_mem.2⟩, fun hf_mem ↦ ⟨hg_meas, hfin_iff.mpr hf_mem.2⟩⟩

private lemma essInf_ennConj_ge_of_essSup_le {p_max : ℝ} (hp_max1 : 1 < p_max)
    (hsup_le : domEssSup p E ≤ ENNReal.ofReal p_max) :
    ENNReal.ofReal (p_max / (p_max - 1)) ≤ domEssInf (ennConj ∘ p) E := by
  have hp'_pos : 0 ≤ p_max / (p_max - 1) :=
    div_nonneg (zero_le_one.trans hp_max1.le) (sub_nonneg.mpr hp_max1.le)
  have hp'_gt1 : 1 < ENNReal.ofReal (p_max / (p_max - 1)) := by
    rw [ENNReal.one_lt_ofReal, lt_div_iff₀ (sub_pos.mpr hp_max1), one_mul]
    linarith
  have h_eq : ennConj (ENNReal.ofReal (p_max / (p_max - 1))) = ENNReal.ofReal p_max := by
    rw [← ENNReal.ofReal_toReal (ennConj_lt_top_iff.mpr hp'_gt1).ne,
      toReal_ennConj hp'_gt1 ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal hp'_pos]
    congr 1
    field_simp [(sub_pos.mpr hp_max1).ne']
    ring
  rw [domEssInf_ennConj, le_ennConj_iff, h_eq]
  exact hsup_le

private lemma essSup_ennConj_le_of_essInf_ge
    (hE : volume E ≠ 0) {p_min : ℝ} (hp_min1 : 1 < p_min)
    (hinf_le : ENNReal.ofReal p_min ≤ domEssInf p E) :
    domEssSup (ennConj ∘ p) E ≤ ENNReal.ofReal (p_min / (p_min - 1)) := by
  have hp'_pos : 0 ≤ p_min / (p_min - 1) :=
    div_nonneg (zero_le_one.trans hp_min1.le) (sub_nonneg.mpr hp_min1.le)
  have hp'_gt1 : 1 < ENNReal.ofReal (p_min / (p_min - 1)) := by
    rw [ENNReal.one_lt_ofReal, lt_div_iff₀ (sub_pos.mpr hp_min1), one_mul]
    linarith
  have h_eq : ennConj (ENNReal.ofReal (p_min / (p_min - 1))) = ENNReal.ofReal p_min := by
    rw [← ENNReal.ofReal_toReal (ennConj_lt_top_iff.mpr hp'_gt1).ne,
      toReal_ennConj hp'_gt1 ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal hp'_pos]
    congr 1
    field_simp [(sub_pos.mpr hp_min1).ne']
    ring
  rw [domEssSup_ennConj p hE, ennConj_le_iff hp'_gt1.le ENNReal.ofReal_lt_top, h_eq]
  exact hinf_le

private lemma one_le_domLpNorm_conj_of_one_le (hp : IsDomExponent E p)
    {p_min p_max : ℝ} (hp_min1 : 1 < p_min) (hp_max1 : 1 < p_max)
    (hinf_le : ENNReal.ofReal p_min ≤ domEssInf p E)
    (hsup_le : domEssSup p E ≤ ENNReal.ofReal p_max)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E))
    (hone_le : 1 ≤ domLpNorm p E f) (hfin : domLpNorm p E f < ⊤) :
    1 ≤ domLpNorm (ennConj ∘ p) E (fun x ↦ |f x| ^ ((p x).toReal - 1)) := by
  have hsup : domEssSup p E < ⊤ := hsup_le.trans_lt ENNReal.ofReal_lt_top
  have hinf : 1 < domEssInf p E := (ENNReal.one_lt_ofReal.mpr hp_min1).trans_le hinf_le
  have hsup' : domEssSup (ennConj ∘ p) E < ⊤ := domEssSup_ennConj_lt_top hinf
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |f x| ^ ((p x).toReal - 1)
  have hg_mem : MemDomVarLp (ennConj ∘ p) E g :=
    (memDomVarLp_rpow_sub_one_iff hp hinf hsup hf).mpr ⟨hf, hfin⟩
  have h1_real : 1 ≤ (domLpNorm p E f).toReal :=
    (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin.ne).mpr hone_le |>.trans_eq'
      ENNReal.toReal_one.symm
  have hone_le_mod : 1 ≤ domModular (ennConj ∘ p) E g := by
    have h1 := domLpNorm_rpow_le_domModular_of_one_le hp hsup hp_min1.le hinf_le hsup_le
      hf hone_le hfin
    rw [domModular_rpow_sub_one_eq hp hinf hsup f]
    exact (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
      (Real.one_le_rpow h1_real (zero_le_one.trans hp_min1.le))).trans h1
  by_contra! hglt
  have hmod_g_lt : domModular (ennConj ∘ p) E g < 1 := by
    set p'_min : ℝ := p_max / (p_max - 1)
    have hp'_min1 : 1 ≤ p'_min := by rw [le_div_iff₀ (sub_pos.mpr hp_max1), one_mul]; linarith
    have hp'_min0 : 0 < p'_min := zero_lt_one.trans_le hp'_min1
    have hsup'_le : domEssSup (ennConj ∘ p) E ≤ ENNReal.ofReal (p_min / (p_min - 1)) := by
      by_cases hE0 : volume E = 0
      · rw [domEssSup_def, Measure.restrict_eq_zero.mpr hE0, essSup_measure_zero]
        exact bot_le
      · exact essSup_ennConj_le_of_essInf_ge hE0 hp_min1 hinf_le
    refine (domModular_le_domLpNorm_rpow_of_le_one hp.ennConj hsup' hp'_min1
      (essInf_ennConj_ge_of_essSup_le hp_max1 hsup_le) hsup'_le
      hg_mem.1 hglt.le).trans_lt ?_
    have hg_real_lt : (domLpNorm (ennConj ∘ p) E g).toReal < 1 := by
      have hg_eq : ENNReal.ofReal (domLpNorm (ennConj ∘ p) E g).toReal =
          domLpNorm (ennConj ∘ p) E g :=
        ENNReal.ofReal_toReal (hglt.trans ENNReal.one_lt_top).ne
      rw [← hg_eq, ← ENNReal.ofReal_one] at hglt
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hglt
    exact ENNReal.ofReal_lt_one.mpr
      (Real.rpow_lt_one ENNReal.toReal_nonneg hg_real_lt hp'_min0)
  exact not_lt_of_ge hone_le_mod hmod_g_lt

/-- **Conjugate power upper bound**:
when `1 < p_min ≤ domEssInf p E` and `domEssSup p E ≤ p_max < ∞`,
`‖|f| ^ (p - 1)‖_{L^{p'(·)}(E)} ≤ ‖f‖_{L^{p(·)}(E)} ^ (b_* - 1)` where
`b_* = if domLpNorm p E f < 1 then p_min else p_max`. -/
theorem domLpNorm_rpow_sub_one_le (hp : IsDomExponent E p)
    {p_min p_max : ℝ} (hp_min1 : 1 < p_min)
    (hinf_le : ENNReal.ofReal p_min ≤ domEssInf p E)
    (hsup_le : domEssSup p E ≤ ENNReal.ofReal p_max)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E))
    (hfin : domLpNorm p E f < ⊤) :
    (domLpNorm (ennConj ∘ p) E (fun x ↦ |f x| ^ ((p x).toReal - 1))).toReal ≤
      (domLpNorm p E f).toReal ^
        ((if domLpNorm p E f < 1 then p_min else p_max) - 1) := by
  by_cases hE : volume E = 0
  · have hinf' : 1 < domEssInf p E := (ENNReal.one_lt_ofReal.mpr hp_min1).trans_le hinf_le
    have hsup' : domEssSup p E < ⊤ := hsup_le.trans_lt ENNReal.ofReal_lt_top
    have hg_mem := (memDomVarLp_rpow_sub_one_iff hp hinf' hsup' hf).mpr ⟨hf, hfin⟩
    have h0g : domLpNorm (ennConj ∘ p) E (fun x ↦ |f x| ^ ((p x).toReal - 1)) = 0 :=
      (domLpNorm_eq_zero_iff hp.ennConj hg_mem.1).mpr
        (ae_restrict_eq_zero_of_measure_zero volume hE _)
    rw [h0g, ENNReal.toReal_zero]
    exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hp_max_ge : p_min ≤ p_max := le_of_ennreal_le_ennreal hE hp_min1.le hinf_le hsup_le
  have hp_max1 : 1 < p_max := hp_min1.trans_le hp_max_ge
  have hp_min0 : 0 < p_min := zero_lt_one.trans hp_min1
  have hp_max0 : 0 < p_max := zero_lt_one.trans hp_max1
  have hinf : 1 < domEssInf p E := (ENNReal.one_lt_ofReal.mpr hp_min1).trans_le hinf_le
  have hsup : domEssSup p E < ⊤ := hsup_le.trans_lt ENNReal.ofReal_lt_top
  have hsup' : domEssSup (ennConj ∘ p) E < ⊤ := domEssSup_ennConj_lt_top hinf
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |f x| ^ ((p x).toReal - 1)
  have hg_mem : MemDomVarLp (ennConj ∘ p) E g :=
    (memDomVarLp_rpow_sub_one_iff hp hinf hsup hf).mpr ⟨hf, hfin⟩
  set p'_min : ℝ := p_max / (p_max - 1)
  set p'_max : ℝ := p_min / (p_min - 1)
  have hp'_min1 : 1 ≤ p'_min := by rw [le_div_iff₀ (sub_pos.mpr hp_max1), one_mul]; linarith
  have hp'_min0 : 0 < p'_min := zero_lt_one.trans_le hp'_min1
  have hp'_max0 : 0 < p'_max := div_pos hp_min0 (sub_pos.mpr hp_min1)
  have hp'_max_ge : p'_min ≤ p'_max := by
    rw [div_le_div_iff₀ (sub_pos.mpr hp_max1) (sub_pos.mpr hp_min1)]
    nlinarith
  have hinf'_le : ENNReal.ofReal p'_min ≤ domEssInf (ennConj ∘ p) E :=
    essInf_ennConj_ge_of_essSup_le hp_max1 hsup_le
  have hsup'_le : domEssSup (ennConj ∘ p) E ≤ ENNReal.ofReal p'_max :=
    essSup_ennConj_le_of_essInf_ge hE hp_min1 hinf_le
  have heq_mod : domModular (ennConj ∘ p) E g = domModular p E f :=
    domModular_rpow_sub_one_eq hp hinf hsup f
  split_ifs with hlt1
  · have hle1 : domLpNorm p E f ≤ 1 := hlt1.le
    have hmod_le : domModular (ennConj ∘ p) E g ≤
        ENNReal.ofReal ((domLpNorm p E f).toReal ^ p_min) :=
      heq_mod ▸ domModular_le_domLpNorm_rpow_of_le_one hp hsup hp_min1.le hinf_le hsup_le hf hle1
    have hmod_le1 : domModular (ennConj ∘ p) E g ≤ 1 :=
      hmod_le.trans (ENNReal.ofReal_le_one.mpr
        (Real.rpow_le_one ENNReal.toReal_nonneg
          ((ENNReal.toReal_le_toReal hfin.ne ENNReal.one_ne_top).mpr hle1 |>.trans_eq
            ENNReal.toReal_one) hp_min0.le))
    have hg_le1 : domLpNorm (ennConj ∘ p) E g ≤ 1 :=
      (domLpNorm_le_one_iff_domModular_le_one hp.ennConj hg_mem.1).mpr hmod_le1
    have hg_pow_le := domLpNorm_rpow_le_domModular_of_le_one hp.ennConj hsup' hp'_min1 hp'_max_ge
      hinf'_le hsup'_le hg_mem.1 hg_le1 |>.trans hmod_le
    have h_real : (domLpNorm (ennConj ∘ p) E g).toReal ^ p'_max ≤
        (domLpNorm p E f).toReal ^ p_min := by
      have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_pow_le
      rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at h'
    calc (domLpNorm (ennConj ∘ p) E g).toReal
        = ((domLpNorm (ennConj ∘ p) E g).toReal ^ p'_max) ^ p'_max⁻¹ :=
            (Real.rpow_rpow_inv ENNReal.toReal_nonneg hp'_max0.ne').symm
      _ ≤ ((domLpNorm p E f).toReal ^ p_min) ^ p'_max⁻¹ :=
            Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) h_real
              (inv_nonneg.mpr hp'_max0.le)
      _ = (domLpNorm p E f).toReal ^ (p_min - 1) := by
            rw [← Real.rpow_mul ENNReal.toReal_nonneg]
            congr 1; dsimp only [p'_max]; rw [inv_div, mul_div_cancel₀ _ hp_min0.ne']
  · have hone_le : 1 ≤ domLpNorm p E f := not_lt.mp hlt1
    have hmod_le : domModular (ennConj ∘ p) E g ≤
        ENNReal.ofReal ((domLpNorm p E f).toReal ^ p_max) :=
      heq_mod ▸ domModular_le_domLpNorm_rpow_of_one_le hp hsup hp_min1.le hinf_le hsup_le
        hf hone_le hfin
    have hone_le_g := one_le_domLpNorm_conj_of_one_le hp hp_min1 hp_max1 hinf_le hsup_le hf
      hone_le hfin
    have hg_pow_le := domLpNorm_rpow_le_domModular_of_one_le hp.ennConj hsup' hp'_min1
      hinf'_le hsup'_le hg_mem.1 hone_le_g hg_mem.2 |>.trans hmod_le
    have h_real : (domLpNorm (ennConj ∘ p) E g).toReal ^ p'_min ≤
        (domLpNorm p E f).toReal ^ p_max := by
      have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_pow_le
      rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at h'
    calc (domLpNorm (ennConj ∘ p) E g).toReal
        = ((domLpNorm (ennConj ∘ p) E g).toReal ^ p'_min) ^ p'_min⁻¹ :=
            (Real.rpow_rpow_inv ENNReal.toReal_nonneg hp'_min0.ne').symm
      _ ≤ ((domLpNorm p E f).toReal ^ p_max) ^ p'_min⁻¹ :=
            Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) h_real
              (inv_nonneg.mpr hp'_min0.le)
      _ = (domLpNorm p E f).toReal ^ (p_max - 1) := by
            rw [← Real.rpow_mul ENNReal.toReal_nonneg]
            congr 1; dsimp only [p'_min]; rw [inv_div, mul_div_cancel₀ _ hp_max0.ne']

/-- **Conjugate power lower bound**:
when `1 < p_min ≤ domEssInf p E`, `domEssSup p E ≤ p_max < ∞`, and `p_min ≤ p_max`,
`‖f‖_{L^{p(·)}(E)} ^ (l_* - 1) ≤ ‖|f| ^ (p - 1)‖_{L^{p'(·)}(E)}` where
`l_* = if domLpNorm p E f < 1 then p_max else p_min`. -/
theorem le_domLpNorm_rpow_sub_one (hp : IsDomExponent E p)
    {p_min p_max : ℝ} (hp_min1 : 1 < p_min) (hp_max_ge : p_min ≤ p_max)
    (hinf_le : ENNReal.ofReal p_min ≤ domEssInf p E)
    (hsup_le : domEssSup p E ≤ ENNReal.ofReal p_max)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E))
    (hfin : domLpNorm p E f < ⊤) :
    (domLpNorm p E f).toReal ^
        ((if domLpNorm p E f < 1 then p_max else p_min) - 1) ≤
      (domLpNorm (ennConj ∘ p) E (fun x ↦ |f x| ^ ((p x).toReal - 1))).toReal := by
  have hp_max1 : 1 < p_max := hp_min1.trans_le hp_max_ge
  have hp_min0 : 0 < p_min := zero_lt_one.trans hp_min1
  have hp_max0 : 0 < p_max := zero_lt_one.trans hp_max1
  by_cases hE : volume E = 0
  · have h0f : domLpNorm p E f = 0 :=
      (domLpNorm_eq_zero_iff hp hf).mpr (ae_restrict_eq_zero_of_measure_zero volume hE f)
    rw [h0f]
    simp [sub_ne_zero.mpr hp_max1.ne', zero_lt_one]
  have hinf : 1 < domEssInf p E := (ENNReal.one_lt_ofReal.mpr hp_min1).trans_le hinf_le
  have hsup : domEssSup p E < ⊤ := hsup_le.trans_lt ENNReal.ofReal_lt_top
  have hsup' : domEssSup (ennConj ∘ p) E < ⊤ := domEssSup_ennConj_lt_top hinf
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |f x| ^ ((p x).toReal - 1)
  have hg_mem : MemDomVarLp (ennConj ∘ p) E g :=
    (memDomVarLp_rpow_sub_one_iff hp hinf hsup hf).mpr ⟨hf, hfin⟩
  set p'_min : ℝ := p_max / (p_max - 1)
  set p'_max : ℝ := p_min / (p_min - 1)
  have hp'_min1 : 1 ≤ p'_min := by rw [le_div_iff₀ (sub_pos.mpr hp_max1), one_mul]; linarith
  have hp'_min0 : 0 < p'_min := zero_lt_one.trans_le hp'_min1
  have hp'_max0 : 0 < p'_max := div_pos hp_min0 (sub_pos.mpr hp_min1)
  have hinf'_le : ENNReal.ofReal p'_min ≤ domEssInf (ennConj ∘ p) E :=
    essInf_ennConj_ge_of_essSup_le hp_max1 hsup_le
  have hsup'_le : domEssSup (ennConj ∘ p) E ≤ ENNReal.ofReal p'_max :=
    essSup_ennConj_le_of_essInf_ge hE hp_min1 hinf_le
  have heq_mod : domModular (ennConj ∘ p) E g = domModular p E f :=
    domModular_rpow_sub_one_eq hp hinf hsup f
  split_ifs with hlt1
  · have hle1 : domLpNorm p E f ≤ 1 := hlt1.le
    have hf_pow_le := domLpNorm_rpow_le_domModular_of_le_one hp hsup hp_min1.le hp_max_ge
      hinf_le hsup_le hf hle1
    have hmod_le1 : domModular (ennConj ∘ p) E g ≤ 1 := by
      have h1 := domModular_le_domLpNorm_rpow_of_le_one hp hsup hp_min1.le hinf_le hsup_le hf hle1
      exact heq_mod.symm ▸ h1.trans (ENNReal.ofReal_le_one.mpr
        (Real.rpow_le_one ENNReal.toReal_nonneg
          ((ENNReal.toReal_le_toReal hfin.ne ENNReal.one_ne_top).mpr hle1 |>.trans_eq
            ENNReal.toReal_one) hp_min0.le))
    have hg_le1 : domLpNorm (ennConj ∘ p) E g ≤ 1 :=
      (domLpNorm_le_one_iff_domModular_le_one hp.ennConj hg_mem.1).mpr hmod_le1
    have hg_mod_le := domModular_le_domLpNorm_rpow_of_le_one hp.ennConj hsup' hp'_min1
      hinf'_le hsup'_le hg_mem.1 hg_le1
    have h_real : (domLpNorm p E f).toReal ^ p_max ≤
        (domLpNorm (ennConj ∘ p) E g).toReal ^ p'_min := by
      have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hf_pow_le.trans (heq_mod.symm ▸ hg_mod_le))
      rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at h'
    calc (domLpNorm p E f).toReal ^ (p_max - 1)
        = ((domLpNorm p E f).toReal ^ p_max) ^ p'_min⁻¹ := by
            rw [← Real.rpow_mul ENNReal.toReal_nonneg]
            congr 1; dsimp only [p'_min]; rw [inv_div, mul_div_cancel₀ _ hp_max0.ne']
      _ ≤ ((domLpNorm (ennConj ∘ p) E g).toReal ^ p'_min) ^ p'_min⁻¹ :=
            Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) h_real
              (inv_nonneg.mpr hp'_min0.le)
      _ = (domLpNorm (ennConj ∘ p) E g).toReal :=
            Real.rpow_rpow_inv ENNReal.toReal_nonneg hp'_min0.ne'
  · have hone_le : 1 ≤ domLpNorm p E f := not_lt.mp hlt1
    have hf_pow_le := domLpNorm_rpow_le_domModular_of_one_le hp hsup hp_min1.le hinf_le hsup_le
      hf hone_le hfin
    have hone_le_g := one_le_domLpNorm_conj_of_one_le hp hp_min1 hp_max1 hinf_le hsup_le hf
      hone_le hfin
    have hg_mod_le := domModular_le_domLpNorm_rpow_of_one_le hp.ennConj hsup' hp'_min1
      hinf'_le hsup'_le hg_mem.1 hone_le_g hg_mem.2
    have h_real : (domLpNorm p E f).toReal ^ p_min ≤
        (domLpNorm (ennConj ∘ p) E g).toReal ^ p'_max := by
      have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hf_pow_le.trans (heq_mod.symm ▸ hg_mod_le))
      rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at h'
    calc (domLpNorm p E f).toReal ^ (p_min - 1)
        = ((domLpNorm p E f).toReal ^ p_min) ^ p'_max⁻¹ := by
            rw [← Real.rpow_mul ENNReal.toReal_nonneg]
            congr 1; dsimp only [p'_max]; rw [inv_div, mul_div_cancel₀ _ hp_min0.ne']
      _ ≤ ((domLpNorm (ennConj ∘ p) E g).toReal ^ p'_max) ^ p'_max⁻¹ :=
            Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) h_real
              (inv_nonneg.mpr hp'_max0.le)
      _ = (domLpNorm (ennConj ∘ p) E g).toReal :=
            Real.rpow_rpow_inv ENNReal.toReal_nonneg hp'_max0.ne'

end HolderAndPowerBounds

/-! ### Dominated convergence, uniform convexity, reflexivity, and duality -/

section UniformConvexityAndReflexivity

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {E : Set (EuclideanSpace ℝ (Fin n))}

/-- **Lebesgue dominated convergence for `domModular`**: if `domEssSup p E < ⊤`,
`f k → f` a.e. on `E`, and `|f k| ≤ g` a.e. on `E` with `domLpNorm p E g < ⊤`, then
`domModular p E (fun x ↦ f k x - f x) → 0`. -/
theorem tendsto_domModular_of_dominated_convergence (hp : IsDomExponent E p)
    (hsup : domEssSup p E < ⊤) {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {f_lim g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) (volume.restrict E))
    (hf_lim : AEStronglyMeasurable f_lim (volume.restrict E))
    (hg : AEStronglyMeasurable g (volume.restrict E)) (hg_fin : domLpNorm p E g < ⊤)
    (h_tendsto : ∀ᵐ x ∂(volume.restrict E), Tendsto (fun k ↦ f k x) atTop (𝓝 (f_lim x)))
    (h_bound : ∀ k, ∀ᵐ x ∂(volume.restrict E), |f k x| ≤ g x) :
    Tendsto (fun k ↦ domModular p E (fun x ↦ f k x - f_lim x)) atTop (𝓝 0) := by
  simp_rw [domModular_eq_lintegral_of_domEssSup_lt_top hp.1 hsup]
  have hpF : AEMeasurable p (volume.restrict (domFinSet p E)) :=
    hp.1.mono_measure (Measure.restrict_mono domFinSet_subset le_rfl)
  have hF_meas : ∀ k, AEMeasurable (fun x ↦ ENNReal.ofReal |f k x - f_lim x| ^ (p x).toReal)
      (volume.restrict (domFinSet p E)) := fun k ↦
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (((hf k).sub hf_lim).mono_measure
        (Measure.restrict_mono domFinSet_subset le_rfl)).norm.aemeasurable).pow hpF.ennreal_toReal
  have hg_pos_bound : ∀ k, (fun x ↦ ENNReal.ofReal |f k x - f_lim x| ^ (p x).toReal) ≤ᵐ[
      volume.restrict (domFinSet p E)]
      fun x ↦ ENNReal.ofReal (2 * |g x|) ^ (p x).toReal := by
    intro k
    have hae_lim_g : ∀ᵐ x ∂(volume.restrict E), |f_lim x| ≤ g x := by
      have hae_all : ∀ᵐ x ∂(volume.restrict E), ∀ m, |f m x| ≤ g x := ae_all_iff.mpr h_bound
      filter_upwards [h_tendsto, hae_all] with x hx hxm
      exact le_of_tendsto hx.abs (eventually_atTop.mpr ⟨0, fun m _ ↦ hxm m⟩)
    filter_upwards
      [(h_bound k).filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl)),
      hae_lim_g.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))]
      with x hxk hxlg
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) ENNReal.toReal_nonneg
    calc |f k x - f_lim x|
        ≤ |f k x| + |f_lim x| := abs_sub _ _
      _ ≤ g x + g x := add_le_add hxk hxlg
      _ ≤ |g x| + |g x| := add_le_add (le_abs_self _) (le_abs_self _)
      _ = 2 * |g x| := by ring
  have h_dom_fin :
      ∫⁻ x in domFinSet p E, ENNReal.ofReal (2 * |g x|) ^ (p x).toReal ≠ ⊤ := by
    have hlt := domModular_div_lt_top_of_domEssSup_lt_top hp hsup hg hg_fin
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [domModular_eq_lintegral_of_domEssSup_lt_top hp.1 hsup] at hlt
    have heq : (fun x ↦ ENNReal.ofReal (2 * |g x|) ^ (p x).toReal) =
        fun x ↦ ENNReal.ofReal |g x / (1 / 2 : ℝ)| ^ (p x).toReal := by
      ext x; congr 2; rw [div_eq_mul_inv, abs_mul]; norm_num; ring
    rw [heq]
    exact hlt.ne
  have h_ae_lim : ∀ᵐ x ∂(volume.restrict (domFinSet p E)),
      Tendsto (fun k ↦ ENNReal.ofReal |f k x - f_lim x| ^ (p x).toReal) atTop (𝓝 0) := by
    have hp1F : ∀ᵐ x ∂(volume.restrict (domFinSet p E)), 1 ≤ p x :=
      hp.2.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))
    filter_upwards [h_tendsto.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl)),
      hp1F, ae_lt_top_domFinSet hp.1] with x hx hx1 hfin_x
    have hqpos : 0 < (p x).toReal := zero_lt_one.trans_le
      (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin_x.ne).mpr hx1)
    have h0 : Tendsto (fun k ↦ ENNReal.ofReal |f k x - f_lim x|) atTop (𝓝 0) := by
      have hsub0 : Tendsto (fun k ↦ |f k x - f_lim x|) atTop (𝓝 0) := by
        simpa using (hx.sub_const (f_lim x)).abs
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub0
    have hcont : ContinuousAt (fun t : ℝ≥0∞ ↦ t ^ (p x).toReal) 0 :=
      ENNReal.continuous_rpow_const.continuousAt
    have h0' : (0 : ℝ≥0∞) ^ (p x).toReal = 0 := ENNReal.zero_rpow_of_pos hqpos
    rw [← h0']
    exact hcont.tendsto.comp h0
  simpa using tendsto_lintegral_of_dominated_convergence'
    (fun x ↦ ENNReal.ofReal (2 * |g x|) ^ (p x).toReal) hF_meas hg_pos_bound h_dom_fin h_ae_lim

/-- **Lebesgue dominated convergence in `L^{p(·)}(E)`**: if `domEssSup p E < ⊤`,
`f k → f` a.e. on `E`, and `|f k| ≤ g` a.e. on `E` with `domLpNorm p E g < ⊤`, then
`domLpNorm p E (fun x ↦ f k x - f x) → 0`. -/
theorem tendsto_domLpNorm_of_dominated_convergence (hp : IsDomExponent E p)
    (hsup : domEssSup p E < ⊤) {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {f_lim g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) (volume.restrict E))
    (hf_lim : AEStronglyMeasurable f_lim (volume.restrict E))
    (hg : AEStronglyMeasurable g (volume.restrict E)) (hg_fin : domLpNorm p E g < ⊤)
    (h_tendsto : ∀ᵐ x ∂(volume.restrict E), Tendsto (fun k ↦ f k x) atTop (𝓝 (f_lim x)))
    (h_bound : ∀ k, ∀ᵐ x ∂(volume.restrict E), |f k x| ≤ g x) :
    Tendsto (fun k ↦ domLpNorm p E (fun x ↦ f k x - f_lim x)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_top_or_lt_top ε with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  set r : ℝ := ε.toReal
  have hr : 0 < r := ENNReal.toReal_pos hε.ne' hε_top.ne
  have hg_div_fin : domLpNorm p E (fun x ↦ g x / r) < ⊤ := by
    have hsm : (fun x ↦ g x / r) = r⁻¹ • g := funext fun x ↦ div_eq_inv_mul _ _
    rw [hsm, domLpNorm_smul hp r⁻¹ g]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_fin
  have hmod_tendsto := tendsto_domModular_of_dominated_convergence hp hsup
    (fun k ↦ ((hf k).const_mul r⁻¹).congr (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm))
    ((hf_lim.const_mul r⁻¹).congr (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm))
    ((hg.const_mul r⁻¹).congr (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm))
    hg_div_fin
    (h_tendsto.mono fun x hx ↦ hx.div_const r)
    (fun k ↦ (h_bound k).mono fun x hx ↦ by
      rw [abs_div, abs_of_pos hr]; exact div_le_div_of_nonneg_right hx hr.le)
  refine (hmod_tendsto.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).mono fun k hk ↦ ?_
  have hsub_eq : (fun x ↦ (f k x - f_lim x) / r) = fun x ↦ f k x / r - f_lim x / r := by
    ext x; ring
  rw [← ENNReal.ofReal_toReal hε_top.ne]
  exact domLpNorm_le_of_domModular_le_one hr (hsub_eq ▸ hk.le)

/-- **Uniform convexity of `VarLp p E`**: whenever `1 < domEssInf p E` and `domEssSup p E < ⊤`,
`VarLp p E` is a uniformly convex Banach space (`UniformConvexSpace (VarLp p E)`). -/
theorem uniformConvexSpace_varLp [hp : Fact (IsDomExponent E p)]
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) :
    UniformConvexSpace (VarLp p E) := by
  refine ⟨fun ε hε ↦ ?_⟩
  by_cases hE : volume E = 0
  · refine ⟨1, zero_lt_one, fun f hf _ _ _ ↦ ?_⟩
    have h0 : domLpNorm p E f = 0 :=
      (domLpNorm_eq_zero_iff hp.out f.aestronglyMeasurable).mpr
        (ae_restrict_eq_zero_of_measure_zero volume hE f)
    have hfn0 : ‖f‖ = 0 := by rw [VarLp.norm_def, h0, ENNReal.toReal_zero]
    linarith
  have hinf_fin : domEssInf p E < ⊤ := (domEssInf_le_domEssSup hE).trans_lt hsup
  set p_min : ℝ := (domEssInf p E).toReal
  set p_max : ℝ := (domEssSup p E).toReal
  have hp_min1 : 1 < p_min := by
    simpa [p_min] using ENNReal.toReal_strict_mono hinf_fin.ne hinf
  have hp_min0 : 0 < p_min := zero_lt_one.trans hp_min1
  have hinf_le : ENNReal.ofReal p_min ≤ domEssInf p E := (ENNReal.ofReal_toReal hinf_fin.ne).le
  have hsup_le : domEssSup p E ≤ ENNReal.ofReal p_max := (ENNReal.ofReal_toReal hsup.ne).ge
  have hp_max_ge : p_min ≤ p_max := le_of_ennreal_le_ennreal hE hp_min1.le hinf_le hsup_le
  have hp_max0 : 0 < p_max := hp_min0.trans_le hp_max_ge
  set ε₀ : ℝ := min ε 2
  have hε₀0 : 0 < ε₀ := lt_min hε zero_lt_two
  have hε₀_half : 0 < ε₀ / 2 := half_pos hε₀0
  have hε₀_half_le1 : ε₀ / 2 ≤ 1 := by linarith [min_le_right ε 2]
  set η_sep : ℝ := (ε₀ / 2) ^ p_max
  have hη_sep0 : 0 < η_sep := Real.rpow_pos_of_pos hε₀_half p_max
  set γ : ℝ := min (1 / 2) ((η_sep / 8) ^ p_min⁻¹)
  have hγ0 : 0 < γ :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hη_sep0 (by norm_num)) _)
  have hγ1 : γ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨κ, hκ0, h_pt_sep⟩ := rpow_midpoint_add_mul_le hp_min1 hγ0
  set η₀ : ℝ := min (1 / 2) (κ * (η_sep / 2))
  have hη₀0 : 0 < η₀ := lt_min (by norm_num) (mul_pos hκ0 (half_pos hη_sep0))
  have hη₀1 : η₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set θ : ℝ := (1 - η₀) ^ p_max⁻¹
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (sub_pos.mpr hη₀1) _
  have hθ1 : θ < 1 := Real.rpow_lt_one (sub_nonneg.mpr hη₀1.le) (sub_lt_self 1 hη₀0)
    (inv_pos.mpr hp_max0)
  refine ⟨2 - 2 * θ, by linarith, fun f hf g hg hfg ↦ ?_⟩
  have hfg_ε₀ : ε₀ ≤ ‖f - g‖ := (min_le_left ε 2).trans hfg
  have hae_half_sub : (fun x ↦ (f x - g x) / 2) =ᵐ[volume.restrict E]
      ((1 / 2 : ℝ) • (f - g : VarLp p E) : VarLp p E) := by
    filter_upwards [VarLp.coeFn_smul (1 / 2 : ℝ) (f - g), VarLp.coeFn_sub f g] with x hsm hsub
    rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, smul_eq_mul]; ring
  have h_sub_norm : ENNReal.ofReal (ε₀ / 2) ≤ domLpNorm p E (fun x ↦ (f x - g x) / 2) := by
    rw [domLpNorm_congr_ae hae_half_sub, VarLp.domLpNorm_eq_ofReal_norm ((1 / 2 : ℝ) • (f - g))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have h_sub_mod_ge : ENNReal.ofReal η_sep ≤ domModular p E (fun x ↦ (f x - g x) / 2) := by
    have h_half_meas : AEStronglyMeasurable (fun x ↦ (f x - g x) / 2) (volume.restrict E) :=
      ((f.aestronglyMeasurable.sub g.aestronglyMeasurable).const_mul (1 / 2 : ℝ)).congr
        (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; ring)
    rcases le_or_gt (domLpNorm p E (fun x ↦ (f x - g x) / 2)) 1 with hle1 | hgt1
    · have h1 := domLpNorm_rpow_le_domModular_of_le_one hp.out hsup hp_min1.le hp_max_ge
        hinf_le hsup_le h_half_meas hle1
      have hreal_ge : ε₀ / 2 ≤ (domLpNorm p E (fun x ↦ (f x - g x) / 2)).toReal := by
        have hfin_h : domLpNorm p E (fun x ↦ (f x - g x) / 2) < ⊤ :=
          hle1.trans_lt ENNReal.one_lt_top
        simpa [ENNReal.toReal_ofReal hε₀_half.le] using ENNReal.toReal_mono hfin_h.ne h_sub_norm
      exact (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow hε₀_half.le hreal_ge hp_max0.le)).trans h1
    · have hfin_h : domLpNorm p E (fun x ↦ (f x - g x) / 2) < ⊤ := by
        rw [domLpNorm_congr_ae hae_half_sub]; exact ((1 / 2 : ℝ) • (f - g)).domLpNorm_lt_top
      have h1 := domLpNorm_rpow_le_domModular_of_one_le hp.out hsup hp_min1.le hinf_le hsup_le
        h_half_meas hgt1.le hfin_h
      have hreal_ge : 1 ≤ (domLpNorm p E (fun x ↦ (f x - g x) / 2)).toReal :=
        (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin_h.ne).mpr hgt1.le |>.trans_eq'
          ENNReal.toReal_one.symm
      exact (ENNReal.ofReal_le_ofReal
        ((Real.rpow_le_one hε₀_half.le hε₀_half_le1 hp_max0.le).trans
          (Real.one_le_rpow hreal_ge hp_min0.le))).trans h1
  have hmod_f1 : domModular p E f ≤ 1 :=
    (domLpNorm_le_one_iff_domModular_le_one hp.out f.aestronglyMeasurable).mp
      (by rw [f.domLpNorm_eq_ofReal_norm]; exact ENNReal.ofReal_le_one.mpr hf.le)
  have hmod_g1 : domModular p E g ≤ 1 :=
    (domLpNorm_le_one_iff_domModular_le_one hp.out g.aestronglyMeasurable).mp
      (by rw [g.domLpNorm_eq_ofReal_norm]; exact ENNReal.ofReal_le_one.mpr hg.le)
  have hFE : volume.restrict (domFinSet p E) = volume.restrict E := by
    have h := restrict_domFinSet_add_restrict_domInfSet hp.out.1
    rwa [restrict_domInfSet_eq_zero_of_domEssSup_lt_top hp.out.1 hsup, add_zero] at h
  have h_mod_eq_E : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      domModular p E h = ∫⁻ x in E, ENNReal.ofReal |h x| ^ (p x).toReal := fun h ↦ by
    rw [domModular_eq_lintegral_of_domEssSup_lt_top hp.out.1 hsup, hFE]
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := f.aestronglyMeasurable.mk f
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := g.aestronglyMeasurable.mk g
  have hf₀_meas : Measurable f₀ := f.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_meas : Measurable g₀ := g.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_ae : (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E] f₀ :=
    f.aestronglyMeasurable.ae_eq_mk
  have hg₀_ae : (g : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E] g₀ :=
    g.aestronglyMeasurable.ae_eq_mk
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | γ * max |f₀ x| |g₀ x| ≤ |f₀ x - g₀ x|}
  have hB_meas : MeasurableSet B := measurableSet_le
    (measurable_const.mul ((continuous_abs.measurable.comp hf₀_meas).max
      (continuous_abs.measurable.comp hg₀_meas)))
    (continuous_abs.measurable.comp (hf₀_meas.sub hg₀_meas))
  have hp_min_ae : ∀ᵐ x ∂(volume.restrict E), p_min ≤ (p x).toReal :=
    (ae_domEssInf_le_toReal hsup).mono fun x hx ↦
      (ENNReal.toReal_ofReal hp_min0.le).symm.trans_le
        ((ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hinf_fin.ne).mpr hinf_le |>.trans hx)
  have hF_meas : ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      AEStronglyMeasurable h (volume.restrict E) →
      AEMeasurable (fun x ↦ ENNReal.ofReal |h x| ^ (p x).toReal) (volume.restrict E) :=
    fun h hh ↦ (ENNReal.measurable_ofReal.comp_aemeasurable hh.norm.aemeasurable).pow
      hp.out.1.ennreal_toReal
  have h_split_E : ∀ F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      (∫⁻ x in E, F x) = (∫⁻ x in E ∩ B, F x) + ∫⁻ x in E \ B, F x := fun F ↦ by
    rw [← lintegral_add_compl _ hB_meas, Measure.restrict_restrict hB_meas, Set.inter_comm B E,
      Measure.restrict_restrict hB_meas.compl, Set.sdiff_eq, Set.inter_comm Bᶜ E]
  have hmod_f₀ : (∫⁻ x in E, ENNReal.ofReal |f₀ x| ^ (p x).toReal) ≤ 1 := by
    have hcongr : (∫⁻ x in E, ENNReal.ofReal |f x| ^ (p x).toReal) =
        ∫⁻ x in E, ENNReal.ofReal |f₀ x| ^ (p x).toReal :=
      lintegral_congr_ae (hf₀_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [← hcongr, ← h_mod_eq_E f]; exact hmod_f1
  have hmod_g₀ : (∫⁻ x in E, ENNReal.ofReal |g₀ x| ^ (p x).toReal) ≤ 1 := by
    have hcongr : (∫⁻ x in E, ENNReal.ofReal |g x| ^ (p x).toReal) =
        ∫⁻ x in E, ENNReal.ofReal |g₀ x| ^ (p x).toReal :=
      lintegral_congr_ae (hg₀_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [← hcongr, ← h_mod_eq_E g]; exact hmod_g1
  have hA_mod :
      (∫⁻ x in E \ B, ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal) ≤
        ENNReal.ofReal (η_sep / 2) := by
    have haeA : (fun x ↦ ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal) ≤ᵐ[
        volume.restrict (E \ B)]
        fun x ↦ ENNReal.ofReal (γ ^ p_min) *
          (ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal) := by
      filter_upwards [hp_min_ae.filter_mono (ae_mono (Measure.restrict_mono sdiff_subset le_rfl)),
        ae_restrict_mem hB_meas.compl |>.filter_mono
          (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))] with x hqx hxB
      have hnot : |f₀ x - g₀ x| < γ * max |f₀ x| |g₀ x| := lt_of_not_ge hxB
      have hq0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
      have hhalf_le : |(f₀ x - g₀ x) / 2| ≤ γ * max |f₀ x| |g₀ x| := by
        rw [abs_div, abs_two]; exact (div_le_self (abs_nonneg _) one_le_two).trans hnot.le
      have hpow_le : ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal ≤
          ENNReal.ofReal (γ ^ p_min) * ENNReal.ofReal (max |f₀ x| |g₀ x|) ^ (p x).toReal := by
        calc ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal
            ≤ ENNReal.ofReal (γ * max |f₀ x| |g₀ x|) ^ (p x).toReal :=
                ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hhalf_le) hq0
          _ = ENNReal.ofReal (γ ^ (p x).toReal) *
                ENNReal.ofReal (max |f₀ x| |g₀ x|) ^ (p x).toReal := by
                rw [ENNReal.ofReal_mul hγ0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0,
                  ENNReal.ofReal_rpow_of_nonneg hγ0.le hq0]
          _ ≤ ENNReal.ofReal (γ ^ p_min) *
                ENNReal.ofReal (max |f₀ x| |g₀ x|) ^ (p x).toReal :=
                mul_le_mul_of_nonneg_right
                  (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1 hqx))
                  (by positivity)
      have hmax_pow : ENNReal.ofReal (max |f₀ x| |g₀ x|) ^ (p x).toReal ≤
          ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal := by
        rcases le_total |f₀ x| |g₀ x| with hfg' | hgf'
        · rw [max_eq_right hfg']; exact le_add_self
        · rw [max_eq_left hgf']; exact le_self_add
      exact hpow_le.trans (mul_le_mul_of_nonneg_left hmax_pow (by positivity))
    have hγp_le : γ ^ p_min ≤ η_sep / 4 := by
      have h1 : γ ^ p_min ≤ ((η_sep / 8) ^ p_min⁻¹) ^ p_min :=
        Real.rpow_le_rpow hγ0.le (min_le_right _ _) hp_min0.le
      rw [Real.rpow_inv_rpow (div_pos hη_sep0 (by norm_num)).le hp_min0.ne'] at h1; linarith
    have h_sum_meas : AEMeasurable
        (fun x ↦ ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal)
        (volume.restrict (E \ B)) :=
      ((hF_meas f₀ hf₀_meas.aestronglyMeasurable).add
        (hF_meas g₀ hg₀_meas.aestronglyMeasurable)).mono_measure
        (Measure.restrict_mono sdiff_subset le_rfl)
    have h_eb_mono :
        (∫⁻ x in E \ B,
            ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal) ≤
          ∫⁻ x in E, ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal :=
      lintegral_mono_set sdiff_subset
    calc (∫⁻ x in E \ B, ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal)
        ≤ ∫⁻ x in E \ B, ENNReal.ofReal (γ ^ p_min) *
            (ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal) :=
          lintegral_mono_ae haeA
      _ = ENNReal.ofReal (γ ^ p_min) * ∫⁻ x in E \ B,
            (ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal) :=
          lintegral_const_mul'' _ h_sum_meas
      _ ≤ ENNReal.ofReal (γ ^ p_min) * ∫⁻ x in E,
            (ENNReal.ofReal |f₀ x| ^ (p x).toReal + ENNReal.ofReal |g₀ x| ^ (p x).toReal) :=
          mul_le_mul_of_nonneg_left h_eb_mono (by positivity)
      _ = ENNReal.ofReal (γ ^ p_min) *
            ((∫⁻ x in E, ENNReal.ofReal |f₀ x| ^ (p x).toReal) +
              (∫⁻ x in E, ENNReal.ofReal |g₀ x| ^ (p x).toReal)) := by
          rw [lintegral_add_left' (hF_meas f₀ hf₀_meas.aestronglyMeasurable) _]
      _ ≤ ENNReal.ofReal (η_sep / 4) * (1 + 1) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hγp_le) (add_le_add hmod_f₀ hmod_g₀)
      _ = ENNReal.ofReal (η_sep / 2) := by
          have h2 : (1 + 1 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [h2, ← ENNReal.ofReal_mul (div_pos hη_sep0 (by norm_num)).le]; congr 1; ring
  have hB_mod :
      ENNReal.ofReal (η_sep / 2) ≤
        ∫⁻ x in E ∩ B, ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal := by
    have hcongr_sub :
        domModular p E (fun x ↦ (f x - g x) / 2) =
          ∫⁻ x in E, ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal := by
      rw [h_mod_eq_E]
      refine lintegral_congr_ae ((hf₀_ae.and hg₀_ae).mono fun x ⟨hfx, hgx⟩ ↦ ?_)
      dsimp only; rw [hfx, hgx]
    rw [hcongr_sub, h_split_E] at h_sub_mod_ge
    have hη_split : ENNReal.ofReal η_sep =
        ENNReal.ofReal (η_sep / 2) + ENNReal.ofReal (η_sep / 2) := by
      rw [← ENNReal.ofReal_add (half_pos hη_sep0).le (half_pos hη_sep0).le, add_halves]
    have h_step : ENNReal.ofReal (η_sep / 2) + ENNReal.ofReal (η_sep / 2) ≤
        (∫⁻ x in E ∩ B, ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal) +
          ENNReal.ofReal (η_sep / 2) :=
      (hη_split ▸ h_sub_mod_ge).trans (add_le_add_right hA_mod _)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h_step
  have hmid_mod : domModular p E (fun x ↦ (f x + g x) / 2) ≤ ENNReal.ofReal (1 - η₀) := by
    have h_sum_le := lintegral_midpoint_add_mul_le hp.out hp_min1.le hκ0 hf₀_meas hg₀_meas
      hB_meas hp_min_ae (fun hqx a b x hxB hfa hgb ↦ by
        rw [← hfa, ← hgb]; exact h_pt_sep hqx (f₀ x) (g₀ x) hxB) hmod_f₀ hmod_g₀
    have hcongr_add :
        domModular p E (fun x ↦ (f x + g x) / 2) =
          ∫⁻ x in E, ENNReal.ofReal |(f₀ x + g₀ x) / 2| ^ (p x).toReal := by
      rw [h_mod_eq_E]
      refine lintegral_congr_ae ((hf₀_ae.and hg₀_ae).mono fun x ⟨hfx, hgx⟩ ↦ ?_)
      dsimp only; rw [hfx, hgx]
    have h_lower_B : ENNReal.ofReal η₀ ≤ ENNReal.ofReal κ *
        (∫⁻ x in E ∩ B, ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal) := by
      calc ENNReal.ofReal η₀
          ≤ ENNReal.ofReal (κ * (η_sep / 2)) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = ENNReal.ofReal κ * ENNReal.ofReal (η_sep / 2) := ENNReal.ofReal_mul hκ0.le
        _ ≤ ENNReal.ofReal κ * (∫⁻ x in E ∩ B,
              ENNReal.ofReal |(f₀ x - g₀ x) / 2| ^ (p x).toReal) := by gcongr
    have h_mod_add_η : domModular p E (fun x ↦ (f x + g x) / 2) + ENNReal.ofReal η₀ ≤ 1 :=
      (add_le_add_right h_lower_B _).trans (hcongr_add ▸ h_sum_le)
    have h1_split : (1 : ℝ≥0∞) = ENNReal.ofReal (1 - η₀) + ENNReal.ofReal η₀ := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hη₀1.le) hη₀0.le, sub_add_cancel, ENNReal.ofReal_one]
    rw [h1_split] at h_mod_add_η
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h_mod_add_η
  have h_scaled_mod : domModular p E (fun x ↦ ((f x + g x) / 2) / θ) ≤ 1 := by
    have h_scale := domModular_div_le_mul_of_domEssSup_lt_top hp.out hsup hp_min1.le hinf_le hsup_le
      (fun x ↦ (f x + g x) / 2) one_pos hθ0
    have h1θ' : 1 ≤ (1 : ℝ) / θ := (one_le_div hθ0).mpr hθ1.le
    have hmax_eq' : max (((1 : ℝ) / θ) ^ p_min) (((1 : ℝ) / θ) ^ p_max) =
        ((1 : ℝ) / θ) ^ p_max :=
      max_eq_right (Real.rpow_le_rpow_of_exponent_le h1θ' hp_max_ge)
    have hθ_pow : ((1 : ℝ) / θ) ^ p_max = (1 - η₀)⁻¹ := by
      dsimp only [θ]
      rw [one_div, ← Real.rpow_neg (sub_nonneg.mpr hη₀1.le),
        ← Real.rpow_mul (sub_nonneg.mpr hη₀1.le), neg_mul,
        inv_mul_cancel₀ hp_max0.ne', Real.rpow_neg_one]
    have h1_id : (fun x ↦ ((f x + g x) / 2) / (1 : ℝ)) = fun x ↦ (f x + g x) / 2 := by
      ext x; simp
    rw [h1_id, hmax_eq', hθ_pow] at h_scale
    calc domModular p E (fun x ↦ ((f x + g x) / 2) / θ)
        ≤ ENNReal.ofReal (1 - η₀)⁻¹ * domModular p E (fun x ↦ (f x + g x) / 2) := h_scale
      _ ≤ ENNReal.ofReal (1 - η₀)⁻¹ * ENNReal.ofReal (1 - η₀) := by gcongr
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hη₀1.le)),
            inv_mul_cancel₀ (sub_pos.mpr hη₀1).ne', ENNReal.ofReal_one]
  have h_mid_norm : ‖(1 / 2 : ℝ) • (f + g : VarLp p E)‖ ≤ θ := by
    have hae_add : (fun x ↦ (f x + g x) / 2) =ᵐ[volume.restrict E]
        ((1 / 2 : ℝ) • (f + g : VarLp p E) : VarLp p E) := by
      filter_upwards [VarLp.coeFn_smul (1 / 2 : ℝ) (f + g), VarLp.coeFn_add f g]
        with x hsm hadd
      rw [hsm, Pi.smul_apply, hadd, Pi.add_apply, smul_eq_mul]; ring
    have h_norm_le : domLpNorm p E ((1 / 2 : ℝ) • (f + g : VarLp p E) : VarLp p E) ≤
        ENNReal.ofReal θ := by
      rw [← domLpNorm_congr_ae hae_add]
      exact domLpNorm_le_of_domModular_le_one hθ0 h_scaled_mod
    rw [VarLp.norm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_norm_le).trans_eq
      (ENNReal.toReal_ofReal hθ0.le)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h_mid_norm
  linarith

/-- **Reflexivity of `VarLp p E`**: whenever `1 < domEssInf p E` and `domEssSup p E < ⊤`,
`VarLp p E` is reflexive (`Surjective (inclusionInDoubleDual ℝ (VarLp p E))`). -/
theorem surjective_inclusionInDoubleDual_varLp [hp : Fact (IsDomExponent E p)]
    (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (VarLp p E)) := by
  have := uniformConvexSpace_varLp hinf hsup
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

/-- Scoped `Fact` instance for the conjugate exponent `ennConj ∘ p`. -/
scoped instance instFactDomExponentEnnConj [hp : Fact (IsDomExponent E p)] :
    Fact (IsDomExponent E (ennConj ∘ p)) :=
  ⟨hp.out.ennConj⟩

/-- Canonical continuous linear pairing from `VarLp (ennConj ∘ p) E` into
`StrongDual ℝ (VarLp p E)` sending `g ↦ (f ↦ ∫ x in E, f x * g x)`. -/
noncomputable def varLpDualPairing (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) [hp : Fact (IsDomExponent E p)] :
    VarLp (ennConj ∘ p) E →L[ℝ] StrongDual ℝ (VarLp p E) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        LinearMap.mkContinuous
          { toFun := fun (f : VarLp p E) ↦ ∫ x in E, f x * g x
            map_add' := fun f₁ f₂ ↦ by
              have hint1 := integrable_mul_of_memDomVarLp hp.out
                ⟨f₁.aestronglyMeasurable, f₁.domLpNorm_lt_top⟩
                ⟨g.aestronglyMeasurable, g.domLpNorm_lt_top⟩
              have hint2 := integrable_mul_of_memDomVarLp hp.out
                ⟨f₂.aestronglyMeasurable, f₂.domLpNorm_lt_top⟩
                ⟨g.aestronglyMeasurable, g.domLpNorm_lt_top⟩
              have hae_add : (fun x ↦ (f₁ + f₂ : VarLp p E) x * g x) =ᵐ[volume.restrict E]
                  fun x ↦ f₁ x * g x + f₂ x * g x := by
                filter_upwards [VarLp.coeFn_add f₁ f₂] with x hx
                rw [hx, Pi.add_apply, add_mul]
              rw [integral_congr_ae hae_add, integral_add hint1 hint2]
            map_smul' := fun c f ↦ by
              have hae_smul : (fun x ↦ (c • f : VarLp p E) x * g x) =ᵐ[volume.restrict E]
                  fun x ↦ c * (f x * g x) := by
                filter_upwards [VarLp.coeFn_smul c f] with x hx
                rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
              rw [integral_congr_ae hae_smul, integral_const_mul, RingHom.id_apply]
              rfl }
          (4 * ‖g‖) fun f ↦ by
            rw [Real.norm_eq_abs, VarLp.norm_def, VarLp.norm_def]
            calc |∫ x in E, f x * g x|
                ≤ 4 * (domLpNorm p E f).toReal * (domLpNorm (ennConj ∘ p) E g).toReal :=
                  abs_integral_mul_le_domLpNorm hp.out
                    ⟨f.aestronglyMeasurable, f.domLpNorm_lt_top⟩
                    ⟨g.aestronglyMeasurable, g.domLpNorm_lt_top⟩
              _ = 4 * (domLpNorm (ennConj ∘ p) E g).toReal * (domLpNorm p E f).toReal := by ring
      map_add' := fun g₁ g₂ ↦ by
        ext f
        have hint1 := integrable_mul_of_memDomVarLp hp.out
          ⟨f.aestronglyMeasurable, f.domLpNorm_lt_top⟩
          ⟨g₁.aestronglyMeasurable, g₁.domLpNorm_lt_top⟩
        have hint2 := integrable_mul_of_memDomVarLp hp.out
          ⟨f.aestronglyMeasurable, f.domLpNorm_lt_top⟩
          ⟨g₂.aestronglyMeasurable, g₂.domLpNorm_lt_top⟩
        have hae_add : (fun x ↦ f x * (g₁ + g₂ : VarLp (ennConj ∘ p) E) x) =ᵐ[volume.restrict E]
            fun x ↦ f x * g₁ x + f x * g₂ x := by
          filter_upwards [VarLp.coeFn_add g₁ g₂] with x hx
          rw [hx, Pi.add_apply, mul_add]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply, add_apply]
        rw [integral_congr_ae hae_add, integral_add hint1 hint2]
      map_smul' := fun c g ↦ by
        ext f
        have hae_smul : (fun x ↦ f x * (c • g : VarLp (ennConj ∘ p) E) x) =ᵐ[volume.restrict E]
            fun x ↦ c * (f x * g x) := by
          filter_upwards [VarLp.coeFn_smul c g] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply, smul_apply,
          smul_eq_mul, RingHom.id_apply]
        rw [integral_congr_ae hae_smul, integral_const_mul] }
    4 fun g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg zero_le_four (norm_nonneg g)) _

/-- Pointwise evaluation of `varLpDualPairing`. -/
@[simp, grind =]
theorem varLpDualPairing_apply [hp : Fact (IsDomExponent E p)]
    (g : VarLp (ennConj ∘ p) E) (f : VarLp p E) :
    varLpDualPairing p E g f = ∫ x in E, f x * g x := rfl

/-- Operator norm bound `‖varLpDualPairing p E g‖ ≤ 4 * ‖g‖`. -/
theorem norm_varLpDualPairing_le [hp : Fact (IsDomExponent E p)]
    (g : VarLp (ennConj ∘ p) E) :
    ‖varLpDualPairing p E g‖ ≤ 4 * ‖g‖ :=
  (ContinuousLinearMap.le_opNorm _ g).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_four _) (norm_nonneg g))

end UniformConvexityAndReflexivity

end MeasureTheory.VariableLebesgue
