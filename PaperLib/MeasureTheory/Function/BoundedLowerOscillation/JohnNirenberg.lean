module

public import PaperLib.MeasureTheory.Function.BoundedLowerOscillation.Basic
public import PaperLib.MeasureTheory.Function.BoundedLowerOscillation.RisingSun

import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# John--Nirenberg Decay and $A_1$ Exponential Integrability for $\mathrm{BLO}$

This module derives the one-sided John--Nirenberg distribution decay and Coifman--Rochberg
one-dimensional $A_1$ exponential integrability for functions of bounded lower oscillation
(`MeasureTheory.MemBLOOn`) on nondegenerate bounded intervals of `ℝ` by iterating F. Riesz's $L^1$
Rising Sun Lemma:

1. **Iterated rising-sun stopping time and dyadic/exponential tail decay**: for any nondegenerate
   bounded interval $I_0 \subseteq \mathbb{R}$ and $f \in \mathrm{BLO}(I_0)$ with positive real
   seminorm $B = \|f\|_{\mathrm{BLO}(I_0), \mathbb{R}} > 0$ and essential infimum
   $m_0 = \mathrm{ess\,inf}_{I_0} f$, inductively applying
   `MeasureTheory.exists_risingSun_subintervals` at threshold $2B$ yields the discrete dyadic
   measure bounds `MeasureTheory.volume_gt_blo_nat_mul_le` and
   `MeasureTheory.volumeReal_gt_blo_nat_mul_le` for all $k \ge 1$, and consequently the continuous
   exponential tail estimate `MeasureTheory.volumeReal_gt_blo_le_four_mul_exp` for all $t > 0$.
2. **Coifman--Rochberg one-dimensional $A_1$ exponential integrability**: combining the layer-cake
   formula with the exponential tail bound and the vanishing-seminorm constancy theorem
   (`MeasureTheory.ae_eq_essInf_of_bloSeminormOn_eq_zero`) shows that whenever $\alpha > 0$
   satisfies $\alpha \|f\|_{\mathrm{BLO}(I_0), \mathbb{R}} < \log 2$, $e^{\alpha f}$ is integrable
   on $I_0$ and satisfies the uniform $A_1$-type mean-to-essential-infimum estimate
   (`MeasureTheory.integrableOn_and_setAverage_exp_le_of_blo`).
3. **Concrete step-indicator witness**: the step function $\mathbf{1}_{(0, 1/2)}$ on $(0, 1)$
   simultaneously satisfies all hypotheses of both corollaries with positive $\mathrm{BLO}$ seminorm
   (`MeasureTheory.indicator_Ioo_zero_half_blo_johnNirenberg_witness`).

## Main declarations

* `MeasureTheory.volume_gt_blo_nat_mul_le`, `MeasureTheory.volumeReal_gt_blo_nat_mul_le`: discrete
  dyadic superlevel decay $|\{x \in I_0 : f(x) - m_0 > (k + 1) B\}| \le 2^{-k} |I_0|$ for $k \ge 1$
  in `ℝ≥0∞` and `ℝ`.
* `MeasureTheory.volumeReal_gt_blo_le_four_mul_exp`: continuous exponential tail decay
  $|\{x \in I_0 : f(x) - m_0 > t\}| \le 4 \exp(-(\log 2 / B)\,t)\,|I_0|$ for $t > 0$.
* `MeasureTheory.essInf_exp_const_mul_of_memBLOOn`,
  `MeasureTheory.integrableOn_and_setAverage_exp_le_of_blo`: commutation of `essInf` with
  $u \mapsto e^{\alpha u}$ ($\alpha > 0$) and Coifman--Rochberg one-dimensional $A_1$ exponential
  integrability for $\alpha \|f\|_{\mathrm{BLO}(I_0), \mathbb{R}} < \log 2$.
* `MeasureTheory.indicator_Ioo_zero_half_blo_johnNirenberg_witness`: concrete non-constant witness
  on $(0, 1)$ simultaneously instantiating the decay and exponential-integrability bounds.

## References

* Chao Zhang, *Sharp constants in the one-sided John-Nirenberg inequality for functions of
  bounded lower oscillation*, arXiv:2608.10892 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Iterated Rising-Sun Stopping Time and Exponential Tail Decay -/

section JohnNirenbergDecay

private lemma setIntegral_eq_volumeReal_mul_setAverage' {I : Set ℝ} (hI : IsBoundedInterval I)
    (g : ℝ → ℝ) :
    ∫ x in I, g x = volume.real I * ⨍ x in I, g x := by
  rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hI.volumeReal_pos.ne', one_mul]

private lemma volumeReal_iUnion_eq_tsum' {ι : Type*} [Countable ι] {J : ι → Set ℝ}
    (hmeas : ∀ j : ι, MeasurableSet (J j)) (hdisj : Pairwise (Disjoint on J))
    (hlt : volume (⋃ j : ι, J j) < ∞) :
    volume.real (⋃ j : ι, J j) = ∑' j : ι, volume.real (J j) := by
  have h1 : ∀ s : Set ℝ, ∫ _ : ℝ in s, (1 : ℝ) = volume.real s := fun s ↦ by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [← h1, integral_iUnion hmeas hdisj (integrableOn_const hlt.ne)]
  simp_rw [h1]

private lemma exists_stopping_subintervals_step {I₀ J : Set ℝ}
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀)
    (hJ_sub : J ⊆ I₀) (hJ : IsBoundedInterval J) {c : ℝ}
    (hc : c ≤ essInf f (volume.restrict J))
    (havg : (⨍ x in J, f x) - c ≤ bloSeminormOnReal f I₀) :
    let B := bloSeminormOnReal f I₀
    ∃ S : Set (Set ℝ),
      S.Countable ∧
      S.PairwiseDisjoint id ∧
      (∀ L ∈ S, IsBoundedInterval L ∧ L ⊆ J ∧ IsOpen L ∧
        (⨍ x in L, f x) = c + 2 * B ∧
        c + B ≤ essInf f (volume.restrict L)) ∧
      volume (⋃₀ S) ≤ (2⁻¹ : ℝ≥0∞) * volume J ∧
      (∀ᵐ x ∂volume.restrict (J \ ⋃₀ S), f x ≤ c + 2 * B) := by
  let B : ℝ := bloSeminormOnReal f I₀
  let g : ℝ → ℝ := fun x ↦ max 0 (f x - c)
  have hfJ : IntegrableOn f J volume := hf.integrableOn_subset hJ_sub
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c) J volume := integrableOn_const hJ.volume_lt_top.ne
  have hae_ge : ∀ᵐ x ∂volume.restrict J, c ≤ f x :=
    (hf.ae_essInf_le hJ_sub hJ).mono fun _ hx ↦ hc.trans hx
  have hg_ae_eq : g =ᵐ[volume.restrict J] fun x ↦ f x - c :=
    hae_ge.mono fun _ hx ↦ max_eq_right (sub_nonneg.mpr hx)
  have hg_int : IntegrableOn g J volume := (hfJ.sub hc_int).congr hg_ae_eq.symm
  have hsub_avg : ∀ {E : Set ℝ}, IsBoundedInterval E → IntegrableOn f E volume →
      (⨍ x in E, (f x - c)) = (⨍ x in E, f x) - c := fun {E} hE hfE ↦ by
    rw [setAverage_eq, setAverage_eq, integral_sub hfE (integrableOn_const hE.volume_lt_top.ne),
      setIntegral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hposE : volume.real E ≠ 0 := hE.volumeReal_pos.ne'
    field_simp [hposE]
  have hg_avg_le : ⨍ x in J, g x ≤ B := by
    rw [average_congr hg_ae_eq, hsub_avg hJ hfJ]
    exact havg
  obtain ⟨S, hS_count, hS_disj, hS_props, hae_comp, _⟩ :=
    exists_risingSun_subintervals hJ hg_int (a := 2 * B) (by linarith)
  have hS_raise : ∀ L ∈ S, IsBoundedInterval L ∧ L ⊆ J ∧ IsOpen L ∧
      (⨍ x in L, f x) = c + 2 * B ∧ c + B ≤ essInf f (volume.restrict L) := by
    intro L hL
    obtain ⟨hL_I, hL_sub_J, hL_open, hL_avg_g⟩ := hS_props L hL
    have hg_L : g =ᵐ[volume.restrict L] fun x ↦ f x - c :=
      ae_restrict_of_ae_restrict_of_subset hL_sub_J hg_ae_eq
    have hfL_avg : (⨍ x in L, f x) - c = 2 * B := by
      rw [← hsub_avg hL_I (hf.integrableOn_subset (hL_sub_J.trans hJ_sub)),
        ← average_congr hg_L, hL_avg_g]
    have hblo_L : (⨍ x in L, f x) - essInf f (volume.restrict L) ≤ B :=
      hf.setAverage_sub_essInf_le (hL_sub_J.trans hJ_sub) hL_I
    exact ⟨hL_I, hL_sub_J, hL_open, by linarith, by linarith⟩
  have hvol_le : volume (⋃₀ S) ≤ (2⁻¹ : ℝ≥0∞) * volume J := by
    have : Countable ↥S := hS_count.to_subtype
    have hdisj_sub : Pairwise (Disjoint on (Subtype.val : ↥S → Set ℝ)) :=
      fun j₁ j₂ hne ↦ hS_disj j₁.property j₂.property (Subtype.coe_ne_coe.mpr hne)
    obtain ⟨_, htsum_le⟩ := summable_and_mul_tsum_volumeReal_le_of_disjoint_setAverage
      hJ hg_int (ae_of_all _ fun _ ↦ le_max_left 0 _) (by linarith : 0 < 2 * B) hdisj_sub
      (fun j ↦ ⟨(hS_props j.val j.property).1, (hS_props j.val j.property).2.1,
        (hS_props j.val j.property).2.2.2⟩)
    have hint_g_le : ∫ x in J, g x ≤ B * volume.real J := by
      rw [setIntegral_eq_volumeReal_mul_setAverage' hJ g, mul_comm]
      exact mul_le_mul_of_nonneg_right hg_avg_le hJ.volumeReal_pos.le
    have hU_sub_J : ⋃₀ S ⊆ J := sUnion_subset fun L hL ↦ (hS_props L hL).2.1
    have hU_lt_top : volume (⋃₀ S) < ∞ := (measure_mono hU_sub_J).trans_lt hJ.volume_lt_top
    have hvol_real_eq : volume.real (⋃₀ S) = ∑' j : ↥S, volume.real j.val := by
      rw [sUnion_eq_iUnion]
      exact volumeReal_iUnion_eq_tsum' (fun j ↦ (hS_props j.val j.property).2.2.1.measurableSet)
        hdisj_sub (sUnion_eq_iUnion ▸ hU_lt_top)
    have hreal_le : volume.real (⋃₀ S) ≤ 2⁻¹ * volume.real J := by
      have hmul : (2 * B) * volume.real (⋃₀ S) ≤ B * volume.real J := by
        rw [hvol_real_eq]
        exact htsum_le.trans hint_g_le
      nlinarith
    have hofReal : ENNReal.ofReal (2⁻¹ * volume.real J) = (2⁻¹ : ℝ≥0∞) * volume J := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat, measureReal_def, ENNReal.ofReal_toReal hJ.volume_lt_top.ne]
    rw [← ENNReal.ofReal_toReal hU_lt_top.ne, ← measureReal_def, ← hofReal]
    exact ENNReal.ofReal_le_ofReal hreal_le
  refine ⟨S, hS_count, hS_disj, hS_raise, hvol_le, hae_comp.mono fun x hx ↦ ?_⟩
  have hle_max : f x - c ≤ g x := le_max_right 0 (f x - c)
  linarith

private lemma exists_iterated_risingSun_family {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀) (m : ℕ) :
    let B := bloSeminormOnReal f I₀
    let m₀ := essInf f (volume.restrict I₀)
    ∃ F : Set (Set ℝ),
      F.Countable ∧
      F.PairwiseDisjoint id ∧
      (∀ J ∈ F, IsBoundedInterval J ∧ J ⊆ I₀ ∧ IsOpen J ∧
        (⨍ x in J, f x) = m₀ + ((m : ℝ) + 2) * B ∧
        m₀ + ((m : ℝ) + 1) * B ≤ essInf f (volume.restrict J)) ∧
      volume (⋃₀ F) ≤ (2⁻¹ : ℝ≥0∞) ^ (m + 1) * volume I₀ ∧
      (∀ᵐ x ∂volume.restrict (I₀ \ ⋃₀ F), f x - m₀ ≤ ((m : ℝ) + 2) * B) := by
  let B : ℝ := bloSeminormOnReal f I₀
  let m₀ : ℝ := essInf f (volume.restrict I₀)
  induction m with
  | zero =>
    obtain ⟨S, hS_count, hS_disj, hS_props, hvol, hae⟩ :=
      exists_stopping_subintervals_step hf hpos Subset.rfl hI₀ (le_rfl : m₀ ≤ m₀)
        (hf.setAverage_sub_essInf_le Subset.rfl hI₀)
    refine ⟨S, hS_count, hS_disj, fun J hJ ↦ ?_, by simpa using hvol,
      hae.mono fun x hx ↦ by push_cast; linarith⟩
    obtain ⟨hJI, hJsub, hJopen, hJavg, hJess⟩ := hS_props J hJ
    exact ⟨hJI, hJsub, hJopen, by push_cast; linarith, by push_cast; linarith⟩
  | succ m ih =>
    obtain ⟨F, hF_count, hF_disj, hF_props, hF_vol, hF_ae⟩ := ih
    have : Countable ↥F := hF_count.to_subtype
    let c : ℝ := m₀ + ((m : ℝ) + 1) * B
    have hstep : ∀ j : ↥F, ∃ S : Set (Set ℝ),
        S.Countable ∧ S.PairwiseDisjoint id ∧
        (∀ L ∈ S, IsBoundedInterval L ∧ L ⊆ j.val ∧ IsOpen L ∧
          (⨍ x in L, f x) = c + 2 * B ∧
          c + B ≤ essInf f (volume.restrict L)) ∧
        volume (⋃₀ S) ≤ (2⁻¹ : ℝ≥0∞) * volume j.val ∧
        (∀ᵐ x ∂volume.restrict (j.val \ ⋃₀ S), f x ≤ c + 2 * B) :=
      fun j ↦ exists_stopping_subintervals_step hf hpos (hF_props j.val j.property).2.1
        (hF_props j.val j.property).1 (hF_props j.val j.property).2.2.2.2
        (by dsimp only [c]; linarith [(hF_props j.val j.property).2.2.2.1])
    choose S hS using hstep
    let F' : Set (Set ℝ) := ⋃ j : ↥F, S j
    have hF'_count : F'.Countable := Set.countable_iUnion fun j ↦ (hS j).1
    have hdisj_F_sub : Pairwise (Disjoint on (Subtype.val : ↥F → Set ℝ)) :=
      fun j₁ j₂ hne ↦ hF_disj j₁.property j₂.property (Subtype.coe_ne_coe.mpr hne)
    have hF'_disj : F'.PairwiseDisjoint id := by
      rintro L₁ hL₁ L₂ hL₂ hne
      obtain ⟨j₁, hj₁⟩ := mem_iUnion.mp hL₁
      obtain ⟨j₂, hj₂⟩ := mem_iUnion.mp hL₂
      by_cases hjj : j₁ = j₂
      · subst hjj
        exact (hS j₁).2.1 hj₁ hj₂ hne
      · exact Disjoint.mono ((hS j₁).2.2.1 L₁ hj₁).2.1 ((hS j₂).2.2.1 L₂ hj₂).2.1
          (hdisj_F_sub hjj)
    have hF'_props : ∀ L ∈ F', IsBoundedInterval L ∧ L ⊆ I₀ ∧ IsOpen L ∧
        (⨍ x in L, f x) = m₀ + (((m + 1 : ℕ) : ℝ) + 2) * B ∧
        m₀ + (((m + 1 : ℕ) : ℝ) + 1) * B ≤ essInf f (volume.restrict L) := by
      intro L hL
      obtain ⟨j, hj⟩ := mem_iUnion.mp hL
      obtain ⟨hLI, hLsub_j, hLopen, hLavg, hLess⟩ := (hS j).2.2.1 L hj
      refine ⟨hLI, hLsub_j.trans (hF_props j.val j.property).2.1, hLopen, ?_, ?_⟩
      · dsimp only [c] at hLavg
        push_cast
        linarith
      · dsimp only [c] at hLess
        push_cast
        linarith
    have hsUnion_F' : ⋃₀ F' = ⋃ j : ↥F, ⋃₀ (S j) := by
      ext x
      simp only [mem_sUnion, F', mem_iUnion]
      exact ⟨fun ⟨t, ⟨j, ht⟩, hx⟩ ↦ ⟨j, t, ht, hx⟩, fun ⟨j, t, ht, hx⟩ ↦ ⟨t, ⟨j, ht⟩, hx⟩⟩
    have hUS_sub : ∀ j : ↥F, ⋃₀ (S j) ⊆ j.val :=
      fun j ↦ sUnion_subset fun L hL ↦ ((hS j).2.2.1 L hL).2.1
    have hUS_meas : ∀ j : ↥F, MeasurableSet (⋃₀ (S j)) :=
      fun j ↦ (isOpen_sUnion fun L hL ↦ ((hS j).2.2.1 L hL).2.2.1).measurableSet
    have hUS_disj : Pairwise (Disjoint on fun j : ↥F ↦ ⋃₀ (S j)) :=
      fun j₁ j₂ hne ↦ Disjoint.mono (hUS_sub j₁) (hUS_sub j₂) (hdisj_F_sub hne)
    have hF_meas : ∀ j : ↥F, MeasurableSet j.val :=
      fun j ↦ (hF_props j.val j.property).2.2.1.measurableSet
    have hF'_vol : volume (⋃₀ F') ≤ (2⁻¹ : ℝ≥0∞) ^ (m + 1 + 1) * volume I₀ := by
      calc volume (⋃₀ F')
        _ = volume (⋃ j : ↥F, ⋃₀ (S j)) := by rw [hsUnion_F']
        _ = ∑' j : ↥F, volume (⋃₀ (S j)) := measure_iUnion hUS_disj hUS_meas
        _ ≤ ∑' j : ↥F, (2⁻¹ : ℝ≥0∞) * volume j.val := tsum_le_tsum fun j ↦ (hS j).2.2.2.1
        _ = (2⁻¹ : ℝ≥0∞) * ∑' j : ↥F, volume j.val := ENNReal.tsum_mul_left
        _ = (2⁻¹ : ℝ≥0∞) * volume (⋃₀ F) := by
            rw [sUnion_eq_iUnion, measure_iUnion hdisj_F_sub hF_meas]
        _ ≤ (2⁻¹ : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ (m + 1) * volume I₀) :=
            mul_le_mul_of_nonneg_left hF_vol bot_le
        _ = (2⁻¹ : ℝ≥0∞) ^ (m + 1 + 1) * volume I₀ := by
            rw [pow_succ' (2⁻¹ : ℝ≥0∞) (m + 1), mul_assoc]
    let D : Option ↥F → Set ℝ := fun o ↦ Option.casesOn o (I₀ \ ⋃₀ F) fun j ↦ j.val \ ⋃₀ (S j)
    have hdiff_sub : I₀ \ ⋃₀ F' ⊆ ⋃ o : Option ↥F, D o := by
      intro x hx
      by_cases hxF : x ∈ ⋃₀ F
      · obtain ⟨J, hJF, hxJ⟩ := mem_sUnion.mp hxF
        refine mem_iUnion.mpr ⟨some ⟨J, hJF⟩, hxJ, fun hxS ↦ hx.2 ?_⟩
        rw [hsUnion_F']
        exact mem_iUnion.mpr ⟨⟨J, hJF⟩, hxS⟩
      · exact mem_iUnion.mpr ⟨none, hx.1, hxF⟩
    have hae_union : ∀ᵐ x ∂volume.restrict (⋃ o : Option ↥F, D o),
        f x - m₀ ≤ (((m + 1 : ℕ) : ℝ) + 2) * B := by
      rw [ae_restrict_iUnion_iff]
      rintro (_ | j)
      · exact hF_ae.mono fun x hx ↦ by push_cast; linarith
      · refine (hS j).2.2.2.2.mono fun x hx ↦ ?_
        dsimp only [c] at hx
        push_cast
        linarith
    exact ⟨F', hF'_count, hF'_disj, hF'_props, hF'_vol,
      ae_restrict_of_ae_restrict_of_subset hdiff_sub hae_union⟩

/-- **Discrete Dyadic John--Nirenberg Decay on $\mathrm{BLO}$ (`ℝ≥0∞` Form)**: for any nondegenerate
bounded interval `I₀`, any `f ∈ BLO(I₀)` with `0 < bloSeminormOnReal f I₀`, and any integer
`1 ≤ k`, the superlevel set `{x ∈ I₀ | (k + 1) * B < f x - essInf_{I₀} f}` has Lebesgue measure at
most `2⁻ᵏ * volume I₀`. -/
theorem volume_gt_blo_nat_mul_le {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀)
    {k : ℕ} (hk : 1 ≤ k) :
    volume {x ∈ I₀ | ((k : ℝ) + 1) * bloSeminormOnReal f I₀ <
        f x - essInf f (volume.restrict I₀)} ≤
      (2⁻¹ : ℝ≥0∞) ^ k * volume I₀ := by
  let m : ℕ := k - 1
  have hkm : m + 1 = k := Nat.sub_add_cancel hk
  obtain ⟨F, _, _, hF_props, hF_vol, hF_ae⟩ := exists_iterated_risingSun_family hI₀ hf hpos m
  have hUF_open : IsOpen (⋃₀ F) := isOpen_sUnion fun J hJ ↦ (hF_props J hJ).2.2.1
  have hae_imp : ∀ᵐ x ∂volume, x ∈ I₀ \ ⋃₀ F →
      f x - essInf f (volume.restrict I₀) ≤ ((k : ℝ) + 1) * bloSeminormOnReal f I₀ := by
    have hae' := (ae_restrict_iff' (hI₀.measurableSet.diff hUF_open.measurableSet)).mp hF_ae
    refine hae'.mono fun x hx hx_mem ↦ (hx hx_mem).trans_eq ?_
    rw [← hkm]
    push_cast
    ring
  have hae_sub : {x ∈ I₀ | ((k : ℝ) + 1) * bloSeminormOnReal f I₀ <
      f x - essInf f (volume.restrict I₀)} ≤ᵐ[volume] ⋃₀ F := by
    filter_upwards [hae_imp] with x hx hgt
    by_contra hnotMem
    linarith [hx ⟨hgt.1, hnotMem⟩, hgt.2]
  exact (measure_mono_ae hae_sub).trans (hkm ▸ hF_vol)

/-- **Discrete Dyadic John--Nirenberg Decay on $\mathrm{BLO}$ (`ℝ` Form)**: real-measure form of
`MeasureTheory.volume_gt_blo_nat_mul_le`. -/
theorem volumeReal_gt_blo_nat_mul_le {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀)
    {k : ℕ} (hk : 1 ≤ k) :
    volume.real {x ∈ I₀ | ((k : ℝ) + 1) * bloSeminormOnReal f I₀ <
        f x - essInf f (volume.restrict I₀)} ≤
      (2 : ℝ)⁻¹ ^ k * volume.real I₀ := by
  have hle := volume_gt_blo_nat_mul_le hI₀ hf hpos hk
  have hrhs_ne_top : (2⁻¹ : ℝ≥0∞) ^ k * volume I₀ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero))
      hI₀.volume_lt_top.ne
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at htoReal
  exact htoReal

/-- **Continuous Exponential John--Nirenberg Decay on $\mathrm{BLO}$**: for any nondegenerate
bounded interval `I₀`, any `f ∈ BLO(I₀)` with `0 < bloSeminormOnReal f I₀`, and any `t > 0`,
`volume.real {x ∈ I₀ | t < f x - essInf_{I₀} f} ≤ 4 * exp (-(log 2 / B) * t) * volume.real I₀`. -/
theorem volumeReal_gt_blo_le_four_mul_exp {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀)
    {t : ℝ} (ht : 0 < t) :
    volume.real {x ∈ I₀ | t < f x - essInf f (volume.restrict I₀)} ≤
      4 * Real.exp (-(Real.log 2 / bloSeminormOnReal f I₀) * t) * volume.real I₀ := by
  let B : ℝ := bloSeminormOnReal f I₀
  let m₀ : ℝ := essInf f (volume.restrict I₀)
  have htB_nn : 0 ≤ t / B := div_nonneg ht.le hpos.le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k : ℕ := ⌊t / B⌋₊
  by_cases hk : k ≤ 1
  · have htB_lt : t / B < 2 := by
      have hk2 : k < 2 := by omega
      exact_mod_cast (Nat.floor_lt htB_nn).mp hk2
    have hexp_quarter : (4 : ℝ)⁻¹ ≤ Real.exp (-(Real.log 2 / B) * t) := by
      have hquarter : (4 : ℝ)⁻¹ = Real.exp (-(2 * Real.log 2)) := by
        rw [Real.exp_neg, show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring,
          Real.exp_add, Real.exp_log zero_lt_two]
        norm_num
      rw [hquarter]
      refine Real.exp_le_exp.mpr ?_
      have hrew : -(Real.log 2 / B) * t = -(t / B) * Real.log 2 := by
        field_simp [hpos.ne']
      rw [hrew]
      nlinarith
    have h1_le : 1 ≤ 4 * Real.exp (-(Real.log 2 / B) * t) := by linarith
    have hsub_vol : volume.real {x ∈ I₀ | t < f x - m₀} ≤ volume.real I₀ :=
      measureReal_mono (sep_subset _ _) hI₀.volume_lt_top.ne
    calc volume.real {x ∈ I₀ | t < f x - m₀}
      _ ≤ 1 * volume.real I₀ := by linarith
      _ ≤ 4 * Real.exp (-(Real.log 2 / B) * t) * volume.real I₀ :=
          mul_le_mul_of_nonneg_right h1_le hI₀.volumeReal_pos.le
  · push Not at hk
    let m : ℕ := k - 1
    have hm1 : 1 ≤ m := by omega
    have hkm : m + 1 = k := by omega
    have hmB_le_t : ((m : ℝ) + 1) * B ≤ t := by
      have hk_le : (k : ℝ) ≤ t / B := Nat.floor_le htB_nn
      have hmk : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hkm
      rw [hmk]
      exact (le_div_iff₀ hpos).mp hk_le
    have hset_sub : {x ∈ I₀ | t < f x - m₀} ⊆ {x ∈ I₀ | ((m : ℝ) + 1) * B < f x - m₀} :=
      fun x hx ↦ ⟨hx.1, hmB_le_t.trans_lt hx.2⟩
    have hvol_mono : volume.real {x ∈ I₀ | t < f x - m₀} ≤
        volume.real {x ∈ I₀ | ((m : ℝ) + 1) * B < f x - m₀} :=
      measureReal_mono hset_sub ((measure_mono (sep_subset _ _)).trans_lt hI₀.volume_lt_top).ne
    have hdyadic := volumeReal_gt_blo_nat_mul_le hI₀ hf hpos hm1
    have htB_lt : t / B < (m : ℝ) + 2 := by
      have hlt_succ : t / B < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / B)
      have hmk : (k : ℝ) + 1 = (m : ℝ) + 2 := by
        rw [← hkm]
        push_cast
        ring
      linarith
    have hpow_eq : (2 : ℝ)⁻¹ ^ m = 4 * (2 : ℝ)⁻¹ ^ (m + 2) := by
      rw [pow_add]
      ring
    have hpow_le_exp : (2 : ℝ)⁻¹ ^ (m + 2) ≤ Real.exp (-(Real.log 2 / B) * t) := by
      have hinv2 : (2 : ℝ)⁻¹ = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log zero_lt_two]
      rw [hinv2, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hrew : -(Real.log 2 / B) * t = -(t / B) * Real.log 2 := by
        field_simp [hpos.ne']
      rw [hrew]
      push_cast
      nlinarith
    calc volume.real {x ∈ I₀ | t < f x - m₀}
      _ ≤ (2 : ℝ)⁻¹ ^ m * volume.real I₀ := hvol_mono.trans hdyadic
      _ = 4 * (2 : ℝ)⁻¹ ^ (m + 2) * volume.real I₀ := by rw [hpow_eq]
      _ ≤ 4 * Real.exp (-(Real.log 2 / B) * t) * volume.real I₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le_exp (by positivity))
            hI₀.volumeReal_pos.le

end JohnNirenbergDecay

/-! ### 2. Coifman--Rochberg One-Dimensional $A_1$ Exponential Integrability -/

section ExponentialIntegrability

private lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-c * t) = c⁻¹ := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ -Real.exp (-c * s) / c) (Real.exp (-c * t)) t := fun t _ ↦ by
    simpa [hc.ne'] using ((hasDerivAt_id t).const_mul c).neg.exp.neg.div_const c
  have htend : Tendsto (fun s ↦ -Real.exp (-c * s) / c) atTop (𝓝 (-0 / c)) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hc))).neg.div_const c
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) htend]
  simp [div_eq_mul_inv]

/-- For `f ∈ BLO(I₀)` on a nondegenerate bounded interval `I₀` and `α > 0`, the essential infimum
commutes with the strictly increasing continuous map `u ↦ Real.exp (α * u)`:
`essInf (fun x ↦ Real.exp (α * f x)) (volume.restrict I₀) =
  Real.exp (α * essInf f (volume.restrict I₀))`. -/
theorem essInf_exp_const_mul_of_memBLOOn {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) {α : ℝ} (hα : 0 < α) :
    essInf (fun x ↦ Real.exp (α * f x)) (volume.restrict I₀) =
      Real.exp (α * essInf f (volume.restrict I₀)) := by
  let μ : Measure ℝ := volume.restrict I₀
  let m₀ : ℝ := essInf f μ
  let u : ℝ → ℝ := fun x ↦ Real.exp (α * f x)
  have hμ : μ ≠ 0 := fun h0 ↦ hI₀.volume_pos.ne' (by
    simpa [μ] using congrArg (fun ν : Measure ℝ ↦ ν univ) h0)
  have hu_bdd : ∃ c : ℝ, ∀ᵐ x ∂μ, c ≤ u x := ⟨0, ae_of_all _ fun _ ↦ Real.exp_nonneg _⟩
  have hlo : Real.exp (α * m₀) ≤ essInf u μ := by
    rw [le_essInf_iff_ae_le hμ hu_bdd]
    exact (hf.ae_essInf_le Subset.rfl hI₀).mono fun _ hx ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hα.le)
  refine le_antisymm ?_ hlo
  have hs_pos : 0 < essInf u μ := (Real.exp_pos _).trans_le hlo
  have hlog_div : α⁻¹ * Real.log (essInf u μ) ≤ m₀ := by
    rw [le_essInf_iff_ae_le hμ (hf.bddBelow_ae_restrict Subset.rfl hI₀)]
    refine (ae_essInf_le_of_bddBelow hu_bdd).mono fun x hx ↦ ?_
    have hlog := Real.log_le_log hs_pos hx
    rw [Real.log_exp] at hlog
    calc α⁻¹ * Real.log (essInf u μ)
      _ ≤ α⁻¹ * (α * f x) := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hα.le)
      _ = f x := inv_mul_cancel_left₀ hα.ne' (f x)
  have hlog_le : Real.log (essInf u μ) ≤ α * m₀ := by
    have hmul := mul_le_mul_of_nonneg_left hlog_div hα.le
    rwa [mul_inv_cancel_left₀ hα.ne'] at hmul
  rw [← Real.exp_log hs_pos]
  exact Real.exp_le_exp.mpr hlog_le

/-- **Coifman--Rochberg One-Dimensional $A_1$ Exponential Integrability**: if `I₀` is a
nondegenerate bounded interval, `f ∈ BLO(I₀)`, and `α > 0` satisfies
`α * bloSeminormOnReal f I₀ < Real.log 2`, then `x ↦ Real.exp (α * f x)` is integrable on `I₀` and
satisfies
`(⨍ x in I₀, Real.exp (α * f x)) ≤ (1 + 4 * α * B / (Real.log 2 - α * B)) *
  essInf (fun x ↦ Real.exp (α * f x)) (volume.restrict I₀)`. -/
theorem integrableOn_and_setAverage_exp_le_of_blo {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) {α : ℝ} (hα : 0 < α)
    (hαB : α * bloSeminormOnReal f I₀ < Real.log 2) :
    IntegrableOn (fun x ↦ Real.exp (α * f x)) I₀ volume ∧
      (⨍ x in I₀, Real.exp (α * f x)) ≤
        (1 + 4 * α * bloSeminormOnReal f I₀ /
            (Real.log 2 - α * bloSeminormOnReal f I₀)) *
          essInf (fun x ↦ Real.exp (α * f x)) (volume.restrict I₀) := by
  rw [essInf_exp_const_mul_of_memBLOOn hI₀ hf hα]
  set B : ℝ := bloSeminormOnReal f I₀
  let μ : Measure ℝ := volume.restrict I₀
  set m₀ : ℝ := essInf f μ
  rcases eq_or_lt_of_le (bloSeminormOnReal_nonneg f I₀) with hB_zero | hB_pos
  · have hB0 : B = 0 := hB_zero.symm
    have hsem0 : bloSeminormOn f I₀ = 0 := by
      rw [← ofReal_bloSeminormOnReal hf]
      change ENNReal.ofReal B = 0
      rw [hB0, ENNReal.ofReal_zero]
    have hae_eq_m₀ : ∀ᵐ x ∂μ, f x = m₀ :=
      ae_eq_essInf_of_bloSeminormOn_eq_zero hsem0 Subset.rfl hI₀
    have hae_exp : (fun x ↦ Real.exp (α * f x)) =ᵐ[μ] fun _ ↦ Real.exp (α * m₀) :=
      hae_eq_m₀.mono fun x hx ↦ by dsimp only; rw [hx]
    refine ⟨(integrableOn_const hI₀.volume_lt_top.ne).congr hae_exp.symm, ?_⟩
    rw [average_congr hae_exp, setAverage_const hI₀.volume_pos.ne' hI₀.volume_lt_top.ne, hB0]
    simp
  · let β : ℝ := Real.log 2 / B
    have hα_lt_β : α < β := (lt_div_iff₀ hB_pos).mpr hαB
    have hβα_pos : 0 < β - α := sub_pos.mpr hα_lt_β
    let X : ℝ → ℝ := fun x ↦ max 0 (f x - m₀)
    have hX_meas : AEMeasurable X μ :=
      aemeasurable_const.max (hf.integrableOn.aemeasurable.sub_const m₀)
    have hX_nn : 0 ≤ᵐ[μ] X := ae_of_all _ fun _ ↦ le_max_left 0 _
    have hφ_cont : Continuous (fun t : ℝ ↦ α * Real.exp (α * t)) := by fun_prop
    have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ hX_nn hX_meas
      (fun t _ ↦ hφ_cont.intervalIntegrable 0 t)
      (ae_of_all _ fun _ ↦ mul_nonneg hα.le (Real.exp_nonneg _))
    have hprim : ∀ x : ℝ, ∫ t in (0 : ℝ)..X x, α * Real.exp (α * t) = Real.exp (α * X x) - 1 := by
      intro x
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) (X x),
          HasDerivAt (fun s ↦ Real.exp (α * s)) (α * Real.exp (α * t)) t := fun t _ ↦ by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul α).exp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hφ_cont.intervalIntegrable 0 (X x))]
      simp
    simp_rw [hprim] at hlc
    let C₀ : ℝ := 4 * α * B / (Real.log 2 - α * B)
    have hC₀_nn : 0 ≤ C₀ := div_nonneg (by positivity) (sub_nonneg.mpr hαB.le)
    have hC₀_eq : 4 * α * (β - α)⁻¹ = C₀ := by
      have hB_ne : B ≠ 0 := hB_pos.ne'
      have hden1 : Real.log 2 / B - α ≠ 0 := hβα_pos.ne'
      have hden2 : Real.log 2 - α * B ≠ 0 := (sub_pos.mpr hαB).ne'
      dsimp only [β, C₀]
      field_simp [hB_ne, hden1, hden2]
    have htail_lint : ∫⁻ x, ENNReal.ofReal (Real.exp (α * X x) - 1) ∂μ ≤
        ENNReal.ofReal (volume.real I₀ * C₀) := by
      rw [hlc]
      have hmono : ∫⁻ t in Ioi (0 : ℝ),
            μ {x : ℝ | t < X x} * ENNReal.ofReal (α * Real.exp (α * t)) ≤
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
            (4 * volume.real I₀ * α * Real.exp (-(β - α) * t)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have hset_eq : {x : ℝ | t < X x} ∩ I₀ = {x ∈ I₀ | t < f x - m₀} := by
          ext x
          simp only [mem_inter_iff, mem_ofPred_eq, X, lt_max_iff]
          exact ⟨fun ⟨h, hxI⟩ ↦ ⟨hxI, h.resolve_left (not_lt_of_gt ht)⟩,
            fun ⟨hxI, hlt⟩ ↦ ⟨Or.inr hlt, hxI⟩⟩
        have hμ_apply : μ {x : ℝ | t < X x} =
            ENNReal.ofReal (volume.real {x ∈ I₀ | t < f x - m₀}) := by
          have hlt_top : volume {x ∈ I₀ | t < f x - m₀} < ∞ :=
            (measure_mono (sep_subset _ _)).trans_lt hI₀.volume_lt_top
          rw [Measure.restrict_apply' hI₀.measurableSet, hset_eq, measureReal_def,
            ENNReal.ofReal_toReal hlt_top.ne]
        have hdecay := volumeReal_gt_blo_le_four_mul_exp hI₀ hf hB_pos ht
        rw [hμ_apply]
        calc ENNReal.ofReal (volume.real {x ∈ I₀ | t < f x - m₀}) *
              ENNReal.ofReal (α * Real.exp (α * t))
          _ ≤ ENNReal.ofReal (4 * Real.exp (-β * t) * volume.real I₀) *
                ENNReal.ofReal (α * Real.exp (α * t)) :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hdecay) bot_le
          _ = ENNReal.ofReal (4 * volume.real I₀ * α * Real.exp (-(β - α) * t)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hexp : Real.exp (-β * t) * Real.exp (α * t) = Real.exp (-(β - α) * t) := by
                rw [← Real.exp_add]
                congr 1
                ring
              calc 4 * Real.exp (-β * t) * volume.real I₀ * (α * Real.exp (α * t))
                _ = 4 * volume.real I₀ * α * (Real.exp (-β * t) * Real.exp (α * t)) := by ring
                _ = 4 * volume.real I₀ * α * Real.exp (-(β - α) * t) := by rw [hexp]
      have hint_exp : IntegrableOn (fun t : ℝ ↦ 4 * volume.real I₀ * α * Real.exp (-(β - α) * t))
          (Ioi 0) volume :=
        (exp_neg_integrableOn_Ioi 0 hβα_pos).const_mul (4 * volume.real I₀ * α)
      have hlint_eval : ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (4 * volume.real I₀ * α * Real.exp (-(β - α) * t)) =
          ENNReal.ofReal (volume.real I₀ * C₀) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
          (ae_of_all _ fun _ ↦ by positivity), integral_const_mul,
          integral_Ioi_exp_neg_mul hβα_pos]
        congr 1
        calc 4 * volume.real I₀ * α * (β - α)⁻¹
          _ = volume.real I₀ * (4 * α * (β - α)⁻¹) := by ring
          _ = volume.real I₀ * C₀ := by rw [hC₀_eq]
      exact hmono.trans_eq hlint_eval
    have hexp_split : ∀ x : ℝ, ENNReal.ofReal (Real.exp (α * X x)) =
        ENNReal.ofReal (Real.exp (α * X x) - 1) + 1 := fun x ↦ by
      have h1le : 1 ≤ Real.exp (α * X x) :=
        Real.one_le_exp (mul_nonneg hα.le (le_max_left 0 _))
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr h1le) zero_le_one,
        sub_add_cancel]
    have hlint_X : ∫⁻ x, ENNReal.ofReal (Real.exp (α * X x)) ∂μ ≤
        ENNReal.ofReal (volume.real I₀ * (1 + C₀)) := by
      simp_rw [hexp_split]
      rw [lintegral_add_right _ measurable_const]
      have hconst : ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ = ENNReal.ofReal (volume.real I₀) := by
        simp [μ, measureReal_def, ENNReal.ofReal_toReal hI₀.volume_lt_top.ne]
      rw [hconst]
      calc (∫⁻ x, ENNReal.ofReal (Real.exp (α * X x) - 1) ∂μ) + ENNReal.ofReal (volume.real I₀)
        _ ≤ ENNReal.ofReal (volume.real I₀ * C₀) + ENNReal.ofReal (volume.real I₀) :=
            add_le_add_left htail_lint _
        _ = ENNReal.ofReal (volume.real I₀ * (1 + C₀)) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hI₀.volumeReal_pos.le hC₀_nn)
              hI₀.volumeReal_pos.le]
            congr 1
            ring
    have hX_int : Integrable (fun x ↦ Real.exp (α * X x)) μ := by
      refine ⟨Real.continuous_exp.comp_aestronglyMeasurable
        (hX_meas.const_mul α).aestronglyMeasurable, ?_⟩
      have hfin : (∫⁻ x, ‖Real.exp (α * X x)‖ₑ ∂μ) =
          ∫⁻ x, ENNReal.ofReal (Real.exp (α * X x)) ∂μ :=
        lintegral_congr fun _ ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [hasFiniteIntegral_def, hfin]
      exact hlint_X.trans_lt ENNReal.ofReal_lt_top
    have hae_X : (fun x ↦ Real.exp (α * X x)) =ᵐ[μ] fun x ↦ Real.exp (α * (f x - m₀)) :=
      (hf.ae_essInf_le Subset.rfl hI₀).mono fun x hx ↦ by
        dsimp only [X]
        rw [max_eq_right (sub_nonneg.mpr hx)]
    have hsub_int : IntegrableOn (fun x ↦ Real.exp (α * (f x - m₀))) I₀ volume :=
      hX_int.congr hae_X
    have hexp_f_eq : (fun x ↦ Real.exp (α * f x)) =
        fun x ↦ Real.exp (α * m₀) * Real.exp (α * (f x - m₀)) := by
      ext x
      rw [← Real.exp_add]
      congr 1
      ring
    have hf_exp_int : IntegrableOn (fun x ↦ Real.exp (α * f x)) I₀ volume := by
      rw [hexp_f_eq]
      exact hsub_int.const_mul (Real.exp (α * m₀))
    refine ⟨hf_exp_int, ?_⟩
    have hint_sub_le : ∫ x in I₀, Real.exp (α * (f x - m₀)) ≤ volume.real I₀ * (1 + C₀) := by
      rw [← integral_congr_ae hae_X,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          hX_int.aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_X).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hI₀.volumeReal_pos.le (by positivity)))
    have havg_sub_le : (⨍ x in I₀, Real.exp (α * (f x - m₀))) ≤ 1 + C₀ := by
      rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hI₀.volumeReal_pos]
      exact hint_sub_le
    have havg_eq : (⨍ x in I₀, Real.exp (α * f x)) =
        (⨍ x in I₀, Real.exp (α * (f x - m₀))) * Real.exp (α * m₀) := by
      rw [hexp_f_eq, setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [havg_eq]
    exact mul_le_mul_of_nonneg_right havg_sub_le (Real.exp_nonneg _)

end ExponentialIntegrability

/-! ### 3. Concrete Step-Indicator Witness on `(0, 1)` -/

section Witness

/-- Concrete non-vacuity witness on `(0, 1)`: the step indicator
`f = (Ioo 0 (1 / 2)).indicator 1` belongs to `BLO(Ioo 0 1)` with strictly positive real seminorm
`1 / 2 ≤ bloSeminormOnReal f (Ioo 0 1) ≤ 1`, simultaneously instantiating both the positive-seminorm
exponential tail bound (`MeasureTheory.volumeReal_gt_blo_le_four_mul_exp`) and the subcritical
Coifman--Rochberg $A_1$ exponential integrability bound
(`MeasureTheory.integrableOn_and_setAverage_exp_le_of_blo`) at `α = Real.log 2 / 2`. -/
theorem indicator_Ioo_zero_half_blo_johnNirenberg_witness :
    let I₀ : Set ℝ := Ioo 0 1
    let f : ℝ → ℝ := (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))
    let α : ℝ := Real.log 2 / 2
    MemBLOOn f I₀ ∧
      1 / 2 ≤ bloSeminormOnReal f I₀ ∧
      bloSeminormOnReal f I₀ ≤ 1 ∧
      volume.real {x ∈ I₀ | (1 : ℝ) < f x - essInf f (volume.restrict I₀)} ≤
        4 * Real.exp (-(Real.log 2 / bloSeminormOnReal f I₀) * 1) * volume.real I₀ ∧
      IntegrableOn (fun x ↦ Real.exp (α * f x)) I₀ volume ∧
      (⨍ x in I₀, Real.exp (α * f x)) ≤
        (1 + 4 * α * bloSeminormOnReal f I₀ /
            (Real.log 2 - α * bloSeminormOnReal f I₀)) *
          essInf (fun x ↦ Real.exp (α * f x)) (volume.restrict I₀) := by
  let I₀ : Set ℝ := Ioo 0 1
  let f : ℝ → ℝ := (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))
  let α : ℝ := Real.log 2 / 2
  have hI₀ : IsBoundedInterval I₀ := isBoundedInterval_Ioo zero_lt_one
  have hf_int : IntegrableOn f I₀ volume :=
    (integrableOn_const hI₀.volume_lt_top.ne).indicator measurableSet_Ioo
  have hf_bounds : ∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1 := fun x ↦ by
    dsimp only [f]
    by_cases hx : x ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [indicator_of_mem hx]; norm_num
    · rw [indicator_of_notMem hx]; norm_num
  obtain ⟨hf_blo, hblo_le_one_enn⟩ := memBLOOn_of_forall_setAverage_sub_essInf_le hf_int zero_le_one
    fun I hsub hI ↦ by
      have hbdd : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict I, m ≤ f x :=
        ⟨0, ae_of_all _ fun x ↦ (hf_bounds x).1⟩
      have hμI : volume.restrict I ≠ 0 := fun h0 ↦ hI.volume_pos.ne' (by
        simpa using congrArg (fun ν : Measure ℝ ↦ ν univ) h0)
      have hess_nn : 0 ≤ essInf f (volume.restrict I) :=
        (le_essInf_iff_ae_le hμI hbdd).mpr (ae_of_all _ fun x ↦ (hf_bounds x).1)
      have hint_le : ∫ x in I, f x ≤ ∫ x in I, (1 : ℝ) :=
        integral_mono_ae (hf_int.mono_set hsub) (integrableOn_const hI.volume_lt_top.ne)
          (ae_of_all _ fun x ↦ (hf_bounds x).2)
      rw [setIntegral_const, smul_eq_mul, mul_one] at hint_le
      have havg_le : ⨍ x in I, f x ≤ 1 := by
        rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hI.volumeReal_pos, mul_one]
        exact hint_le
      exact ⟨hbdd, by linarith⟩
  have hblo_le_one : bloSeminormOnReal f I₀ ≤ 1 := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hblo_le_one_enn
    rwa [ENNReal.toReal_ofReal zero_le_one, ← bloSeminormOnReal_def] at hle
  have hsub_half : Ioo (0 : ℝ) (1 / 2) ⊆ I₀ := Ioo_subset_Ioo le_rfl (by norm_num)
  have hsub_upper : Ioo (1 / 2 : ℝ) 1 ⊆ I₀ := Ioo_subset_Ioo (by norm_num) le_rfl
  have hvol_I₀ : volume.real I₀ = 1 := by
    rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  have havg_I₀ : ⨍ x in I₀, f x = 1 / 2 := by
    rw [setAverage_eq, hvol_I₀, inv_one, one_smul, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr hsub_half, setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have hess_I₀ : essInf f (volume.restrict I₀) = 0 := by
    have hμ₀ : volume.restrict I₀ ≠ 0 := fun h0 ↦ hI₀.volume_pos.ne' (by
      simpa using congrArg (fun ν : Measure ℝ ↦ ν univ) h0)
    have hnn : 0 ≤ essInf f (volume.restrict I₀) :=
      (le_essInf_iff_ae_le hμ₀ (hf_blo.bddBelow_ae_restrict Subset.rfl hI₀)).mpr
        (ae_of_all _ fun x ↦ (hf_bounds x).1)
    have hI_up : IsBoundedInterval (Ioo (1 / 2 : ℝ) 1) := isBoundedInterval_Ioo (by norm_num)
    have hμ_up : volume.restrict (Ioo (1 / 2 : ℝ) 1) ≠ 0 := fun h0 ↦ hI_up.volume_pos.ne' (by
      simpa using congrArg (fun ν : Measure ℝ ↦ ν univ) h0)
    have hae_zero : f =ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)] fun _ ↦ (0 : ℝ) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        indicator_of_notMem (fun hx' ↦ by linarith [hx.1, hx'.2]) _
    have hess_up : essInf f (volume.restrict (Ioo (1 / 2 : ℝ) 1)) = 0 := by
      rw [essInf_congr_ae hae_zero, essInf_const 0 hμ_up]
    have hle_up : essInf f (volume.restrict I₀) ≤ essInf f (volume.restrict (Ioo (1 / 2 : ℝ) 1)) :=
      essInf_mono_subset hsub_upper hI_up.volume_pos.ne'
        (hf_blo.bddBelow_ae_restrict Subset.rfl hI₀)
    linarith
  have hhalf_le_blo : 1 / 2 ≤ bloSeminormOnReal f I₀ := by
    have hosc := hf_blo.setAverage_sub_essInf_le Subset.rfl hI₀
    linarith [havg_I₀, hess_I₀]
  have hB_pos : 0 < bloSeminormOnReal f I₀ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hα_pos : 0 < α := half_pos hlog2_pos
  have hαB : α * bloSeminormOnReal f I₀ < Real.log 2 := by
    dsimp only [α]
    nlinarith
  obtain ⟨hint_exp, havg_exp⟩ := integrableOn_and_setAverage_exp_le_of_blo hI₀ hf_blo hα_pos hαB
  exact ⟨hf_blo, hhalf_le_blo, hblo_le_one,
    volumeReal_gt_blo_le_four_mul_exp hI₀ hf_blo hB_pos zero_lt_one, hint_exp, havg_exp⟩

end Witness

end MeasureTheory
