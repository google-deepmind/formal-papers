module

public import PaperLib.Probability.RandomMatrix.GordonSmooth

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gordon's Min-Max Gaussian Comparison Inequality and Slepian's Lemma

This file proves Gordon's (1985) min-max Gaussian comparison theorem for finite-index centered
Gaussian processes, derives tail-probability, Lebesgue-integral, Bochner-integral, and exponential
comparison corollaries, deduces Slepian's lemma (for both `sup` and `inf`) as the one-row / signed
specializations, and provides concrete strict-inequality and sharpness examples.

## Main declarations

* `ProbabilityTheory.measure_inf_sup_ge_le_of_gordon`:
  Gordon's tail comparison `P(inf_i sup_j X_{ij} ≥ t) ≤ P(inf_i sup_j Y_{ij} ≥ t)`.
* `ProbabilityTheory.measure_inf_sup_gt_le_of_gordon`:
  strict-threshold tail comparison `P(inf_i sup_j X_{ij} > t) ≤ P(inf_i sup_j Y_{ij} > t)`.
* `ProbabilityTheory.lintegral_inf_sup_comp_le_of_gordon`:
  Lebesgue-integral comparison for monotone `ψ : ℝ → ℝ≥0∞`.
* `ProbabilityTheory.integral_inf_sup_comp_le_of_gordon`:
  Bochner-integral comparison for monotone `ψ : ℝ → ℝ`.
* `ProbabilityTheory.integral_sup_inf_comp_ge_of_gordon_antitone`:
  Bochner-integral comparison for antitone `ψ : ℝ → ℝ`.
* `ProbabilityTheory.integral_inf_sup_le_of_gordon`,
  `ProbabilityTheory.integral_sup_inf_ge_of_gordon`,
  `ProbabilityTheory.integral_sup_inf_exp_neg_ge_of_gordon`:
  unconditional identity and exponential-moment Gordon comparisons.
* `ProbabilityTheory.measure_sup_ge_of_slepian`,
  `ProbabilityTheory.integral_sup_comp_ge_of_slepian`,
  `ProbabilityTheory.integral_inf_comp_le_of_slepian`,
  `ProbabilityTheory.integral_sup_ge_of_slepian`,
  `ProbabilityTheory.integral_inf_le_of_slepian`,
  `ProbabilityTheory.integral_sup_exp_ge_of_slepian`:
  Slepian's tail, monotone-function, identity, and exponential comparisons.
* `ProbabilityTheory.exists_fin_two_gordon_strict_witness`,
  `ProbabilityTheory.exists_gordon_counterexample_diag_only`:
  strict-inequality and diagonal-variance-sharpness examples.

## References

* Mihailo Stojnic, *An RDT based approach to large deviations of Wishart and Wigner matrices
  spectral edges*, arXiv:2606.25501 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Gordon's min-max Gaussian comparison theorem and integral corollaries -/

section GordonComparison

private lemma integrable_abs_eval_pi_gaussianReal' {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr (integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussianReal' {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal' a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private lemma neg_inf'_eq_sup'_neg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    -(s.inf' hs f) = s.sup' hs fun i ↦ -(f i) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun i hi ↦ neg_le_neg (Finset.inf'_le f hi))
  rw [neg_le]
  exact Finset.le_inf' hs _ fun i hi ↦ neg_le.mp (Finset.le_sup' (fun j ↦ -(f j)) hi)

private lemma neg_sup'_eq_inf'_neg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    -(s.sup' hs f) = s.inf' hs fun i ↦ -(f i) := by
  refine le_antisymm (Finset.le_inf' hs _ fun i hi ↦ neg_le_neg (Finset.le_sup' f hi)) ?_
  rw [le_neg]
  exact Finset.sup'_le hs _ fun i hi ↦ le_neg.mp (Finset.inf'_le (fun j ↦ -(f j)) hi)

private lemma infSup_neg_eq_neg_supInf {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (z : I → J → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ -(z i j)) =
      -(Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ z i j) := by
  have hrow (i : I) :
      (Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ -(z i j)) =
        -(Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ z i j) :=
    (neg_inf'_eq_sup'_neg Finset.univ Finset.univ_nonempty (z i)).symm
  simp_rw [hrow]
  exact (neg_sup'_eq_inf'_neg Finset.univ Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ z i j)).symm

private lemma measurable_infSup_linear {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι] (C : I → J → ι → ℝ) :
    Measurable fun g : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι, C i j a * g a :=
  (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
    Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop).measurable

private lemma integrable_infSup_linear_pi_gaussianReal {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι] (C : I → J → ι → ℝ) :
    Integrable (fun g : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι, C i j a * g a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_abs_linear_pi_gaussianReal' (C i j)).mono'
    (measurable_infSup_linear C).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι, C i j a * g a)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : J ↦ ∑ a : ι, C i₀ j a * g a)
  rw [hi₀, hj₀]
  exact (Finset.single_le_sum (f := fun j ↦ |∑ a : ι, C i₀ j a * g a|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j₀)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j : J, |∑ a : ι, C i j a * g a|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))

private lemma integrable_exp_mul_linear_pi_gaussianReal {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (c : ℝ) :
    Integrable (fun g : ι → ℝ ↦ Real.exp (c * ∑ a : ι, v a * g a))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmeas : ∀ a : ι, Measurable (fun g : ι → ℝ ↦ v a * g a) := fun a ↦
    measurable_const.mul (measurable_pi_apply a)
  have hind : iIndepFun (fun a (g : ι → ℝ) ↦ v a * g a) μ :=
    (iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1) (X := fun _ t ↦ t)
      (fun _ ↦ aemeasurable_id)).comp (fun a t ↦ v a * t) (fun _ ↦ by fun_prop)
  have hint_coord (a : ι) (_ : a ∈ Finset.univ) :
      Integrable (fun g : ι → ℝ ↦ Real.exp (c * (v a * g a))) μ := by
    have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a
    have hcomp : (fun g : ι → ℝ ↦ Real.exp (c * (v a * g a))) =
        (fun x : ℝ ↦ Real.exp ((c * v a) * x)) ∘ (fun g ↦ g a) := by
      funext g; simp [mul_assoc]
    rw [hcomp]
    exact (hmp.integrable_comp (by fun_prop)).mpr (integrable_exp_mul_gaussianReal (c * v a))
  have hsum := hind.integrable_exp_mul_sum (t := c) hmeas hint_coord
  refine hsum.congr (ae_of_all _ fun g ↦ ?_)
  simp [Finset.sum_apply]

private lemma integrable_supInf_exp_neg_pi_gaussianReal {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι] (C : I → J → ι → ℝ) (c : ℝ) :
    Integrable (fun g : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : J ↦
          Real.exp (-c * ∑ a : ι, C i j a * g a))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hmeas : Measurable (fun g : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
      Finset.univ.inf' Finset.univ_nonempty fun j : J ↦
        Real.exp (-c * ∑ a : ι, C i j a * g a)) :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop).measurable
  refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_exp_mul_linear_pi_gaussianReal (C i j) (-c)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : I ↦ Finset.univ.inf' Finset.univ_nonempty fun j : J ↦
        Real.exp (-c * ∑ a : ι, C i j a * g a))
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : J ↦ Real.exp (-c * ∑ a : ι, C i₀ j a * g a))
    rw [hi₀, hj₀]
    exact (Finset.single_le_sum (f := fun j ↦ Real.exp (-c * ∑ a : ι, C i₀ j a * g a))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j : J, Real.exp (-c * ∑ a : ι, C i j a * g a))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))
  · exact Finset.le_sup'_of_le (fun i : I ↦ Finset.univ.inf' Finset.univ_nonempty fun j : J ↦
        Real.exp (-c * ∑ a : ι, C i j a * g a))
      (Finset.mem_univ (Classical.arbitrary I))
      (Finset.le_inf' _ _ fun j _ ↦ (Real.exp_pos _).le)

private lemma inf'_sup'_comp_of_monotone {I J α β : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [LinearOrder α] [LinearOrder β]
    {ψ : α → β} (hψ : Monotone ψ) (z : I → J → α) :
    (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ψ (z i j)) =
      ψ (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ z i j) := by
  have hsup (i : I) : (Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ψ (z i j)) =
      ψ (Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ z i j) :=
    (Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty ψ (fun x y ↦ hψ.map_sup x y)).symm
  simp_rw [hsup]
  exact (Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty ψ (fun x y ↦ hψ.map_inf x y)).symm

private lemma sup'_inf'_comp_of_antitone {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {ψ : ℝ → ℝ} (hψ : Antitone ψ) (z : I → J → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
      Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ψ (z i j)) =
      ψ (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ z i j) := by
  have hneg_mono : Monotone fun x : ℝ ↦ -(ψ x) := fun _ _ hab ↦ neg_le_neg (hψ hab)
  have hcomp := inf'_sup'_comp_of_monotone hneg_mono z
  have hsup (i : I) :
      (Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ -(ψ (z i j))) =
        -(Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ψ (z i j)) :=
    (neg_inf'_eq_sup'_neg Finset.univ Finset.univ_nonempty (fun j : J ↦ ψ (z i j))).symm
  have hinf :
      (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        -(Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ψ (z i j))) =
        -(Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ψ (z i j)) :=
    (neg_sup'_eq_inf'_neg Finset.univ Finset.univ_nonempty
      (fun i : I ↦ Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ψ (z i j))).symm
  simp_rw [hsup] at hcomp
  rw [hinf] at hcomp
  exact neg_inj.mp hcomp

private lemma measure_monotone_comp_le {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Preorder γ]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν]
    {U : α → ℝ} {V : β → ℝ} {ψ : ℝ → γ} (hψ : Monotone ψ)
    (htail : ∀ t : ℝ, μ {x | t ≤ U x} ≤ ν {y | t ≤ V y})
    (htail_gt : ∀ t : ℝ, μ {x | t < U x} ≤ ν {y | t < V y})
    (r : γ) :
    μ {x | r ≤ ψ (U x)} ≤ ν {y | r ≤ ψ (V y)} := by
  let S : Set ℝ := {u | r ≤ ψ u}
  by_cases hS : S = ∅
  · have hL : {x | r ≤ ψ (U x)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx ↦ Set.eq_empty_iff_forall_notMem.mp hS (U x) hx
    rw [hL, measure_empty]
    exact bot_le
  · by_cases hS_univ : S = Set.univ
    · have hL : {x | r ≤ ψ (U x)} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        change U x ∈ S
        rw [hS_univ]; trivial
      have hR : {y | r ≤ ψ (V y)} = Set.univ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        change V y ∈ S
        rw [hS_univ]; trivial
      rw [hL, hR, measure_univ, measure_univ]
    · have hne : S.Nonempty := Set.ne_empty_iff_nonempty.mp hS
      have hnot : (Sᶜ).Nonempty := Set.ne_empty_iff_nonempty.mp fun hc ↦ hS_univ
        (Set.compl_empty_iff.mp hc)
      obtain ⟨u₀, hu₀⟩ := hnot
      have hbdd : BddBelow S := ⟨u₀, fun u hu ↦ by
        by_contra! hlt
        exact hu₀ (hu.trans (hψ hlt.le))⟩
      set s₀ : ℝ := sInf S
      by_cases hs₀_mem : s₀ ∈ S
      · have hL : {x | r ≤ ψ (U x)} = {x | s₀ ≤ U x} := by
          ext x
          simp only [Set.mem_ofPred_eq]
          exact ⟨fun hx ↦ csInf_le hbdd hx, fun hx ↦ hs₀_mem.trans (hψ hx)⟩
        have hR : {y | r ≤ ψ (V y)} = {y | s₀ ≤ V y} := by
          ext y
          simp only [Set.mem_ofPred_eq]
          exact ⟨fun hy ↦ csInf_le hbdd hy, fun hy ↦ hs₀_mem.trans (hψ hy)⟩
        rw [hL, hR]
        exact htail s₀
      · have hL : {x | r ≤ ψ (U x)} = {x | s₀ < U x} := by
          ext x
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hx
            rcases eq_or_lt_of_le (csInf_le hbdd hx) with h | h
            · have hs' : s₀ ∈ S := by change sInf S ∈ S; rw [h]; exact hx
              exact absurd hs' hs₀_mem
            · exact h
          · intro hlt
            obtain ⟨w, hwS, hwu⟩ := exists_lt_of_csInf_lt hne hlt
            exact hwS.trans (hψ hwu.le)
        have hR : {y | r ≤ ψ (V y)} = {y | s₀ < V y} := by
          ext y
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hy
            rcases eq_or_lt_of_le (csInf_le hbdd hy) with h | h
            · have hs' : s₀ ∈ S := by change sInf S ∈ S; rw [h]; exact hy
              exact absurd hs' hs₀_mem
            · exact h
          · intro hlt
            obtain ⟨w, hwS, hwu⟩ := exists_lt_of_csInf_lt hne hlt
            exact hwS.trans (hψ hwu.le)
        rw [hL, hR]
        exact htail_gt s₀

private lemma iSup_min_natCast {γ : Type*} (f : γ → ℝ≥0∞) :
    (⨆ N : ℕ, fun x ↦ min (f x) (N : ℝ≥0∞)) = f := by
  funext x
  simp only [iSup_apply]
  refine le_antisymm (iSup_le fun N ↦ min_le_left _ _) ?_
  rcases eq_or_ne (f x) ⊤ with htop | hne
  · rw [htop]
    simp_rw [min_eq_right le_top]
    exact ENNReal.iSup_natCast.symm.le
  · obtain ⟨N, hN⟩ := exists_nat_ge (f x).toReal
    have hfx : f x ≤ (N : ℝ≥0∞) := by
      simpa [ENNReal.ofReal_toReal hne] using ENNReal.ofReal_le_ofReal hN
    exact le_iSup_of_le N (le_min le_rfl hfx)

private lemma lintegral_monotone_comp_le {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν]
    {U : α → ℝ} {V : β → ℝ} (hU : Measurable U) (hV : Measurable V)
    {ψ : ℝ → ℝ≥0∞} (hψ : Monotone ψ) (hψ_meas : Measurable ψ)
    (htail : ∀ t : ℝ, μ {x | t ≤ U x} ≤ ν {y | t ≤ V y})
    (htail_gt : ∀ t : ℝ, μ {x | t < U x} ≤ ν {y | t < V y}) :
    ∫⁻ x, ψ (U x) ∂μ ≤ ∫⁻ y, ψ (V y) ∂ν := by
  have htrunc (N : ℕ) : ∫⁻ x, min (ψ (U x)) N ∂μ ≤ ∫⁻ y, min (ψ (V y)) N ∂ν := by
    let fN : α → ℝ := fun x ↦ (min (ψ (U x)) N).toReal
    let gN : β → ℝ := fun y ↦ (min (ψ (V y)) N).toReal
    have hfN_meas : Measurable fN := ((hψ_meas.comp hU).min measurable_const).ennreal_toReal
    have hgN_meas : Measurable gN := ((hψ_meas.comp hV).min measurable_const).ennreal_toReal
    have hfN_eq (x : α) : ENNReal.ofReal (fN x) = min (ψ (U x)) N :=
      ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top N)).ne
    have hgN_eq (y : β) : ENNReal.ofReal (gN y) = min (ψ (V y)) N :=
      ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top N)).ne
    simp_rw [← hfN_eq, ← hgN_eq]
    rw [lintegral_eq_lintegral_meas_le μ (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
        hfN_meas.aemeasurable,
      lintegral_eq_lintegral_meas_le ν (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
        hgN_meas.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioi fun r _ ↦ ?_
    have hL : {x | r ≤ fN x} = {x | ENNReal.ofReal r ≤ min (ψ (U x)) N} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, hfN_eq]
    have hR : {y | r ≤ gN y} = {y | ENNReal.ofReal r ≤ min (ψ (V y)) N} := by
      ext y
      simp only [Set.mem_ofPred_eq]
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, hgN_eq]
    rw [hL, hR]
    by_cases hrN : ENNReal.ofReal r ≤ (N : ℝ≥0∞)
    · have hL' : {x | ENNReal.ofReal r ≤ min (ψ (U x)) N} = {x | ENNReal.ofReal r ≤ ψ (U x)} := by
        ext x; simp [le_min_iff, hrN]
      have hR' : {y | ENNReal.ofReal r ≤ min (ψ (V y)) N} = {y | ENNReal.ofReal r ≤ ψ (V y)} := by
        ext y; simp [le_min_iff, hrN]
      rw [hL', hR']
      exact measure_monotone_comp_le hψ htail htail_gt (ENNReal.ofReal r)
    · have hL' : {x | ENNReal.ofReal r ≤ min (ψ (U x)) N} = ∅ := by
        ext x; simp [le_min_iff, hrN]
      rw [hL', measure_empty]
      exact bot_le
  have hmonoX : Monotone (fun N : ℕ ↦ fun x ↦ min (ψ (U x)) (N : ℝ≥0∞)) :=
    fun _ _ hab _ ↦ min_le_min_left _ (Nat.cast_le.mpr hab)
  have hmonoY : Monotone (fun N : ℕ ↦ fun y ↦ min (ψ (V y)) (N : ℝ≥0∞)) :=
    fun _ _ hab _ ↦ min_le_min_left _ (Nat.cast_le.mpr hab)
  have hsupX : ∫⁻ x, ψ (U x) ∂μ = ⨆ N : ℕ, ∫⁻ x, min (ψ (U x)) (N : ℝ≥0∞) ∂μ := by
    calc ∫⁻ x, ψ (U x) ∂μ
        = ∫⁻ x, ⨆ N : ℕ, min (ψ (U x)) (N : ℝ≥0∞) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          simpa only [iSup_apply] using (congrFun (iSup_min_natCast (fun x ↦ ψ (U x))) x).symm
      _ = ⨆ N : ℕ, ∫⁻ x, min (ψ (U x)) (N : ℝ≥0∞) ∂μ :=
          lintegral_iSup (fun N ↦ (hψ_meas.comp hU).min measurable_const) hmonoX
  have hsupY : ∫⁻ y, ψ (V y) ∂ν = ⨆ N : ℕ, ∫⁻ y, min (ψ (V y)) (N : ℝ≥0∞) ∂ν := by
    calc ∫⁻ y, ψ (V y) ∂ν
        = ∫⁻ y, ⨆ N : ℕ, min (ψ (V y)) (N : ℝ≥0∞) ∂ν := by
          refine lintegral_congr fun y ↦ ?_
          simpa only [iSup_apply] using (congrFun (iSup_min_natCast (fun y ↦ ψ (V y))) y).symm
      _ = ⨆ N : ℕ, ∫⁻ y, min (ψ (V y)) (N : ℝ≥0∞) ∂ν :=
          lintegral_iSup (fun N ↦ (hψ_meas.comp hV).min measurable_const) hmonoY
  rw [hsupX, hsupY]
  exact iSup_le fun N ↦ (htrunc N).trans
    (le_iSup (fun M : ℕ ↦ ∫⁻ y, min (ψ (V y)) (M : ℝ≥0∞) ∂ν) N)

private lemma tendsto_integral_max_neg {γ : Type*} [MeasurableSpace γ] (ρ : Measure γ)
    [IsProbabilityMeasure ρ] (W : γ → ℝ) (hWm : Measurable W) (hWi : Integrable W ρ) :
    Filter.Tendsto (fun n : ℕ ↦ ∫ z, max (W z) (-(n : ℝ)) ∂ρ) Filter.atTop
      (𝓝 (∫ z, W z ∂ρ)) := by
  refine tendsto_integral_of_dominated_convergence (bound := fun z ↦ |W z| + 1)
    (fun n ↦ (hWm.max measurable_const).aestronglyMeasurable) (hWi.abs.add (integrable_const 1))
    (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
  · rw [Real.norm_eq_abs, abs_le]
    rcases le_total (W z) (-(n : ℝ)) with h | h
    · rw [max_eq_right h]
      have hn0 : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
      constructor <;> linarith [neg_abs_le (W z), abs_nonneg (W z)]
    · rw [max_eq_left h]
      constructor <;> linarith [neg_abs_le (W z), le_abs_self (W z)]
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (-W z)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hn' : -(n : ℝ) ≤ W z := by
      have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact (max_eq_left hn').symm

private lemma integral_le_integral_of_meas_ge_le {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν]
    {U : α → ℝ} {V : β → ℝ} (hU_meas : Measurable U) (hV_meas : Measurable V)
    (hU_int : Integrable U μ) (hV_int : Integrable V ν)
    (htail : ∀ t : ℝ, μ {x | t ≤ U x} ≤ ν {y | t ≤ V y}) :
    ∫ x, U x ∂μ ≤ ∫ y, V y ∂ν := by
  have hnonneg_case {U₀ : α → ℝ} {V₀ : β → ℝ} (hU₀m : Measurable U₀) (hV₀m : Measurable V₀)
      (hU₀n : 0 ≤ U₀) (hV₀n : 0 ≤ V₀) (hU₀i : Integrable U₀ μ) (hV₀i : Integrable V₀ ν)
      (ht₀ : ∀ t : ℝ, μ {x | t ≤ U₀ x} ≤ ν {y | t ≤ V₀ y}) :
      ∫ x, U₀ x ∂μ ≤ ∫ y, V₀ y ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hU₀n) hU₀m.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hV₀n) hV₀m.aestronglyMeasurable]
    have hle : ∫⁻ x, ENNReal.ofReal (U₀ x) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (V₀ y) ∂ν := by
      rw [lintegral_eq_lintegral_meas_le μ (ae_of_all _ hU₀n) hU₀m.aemeasurable,
        lintegral_eq_lintegral_meas_le ν (ae_of_all _ hV₀n) hV₀m.aemeasurable]
      exact lintegral_mono fun t ↦ ht₀ t
    exact ENNReal.toReal_mono hV₀i.lintegral_lt_top.ne hle
  have hpos_trunc (M : ℝ) : ∫ x, max (U x) (-M) ∂μ ≤ ∫ y, max (V y) (-M) ∂ν := by
    let Uₘ : α → ℝ := fun x ↦ max (U x + M) 0
    let Vₘ : β → ℝ := fun y ↦ max (V y + M) 0
    have hUₘi : Integrable Uₘ μ := (hU_int.add (integrable_const M)).pos_part
    have hVₘi : Integrable Vₘ ν := (hV_int.add (integrable_const M)).pos_part
    have htₘ (t : ℝ) : μ {x | t ≤ Uₘ x} ≤ ν {y | t ≤ Vₘ y} := by
      by_cases ht : t ≤ 0
      · have hL : {x | t ≤ Uₘ x} = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun x ↦ ht.trans (le_max_right _ _)
        have hR : {y | t ≤ Vₘ y} = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun y ↦ ht.trans (le_max_right _ _)
        rw [hL, hR, measure_univ, measure_univ]
      · push Not at ht
        have hL : {x | t ≤ Uₘ x} = {x | t - M ≤ U x} := by
          ext x
          simp only [Set.mem_ofPred_eq, Uₘ, le_max_iff]
          exact ⟨fun h ↦ h.elim (fun h' ↦ by linarith) (fun h' ↦ absurd h' (not_le.mpr ht)),
            fun h ↦ Or.inl (by linarith)⟩
        have hR : {y | t ≤ Vₘ y} = {y | t - M ≤ V y} := by
          ext y
          simp only [Set.mem_ofPred_eq, Vₘ, le_max_iff]
          exact ⟨fun h ↦ h.elim (fun h' ↦ by linarith) (fun h' ↦ absurd h' (not_le.mpr ht)),
            fun h ↦ Or.inl (by linarith)⟩
        rw [hL, hR]
        exact htail (t - M)
    have hle := hnonneg_case ((hU_meas.add_const M).max measurable_const)
      ((hV_meas.add_const M).max measurable_const) (fun x ↦ le_max_right _ _)
      (fun y ↦ le_max_right _ _) hUₘi hVₘi htₘ
    have hU_sub : (fun x ↦ max (U x) (-M)) = fun x ↦ Uₘ x - M := by
      funext x
      rcases le_total (U x + M) 0 with h | h
      · have h' : U x ≤ -M := by linarith
        simp [Uₘ, h, h']
      · have h' : -M ≤ U x := by linarith
        simp [Uₘ, h, h']
    have hV_sub : (fun y ↦ max (V y) (-M)) = fun y ↦ Vₘ y - M := by
      funext y
      rcases le_total (V y + M) 0 with h | h
      · have h' : V y ≤ -M := by linarith
        simp [Vₘ, h, h']
      · have h' : -M ≤ V y := by linarith
        simp [Vₘ, h, h']
    rw [hU_sub, hV_sub, integral_sub hUₘi (integrable_const M),
      integral_sub hVₘi (integrable_const M), integral_const, integral_const, probReal_univ,
      probReal_univ, smul_eq_mul, one_mul]
    exact sub_le_sub_right hle M
  have ht1 := tendsto_integral_max_neg μ U hU_meas hU_int
  have ht2 := tendsto_integral_max_neg ν V hV_meas hV_int
  exact le_of_tendsto_of_tendsto ht1 ht2
    (Filter.Eventually.of_forall fun n : ℕ ↦ hpos_trunc (n : ℝ))

/-- **Gordon's min-max Gaussian comparison inequality (tail probability, `≥ t`).** If centered
Gaussian arrays `X i j = ∑ a, A i j a * g a` and `Y i j = ∑ b, B i j b * h b` have equal
diagonal variances (`hdiag`), smaller-or-equal within-row covariances for `Y` (`hsame`), and
smaller-or-equal cross-row covariances for `X` (`hdiff`), then for every `t : ℝ`,
`P(inf_i sup_j X i j ≥ t) ≤ P(inf_i sup_j Y i j ≥ t)`. -/
theorem measure_inf_sup_ge_le_of_gordon
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j l, ∑ b : ι₂, B i j b * B i l b ≤ ∑ a : ι₁, A i j a * A i l a)
    (hdiff : ∀ i l j k, i ≠ l → ∑ a : ι₁, A i j a * A l k a ≤ ∑ b : ι₂, B i j b * B l k b)
    (t : ℝ) :
    (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1)
        {g | t ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a} ≤
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)
        {h | t ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b} := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : (ι₁ → ℝ) → I → J → ℝ := fun g i j ↦ ∑ a : ι₁, A i j a * g a
  let Y : (ι₂ → ℝ) → I → J → ℝ := fun h i j ↦ ∑ b : ι₂, B i j b * h b
  let uX : (ι₁ → ℝ) → ℝ := fun g ↦
    Finset.univ.inf' Finset.univ_nonempty fun i ↦ Finset.univ.sup' Finset.univ_nonempty (X g i)
  let uY : (ι₂ → ℝ) → ℝ := fun h ↦
    Finset.univ.inf' Finset.univ_nonempty fun i ↦ Finset.univ.sup' Finset.univ_nonempty (Y h i)
  have huX_meas : Measurable uX := measurable_infSup_linear A
  have huY_meas : Measurable uY := measurable_infSup_linear B
  let ε : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by positivity
  have hstep (k : ℕ) : μ₁ {g | t ≤ uX g} ≤ μ₂ {h | t - ε k < uY h} := by
    have hF := integral_gordonSmoothMinMax_step_le A B hdiag hsame hdiff (t := t) (hε k)
    have hL : μ₁.real {g | t ≤ uX g} ≤
        ∫ g, gordonSmoothMinMax (gordonSmoothStep t (ε k)) (X g) ∂μ₁ := by
      have hset : MeasurableSet {g | t ≤ uX g} := measurableSet_le measurable_const huX_meas
      have hind_int : Integrable ({g | t ≤ uX g}.indicator (1 : (ι₁ → ℝ) → ℝ)) μ₁ :=
        (integrable_const 1).indicator hset
      have hF_int : Integrable (fun g ↦ gordonSmoothMinMax (gordonSmoothStep t (ε k)) (X g)) μ₁ :=
        (integrable_const 1).mono'
          (continuous_gordonSmoothMinMax (continuous_gordonSmoothStep t (ε k))
            fun i j ↦ by dsimp [X]; fun_prop).aestronglyMeasurable
          (ae_of_all _ fun g ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (gordonSmoothMinMax_step_nonneg _ _ _)]
            exact gordonSmoothMinMax_step_le_one _ _ _)
      have hpt (g : ι₁ → ℝ) : {g | t ≤ uX g}.indicator (1 : (ι₁ → ℝ) → ℝ) g ≤
          gordonSmoothMinMax (gordonSmoothStep t (ε k)) (X g) := by
        by_cases hg : t ≤ uX g
        · rw [Set.indicator_of_mem hg, Pi.one_apply, gordonSmoothMinMax_eq_one_of_le (hε k) hg]
        · rw [Set.indicator_of_notMem hg]
          exact gordonSmoothMinMax_step_nonneg _ _ _
      calc μ₁.real {g | t ≤ uX g}
          = ∫ g, {g | t ≤ uX g}.indicator (1 : (ι₁ → ℝ) → ℝ) g ∂μ₁ :=
            (integral_indicator_one hset).symm
        _ ≤ ∫ g, gordonSmoothMinMax (gordonSmoothStep t (ε k)) (X g) ∂μ₁ :=
            integral_mono hind_int hF_int hpt
    have hR : ∫ h, gordonSmoothMinMax (gordonSmoothStep t (ε k)) (Y h) ∂μ₂ ≤
        μ₂.real {h | t - ε k < uY h} := by
      have hset : MeasurableSet {h | t - ε k < uY h} := measurableSet_lt measurable_const huY_meas
      have hind_int : Integrable ({h | t - ε k < uY h}.indicator (1 : (ι₂ → ℝ) → ℝ)) μ₂ :=
        (integrable_const 1).indicator hset
      have hF_int : Integrable (fun h ↦ gordonSmoothMinMax (gordonSmoothStep t (ε k)) (Y h)) μ₂ :=
        (integrable_const 1).mono'
          (continuous_gordonSmoothMinMax (continuous_gordonSmoothStep t (ε k))
            fun i j ↦ by dsimp [Y]; fun_prop).aestronglyMeasurable
          (ae_of_all _ fun h ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (gordonSmoothMinMax_step_nonneg _ _ _)]
            exact gordonSmoothMinMax_step_le_one _ _ _)
      have hpt (h : ι₂ → ℝ) : gordonSmoothMinMax (gordonSmoothStep t (ε k)) (Y h) ≤
          {h | t - ε k < uY h}.indicator (1 : (ι₂ → ℝ) → ℝ) h := by
        by_cases hh : t - ε k < uY h
        · rw [Set.indicator_of_mem hh, Pi.one_apply]
          exact gordonSmoothMinMax_step_le_one _ _ _
        · rw [Set.indicator_of_notMem hh, gordonSmoothMinMax_eq_zero_of_le (hε k) (not_lt.mp hh)]
      calc ∫ h, gordonSmoothMinMax (gordonSmoothStep t (ε k)) (Y h) ∂μ₂
          ≤ ∫ h, {h | t - ε k < uY h}.indicator (1 : (ι₂ → ℝ) → ℝ) h ∂μ₂ :=
            integral_mono hF_int hind_int hpt
        _ = μ₂.real {h | t - ε k < uY h} := integral_indicator_one hset
    have hreal : μ₁.real {g | t ≤ uX g} ≤ μ₂.real {h | t - ε k < uY h} := hL.trans (hF.trans hR)
    simpa only [measureReal_def, ENNReal.toReal_le_toReal (measure_ne_top μ₁ _)
      (measure_ne_top μ₂ _)] using hreal
  have hanti : Antitone (fun k : ℕ ↦ {h | t - ε k < uY h}) := by
    intro a b hab h hh
    have hε_anti : ε b ≤ ε a := by dsimp only [ε]; gcongr
    have hh' : t - ε b < uY h := hh
    change t - ε a < uY h
    linarith
  have hinter : (⋂ k : ℕ, {h | t - ε k < uY h}) = {h | t ≤ uY h} := by
    ext h
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hk
      by_contra! hlt
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hmem := hk N
      have hεN : ε N = 1 / ((N : ℝ) + 1) := rfl
      linarith
    · intro ht k
      linarith [hε k]
  have htend : Filter.Tendsto (fun k : ℕ ↦ μ₂ {h | t - ε k < uY h}) Filter.atTop
      (𝓝 (μ₂ {h | t ≤ uY h})) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop
      (fun k ↦ (measurableSet_lt measurable_const huY_meas).nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ₂ _⟩
  change μ₁ {g | t ≤ uX g} ≤ μ₂ {h | t ≤ uY h}
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hstep)

/-- **Gordon's min-max Gaussian comparison inequality (strict threshold, `> t`).** Under the
Gordon covariance hypotheses, `P(inf_i sup_j X i j > t) ≤ P(inf_i sup_j Y i j > t)` for all
`t : ℝ`. -/
theorem measure_inf_sup_gt_le_of_gordon
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j l, ∑ b : ι₂, B i j b * B i l b ≤ ∑ a : ι₁, A i j a * A i l a)
    (hdiff : ∀ i l j k, i ≠ l → ∑ a : ι₁, A i j a * A l k a ≤ ∑ b : ι₂, B i j b * B l k b)
    (t : ℝ) :
    (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1)
        {g | t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a} ≤
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)
        {h | t < Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b} := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let uX : (ι₁ → ℝ) → ℝ := fun g ↦
    Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a
  let uY : (ι₂ → ℝ) → ℝ := fun h ↦
    Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b
  let δ : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 < δ k := by positivity
  have hmonoX : Monotone (fun k : ℕ ↦ {g | t + δ k ≤ uX g}) := by
    intro a b hab g hg
    have hδ_anti : δ b ≤ δ a := by dsimp only [δ]; gcongr
    exact le_trans (by linarith) (Set.mem_ofPred_eq.mp hg)
  have hmonoY : Monotone (fun k : ℕ ↦ {h | t + δ k ≤ uY h}) := by
    intro a b hab h hh
    have hδ_anti : δ b ≤ δ a := by dsimp only [δ]; gcongr
    exact le_trans (by linarith) (Set.mem_ofPred_eq.mp hh)
  have hunionX : (⋃ k : ℕ, {g | t + δ k ≤ uX g}) = {g | t < uX g} := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩; linarith [hδ k]
    · intro hlt
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨N, by have hδN : δ N = 1 / ((N : ℝ) + 1) := rfl; linarith⟩
  have hunionY : (⋃ k : ℕ, {h | t + δ k ≤ uY h}) = {h | t < uY h} := by
    ext h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩; linarith [hδ k]
    · intro hlt
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨N, by have hδN : δ N = 1 / ((N : ℝ) + 1) := rfl; linarith⟩
  have htendX : Filter.Tendsto (fun k : ℕ ↦ μ₁ {g | t + δ k ≤ uX g}) Filter.atTop
      (𝓝 (μ₁ {g | t < uX g})) := by
    rw [← hunionX]; exact tendsto_measure_iUnion_atTop hmonoX
  have htendY : Filter.Tendsto (fun k : ℕ ↦ μ₂ {h | t + δ k ≤ uY h}) Filter.atTop
      (𝓝 (μ₂ {h | t < uY h})) := by
    rw [← hunionY]; exact tendsto_measure_iUnion_atTop hmonoY
  change μ₁ {g | t < uX g} ≤ μ₂ {h | t < uY h}
  exact le_of_tendsto_of_tendsto htendX htendY (Filter.Eventually.of_forall fun k ↦
    measure_inf_sup_ge_le_of_gordon A B hdiag hsame hdiff (t + δ k))

/-- **Gordon's min-max Gaussian comparison inequality (monotone `ℝ≥0∞` Lebesgue integral).**
For any monotone measurable function `ψ : ℝ → ℝ≥0∞`, under the Gordon covariance hypotheses,
`∫⁻ g, inf_i sup_j ψ (X i j g) ≤ ∫⁻ h, inf_i sup_j ψ (Y i j h)`. -/
theorem lintegral_inf_sup_comp_le_of_gordon
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j l, ∑ b : ι₂, B i j b * B i l b ≤ ∑ a : ι₁, A i j a * A i l a)
    (hdiff : ∀ i l j k, i ≠ l → ∑ a : ι₁, A i j a * A l k a ≤ ∑ b : ι₂, B i j b * B l k b)
    {ψ : ℝ → ℝ≥0∞} (hψ : Monotone ψ) (hψ_meas : Measurable ψ) :
    ∫⁻ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ψ (∑ a : ι₁, A i j a * g a))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫⁻ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ψ (∑ b : ι₂, B i j b * h b))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  have hrewX : (fun g : ι₁ → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ψ (∑ a : ι₁, A i j a * g a)) =
      fun g ↦ ψ (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a) :=
    funext fun g ↦ inf'_sup'_comp_of_monotone hψ _
  have hrewY : (fun h : ι₂ → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ψ (∑ b : ι₂, B i j b * h b)) =
      fun h ↦ ψ (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b) :=
    funext fun h ↦ inf'_sup'_comp_of_monotone hψ _
  rw [hrewX, hrewY]
  exact lintegral_monotone_comp_le (measurable_infSup_linear A) (measurable_infSup_linear B)
    hψ hψ_meas (measure_inf_sup_ge_le_of_gordon A B hdiag hsame hdiff)
    (measure_inf_sup_gt_le_of_gordon A B hdiag hsame hdiff)

/-- **Gordon's min-max Gaussian comparison inequality (monotone real Bochner integral).**
For any monotone function `ψ : ℝ → ℝ` with integrable `inf_i sup_j` compositions,
`∫ g, inf_i sup_j ψ (X i j g) ≤ ∫ h, inf_i sup_j ψ (Y i j h)`. -/
theorem integral_inf_sup_comp_le_of_gordon
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j l, ∑ b : ι₂, B i j b * B i l b ≤ ∑ a : ι₁, A i j a * A i l a)
    (hdiff : ∀ i l j k, i ≠ l → ∑ a : ι₁, A i j a * A l k a ≤ ∑ b : ι₂, B i j b * B l k b)
    {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hX_int : Integrable (fun g ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ψ (∑ a : ι₁, A i j a * g a))
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1))
    (hY_int : Integrable (fun h ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ψ (∑ b : ι₂, B i j b * h b))
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)) :
    ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ψ (∑ a : ι₁, A i j a * g a))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ψ (∑ b : ι₂, B i j b * h b))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  let U : (ι₁ → ℝ) → ℝ := fun g ↦ ψ (Finset.univ.inf' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a)
  let V : (ι₂ → ℝ) → ℝ := fun h ↦ ψ (Finset.univ.inf' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b)
  have hrewX : (fun g : ι₁ → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ψ (∑ a : ι₁, A i j a * g a)) = U :=
    funext fun g ↦ inf'_sup'_comp_of_monotone hψ _
  have hrewY : (fun h : ι₂ → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ψ (∑ b : ι₂, B i j b * h b)) = V :=
    funext fun h ↦ inf'_sup'_comp_of_monotone hψ _
  have hU_int : Integrable U (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := hrewX ▸ hX_int
  have hV_int : Integrable V (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := hrewY ▸ hY_int
  have hle := integral_le_integral_of_meas_ge_le
    (U := U) (V := V)
    (hψ.measurable.comp (measurable_infSup_linear A))
    (hψ.measurable.comp (measurable_infSup_linear B)) hU_int hV_int
    (measure_monotone_comp_le hψ (measure_inf_sup_ge_le_of_gordon A B hdiag hsame hdiff)
      (measure_inf_sup_gt_le_of_gordon A B hdiag hsame hdiff))
  rw [hrewX, hrewY]
  exact hle

/-- **Gordon's max-min Gaussian comparison inequality (antitone real Bochner integral).**
For any antitone function `ψ : ℝ → ℝ` with integrable `sup_i inf_j` compositions,
`∫ h, sup_i inf_j ψ (Y i j h) ≤ ∫ g, sup_i inf_j ψ (X i j g)`. -/
theorem integral_sup_inf_comp_ge_of_gordon_antitone
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j l, ∑ b : ι₂, B i j b * B i l b ≤ ∑ a : ι₁, A i j a * A i l a)
    (hdiff : ∀ i l j k, i ≠ l → ∑ a : ι₁, A i j a * A l k a ≤ ∑ b : ι₂, B i j b * B l k b)
    {ψ : ℝ → ℝ} (hψ : Antitone ψ)
    (hX_int : Integrable (fun g ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ ψ (∑ a : ι₁, A i j a * g a))
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1))
    (hY_int : Integrable (fun h ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ ψ (∑ b : ι₂, B i j b * h b))
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)) :
    ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ ψ (∑ b : ι₂, B i j b * h b))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ ψ (∑ a : ι₁, A i j a * g a))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  have hneg_mono : Monotone fun x : ℝ ↦ -(ψ x) := fun _ _ hab ↦ neg_le_neg (hψ hab)
  have hrewX : (fun g : ι₁ → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ -(ψ (∑ a : ι₁, A i j a * g a))) =
      fun g ↦ -(Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ ψ (∑ a : ι₁, A i j a * g a)) := by
    funext g
    rw [inf'_sup'_comp_of_monotone hneg_mono, ← sup'_inf'_comp_of_antitone hψ]
  have hrewY : (fun h : ι₂ → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ -(ψ (∑ b : ι₂, B i j b * h b))) =
      fun h ↦ -(Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ ψ (∑ b : ι₂, B i j b * h b)) := by
    funext h
    rw [inf'_sup'_comp_of_monotone hneg_mono, ← sup'_inf'_comp_of_antitone hψ]
  have hX_int' : Integrable (fun g ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ -(ψ (∑ a : ι₁, A i j a * g a)))
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) :=
    hrewX ▸ hX_int.neg
  have hY_int' : Integrable (fun h ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ -(ψ (∑ b : ι₂, B i j b * h b)))
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) :=
    hrewY ▸ hY_int.neg
  have hle := integral_inf_sup_comp_le_of_gordon A B hdiag hsame hdiff hneg_mono hX_int' hY_int'
  have hL : ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ -(ψ (∑ a : ι₁, A i j a * g a)))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) =
      -(∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ ψ (∑ a : ι₁, A i j a * g a))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1)) := by
    rw [hrewX, integral_neg]
  have hR : ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ -(ψ (∑ b : ι₂, B i j b * h b)))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) =
      -(∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ ψ (∑ b : ι₂, B i j b * h b))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)) := by
    rw [hrewY, integral_neg]
  rw [hL, hR] at hle
  linarith

/-- **Gordon's min-max Gaussian comparison inequality (expected min-max).** Under the Gordon
covariance hypotheses, `𝔼[inf_i sup_j X i j] ≤ 𝔼[inf_i sup_j Y i j]`. -/
theorem integral_inf_sup_le_of_gordon
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j l, ∑ b : ι₂, B i j b * B i l b ≤ ∑ a : ι₁, A i j a * A i l a)
    (hdiff : ∀ i l j k, i ≠ l → ∑ a : ι₁, A i j a * A l k a ≤ ∑ b : ι₂, B i j b * B l k b) :
    ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) :=
  integral_inf_sup_comp_le_of_gordon A B hdiag hsame hdiff (ψ := fun x : ℝ ↦ x)
    (fun _ _ h ↦ h) (integrable_infSup_linear_pi_gaussianReal A)
    (integrable_infSup_linear_pi_gaussianReal B)

/-- **Gordon's max-min Gaussian comparison inequality (expected max-min).** Under the Gordon
covariance hypotheses, `𝔼[sup_i inf_j Y i j] ≤ 𝔼[sup_i inf_j X i j]`. -/
theorem integral_sup_inf_ge_of_gordon
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j l, ∑ b : ι₂, B i j b * B i l b ≤ ∑ a : ι₁, A i j a * A i l a)
    (hdiff : ∀ i l j k, i ≠ l → ∑ a : ι₁, A i j a * A l k a ≤ ∑ b : ι₂, B i j b * B l k b) :
    ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  have hle := integral_inf_sup_le_of_gordon (fun i j a ↦ -(A i j a)) (fun i j b ↦ -(B i j b))
    (fun i j ↦ by simpa only [neg_sq] using hdiag i j)
    (fun i j l ↦ by simpa only [neg_mul_neg] using hsame i j l)
    (fun i l j k hil ↦ by simpa only [neg_mul_neg] using hdiff i l j k hil)
  have hrewA : (fun g : ι₁ → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι₁, (-A i j a) * g a) =
      fun g ↦ -(Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ∑ a : ι₁, A i j a * g a) := by
    funext g
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    exact infSup_neg_eq_neg_supInf _
  have hrewB : (fun h : ι₂ → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ b : ι₂, (-B i j b) * h b) =
      fun h ↦ -(Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ∑ b : ι₂, B i j b * h b) := by
    funext h
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    exact infSup_neg_eq_neg_supInf _
  rw [hrewA, hrewB, integral_neg, integral_neg] at hle
  linarith

/-- **Gordon's max-min Gaussian exponential comparison.** For `0 ≤ c` and centered Gaussian arrays
satisfying Gordon's covariance hypotheses,
`𝔼[sup_i inf_j exp (-c Y i j)] ≤ 𝔼[sup_i inf_j exp (-c X i j)]`. -/
theorem integral_sup_inf_exp_neg_ge_of_gordon
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j l, ∑ b : ι₂, B i j b * B i l b ≤ ∑ a : ι₁, A i j a * A i l a)
    (hdiff : ∀ i l j k, i ≠ l → ∑ a : ι₁, A i j a * A l k a ≤ ∑ b : ι₂, B i j b * B l k b)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦
          Real.exp (-c * ∑ b : ι₂, B i j b * h b))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦
          Real.exp (-c * ∑ a : ι₁, A i j a * g a))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (-c * x)
  have hanti : Antitone ψ := fun a b hab ↦ Real.exp_le_exp.mpr (by nlinarith)
  have hA_int : Integrable (fun g ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ ψ (∑ a : ι₁, A i j a * g a))
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) :=
    (integrable_supInf_exp_neg_pi_gaussianReal A c).congr (ae_of_all _ fun _ ↦ rfl)
  have hB_int : Integrable (fun h ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦
      Finset.univ.inf' Finset.univ_nonempty fun j ↦ ψ (∑ b : ι₂, B i j b * h b))
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) :=
    (integrable_supInf_exp_neg_pi_gaussianReal B c).congr (ae_of_all _ fun _ ↦ rfl)
  change ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ ψ (∑ b : ι₂, B i j b * h b))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ ψ (∑ a : ι₁, A i j a * g a))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1)
  exact integral_sup_inf_comp_ge_of_gordon_antitone A B hdiag hsame hdiff hanti hA_int hB_int

end GordonComparison

/-! ### 2. Slepian's lemma and increasing-function comparisons -/

section Slepian

private lemma slepian_to_gordon_diag {I ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hdiag : ∀ i, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2) :
    ∀ (_ : Unit) (i : I), ∑ b : ι₂, B i b ^ 2 = ∑ a : ι₁, A i a ^ 2 :=
  fun _ i ↦ (hdiag i).symm

private lemma slepian_to_gordon_same {I ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hcov : ∀ i j, ∑ a : ι₁, A i a * A j a ≤ ∑ b : ι₂, B i b * B j b) :
    ∀ (_ : Unit) (i j : I), ∑ a : ι₁, A i a * A j a ≤ ∑ b : ι₂, B i b * B j b :=
  fun _ i j ↦ hcov i j

/-- **Slepian's lemma (tail probability).** If centered Gaussian vectors `X i = ∑ a, A i a * g a`
and `Y i = ∑ b, B i b * h b` have equal variances and `Cov(X_i, X_j) ≤ Cov(Y_i, Y_j)` for all
`i, j`, then `P(sup_i Y i ≥ t) ≤ P(sup_i X i ≥ t)` for every `t : ℝ`. -/
theorem measure_sup_ge_of_slepian
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hdiag : ∀ i, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i j, ∑ a : ι₁, A i a * A j a ≤ ∑ b : ι₂, B i b * B j b)
    (t : ℝ) :
    (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)
        {h | t ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * h b} ≤
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1)
        {g | t ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι₁, A i a * g a} := by
  have hg := measure_inf_sup_ge_le_of_gordon (I := Unit) (J := I)
    (fun _ ↦ B) (fun _ ↦ A) (slepian_to_gordon_diag A B hdiag)
    (slepian_to_gordon_same A B hcov)
    (fun u v _ _ huv ↦ absurd (Subsingleton.elim u v) huv) t
  simpa only [Finset.univ_unique, PUnit.default_eq_unit, Finset.inf'_singleton] using hg

/-- **Slepian's comparison for monotone functions of the supremum.** Under Slepian's covariance
hypotheses, `𝔼[sup_i ψ (Y i)] ≤ 𝔼[sup_i ψ (X i)]` for any monotone `ψ : ℝ → ℝ` with integrable
compositions. -/
theorem integral_sup_comp_ge_of_slepian
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hdiag : ∀ i, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i j, ∑ a : ι₁, A i a * A j a ≤ ∑ b : ι₂, B i b * B j b)
    {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hX_int : Integrable (fun g ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦
      ψ (∑ a : ι₁, A i a * g a)) (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1))
    (hY_int : Integrable (fun h ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦
      ψ (∑ b : ι₂, B i b * h b)) (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)) :
    ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (∑ b : ι₂, B i b * h b))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (∑ a : ι₁, A i a * g a))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  have hY_int' : Integrable (fun h ↦ Finset.univ.inf' Finset.univ_nonempty fun (_ : Unit) ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (∑ b : ι₂, B i b * h b))
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) :=
    hY_int.congr (ae_of_all _ fun h ↦ by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.inf'_singleton])
  have hX_int' : Integrable (fun g ↦ Finset.univ.inf' Finset.univ_nonempty fun (_ : Unit) ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ψ (∑ a : ι₁, A i a * g a))
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) :=
    hX_int.congr (ae_of_all _ fun g ↦ by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.inf'_singleton])
  have hg := integral_inf_sup_comp_le_of_gordon (I := Unit) (J := I)
    (fun _ ↦ B) (fun _ ↦ A) (slepian_to_gordon_diag A B hdiag)
    (slepian_to_gordon_same A B hcov)
    (fun u v _ _ huv ↦ absurd (Subsingleton.elim u v) huv) hψ hY_int' hX_int'
  simpa only [Finset.univ_unique, PUnit.default_eq_unit, Finset.inf'_singleton] using hg

/-- **Slepian's comparison for monotone functions of the infimum.** Under Slepian's covariance
hypotheses, `𝔼[inf_i ψ (X i)] ≤ 𝔼[inf_i ψ (Y i)]` for any monotone `ψ : ℝ → ℝ` with integrable
compositions. -/
theorem integral_inf_comp_le_of_slepian
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hdiag : ∀ i, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i j, ∑ a : ι₁, A i a * A j a ≤ ∑ b : ι₂, B i b * B j b)
    {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (hX_int : Integrable (fun g ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      ψ (∑ a : ι₁, A i a * g a)) (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1))
    (hY_int : Integrable (fun h ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      ψ (∑ b : ι₂, B i b * h b)) (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1)) :
    ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (∑ a : ι₁, A i a * g a))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ψ (∑ b : ι₂, B i b * h b))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  let ψneg : ℝ → ℝ := fun u ↦ -(ψ (-u))
  have hψneg : Monotone ψneg := fun a b hab ↦ neg_le_neg (hψ (neg_le_neg hab))
  have hdiag_neg : ∀ i, ∑ a : ι₁, (-A i a) ^ 2 = ∑ b : ι₂, (-B i b) ^ 2 := fun i ↦ by
    simpa only [neg_sq] using hdiag i
  have hcov_neg : ∀ i j, ∑ a : ι₁, (-A i a) * (-A j a) ≤ ∑ b : ι₂, (-B i b) * (-B j b) :=
    fun i j ↦ by simpa only [neg_mul_neg] using hcov i j
  have hrewA : (fun g : ι₁ → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
      ψneg (∑ a : ι₁, (-A i a) * g a)) =
      fun g ↦ -(Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ ψ (∑ a : ι₁, A i a * g a)) := by
    funext g
    simp_rw [neg_mul, Finset.sum_neg_distrib, ψneg, neg_neg]
    exact (neg_inf'_eq_sup'_neg Finset.univ Finset.univ_nonempty _).symm
  have hrewB : (fun h : ι₂ → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
      ψneg (∑ b : ι₂, (-B i b) * h b)) =
      fun h ↦ -(Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ ψ (∑ b : ι₂, B i b * h b)) := by
    funext h
    simp_rw [neg_mul, Finset.sum_neg_distrib, ψneg, neg_neg]
    exact (neg_inf'_eq_sup'_neg Finset.univ Finset.univ_nonempty _).symm
  have hs := integral_sup_comp_ge_of_slepian (fun i a ↦ -A i a) (fun i b ↦ -B i b)
    hdiag_neg hcov_neg hψneg (hrewA ▸ hX_int.neg) (hrewB ▸ hY_int.neg)
  rw [hrewA, hrewB, integral_neg, integral_neg] at hs
  linarith

/-- **Slepian's lemma (expected supremum).** Under Slepian's covariance hypotheses,
`𝔼[sup_i Y i] ≤ 𝔼[sup_i X i]`. -/
theorem integral_sup_ge_of_slepian
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hdiag : ∀ i, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i j, ∑ a : ι₁, A i a * A j a ≤ ∑ b : ι₂, B i b * B j b) :
    ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι₁, A i a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  have hg := integral_inf_sup_le_of_gordon (I := Unit) (J := I)
    (fun _ ↦ B) (fun _ ↦ A) (slepian_to_gordon_diag A B hdiag)
    (slepian_to_gordon_same A B hcov)
    (fun u v _ _ huv ↦ absurd (Subsingleton.elim u v) huv)
  simpa only [Finset.univ_unique, PUnit.default_eq_unit, Finset.inf'_singleton] using hg

/-- **Slepian's lemma (expected infimum).** Under Slepian's covariance hypotheses,
`𝔼[inf_i X i] ≤ 𝔼[inf_i Y i]`. -/
theorem integral_inf_le_of_slepian
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hdiag : ∀ i, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i j, ∑ a : ι₁, A i a * A j a ≤ ∑ b : ι₂, B i b * B j b) :
    ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ∑ a : ι₁, A i a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  have hs := integral_sup_ge_of_slepian (fun i a ↦ -A i a) (fun i b ↦ -B i b)
    (fun i ↦ by simpa only [neg_sq] using hdiag i)
    (fun i j ↦ by simpa only [neg_mul_neg] using hcov i j)
  have hrewA : (fun g : ι₁ → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
      ∑ a : ι₁, (-A i a) * g a) =
      fun g ↦ -(Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ ∑ a : ι₁, A i a * g a) := by
    funext g
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    exact (neg_inf'_eq_sup'_neg Finset.univ Finset.univ_nonempty _).symm
  have hrewB : (fun h : ι₂ → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
      ∑ b : ι₂, (-B i b) * h b) =
      fun h ↦ -(Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ ∑ b : ι₂, B i b * h b) := by
    funext h
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    exact (neg_inf'_eq_sup'_neg Finset.univ Finset.univ_nonempty _).symm
  rw [hrewA, hrewB, integral_neg, integral_neg] at hs
  linarith

/-- **Slepian's lemma (exponential supremum).** For `0 ≤ c` and centered Gaussian vectors
satisfying Slepian's covariance hypotheses, `𝔼[sup_i exp (c * Y i)] ≤ 𝔼[sup_i exp (c * X i)]`. -/
theorem integral_sup_exp_ge_of_slepian
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hdiag : ∀ i, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i j, ∑ a : ι₁, A i a * A j a ≤ ∑ b : ι₂, B i b * B j b)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
          Real.exp (c * ∑ b : ι₂, B i b * h b))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
          Real.exp (c * ∑ a : ι₁, A i a * g a))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  have hB_int : Integrable (fun h ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦
      Real.exp (c * ∑ b : ι₂, B i b * h b)) (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
    refine (integrable_supInf_exp_neg_pi_gaussianReal (I := I) (J := Unit)
      (fun i _ b ↦ -B i b) c).congr (ae_of_all _ fun h ↦ ?_)
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.inf'_singleton,
      neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]
  have hA_int : Integrable (fun g ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦
      Real.exp (c * ∑ a : ι₁, A i a * g a)) (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
    refine (integrable_supInf_exp_neg_pi_gaussianReal (I := I) (J := Unit)
      (fun i _ a ↦ -A i a) c).congr (ae_of_all _ fun g ↦ ?_)
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.inf'_singleton,
      neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]
  exact integral_sup_comp_ge_of_slepian A B hdiag hcov
    (ψ := fun x : ℝ ↦ Real.exp (c * x))
    (fun _ _ h ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hc)) hA_int hB_int

end Slepian

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma integral_max_two_indep_gaussianReal :
    ∫ g : Fin 2 → ℝ, max (g 0) (g 1)
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) = 1 / √Real.pi := by
  set μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have hmax (x y : ℝ) : max x y = (x + y + |x - y|) / 2 := by
    rcases le_total x y with h | h
    · simp [h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · simp [h, abs_of_nonneg (sub_nonneg.mpr h)]
  have hg0_int : Integrable (fun g : Fin 2 → ℝ ↦ g 0) μ :=
    ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0).integrable_comp
      continuous_id.aestronglyMeasurable).mpr ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hg1_int : Integrable (fun g : Fin 2 → ℝ ↦ g 1) μ :=
    ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 1).integrable_comp
      continuous_id.aestronglyMeasurable).mpr ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hdiff_int : Integrable (fun g : Fin 2 → ℝ ↦ |g 0 - g 1|) μ := (hg0_int.sub hg1_int).abs
  have h0 : ∫ g : Fin 2 → ℝ, g 0 ∂μ = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0
    have h := integral_map (μ := μ) (f := fun x : ℝ ↦ x) hmp.measurable.aemeasurable
      continuous_id.aestronglyMeasurable
    rw [hmp.map_eq, integral_id_gaussianReal] at h
    exact h.symm
  have h1 : ∫ g : Fin 2 → ℝ, g 1 ∂μ = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 1
    have h := integral_map (μ := μ) (f := fun x : ℝ ↦ x) hmp.measurable.aemeasurable
      continuous_id.aestronglyMeasurable
    rw [hmp.map_eq, integral_id_gaussianReal] at h
    exact h.symm
  have hdiff : ∫ g : Fin 2 → ℝ, |g 0 - g 1| ∂μ = 2 / √Real.pi := by
    have hind : (fun g : Fin 2 → ℝ ↦ g 0) ⟂ᵢ[μ] fun g : Fin 2 → ℝ ↦ -g 1 :=
      (iIndepFun_pi (μ := fun _ : Fin 2 ↦ gaussianReal 0 1) (X := fun _ t ↦ t)
        (fun _ ↦ aemeasurable_id)).indepFun (by decide : (0 : Fin 2) ≠ 1) |>.comp
        measurable_id measurable_neg
    have hl0 : HasLaw (fun g : Fin 2 → ℝ ↦ g 0) (gaussianReal 0 1) μ :=
      ⟨(measurable_pi_apply 0).aemeasurable,
        (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0).map_eq⟩
    have hl1 : HasLaw (fun g : Fin 2 → ℝ ↦ -g 1) (gaussianReal 0 1) μ := by
      have hl : HasLaw (fun g : Fin 2 → ℝ ↦ g 1) (gaussianReal 0 1) μ :=
        ⟨(measurable_pi_apply 1).aemeasurable,
          (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 1).map_eq⟩
      have hneg := gaussianReal_neg hl
      rw [neg_zero] at hneg
      exact hneg
    have hlaw : μ.map (fun g : Fin 2 → ℝ ↦ g 0 - g 1) = gaussianReal 0 2 := by
      have hsub := gaussianReal_add_gaussianReal_of_indepFun hind hl0 hl1
      simpa [sub_eq_add_neg, one_add_one_eq_two, Pi.add_def] using hsub
    have hmap : ∫ g : Fin 2 → ℝ, |g 0 - g 1| ∂μ = ∫ x : ℝ, |x| ∂(gaussianReal 0 2) := by
      have hm := integral_map (μ := μ) (φ := fun g : Fin 2 → ℝ ↦ g 0 - g 1)
        (f := fun x : ℝ ↦ |x|) ((measurable_pi_apply 0).sub (measurable_pi_apply 1)).aemeasurable
        continuous_abs.aestronglyMeasurable
      rw [hlaw] at hm
      exact hm.symm
    rw [hmap, integral_abs_gaussianReal 2]
    rw [NNReal.coe_ofNat, show (2 : ℝ) * 2 / Real.pi = 4 / Real.pi by ring,
      Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hfn : (fun g : Fin 2 → ℝ ↦ max (g 0) (g 1)) =
      fun g ↦ (g 0 + g 1 + |g 0 - g 1|) / 2 := funext fun g ↦ hmax (g 0) (g 1)
  have hg01_int : Integrable (fun g : Fin 2 → ℝ ↦ g 0 + g 1) μ := hg0_int.add hg1_int
  rw [hfn, integral_div, integral_add hg01_int hdiff_int,
    integral_add hg0_int hg1_int, h0, h1, hdiff, zero_add, zero_add]
  ring

/-- **Non-vacuity witness (`Fin 2 × Fin 2` Gordon comparison).** A concrete non-degenerate
`Fin 2 × Fin 2` witness satisfying all Gordon covariance conditions (`hdiag`, `hsame`, `hdiff`)
where `𝔼[inf_i sup_j X_{ij}] < 𝔼[inf_i sup_j Y_{ij}]` strictly (`-1/√π < 1/√π`). -/
theorem exists_fin_two_gordon_strict_witness :
    ∃ (A : Fin 2 → Fin 2 → Fin 2 → ℝ) (B : Fin 2 → Fin 2 → Fin 2 → ℝ),
      (∀ i j, ∑ a : Fin 2, A i j a ^ 2 = ∑ b : Fin 2, B i j b ^ 2) ∧
      (∀ i j l, ∑ b : Fin 2, B i j b * B i l b ≤ ∑ a : Fin 2, A i j a * A i l a) ∧
      (∀ i l j k, i ≠ l → ∑ a : Fin 2, A i j a * A l k a ≤ ∑ b : Fin 2, B i j b * B l k b) ∧
      ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : Fin 2, A i j a * g a)
          ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) <
        ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : Fin 2, B i j b * h b)
          ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
  let A : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j a ↦
    if i = 0 then (if a = 0 then 1 else 0) else (if a = 1 then 1 else 0)
  let B : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ j b ↦ if b = j then 1 else 0
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A, B]
  · intro i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [A, B]
  · intro i l j k hil
    fin_cases i <;> fin_cases l <;> simp at hil <;> fin_cases j <;> fin_cases k <;> simp [A, B]
  · have hLHS : ∫ g : Fin 2 → ℝ, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ a : Fin 2, A i j a * g a)
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) = -1 / √Real.pi := by
      have hfn : (fun g : Fin 2 → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ a : Fin 2, A i j a * g a) =
          fun g : Fin 2 → ℝ ↦ -(max (-g 0) (-g 1)) := by
        funext g
        have hrow0 : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦
            ∑ a : Fin 2, A 0 j a * g a) = g 0 := by
          have hconst (j : Fin 2) : (∑ a : Fin 2, A 0 j a * g a) = g 0 := by
            simp [A]
          simp only [hconst, Finset.sup'_const]
        have hrow1 : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦
            ∑ a : Fin 2, A 1 j a * g a) = g 1 := by
          have hconst (j : Fin 2) : (∑ a : Fin 2, A 1 j a * g a) = g 1 := by
            simp [A]
          simp only [hconst, Finset.sup'_const]
        have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
            Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ a : Fin 2, A i j a * g a) =
            min (g 0) (g 1) := by
          refine le_antisymm (le_min ?_ ?_) (Finset.le_inf' _ _ fun i _ ↦ ?_)
          · simpa only [hrow0] using Finset.inf'_le (fun i : Fin 2 ↦
              Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ a : Fin 2, A i j a * g a)
              (Finset.mem_univ (0 : Fin 2))
          · simpa only [hrow1] using Finset.inf'_le (fun i : Fin 2 ↦
              Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ a : Fin 2, A i j a * g a)
              (Finset.mem_univ (1 : Fin 2))
          · fin_cases i
            · exact (min_le_left _ _).trans_eq hrow0.symm
            · exact (min_le_right _ _).trans_eq hrow1.symm
        rw [hinf]
        rcases le_total (g 0) (g 1) with h | h
        · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
        · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
      have hmp_neg : MeasurePreserving (fun g : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ -g i)
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) :=
        measurePreserving_pi (fun _ : Fin 2 ↦ gaussianReal 0 1)
          (fun _ : Fin 2 ↦ gaussianReal 0 1) fun _ ↦
            ⟨measurable_neg, by simp only [gaussianReal_map_neg, neg_zero]⟩
      rw [hfn, integral_neg]
      have hmap : ∫ g : Fin 2 → ℝ, max (-g 0) (-g 1)
          ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =
          ∫ g : Fin 2 → ℝ, max (g 0) (g 1)
            ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
        have h := integral_map (μ := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
          (f := fun g : Fin 2 → ℝ ↦ max (g 0) (g 1))
          hmp_neg.measurable.aemeasurable
          (Continuous.max (continuous_apply 0) (continuous_apply 1)).aestronglyMeasurable
        rw [hmp_neg.map_eq] at h
        exact h.symm
      rw [hmap, integral_max_two_indep_gaussianReal]
      ring
    have hRHS : ∫ h : Fin 2 → ℝ, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ b : Fin 2, B i j b * h b)
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) = 1 / √Real.pi := by
      have hfn : (fun h : Fin 2 → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ b : Fin 2, B i j b * h b) =
          fun h : Fin 2 → ℝ ↦ max (h 0) (h 1) := by
        funext h
        have hrow (i : Fin 2) : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦
            ∑ b : Fin 2, B i j b * h b) = max (h 0) (h 1) := by
          refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (max_le ?_ ?_)
          · fin_cases j <;> simp [B]
          · refine le_trans ?_ (Finset.le_sup' (fun j : Fin 2 ↦ ∑ b : Fin 2, B i j b * h b)
              (Finset.mem_univ (0 : Fin 2)))
            simp [B]
          · refine le_trans ?_ (Finset.le_sup' (fun j : Fin 2 ↦ ∑ b : Fin 2, B i j b * h b)
              (Finset.mem_univ (1 : Fin 2)))
            simp [B]
        simp only [hrow, Finset.inf'_const]
      rw [hfn, integral_max_two_indep_gaussianReal]
    rw [hLHS, hRHS, neg_div]
    have hpos : 0 < 1 / √Real.pi := one_div_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
    linarith

/-- **Sharpness witness against weakening diagonal variance equality.** If equal variances
`∀ i j, Var(X_{ij}) = Var(Y_{ij})` are weakened to `∀ i, Var(X_{i,0}) = Var(Y_{i,0})` (even
together with the cross- and same-row covariance inequalities), then `integral_inf_sup_le_of_gordon`
fails on `Fin 1 × Fin 2`. -/
theorem exists_gordon_counterexample_diag_only :
    ∃ (A : Fin 1 → Fin 2 → Fin 1 → ℝ) (B : Fin 1 → Fin 2 → Fin 1 → ℝ),
      (∀ i, ∑ a : Fin 1, A i 0 a ^ 2 = ∑ b : Fin 1, B i 0 b ^ 2) ∧
      (∀ i j l, ∑ b : Fin 1, B i j b * B i l b ≤ ∑ a : Fin 1, A i j a * A i l a) ∧
      (∀ i l j k, i ≠ l → ∑ a : Fin 1, A i j a * A l k a ≤ ∑ b : Fin 1, B i j b * B l k b) ∧
      ¬ (∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : Fin 1, A i j a * g a)
          ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) ≤
        ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : Fin 1, B i j b * h b)
          ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) := by
  let A : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ j _ ↦ if j = 0 then 0 else 1
  let B : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 0
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i; simp [A, B]
  · intro i j l; fin_cases i; fin_cases j <;> fin_cases l <;> simp [A, B]
  · intro i l _ _ hil; exact absurd (Subsingleton.elim i l) hil
  · have hLHS : ∫ g : Fin 1 → ℝ, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ a : Fin 1, A i j a * g a)
        ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) = √(1 / (2 * Real.pi)) := by
      have hfn : (fun g : Fin 1 → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ a : Fin 1, A i j a * g a) =
          fun g : Fin 1 → ℝ ↦ max 0 (g 0) := by
        funext g
        simp [A, Fin.univ_succ, Finset.sup'_insert]
      rw [hfn]
      have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
      have hmap : ∫ g : Fin 1 → ℝ, max 0 (g 0)
          ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) =
          ∫ x : ℝ, max 0 x ∂gaussianReal 0 1 := by
        have h := integral_map (μ := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)
          (f := fun x : ℝ ↦ max 0 x) hmp.measurable.aemeasurable
          (continuous_const.max continuous_id).aestronglyMeasurable
        rw [hmp.map_eq] at h
        exact h.symm
      rw [hmap]
      have hmax (x : ℝ) : max 0 x = (x + |x|) / 2 := by
        rcases le_total 0 x with hx | hx
        · simp [hx, abs_of_nonneg hx]
        · simp [hx, abs_of_nonpos hx]
      have hfn2 : (fun x : ℝ ↦ max 0 x) = fun x ↦ (x + |x|) / 2 := funext hmax
      have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 1).integrable le_rfl
      have hsqrt_eq : √(2 * ((1 : ℝ≥0) : ℝ) / Real.pi) / 2 = √(1 / (2 * Real.pi)) := by
        rw [NNReal.coe_one, mul_one, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
          Real.sqrt_one, Real.sqrt_mul (by positivity)]
        have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have h2 : √(2 : ℝ) ≠ 0 := by positivity
        field_simp
        rw [Real.sq_sqrt (by positivity)]
      rw [hfn2, integral_div, integral_add hid
        (integrable_abs_gaussianReal 0 1), integral_id_gaussianReal, integral_abs_gaussianReal 1,
        zero_add, hsqrt_eq]
    have hRHS : ∫ h : Fin 1 → ℝ, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ b : Fin 1, B i j b * h b)
        ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) = 0 := by
      have hfn : (fun h : Fin 1 → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i : Fin 1 ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ ∑ b : Fin 1, B i j b * h b) =
          fun _ ↦ (0 : ℝ) := by
        funext h; simp [B]
      rw [hfn, integral_zero]
    rw [hLHS, hRHS, not_le]
    exact Real.sqrt_pos.mpr (by positivity)

end Witnesses

end ProbabilityTheory
