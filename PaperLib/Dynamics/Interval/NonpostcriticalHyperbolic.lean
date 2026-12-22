module

public import PaperLib.Dynamics.Interval.KoebeDistortion
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Countable-Critical Null Pullback and Hyperbolicity of Non-Postcritical Periodic Points

This module establishes two foundational measure-theoretic and hyperbolic estimates for smooth
one-dimensional maps on $\mathbb{R}$:

1. **Countable-critical null-set pullback**: under any $C^1$ map $f : \mathbb{R} \to \mathbb{R}$
   whose critical set $\{x \in \mathbb{R} \mid f'(x) = 0\}$ is countable, the preimage $f^{-1}(N)$
   of every Lebesgue null set $N \subseteq \mathbb{R}$ has Lebesgue measure zero.
2. **Hyperbolicity of non-postcritical periodic points**: under a $C^3$ map $f : \mathbb{R} \to
   \mathbb{R}$ with negative Schwarzian derivative and bounded displacement $|f(x) - x| \le M$,
   every periodic point $q$ whose orbit avoids critical points and stays at positive distance from
   all forward critical orbits satisfies $|(f^{[p]})'(q)| > 1$.

## Main declarations

- `Dynamics.measure_preimage_inter_Icc_eq_zero`,
  `Dynamics.measure_preimage_eq_zero_of_countable_crit`: local noncritical and countable-critical
  preimages of Lebesgue null sets under $C^1$ maps have Lebesgue measure zero.
- `Dynamics.HasNegSchwarzianOn.exists_crit_of_bdd_disp`: every globally defined $C^3$ map with
  negative Schwarzian derivative and bounded displacement admits a critical point.
- `Dynamics.HasNegSchwarzianOn.one_lt_abs_deriv_iterate_of_not_postcritical`: Singer's
  repelling multiplier bound $|(f^{[p]})'(q)| > 1$ for periodic points outside the postcritical
  closure.
- `Dynamics.hasNegSchwarzianOn_conj_neg`, `Dynamics.deriv_conj_neg`,
  `Dynamics.iterate_conj_neg`: Schwarzian, derivative, and iterate conjugacy identities under
  spatial reflection $x \mapsto -f(-x)$.
- `Dynamics.iterate_differentiableAt`, `Dynamics.iterate_crit_back`,
  `Dynamics.iterate_disp_bound`: differentiability, critical-point pullback, and linear
  displacement growth for iterates.

## References

* Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michał Misiurewicz, Georgios
  Piliouras, *Interval maps mimicking circle rotations*, arXiv:2411.01495 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Topology Set MeasureTheory NNReal ENNReal

namespace Dynamics

section ConjugacyReflection

/-- Spatial reflection $x \mapsto -g(-x)$ preserves negative Schwarzian derivative on
$\mathbb{R}$. -/
theorem hasNegSchwarzianOn_conj_neg {g : ℝ → ℝ} (hg : HasNegSchwarzianOn g Set.univ) :
    HasNegSchwarzianOn (fun x : ℝ ↦ -g (-x)) Set.univ := by
  let σ : ℝ → ℝ := fun x ↦ -x
  have hcomp : HasNegSchwarzianOn (g ∘ σ) Set.univ := by
    refine ⟨fun x _ ↦ (hg.contDiffAt (Set.mem_univ _)).comp x contDiffAt_id.neg,
      fun x _ hderiv ↦ ?_⟩
    have hσ3 : ContDiffAt ℝ 3 σ x := contDiffAt_id.neg
    have hg3 : ContDiffAt ℝ 3 g (σ x) := hg.contDiffAt (Set.mem_univ _)
    have hσ' : deriv σ x = -1 := by simp [σ]
    have hd_eq : deriv σ = fun _ : ℝ ↦ (-1 : ℝ) := funext fun y ↦ by simp [σ]
    have hσ'' : iteratedDeriv 2 σ x = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd_eq, deriv_const]
    have hσ''' : iteratedDeriv 3 σ x = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd_eq]
      simp
    have hSσ : schwarzian σ x = 0 := by
      rw [schwarzian_def, hσ''', hσ'']
      ring
    have hg' : deriv g (σ x) ≠ 0 := by
      change deriv (g ∘ σ) x ≠ 0 at hderiv
      rw [deriv_comp x (hg3.differentiableAt (by norm_num))
        (hσ3.differentiableAt (by norm_num)), hσ'] at hderiv
      simpa using hderiv
    rw [schwarzian_comp hσ3 hg3 hg', hSσ, hσ']
    have hs := hg.schwarzian_lt_zero (Set.mem_univ (σ x)) hg'
    nlinarith
  have hneg : HasNegSchwarzianOn (-(g ∘ σ)) Set.univ := by
    refine ⟨fun x _ ↦ (hcomp.1 x (Set.mem_univ x)).neg, fun x _ hderiv ↦ ?_⟩
    have h1 : deriv (-(g ∘ σ)) = -deriv (g ∘ σ) := funext fun _ ↦ deriv.neg
    have h2 : iteratedDeriv 2 (-(g ∘ σ)) = -iteratedDeriv 2 (g ∘ σ) := funext fun _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv.neg, iteratedDeriv_succ,
        iteratedDeriv_one]
      rfl
    have h3 : iteratedDeriv 3 (-(g ∘ σ)) x = -iteratedDeriv 3 (g ∘ σ) x := by
      rw [iteratedDeriv_succ, h2, deriv.neg, ← iteratedDeriv_succ]
    have hne : deriv (g ∘ σ) x ≠ 0 := by simpa [h1] using hderiv
    have hs : schwarzian (-(g ∘ σ)) x = schwarzian (g ∘ σ) x := by
      rw [schwarzian_def, schwarzian_def, h1, h2, h3]
      simp only [Pi.neg_apply, neg_div_neg_eq]
    rw [hs]
    exact hcomp.schwarzian_lt_zero (Set.mem_univ x) hne
  have hfun : (-(g ∘ σ)) = fun x : ℝ ↦ -g (-x) := rfl
  rwa [hfun] at hneg

/-- Derivative of the spatial reflection $t \mapsto -g(-t)$ at $x$. -/
theorem deriv_conj_neg {g : ℝ → ℝ} (x : ℝ) (hg : DifferentiableAt ℝ g (-x)) :
    deriv (fun t : ℝ ↦ -g (-t)) x = deriv g (-x) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
  have h2 : HasDerivAt (fun t : ℝ ↦ g (-t)) (deriv g (-x) * (-1)) x :=
    hg.hasDerivAt.comp x h1
  simpa using h2.neg.deriv

/-- Iterate formula $(t \mapsto -g(-t))^{[k]}(x) = -g^{[k]}(-x)$. -/
theorem iterate_conj_neg (g : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    (fun t : ℝ ↦ -g (-t))^[k] x = -g^[k] (-x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', ih]

end ConjugacyReflection

section CountableCriticalNull

/-- Local Lipschitz null-set pullback: if $f : \mathbb{R} \to \mathbb{R}$ is $C^1$ and has no
critical points on $[a, b]$, then $f^{-1}(N) \cap [a, b]$ has Lebesgue measure zero for every
Lebesgue null set $N \subseteq \mathbb{R}$. -/
theorem measure_preimage_inter_Icc_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ 1 f) (hab : a ≤ b) (hcrit : ∀ x ∈ Set.Icc a b, deriv f x ≠ 0)
    {N : Set ℝ} (hN : volume N = 0) :
    volume (f ⁻¹' N ∩ Set.Icc a b) = 0 := by
  have hcont_d : ContinuousOn (fun x ↦ |deriv f x|) (Set.Icc a b) :=
    continuous_abs.comp_continuousOn (hf.continuous_deriv le_rfl).continuousOn
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) hcont_d
  set m := |deriv f y₀|
  have hm_pos : 0 < m := abs_pos.mpr (hcrit y₀ hy₀_mem)
  have hcont_f : ContinuousOn f (Set.Icc a b) := hf.continuous.continuousOn
  have hdiff_f : DifferentiableOn ℝ f (Set.Icc a b) :=
    (hf.differentiable one_ne_zero).differentiableOn
  have hdist : ∀ z₁ ∈ Set.Icc a b, ∀ z₂ ∈ Set.Icc a b,
      m * dist z₁ z₂ ≤ dist (f z₁) (f z₂) := by
    intro z₁ hz₁ z₂ hz₂
    rcases lt_trichotomy z₁ z₂ with h12 | rfl | h21
    · have hsub : Set.Icc z₁ z₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc hz₁.1 hz₂.2
      obtain ⟨ξ, hξ_mem, hξd⟩ := exists_deriv_eq_slope f h12 (hcont_f.mono hsub)
        (hdiff_f.mono (Set.Ioo_subset_Icc_self.trans hsub))
      have heq : f z₂ - f z₁ = deriv f ξ * (z₂ - z₁) := by
        rw [hξd, div_mul_cancel₀ _ (sub_ne_zero.mpr h12.ne')]
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (f z₁), abs_sub_comm z₁, heq, abs_mul]
      exact mul_le_mul_of_nonneg_right (hy₀_min (hsub (Set.Ioo_subset_Icc_self hξ_mem)))
        (abs_nonneg _)
    · simp
    · have hsub : Set.Icc z₂ z₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc hz₂.1 hz₁.2
      obtain ⟨ξ, hξ_mem, hξd⟩ := exists_deriv_eq_slope f h21 (hcont_f.mono hsub)
        (hdiff_f.mono (Set.Ioo_subset_Icc_self.trans hsub))
      have heq : f z₁ - f z₂ = deriv f ξ * (z₁ - z₂) := by
        rw [hξd, div_mul_cancel₀ _ (sub_ne_zero.mpr h21.ne')]
      rw [Real.dist_eq, Real.dist_eq, heq, abs_mul]
      exact mul_le_mul_of_nonneg_right (hy₀_min (hsub (Set.Ioo_subset_Icc_self hξ_mem)))
        (abs_nonneg _)
  have hinj : Set.InjOn f (Set.Icc a b) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hle := hdist z₁ hz₁ z₂ hz₂
    rw [heq, dist_self] at hle
    exact dist_le_zero.mp (nonpos_of_mul_nonpos_right hle hm_pos)
  let ψ := Function.invFunOn f (Set.Icc a b)
  let mInv : ℝ≥0 := ⟨m⁻¹, inv_nonneg.mpr hm_pos.le⟩
  have hlip : LipschitzOnWith mInv ψ (f '' Set.Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    have h1 : ψ (f z₁) = z₁ :=
      hinj (Function.invFunOn_mem ⟨z₁, hz₁, rfl⟩) hz₁ (Function.invFunOn_eq ⟨z₁, hz₁, rfl⟩)
    have h2 : ψ (f z₂) = z₂ :=
      hinj (Function.invFunOn_mem ⟨z₂, hz₂, rfl⟩) hz₂ (Function.invFunOn_eq ⟨z₂, hz₂, rfl⟩)
    rw [h1, h2]
    change dist z₁ z₂ ≤ m⁻¹ * dist (f z₁) (f z₂)
    rw [inv_mul_eq_div, le_div_iff₀ hm_pos, mul_comm]
    exact hdist z₁ hz₁ z₂ hz₂
  have hsub_img : f ⁻¹' N ∩ Set.Icc a b ⊆ ψ '' (N ∩ f '' Set.Icc a b) := fun z ⟨hzN, hzI⟩ ↦
    ⟨f z, ⟨hzN, Set.mem_image_of_mem f hzI⟩,
      hinj (Function.invFunOn_mem ⟨z, hzI, rfl⟩) hzI (Function.invFunOn_eq ⟨z, hzI, rfl⟩)⟩
  have hvol_zero : volume (N ∩ f '' Set.Icc a b) = 0 :=
    measure_mono_null Set.inter_subset_left hN
  have himg_zero : volume (ψ '' (N ∩ f '' Set.Icc a b)) = 0 := by
    have h := (hlip.mono (Set.inter_subset_right :
      N ∩ f '' Set.Icc a b ⊆ f '' Set.Icc a b)).hausdorffMeasure_image_le zero_le_one
    rw [hausdorffMeasure_real, ENNReal.rpow_one, hvol_zero, mul_zero] at h
    exact le_antisymm h bot_le
  exact measure_mono_null hsub_img himg_zero

/-- If $f : \mathbb{R} \to \mathbb{R}$ is $C^1$ with a countable critical set
$\{x \in \mathbb{R} \mid f'(x) = 0\}$, then the preimage $f^{-1}(N)$ of every Lebesgue null set
$N \subseteq \mathbb{R}$ has Lebesgue measure zero. -/
theorem measure_preimage_eq_zero_of_countable_crit {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hcrit : ({x : ℝ | deriv f x = 0}).Countable)
    {N : Set ℝ} (hN : volume N = 0) :
    volume (f ⁻¹' N) = 0 := by
  let C := {x : ℝ | deriv f x = 0}
  let I := {p : ℚ × ℚ // (p.1 : ℝ) ≤ p.2 ∧ ∀ y ∈ Set.Icc (p.1 : ℝ) p.2, deriv f y ≠ 0}
  have hcover : f ⁻¹' N ⊆ C ∪ ⋃ p : I, f ⁻¹' N ∩ Set.Icc (p.val.1 : ℝ) p.val.2 := by
    intro x hx
    by_cases hcx : x ∈ C
    · exact Or.inl hcx
    · refine Or.inr (Set.mem_iUnion.mpr ?_)
      have hopen : IsOpen {y : ℝ | deriv f y ≠ 0} :=
        isOpen_ne.preimage (hf.continuous_deriv le_rfl)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hcx
      obtain ⟨p, _, hxp⟩ := exists_rat_btwn (sub_lt_self x hε)
      obtain ⟨q, hxq, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
      have hpq : (p : ℝ) ≤ q := (hxp.trans hxq).le
      have hsub_ball : Set.Icc (p : ℝ) q ⊆ Metric.ball x ε := fun y hy ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hnc : ∀ y ∈ Set.Icc (p : ℝ) q, deriv f y ≠ 0 :=
        fun y hy ↦ hball (hsub_ball hy)
      exact ⟨⟨(p, q), hpq, hnc⟩, hx, hxp.le, hxq.le⟩
  have hB_null : ∀ p : I, volume (f ⁻¹' N ∩ Set.Icc (p.val.1 : ℝ) p.val.2) = 0 :=
    fun p ↦ measure_preimage_inter_Icc_eq_zero hf p.property.1 p.property.2 hN
  exact measure_mono_null hcover
    (measure_union_null (hcrit.measure_zero volume) (measure_iUnion_null hB_null))

end CountableCriticalNull

section RepellingPeriodicPoints

private lemma exists_fixedPt_between {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ}
    (ha : g a < a) (hb : b < g b) :
    ∃ w ∈ Set.Ioo (min a b) (max a b), g w = w := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hcont : Continuous (fun x ↦ g x - x) := hg.sub continuous_id
    obtain ⟨w, hw, hwd⟩ := intermediate_value_Icc hab.le hcont.continuousOn
      ⟨by change g a - a ≤ 0; linarith, by change 0 ≤ g b - b; linarith⟩
    change g w - w = 0 at hwd
    have hw_ioo : w ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne hw.1 (fun heq ↦ by subst heq; linarith),
       lt_of_le_of_ne hw.2 (fun heq ↦ by subst heq; linarith)⟩
    exact ⟨w, by simpa [hab.le] using hw_ioo, sub_eq_zero.mp hwd⟩
  · exact absurd (ha.trans hb) (lt_irrefl _)
  · have hcont : Continuous (fun x ↦ x - g x) := continuous_id.sub hg
    obtain ⟨w, hw, hwd⟩ := intermediate_value_Icc hba.le hcont.continuousOn
      ⟨by change b - g b ≤ 0; linarith, by change 0 ≤ a - g a; linarith⟩
    change w - g w = 0 at hwd
    have hw_ioo : w ∈ Set.Ioo b a :=
      ⟨lt_of_le_of_ne hw.1 (fun heq ↦ by subst heq; linarith),
       lt_of_le_of_ne hw.2 (fun heq ↦ by subst heq; linarith)⟩
    exact ⟨w, by simpa [hba.le] using hw_ioo, (sub_eq_zero.mp hwd).symm⟩

private lemma convex_le_of_lt_of_lt {Ψ : ℝ → ℝ} {a b : ℝ}
    (hconv : ConvexOn ℝ (Set.Iic b) Ψ) (hab : a < b) (hΨ : Ψ b < Ψ a) :
    ∀ x ≤ a, Ψ a ≤ Ψ x := by
  intro x hxa
  rcases eq_or_lt_of_le hxa with rfl | hlt
  · exact le_rfl
  · have hden : 0 < b - x := sub_pos.mpr (hlt.trans hab)
    let α : ℝ := (b - a) / (b - x)
    let β : ℝ := (a - x) / (b - x)
    have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hab.le) hden.le
    have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hlt.le) hden.le
    have hαβ : α + β = 1 := by
      dsimp [α, β]
      field_simp
      ring
    have hcomb : α • x + β • b = a := by
      dsimp [α, β, smul_eq_mul]
      field_simp
      ring
    have hconv_ineq := hconv.2 (hlt.trans hab).le (Set.mem_Iic.mpr le_rfl) hα hβ hαβ
    rw [hcomb] at hconv_ineq
    simp only [smul_eq_mul] at hconv_ineq
    have hmul_le : (b - x) * Ψ a ≤ (b - a) * Ψ x + (a - x) * Ψ b := by
      have h1 := mul_le_mul_of_nonneg_left hconv_ineq hden.le
      dsimp [α, β] at h1
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden.ne', ← mul_assoc,
        mul_div_cancel₀ _ hden.ne'] at h1
      exact h1
    have hdiff : (b - a) * Ψ a ≤ (b - a) * Ψ x := by nlinarith
    exact le_of_mul_le_mul_left hdiff (sub_pos.mpr hab)

private lemma invSqrt_convexOn_of_pos_deriv {g : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hg : HasNegSchwarzianOn g D) (hpos : ∀ x ∈ D, 0 < deriv g x) :
    ConvexOn ℝ D (fun t ↦ Real.exp (-1 / 2 * Real.log (deriv g t))) := by
  let Ψ : ℝ → ℝ := fun t ↦ Real.exp (-1 / 2 * Real.log (deriv g t))
  have hderiv : ∀ u ∈ D,
      HasDerivAt Ψ (-1 / 2 * (iteratedDeriv 2 g u / deriv g u) * Ψ u) u ∧
        HasDerivAt (deriv Ψ) (-1 / 2 * schwarzian g u * Ψ u) u := by
    intro u hu
    have hC3 := hg.contDiffAt hu
    have hdf2 : ContDiffAt ℝ 2 (deriv g) u := hC3.derivWithin (by norm_num)
    have hddf1 : ContDiffAt ℝ 1 (deriv (deriv g)) u := hdf2.derivWithin (by norm_num)
    have hpos_ev : ∀ᶠ t in 𝓝 u, 0 < deriv g t :=
      (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) u).eventually_lt
        hdf2.continuousAt (hpos u hu)
    have hd1_ev : ∀ᶠ t in 𝓝 u,
        HasDerivAt Ψ (-1 / 2 * (deriv (deriv g) t / deriv g t) * Ψ t) t := by
      filter_upwards [hpos_ev, hdf2.eventually (by norm_num)] with t ht hdt
      have hder : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
        (hdt.differentiableAt (by norm_num)).hasDerivAt
      have hlog := hder.log ht.ne'
      refine ((hlog.const_mul (-1 / 2 : ℝ)).exp).congr_deriv ?_
      dsimp only [Ψ]
      ring
    refine ⟨?_, ?_⟩
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hd1_ev.self_of_nhds
    · have hd_eq : deriv Ψ =ᶠ[𝓝 u] fun t ↦ -1 / 2 * (deriv (deriv g) t / deriv g t) * Ψ t :=
        hd1_ev.mono fun t ht ↦ ht.deriv
      have hd_q : HasDerivAt (fun t ↦ deriv (deriv g) t / deriv g t)
          ((deriv (deriv (deriv g)) u * deriv g u - deriv (deriv g) u * deriv (deriv g) u) /
            deriv g u ^ 2) u :=
        (hddf1.differentiableAt (by norm_num)).hasDerivAt.div
          (hdf2.differentiableAt (by norm_num)).hasDerivAt (hpos u hu).ne'
      have hprod := ((hd_q.const_mul (-1 / 2 : ℝ)).mul hd1_ev.self_of_nhds).congr_of_eventuallyEq
        hd_eq
      refine hprod.congr_deriv ?_
      rw [schwarzian_def]
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      have hne : deriv g u ≠ 0 := (hpos u hu).ne'
      field_simp
      ring
  refine convexOn_of_deriv2_nonneg' hD
    (fun u hu ↦ (hderiv u hu).1.differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hderiv u hu).2.differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
  change 0 ≤ deriv (deriv Ψ) u
  rw [(hderiv u hu).2.deriv]
  have hS : schwarzian g u ≤ 0 := (hg.schwarzian_lt_zero hu (hpos u hu).ne').le
  have hΨ : 0 ≤ Ψ u := (Real.exp_pos _).le
  nlinarith

private lemma not_bdd_disp_of_deriv_le_lt_one {g : ℝ → ℝ} {c₂ M : ℝ}
    (hg : HasNegSchwarzianOn g Set.univ)
    (hle : ∀ x ≤ c₂, deriv g x ≤ deriv g c₂) (hc₂ : deriv g c₂ < 1)
    (hbdd : ∀ x : ℝ, |g x - x| ≤ M) : False := by
  have hcont_g : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg.contDiffAt (Set.mem_univ x)).continuousAt
  have hdiff_g : Differentiable ℝ g :=
    fun x ↦ (hg.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
  have h1m : 0 < 1 - deriv g c₂ := sub_pos.mpr hc₂
  obtain ⟨x, hx_lt⟩ := exists_lt (c₂ - (M + |g c₂ - c₂| + 1) / (1 - deriv g c₂))
  have hxc₂ : x < c₂ := by
    have h1 : 0 ≤ M + |g c₂ - c₂| := add_nonneg ((abs_nonneg _).trans (hbdd 0)) (abs_nonneg _)
    have h2 : 0 < (M + |g c₂ - c₂| + 1) / (1 - deriv g c₂) := div_pos (by linarith) h1m
    linarith
  obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope g hxc₂
    hcont_g.continuousOn (hdiff_g.differentiableOn.mono Set.Ioo_subset_Icc_self)
  have hξ_le : deriv g ξ ≤ deriv g c₂ := hle ξ hξ.2.le
  have hmvt : g c₂ - g x = deriv g ξ * (c₂ - x) := by
    rw [hξd, div_mul_cancel₀ _ (sub_ne_zero.mpr hxc₂.ne')]
  have hmul : deriv g ξ * (c₂ - x) ≤ deriv g c₂ * (c₂ - x) :=
    mul_le_mul_of_nonneg_right hξ_le (sub_pos.mpr hxc₂).le
  have h1 : g c₂ - g x ≤ deriv g c₂ * (c₂ - x) := hmvt ▸ hmul
  have hbdd_x : g x - x ≤ M := (le_abs_self _).trans (hbdd x)
  have hgap : M + |g c₂ - c₂| + 1 < (1 - deriv g c₂) * (c₂ - x) := by
    rw [← div_lt_iff₀' h1m]
    linarith
  have hgc2 : -(g c₂ - c₂) ≤ |g c₂ - c₂| := neg_le_abs _
  have hexp : (1 - deriv g c₂) * (c₂ - x) = (c₂ - x) - deriv g c₂ * (c₂ - x) := by ring
  linarith [h1, hbdd_x, hgap, hgc2, hexp]

private lemma not_bdd_disp_of_invSqrt_lt_on_Iic {g : ℝ → ℝ} {a b v M : ℝ}
    (hg : HasNegSchwarzianOn g Set.univ) (hpos : ∀ x ≤ v, 0 < deriv g x)
    (hav : a ≤ v) (hbv : b ≤ v) (hab : a < b)
    (hderiv_lt : deriv g a < deriv g b) (ha_lt_one : deriv g a < 1)
    (hbdd : ∀ x : ℝ, |g x - x| ≤ M) : False := by
  let Ψ : ℝ → ℝ := fun t ↦ Real.exp (-1 / 2 * Real.log (deriv g t))
  have hconv := invSqrt_convexOn_of_pos_deriv (convex_Iic v) (hg.mono (Set.subset_univ _)) hpos
  have hΨ_lt : Ψ b < Ψ a := by
    dsimp [Ψ]
    rw [Real.exp_lt_exp]
    have hlog := (Real.log_lt_log_iff (hpos a hav) (hpos b hbv)).mpr hderiv_lt
    linarith
  have hΨ_le := convex_le_of_lt_of_lt (hconv.subset (Set.Iic_subset_Iic.mpr hbv) (convex_Iic b))
    hab hΨ_lt
  have hd_le : ∀ x ≤ a, deriv g x ≤ deriv g a := fun x hxa ↦ by
    have h1 := Real.exp_le_exp.mp (hΨ_le x hxa)
    have h2 : Real.log (deriv g x) ≤ Real.log (deriv g a) := by linarith
    exact (Real.log_le_log_iff (hpos x (hxa.trans hav)) (hpos a hav)).mp h2
  exact not_bdd_disp_of_deriv_le_lt_one hg hd_le ha_lt_one hbdd

private lemma largest_fixedPt_left_gt {g : ℝ → ℝ} {q δ a₀ : ℝ}
    (hcont_g : Continuous g) (hδ : 0 < δ)
    (hgt : ∀ x ∈ Set.Ioo (q - δ) q, x < g x)
    (ha₀_lt : a₀ < q) (ha₀_fix : g a₀ = a₀) :
    ∃ u < q, a₀ ≤ u ∧ g u = u ∧ ∀ x ∈ Set.Ioo u q, x < g x := by
  have hle_qd : ∀ x < q, g x = x → x ≤ q - δ := fun x hxq hxf ↦ by
    by_contra! hgt_qd
    have h1 := hgt x ⟨hgt_qd, hxq⟩
    linarith
  let F := {x : ℝ | x ≤ q - δ ∧ g x = x}
  have hF_closed : IsClosed F :=
    isClosed_Iic.inter (isClosed_eq hcont_g continuous_id)
  have hF_ne : F.Nonempty := ⟨a₀, hle_qd a₀ ha₀_lt ha₀_fix, ha₀_fix⟩
  have hF_bdd : BddAbove F := ⟨q - δ, fun x hx ↦ hx.1⟩
  let u := sSup F
  have hu_mem : u ∈ F := hF_closed.csSup_mem hF_ne hF_bdd
  have ha₀_le_u : a₀ ≤ u := le_csSup hF_bdd ⟨hle_qd a₀ ha₀_lt ha₀_fix, ha₀_fix⟩
  have hu_lt : u < q := hu_mem.1.trans_lt (sub_lt_self q hδ)
  have hgt_uq : ∀ x ∈ Set.Ioo u q, x < g x := by
    let x₀ := q - min (δ / 2) ((q - u) / 2)
    have hx₀_in : x₀ ∈ Set.Ioo u q :=
      ⟨by dsimp [x₀]; linarith [min_le_right (δ / 2) ((q - u) / 2)],
       by dsimp [x₀]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hu_lt))]⟩
    have hx₀_gt : x₀ < g x₀ := hgt x₀
      ⟨by dsimp [x₀]; linarith [min_le_left (δ / 2) ((q - u) / 2)], hx₀_in.2⟩
    intro x hx
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : x ≤ u := le_csSup hF_bdd ⟨hle_qd x hx.2 heq, heq⟩
      linarith [hx.1]
    · obtain ⟨w, hw, hwf⟩ := exists_fixedPt_between hcont_g hlt hx₀_gt
      have hw_in : w ∈ Set.Ioo u q :=
        ⟨lt_trans (lt_min hx.1 hx₀_in.1) hw.1, lt_trans hw.2 (max_lt hx.2 hx₀_in.2)⟩
      have hle_u : w ≤ u := le_csSup hF_bdd ⟨hle_qd w hw_in.2 hwf, hwf⟩
      linarith [hw_in.1]
  exact ⟨u, hu_lt, ha₀_le_u, hu_mem.2, hgt_uq⟩

private lemma left_fixedPt_or_no_crit {g : ℝ → ℝ} {q δ d : ℝ}
    (hg : HasNegSchwarzianOn g Set.univ)
    (hq_fix : g q = q) (hq_pos : 0 < deriv g q)
    (hδ : 0 < δ) (hgt : ∀ x ∈ Set.Ioo (q - δ) q, x < g x)
    (hd : 0 < d) (hsep : ∀ c : ℝ, deriv g c = 0 → ∀ k : ℕ, 1 ≤ k → d ≤ |g^[k] c - q|) :
    (∃ u < q, g u = u ∧ (∀ x ∈ Set.Icc u q, deriv g x ≠ 0) ∧ ∀ x ∈ Set.Ioo u q, x < g x) ∨
      ((∀ x ≤ q, 0 < deriv g x) ∧ ∀ x < q, x < g x) := by
  have hcont_g : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg.contDiffAt (Set.mem_univ x)).continuousAt
  have hdiff_g : Differentiable ℝ g :=
    fun x ↦ (hg.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
  have hcont_d : Continuous (deriv g) := continuous_iff_continuousAt.mpr fun x ↦
    (((hg.contDiffAt (Set.mem_univ x)).derivWithin (m := 2) (by norm_num)).differentiableAt
      (by norm_num)).continuousAt
  by_cases hcrit_left : ∃ c < q, deriv g c = 0
  · left
    let C := {x : ℝ | x ≤ q ∧ deriv g x = 0}
    have hC_closed : IsClosed C :=
      isClosed_Iic.inter (isClosed_singleton.preimage hcont_d)
    have hC_ne : C.Nonempty := by
      obtain ⟨c, hcq, hcd⟩ := hcrit_left
      exact ⟨c, hcq.le, hcd⟩
    have hC_bdd : BddAbove C := ⟨q, fun x hx ↦ hx.1⟩
    let c₀ := sSup C
    have hc₀_mem : c₀ ∈ C := hC_closed.csSup_mem hC_ne hC_bdd
    have hc₀_lt : c₀ < q := lt_of_le_of_ne hc₀_mem.1 (fun heq ↦ by
      have := hc₀_mem.2; rw [heq] at this; linarith)
    have hnc_right : ∀ x ∈ Set.Ioo c₀ q, deriv g x ≠ 0 := fun x hx hxd ↦ by
      have hle : x ≤ c₀ := le_csSup hC_bdd ⟨hx.2.le, hxd⟩
      linarith [hx.1]
    have hpos_right : ∀ x ∈ Set.Ioc c₀ q, 0 < deriv g x := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.2 with rfl | hxq
      · exact hq_pos
      · by_contra! hle
        obtain ⟨w, hw, hwd⟩ := isPreconnected_Icc.intermediate_value₂
          (Set.left_mem_Icc.mpr hxq.le) (Set.right_mem_Icc.mpr hxq.le)
          hcont_d.continuousOn continuousOn_const hle hq_pos.le
        rcases eq_or_lt_of_le hw.2 with rfl | hwq
        · linarith
        · exact hnc_right w ⟨hx.1.trans_le hw.1, hwq⟩ hwd
    by_cases hfix_in : ∃ w ∈ Set.Ioo c₀ q, g w = w
    · obtain ⟨w₀, hw₀_mem, hw₀_fix⟩ := hfix_in
      obtain ⟨u, huq, hwu, huf, hgt_uq⟩ :=
        largest_fixedPt_left_gt hcont_g hδ hgt hw₀_mem.2 hw₀_fix
      have hc₀_lt_u : c₀ < u := hw₀_mem.1.trans_le hwu
      exact ⟨u, huq, huf, fun x hx ↦ by
        rcases eq_or_lt_of_le hx.2 with rfl | hxq
        · exact hq_pos.ne'
        · exact hnc_right x ⟨hc₀_lt_u.trans_le hx.1, hxq⟩, hgt_uq⟩
    · exfalso
      have hstrict : StrictMonoOn g (Set.Icc c₀ q) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc c₀ q) hcont_g.continuousOn fun x hx ↦ ?_
        rw [interior_Icc] at hx
        exact hpos_right x ⟨hx.1, hx.2.le⟩
      let x₀ := q - min (δ / 2) ((q - c₀) / 2)
      have hx₀_in : x₀ ∈ Set.Ioo c₀ q :=
        ⟨by dsimp [x₀]; linarith [min_le_right (δ / 2) ((q - c₀) / 2)],
         by dsimp [x₀]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hc₀_lt))]⟩
      have hx₀_gt : x₀ < g x₀ := hgt x₀
        ⟨by dsimp [x₀]; linarith [min_le_left (δ / 2) ((q - c₀) / 2)], hx₀_in.2⟩
      have hall_gt : ∀ x ∈ Set.Ico c₀ q, x < g x := fun x hx ↦ by
        by_contra! hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rcases eq_or_lt_of_le hx.1 with rfl | hcx
          · obtain ⟨η, hη, hη_deriv⟩ := Metric.continuousAt_iff.mp
              (hcont_d.continuousAt) (1 / 2) (by norm_num)
            let x₁ := c₀ + min (η / 2) ((q - c₀) / 2)
            have hx₁_mem : x₁ ∈ Set.Ioo c₀ q :=
              ⟨by dsimp [x₁]; linarith [lt_min (half_pos hη) (half_pos (sub_pos.mpr hc₀_lt))],
               by dsimp [x₁]; linarith [min_le_right (η / 2) ((q - c₀) / 2)]⟩
            obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope g hx₁_mem.1
              (hcont_g.continuousOn.mono (Set.Icc_subset_Icc le_rfl hx₁_mem.2.le))
              (hdiff_g.differentiableOn.mono (Set.Ioo_subset_Icc_self.trans
                (Set.Icc_subset_Icc le_rfl hx₁_mem.2.le)))
            have hξ_dist : dist ξ c₀ < η := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
              dsimp [x₁] at hξ
              linarith [hξ.2, min_le_left (η / 2) ((q - c₀) / 2)]
            have hξ_lt : deriv g ξ < 1 / 2 := by
              have h1 := hη_deriv hξ_dist
              rw [hc₀_mem.2, Real.dist_eq, sub_zero, abs_lt] at h1
              exact h1.2
            have hmvt : g x₁ - g c₀ = deriv g ξ * (x₁ - c₀) := by
              rw [hξd, div_mul_cancel₀ _ (sub_ne_zero.mpr hx₁_mem.1.ne')]
            have hx₁_lt : g x₁ < x₁ := by nlinarith [hx₁_mem.1]
            obtain ⟨w₁, hw₁, hwf⟩ := exists_fixedPt_between hcont_g hx₁_lt hx₀_gt
            have hw₁_lo : min x₁ x₀ < w₁ := hw₁.1
            have hw₁_hi : w₁ < max x₁ x₀ := hw₁.2
            exact hfix_in ⟨w₁, ⟨lt_trans (lt_min hx₁_mem.1 hx₀_in.1) hw₁_lo,
              lt_trans hw₁_hi (max_lt hx₁_mem.2 hx₀_in.2)⟩, hwf⟩
          · exact hfix_in ⟨x, ⟨hcx, hx.2⟩, heq⟩
        · obtain ⟨w₁, hw₁, hwf⟩ := exists_fixedPt_between hcont_g hlt hx₀_gt
          have hw₁_lo : min x x₀ < w₁ := hw₁.1
          have hw₁_hi : w₁ < max x x₀ := hw₁.2
          exact hfix_in ⟨w₁, ⟨(le_min hx.1 hx₀_in.1.le).trans_lt hw₁_lo,
            lt_trans hw₁_hi (max_lt hx.2 hx₀_in.2)⟩, hwf⟩
      have horb_in : ∀ k : ℕ, 1 ≤ k → g^[k] c₀ ∈ Set.Ioo c₀ q := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base =>
          rw [Function.iterate_one]
          refine ⟨hall_gt c₀ ⟨le_rfl, hc₀_lt⟩, ?_⟩
          rw [← hq_fix]
          exact hstrict (Set.left_mem_Icc.mpr hc₀_lt.le) (Set.right_mem_Icc.mpr hc₀_lt.le) hc₀_lt
        | succ k hk ih =>
          rw [Function.iterate_succ_apply']
          refine ⟨ih.1.trans (hall_gt (g^[k] c₀) ⟨ih.1.le, ih.2⟩), ?_⟩
          rw [← hq_fix]
          exact hstrict ⟨ih.1.le, ih.2.le⟩ (Set.right_mem_Icc.mpr hc₀_lt.le) ih.2
      have horb_mono : Monotone (fun k : ℕ ↦ g^[k + 1] c₀) := by
        refine (strictMono_nat_of_lt_succ fun k ↦ ?_).monotone
        rw [Function.iterate_succ_apply' g (k + 1) c₀]
        have hmem := horb_in (k + 1) (Nat.succ_pos k)
        exact hall_gt _ ⟨hmem.1.le, hmem.2⟩
      have horb_bdd : BddAbove (Set.range (fun k : ℕ ↦ g^[k + 1] c₀)) :=
        ⟨q, fun y ⟨k, hk⟩ ↦ hk ▸ (horb_in (k + 1) (Nat.succ_pos k)).2.le⟩
      let L := ⨆ k : ℕ, g^[k + 1] c₀
      have htend : Tendsto (fun k : ℕ ↦ g^[k + 1] c₀) atTop (𝓝 L) :=
        tendsto_atTop_ciSup horb_mono horb_bdd
      have htend_succ : Tendsto (fun k : ℕ ↦ g (g^[k + 1] c₀)) atTop (𝓝 (g L)) :=
        hcont_g.continuousAt.tendsto.comp htend
      have htend_shift : Tendsto (fun k : ℕ ↦ g^[k + 1] c₀) atTop (𝓝 (g L)) :=
        (tendsto_add_atTop_iff_nat 1).mp
          (by simpa only [Function.iterate_succ_apply'] using htend_succ)
      have hL_fix : g L = L := tendsto_nhds_unique htend_shift htend
      have hL_in : L ∈ Set.Ioo c₀ q ∪ {q} := by
        have hc₀_lt_L : c₀ < L :=
          (horb_in 1 le_rfl).1.trans_le (le_ciSup horb_bdd 0)
        have hL_le_q : L ≤ q := ciSup_le fun k ↦ (horb_in (k + 1) (Nat.succ_pos k)).2.le
        rcases eq_or_lt_of_le hL_le_q with hLq | hLq
        · exact Or.inr hLq
        · exact Or.inl ⟨hc₀_lt_L, hLq⟩
      have hL_eq_q : L = q := by
        rcases hL_in with hL_ioo | hLq
        · exact (hfix_in ⟨L, hL_ioo, hL_fix⟩).elim
        · exact hLq
      rw [hL_eq_q] at htend
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend d hd
      have h1 := hN N le_rfl
      have h2 := hsep c₀ hc₀_mem.2 (N + 1) (Nat.le_add_left 1 N)
      rw [Real.dist_eq] at h1
      linarith
  · push Not at hcrit_left
    have hpos_left : ∀ x ≤ q, 0 < deriv g x := fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · exact hq_pos
      · by_contra! hle
        obtain ⟨w, hw, hwd⟩ := intermediate_value_Icc hlt.le hcont_d.continuousOn
          ⟨hle, hq_pos.le⟩
        rcases eq_or_lt_of_le hw.2 with rfl | hwq
        · linarith
        · exact hcrit_left w hwq hwd
    by_cases hfix_left : ∃ a₀ < q, g a₀ = a₀
    · obtain ⟨a₀, ha₀q, ha₀f⟩ := hfix_left
      obtain ⟨u, huq, _, huf, hgt_uq⟩ :=
        largest_fixedPt_left_gt hcont_g hδ hgt ha₀q ha₀f
      exact Or.inl ⟨u, huq, huf, fun x hx ↦ (hpos_left x hx.2).ne', hgt_uq⟩
    · push Not at hfix_left
      right
      refine ⟨hpos_left, fun x hx ↦ ?_⟩
      let x₀ := q - min (δ / 2) ((q - x) / 2)
      have hx₀_in : x₀ ∈ Set.Ioo (q - δ) q :=
        ⟨by dsimp [x₀]; linarith [min_le_left (δ / 2) ((q - x) / 2)],
         by dsimp [x₀]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx))]⟩
      have hx₀_gt : x₀ < g x₀ := hgt x₀ hx₀_in
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hfix_left x hx heq
      · obtain ⟨w, hw, hwf⟩ := exists_fixedPt_between hcont_g hlt hx₀_gt
        exact hfix_left w (lt_trans hw.2 (max_lt hx hx₀_in.2)) hwf

private lemma right_fixedPt_or_no_crit {g : ℝ → ℝ} {q δ d : ℝ}
    (hg : HasNegSchwarzianOn g Set.univ)
    (hq_fix : g q = q) (hq_pos : 0 < deriv g q)
    (hδ : 0 < δ) (hlt : ∀ x ∈ Set.Ioo q (q + δ), g x < x)
    (hd : 0 < d) (hsep : ∀ c : ℝ, deriv g c = 0 → ∀ k : ℕ, 1 ≤ k → d ≤ |g^[k] c - q|) :
    (∃ v > q, g v = v ∧ (∀ x ∈ Set.Icc q v, deriv g x ≠ 0) ∧ ∀ x ∈ Set.Ioo q v, g x < x) ∨
      ((∀ x ≥ q, 0 < deriv g x) ∧ ∀ x > q, g x < x) := by
  let g' : ℝ → ℝ := fun x ↦ -g (-x)
  have hdiff_g : ∀ x, DifferentiableAt ℝ g x :=
    fun x ↦ (hg.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
  have hg' : HasNegSchwarzianOn g' Set.univ := hasNegSchwarzianOn_conj_neg hg
  have hq_fix' : g' (-q) = -q := by simp [g', hq_fix]
  have hq_pos' : 0 < deriv g' (-q) := by
    have hdq : deriv g' (-q) = deriv g q := by
      simpa [g'] using deriv_conj_neg (-q) (by simpa using hdiff_g q)
    linarith
  have hgt' : ∀ x ∈ Set.Ioo (-q - δ) (-q), x < g' x := fun x hx ↦ by
    have hx' : -x ∈ Set.Ioo q (q + δ) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have := hlt (-x) hx'
    dsimp [g']
    linarith
  have hsep' : ∀ c : ℝ, deriv g' c = 0 → ∀ k : ℕ, 1 ≤ k → d ≤ |g'^[k] c - (-q)| := by
    intro c hcd k hk
    have hdc : deriv g' c = deriv g (-c) := deriv_conj_neg c (hdiff_g (-c))
    rw [hdc] at hcd
    rw [show g'^[k] c = -g^[k] (-c) from iterate_conj_neg g k c]
    have h1 := hsep (-c) hcd k hk
    rwa [show -g^[k] (-c) - -q = -(g^[k] (-c) - q) by ring, abs_neg]
  rcases left_fixedPt_or_no_crit hg' hq_fix' hq_pos' hδ hgt' hd hsep' with
    ⟨u, huq, huf, hnc', hgt_uq⟩ | ⟨hpos', hgt_all⟩
  · left
    refine ⟨-u, by linarith, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 : -g (-u) = u := huf
      linarith
    · have hx' : -x ∈ Set.Icc u (-q) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hdx : deriv g' (-x) = deriv g x := by
        simpa [g'] using deriv_conj_neg (-x) (by simpa using hdiff_g x)
      exact hdx ▸ hnc' (-x) hx'
    · have hx' : -x ∈ Set.Ioo u (-q) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h1 := hgt_uq (-x) hx'
      dsimp [g'] at h1
      rw [neg_neg] at h1
      linarith
  · right
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hdx : deriv g' (-x) = deriv g x := by
        simpa [g'] using deriv_conj_neg (-x) (by simpa using hdiff_g x)
      exact hdx ▸ hpos' (-x) (by linarith)
    · have h1 := hgt_all (-x) (by linarith)
      dsimp [g'] at h1
      rw [neg_neg] at h1
      linarith

private lemma local_lt_id_right_of_deriv_eq_one_of_deriv2_neg {g : ℝ → ℝ} {q : ℝ}
    (hg : HasNegSchwarzianOn g Set.univ) (hq_fix : g q = q) (hq_one : deriv g q = 1)
    (hd2 : iteratedDeriv 2 g q < 0) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo q (q + δ), g x < x := by
  have hC3 := hg.contDiffAt (Set.mem_univ q)
  have hdf2 : ContDiffAt ℝ 2 (deriv g) q := hC3.derivWithin (by norm_num)
  have hddf1 : ContDiffAt ℝ 1 (deriv (deriv g)) q := hdf2.derivWithin (by norm_num)
  have hcont_g : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg.contDiffAt (Set.mem_univ x)).continuousAt
  have hdiff_g : Differentiable ℝ g :=
    fun x ↦ (hg.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
  have hcont_d1 : Continuous (deriv g) := continuous_iff_continuousAt.mpr fun x ↦
    (((hg.contDiffAt (Set.mem_univ x)).derivWithin (m := 2) (by norm_num)).differentiableAt
      (by norm_num)).continuousAt
  have hdiff_d1 : Differentiable ℝ (deriv g) := fun x ↦
    ((hg.contDiffAt (Set.mem_univ x)).derivWithin (m := 2) (by norm_num)).differentiableAt
      (by norm_num)
  have hd2_at : deriv (deriv g) q < 0 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hd2
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (hddf1.continuousAt) (-(deriv (deriv g) q) / 2) (by linarith)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨η, hη, hηd⟩ := exists_deriv_eq_slope g hx.1
    hcont_g.continuousOn (hdiff_g.differentiableOn.mono Set.Ioo_subset_Icc_self)
  have hη_lt : deriv g η < 1 := by
    obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope (deriv g) hη.1
      hcont_d1.continuousOn (hdiff_d1.differentiableOn.mono Set.Ioo_subset_Icc_self)
    have hξ_dist : dist ξ q < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
      linarith [hξ.2, hη.2, hx.2]
    have hξ_neg : deriv (deriv g) ξ < 0 := by
      have h1 := hball hξ_dist
      rw [Real.dist_eq, abs_lt] at h1
      linarith [h1.2]
    have hmvt : deriv g η - deriv g q = deriv (deriv g) ξ * (η - q) := by
      rw [hξd, div_mul_cancel₀ _ (sub_ne_zero.mpr hη.1.ne')]
    nlinarith [hη.1]
  have hmvt : g x - g q = deriv g η * (x - q) := by
    rw [hηd, div_mul_cancel₀ _ (sub_ne_zero.mpr hx.1.ne')]
  nlinarith [hx.1]

private lemma local_attracted_side_of_deriv_eq_one {g : ℝ → ℝ} {q : ℝ}
    (hg : HasNegSchwarzianOn g Set.univ) (hq_fix : g q = q) (hq_one : deriv g q = 1) :
    (∃ δ > 0, ∀ x ∈ Set.Ioo (q - δ) q, x < g x) ∨
      (∃ δ > 0, ∀ x ∈ Set.Ioo q (q + δ), g x < x) := by
  have hS : schwarzian g q < 0 := hg.schwarzian_lt_zero (Set.mem_univ q) (by linarith)
  rw [schwarzian_def, hq_one, div_one, div_one] at hS
  rcases lt_trichotomy (iteratedDeriv 2 g q) 0 with hd2_neg | hd2_zero | hd2_pos
  · exact Or.inr (local_lt_id_right_of_deriv_eq_one_of_deriv2_neg hg hq_fix hq_one hd2_neg)
  · left
    have hC3 := hg.contDiffAt (Set.mem_univ q)
    have hdf2 : ContDiffAt ℝ 2 (deriv g) q := hC3.derivWithin (by norm_num)
    have hddf1 : ContDiffAt ℝ 1 (deriv (deriv g)) q := hdf2.derivWithin (by norm_num)
    have hcont_g : Continuous g :=
      continuous_iff_continuousAt.mpr fun x ↦ (hg.contDiffAt (Set.mem_univ x)).continuousAt
    have hdiff_g : Differentiable ℝ g :=
      fun x ↦ (hg.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
    have hcont_d1 : Continuous (deriv g) := continuous_iff_continuousAt.mpr fun x ↦
      (((hg.contDiffAt (Set.mem_univ x)).derivWithin (m := 2) (by norm_num)).differentiableAt
        (by norm_num)).continuousAt
    have hdiff_d1 : Differentiable ℝ (deriv g) := fun x ↦
      ((hg.contDiffAt (Set.mem_univ x)).derivWithin (m := 2) (by norm_num)).differentiableAt
        (by norm_num)
    have h3 : iteratedDeriv 3 g q < 0 := by
      have hsq : iteratedDeriv 2 g q ^ 2 = 0 := by rw [hd2_zero]; norm_num
      linarith
    have hd3_at : deriv (deriv (deriv g)) q < 0 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h3
    have hd2_deriv : HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) q) q :=
      (hddf1.differentiableAt (by norm_num)).hasDerivAt
    obtain ⟨δ, hδ, hslope_neg⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hd2_deriv.tendsto_slope.eventually_lt_const hd3_at))
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    obtain ⟨η, hη, hηd⟩ := exists_deriv_eq_slope g hx.2
      hcont_g.continuousOn (hdiff_g.differentiableOn.mono Set.Ioo_subset_Icc_self)
    have hη_lt : deriv g η < 1 := by
      obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope (deriv g) hη.2
        hcont_d1.continuousOn (hdiff_d1.differentiableOn.mono Set.Ioo_subset_Icc_self)
      have hξ_pos : 0 < deriv (deriv g) ξ := by
        have hξ_dist : dist ξ q < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
          linarith [hx.1, hη.1, hξ.1]
        have h1 := hslope_neg hξ_dist hξ.2.ne
        rw [slope_def_field] at h1
        have hd2_at : deriv (deriv g) q = 0 := by
          simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hd2_zero
        rw [hd2_at, sub_zero] at h1
        exact ((div_neg_iff.mp h1).resolve_right (fun h ↦ by linarith [hξ.2])).1
      have hmvt : deriv g q - deriv g η = deriv (deriv g) ξ * (q - η) := by
        rw [hξd, div_mul_cancel₀ _ (sub_ne_zero.mpr hη.2.ne')]
      nlinarith [hη.2]
    have hmvt : g q - g x = deriv g η * (q - x) := by
      rw [hηd, div_mul_cancel₀ _ (sub_ne_zero.mpr hx.2.ne')]
    nlinarith [hx.2]
  · left
    let g' : ℝ → ℝ := fun x ↦ -g (-x)
    have hdiff_g : ∀ x, DifferentiableAt ℝ g x :=
      fun x ↦ (hg.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
    have hdiff_dg : ∀ x, DifferentiableAt ℝ (deriv g) x := fun x ↦
      ((hg.contDiffAt (Set.mem_univ x)).derivWithin (m := 2) (by norm_num)).differentiableAt
        (by norm_num)
    have hg' : HasNegSchwarzianOn g' Set.univ := hasNegSchwarzianOn_conj_neg hg
    have hq_fix' : g' (-q) = -q := by simp [g', hq_fix]
    have hq_one' : deriv g' (-q) = 1 := by
      have hdq : deriv g' (-q) = deriv g q := by
        simpa [g'] using deriv_conj_neg (-q) (by simpa using hdiff_g q)
      linarith
    have hd2' : iteratedDeriv 2 g' (-q) < 0 := by
      have hd1_eq : deriv g' = fun x : ℝ ↦ deriv g (-x) := funext fun x ↦ by
        simpa [g'] using deriv_conj_neg x (hdiff_g (-x))
      have hd2_eq : deriv (deriv g') (-q) = -deriv (deriv g) q := by
        rw [hd1_eq]
        have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) (-q) := (hasDerivAt_id (-q)).neg
        have h2 : HasDerivAt (fun t : ℝ ↦ deriv g (-t))
            (deriv (deriv g) (-(-q)) * (-1)) (-q) :=
          (by simpa using hdiff_dg q : DifferentiableAt ℝ (deriv g) (-(-q))).hasDerivAt.comp
            (-q) h1
        simpa using h2.deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_eq]
      have hd2_at : 0 < deriv (deriv g) q := by
        simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hd2_pos
      linarith
    obtain ⟨δ, hδ, hlt'⟩ :=
      local_lt_id_right_of_deriv_eq_one_of_deriv2_neg hg' hq_fix' hq_one' hd2'
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hx' : -x ∈ Set.Ioo (-q) (-q + δ) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 : -g (-(-x)) < -x := hlt' (-x) hx'
    rw [neg_neg] at h1
    linarith

/-- Every $p$-fold iterate of an everywhere differentiable map $f : \mathbb{R} \to \mathbb{R}$ is
differentiable at every $x \in \mathbb{R}$. -/
theorem iterate_differentiableAt {f : ℝ → ℝ} (hf : ∀ x, DifferentiableAt ℝ f x) :
    ∀ (p : ℕ) (x : ℝ), DifferentiableAt ℝ (f^[p]) x
  | 0, _ => differentiableAt_id
  | p + 1, x => by
    rw [Function.iterate_succ']
    exact (hf (f^[p] x)).comp x (iterate_differentiableAt hf p x)

private lemma iterate_deriv_ne_zero {f : ℝ → ℝ} (hf : ∀ x, DifferentiableAt ℝ f x) (q : ℝ) :
    ∀ p : ℕ, (∀ k : ℕ, deriv f (f^[k] q) ≠ 0) → deriv (f^[p]) q ≠ 0
  | 0, _ => by simp
  | p + 1, h => by
    rw [Function.iterate_succ', deriv_comp q (hf (f^[p] q)) (iterate_differentiableAt hf p q)]
    exact mul_ne_zero (h p) (iterate_deriv_ne_zero hf q p h)

/-- If $(f^{[p]})'(c) = 0$ for an everywhere differentiable map $f : \mathbb{R} \to \mathbb{R}$,
then $f'(f^{[j]}(c)) = 0$ for some $0 \le j < p$. -/
theorem iterate_crit_back {f : ℝ → ℝ} (hf : ∀ x, DifferentiableAt ℝ f x) :
    ∀ (p : ℕ) (c : ℝ), deriv (f^[p]) c = 0 → ∃ j < p, deriv f (f^[j] c) = 0
  | 0, c, hd => by simp at hd
  | p + 1, c, hd => by
    rw [Function.iterate_succ', deriv_comp c (hf (f^[p] c)) (iterate_differentiableAt hf p c)] at hd
    rcases mul_eq_zero.mp hd with hfn | hiter
    · exact ⟨p, Nat.lt_succ_self p, hfn⟩
    · obtain ⟨j, hj, hfj⟩ := iterate_crit_back hf p c hiter
      exact ⟨j, Nat.lt_succ_of_lt hj, hfj⟩

/-- Linear growth bound $|f^{[p]}(x) - x| \le p M$ for maps with $|f(x) - x| \le M$. -/
theorem iterate_disp_bound {f : ℝ → ℝ} {M : ℝ} (hbdd : ∀ x : ℝ, |f x - x| ≤ M) :
    ∀ (p : ℕ) (x : ℝ), |f^[p] x - x| ≤ p * M
  | 0, x => by simp
  | p + 1, x => by
    rw [Function.iterate_succ_apply']
    have h1 := hbdd (f^[p] x)
    have h2 := iterate_disp_bound hbdd p x
    have htri : |f (f^[p] x) - x| ≤ |f (f^[p] x) - f^[p] x| + |f^[p] x - x| := by
      simpa [sub_eq_add_neg, add_assoc] using abs_add_le (f (f^[p] x) - f^[p] x) (f^[p] x - x)
    push_cast
    linarith

/-- Every globally defined $C^3$ map $g : \mathbb{R} \to \mathbb{R}$ with negative Schwarzian
derivative and bounded displacement $|g(x) - x| \le M$ admits at least one critical point. -/
theorem HasNegSchwarzianOn.exists_crit_of_bdd_disp {g : ℝ → ℝ} {M : ℝ}
    (hg : HasNegSchwarzianOn g Set.univ) (hbdd : ∀ x : ℝ, |g x - x| ≤ M) :
    ∃ c : ℝ, deriv g c = 0 := by
  by_contra! hnc
  have hcont_g : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg.contDiffAt (Set.mem_univ x)).continuousAt
  have hdiff_g : Differentiable ℝ g :=
    fun x ↦ (hg.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
  have hcont_d : Continuous (deriv g) := continuous_iff_continuousAt.mpr fun x ↦
    (((hg.contDiffAt (Set.mem_univ x)).derivWithin (m := 2) (by norm_num)).differentiableAt
      (by norm_num)).continuousAt
  have hpos_all : ∀ x : ℝ, 0 < deriv g x := by
    have hgt1 : g (2 * M + 1) > g 0 := by
      have h0 : |g 0 - 0| ≤ M := hbdd 0
      have h1 : |g (2 * M + 1) - (2 * M + 1)| ≤ M := hbdd (2 * M + 1)
      have hM : 0 ≤ M := (abs_nonneg _).trans h0
      linarith [(abs_le.mp h0).2, (abs_le.mp h1).1]
    have h01 : (0 : ℝ) < 2 * M + 1 := by linarith [(abs_nonneg _).trans (hbdd 0)]
    have hsub0 : (0 : ℝ) < (2 * M + 1) - 0 := by linarith
    obtain ⟨c₀, _, hc₀d⟩ := exists_deriv_eq_slope g h01 hcont_g.continuousOn
      (hdiff_g.differentiableOn.mono Set.Ioo_subset_Icc_self)
    have hc₀_pos : 0 < deriv g c₀ := by
      rw [hc₀d]
      exact div_pos (by linarith) hsub0
    intro x
    by_contra! hle
    rcases le_total x c₀ with hxc | hcx
    · obtain ⟨w, _, hwd⟩ := intermediate_value_Icc hxc hcont_d.continuousOn ⟨hle, hc₀_pos.le⟩
      exact hnc w hwd
    · obtain ⟨w, _, hwd⟩ := intermediate_value_Icc' hcx hcont_d.continuousOn ⟨hle, hc₀_pos.le⟩
      exact hnc w hwd
  let Ψ : ℝ → ℝ := fun t ↦ Real.exp (-1 / 2 * Real.log (deriv g t))
  have hconv := invSqrt_convexOn_of_pos_deriv convex_univ hg (fun x _ ↦ hpos_all x)
  have hgrowth : ∀ {h : ℝ → ℝ}, HasNegSchwarzianOn h Set.univ →
      (∀ x : ℝ, |h x - x| ≤ M) → (∀ x : ℝ, 0 < deriv h x) →
      (∃ x₁ > 0, Real.exp (-1 / 2 * Real.log (deriv h 0)) <
        Real.exp (-1 / 2 * Real.log (deriv h x₁))) → False := by
    intro h hh hbdd_h hpos_h ⟨x₁, hx₁, hlt⟩
    let Φ : ℝ → ℝ := fun t ↦ Real.exp (-1 / 2 * Real.log (deriv h t))
    have hconv_h := invSqrt_convexOn_of_pos_deriv convex_univ hh (fun x _ ↦ hpos_h x)
    set α : ℝ := (Φ x₁ - Φ 0) / x₁
    have hα_pos : 0 < α := div_pos (sub_pos.mpr hlt) hx₁
    have hΦ_ge : ∀ x ≥ x₁, α * x ≤ Φ x := fun x hx ↦ by
      have hden : 0 < x := hx₁.trans_le hx
      have h1 := hconv_h.2 (Set.mem_univ 0) (Set.mem_univ x)
        (div_nonneg (sub_nonneg.mpr hx) hden.le) (div_nonneg hx₁.le hden.le)
        (by field_simp; ring)
      have hcomb : ((x - x₁) / x) • (0 : ℝ) + (x₁ / x) • x = x₁ := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        exact div_mul_cancel₀ x₁ hden.ne'
      rw [hcomb] at h1
      simp only [smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hden.le
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden.ne', ← mul_assoc,
        mul_div_cancel₀ _ hden.ne'] at h2
      have hΦ0 : 0 < Φ 0 := Real.exp_pos _
      change x * Φ x₁ ≤ (x - x₁) * Φ 0 + x₁ * Φ x at h2
      have h3 : (Φ x₁ - Φ 0) * x ≤ x₁ * Φ x := calc
        (Φ x₁ - Φ 0) * x = x * Φ x₁ - x * Φ 0 := by ring
        _ ≤ ((x - x₁) * Φ 0 + x₁ * Φ x) - x * Φ 0 := sub_le_sub_right h2 _
        _ = x₁ * Φ x - x₁ * Φ 0 := by ring
        _ ≤ x₁ * Φ x := sub_le_self _ (mul_pos hx₁ hΦ0).le
      have h4 : α * x * x₁ ≤ Φ x * x₁ := by
        dsimp [α]
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hx₁.ne']
        exact h3.trans_eq (mul_comm x₁ (Φ x))
      exact le_of_mul_le_mul_right h4 hx₁
    have hd_le : ∀ x ≥ x₁, deriv h x ≤ (α * x)⁻¹ ^ 2 := fun x hx ↦ by
      have h1 : Real.log (α * x) ≤ -1 / 2 * Real.log (deriv h x) := by
        rw [← Real.exp_le_exp, Real.exp_log (mul_pos hα_pos (hx₁.trans_le hx))]
        exact hΦ_ge x hx
      have h2 : Real.log (deriv h x) ≤ Real.log ((α * x)⁻¹ ^ 2) := by
        rw [Real.log_pow, Real.log_inv]
        push_cast
        linarith
      exact (Real.log_le_log_iff (hpos_h x) (sq_pos_of_pos (inv_pos.mpr
        (mul_pos hα_pos (hx₁.trans_le hx))))).mp h2
    have hcont_h : Continuous h :=
      continuous_iff_continuousAt.mpr fun x ↦ (hh.contDiffAt (Set.mem_univ x)).continuousAt
    have hdiff_h : Differentiable ℝ h :=
      fun x ↦ (hh.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
    have hstep : ∀ k : ℕ, h ((2 : ℝ) ^ (k + 1) * x₁) - h ((2 : ℝ) ^ k * x₁) ≤
        x₁⁻¹ * α⁻¹ ^ 2 * (1 / 2 : ℝ) ^ k := fun k ↦ by
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlt_k : (2 : ℝ) ^ k * x₁ < (2 : ℝ) ^ (k + 1) * x₁ := by
        rw [pow_succ]
        nlinarith
      obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope h hlt_k hcont_h.continuousOn
        (hdiff_h.differentiableOn.mono Set.Ioo_subset_Icc_self)
      have h1le2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hx₁_le_2k : x₁ ≤ (2 : ℝ) ^ k * x₁ := le_mul_of_one_le_left hx₁.le h1le2k
      have hx₁_le_ξ : x₁ ≤ ξ := hx₁_le_2k.trans hξ.1.le
      have hd_ξ := hd_le ξ hx₁_le_ξ
      have hinv_le : (α * ξ)⁻¹ ^ 2 ≤ (α * ((2 : ℝ) ^ k * x₁))⁻¹ ^ 2 := by
        have hpos1 : 0 < α * ((2 : ℝ) ^ k * x₁) := mul_pos hα_pos (mul_pos h2k hx₁)
        have hle1 : α * ((2 : ℝ) ^ k * x₁) ≤ α * ξ :=
          mul_le_mul_of_nonneg_left hξ.1.le hα_pos.le
        exact pow_le_pow_left₀ (inv_nonneg.mpr (mul_pos hα_pos (hx₁.trans_le hx₁_le_ξ)).le)
          (inv_anti₀ hpos1 hle1) 2
      have hmvt : h ((2 : ℝ) ^ (k + 1) * x₁) - h ((2 : ℝ) ^ k * x₁) =
          deriv h ξ * ((2 : ℝ) ^ (k + 1) * x₁ - (2 : ℝ) ^ k * x₁) := by
        rw [hξd, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt_k.ne')]
      have hsub_eq : (2 : ℝ) ^ (k + 1) * x₁ - (2 : ℝ) ^ k * x₁ = (2 : ℝ) ^ k * x₁ := by
        rw [pow_succ]; ring
      rw [hmvt, hsub_eq]
      have hstep1 : deriv h ξ * ((2 : ℝ) ^ k * x₁) ≤
          (α * ((2 : ℝ) ^ k * x₁))⁻¹ ^ 2 * ((2 : ℝ) ^ k * x₁) :=
        mul_le_mul_of_nonneg_right (hd_ξ.trans hinv_le) (mul_pos h2k hx₁).le
      have hstep2 : (α * ((2 : ℝ) ^ k * x₁))⁻¹ ^ 2 * ((2 : ℝ) ^ k * x₁) =
          x₁⁻¹ * α⁻¹ ^ 2 * (1 / 2 : ℝ) ^ k := by
        have h2k_ne : (2 : ℝ) ^ k ≠ 0 := h2k.ne'
        have hα_ne : α ≠ 0 := hα_pos.ne'
        have hx₁_ne : x₁ ≠ 0 := hx₁.ne'
        have hhalf : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        field_simp
        exact hhalf.symm
      exact hstep1.trans_eq hstep2
    have hsum : ∀ m : ℕ,
        ∑ k ∈ Finset.range m, (h ((2 : ℝ) ^ (k + 1) * x₁) - h ((2 : ℝ) ^ k * x₁)) =
          h ((2 : ℝ) ^ m * x₁) - h x₁ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k ≤ 2 := fun m ↦ by
      have h1 : ∀ n : ℕ,
          (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) * (1 - 1 / 2) = 1 - (1 / 2 : ℝ) ^ n := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
          ring
      have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      linarith [h1 m]
    have htele : ∀ m : ℕ, h ((2 : ℝ) ^ m * x₁) - h x₁ ≤ 2 * (x₁⁻¹ * α⁻¹ ^ 2) := fun m ↦ by
      have hbound : ∑ k ∈ Finset.range m, (h ((2 : ℝ) ^ (k + 1) * x₁) - h ((2 : ℝ) ^ k * x₁)) ≤
          ∑ k ∈ Finset.range m, x₁⁻¹ * α⁻¹ ^ 2 * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ ↦ hstep k
      have hcoeff : 0 ≤ x₁⁻¹ * α⁻¹ ^ 2 := mul_nonneg (inv_nonneg.mpr hx₁.le) (sq_nonneg _)
      rw [hsum m, ← Finset.mul_sum] at hbound
      linarith [mul_le_mul_of_nonneg_left (hgeom m) hcoeff]
    obtain ⟨m, hm⟩ := exists_nat_gt ((M + h x₁ + 2 * (x₁⁻¹ * α⁻¹ ^ 2) + 1) / x₁)
    have hm_ge : (m : ℝ) ≤ (2 : ℝ) ^ m := by
      have : m < 2 ^ m := Nat.lt_two_pow_self
      exact_mod_cast this.le
    have h1 := htele m
    have h2 : (2 : ℝ) ^ m * x₁ - M ≤ h ((2 : ℝ) ^ m * x₁) := by
      linarith [(abs_le.mp (hbdd_h ((2 : ℝ) ^ m * x₁))).1]
    have h3 : (M + h x₁ + 2 * (x₁⁻¹ * α⁻¹ ^ 2) + 1) < (m : ℝ) * x₁ := by
      rwa [div_lt_iff₀ hx₁] at hm
    have h4 : (m : ℝ) * x₁ ≤ (2 : ℝ) ^ m * x₁ := mul_le_mul_of_nonneg_right hm_ge hx₁.le
    linarith
  by_cases hpos_side : ∃ x₁ > 0, Ψ 0 < Ψ x₁
  · exact hgrowth hg hbdd hpos_all hpos_side
  · push Not at hpos_side
    by_cases hneg_side : ∃ x₁ < 0, Ψ 0 < Ψ x₁
    · obtain ⟨x₁, hx₁, hlt⟩ := hneg_side
      let g' : ℝ → ℝ := fun x ↦ -g (-x)
      have hg' : HasNegSchwarzianOn g' Set.univ := hasNegSchwarzianOn_conj_neg hg
      have hbdd' : ∀ x : ℝ, |g' x - x| ≤ M := fun x ↦ by
        have h1 := hbdd (-x)
        rwa [show g' x - x = -(g (-x) - (-x)) by dsimp [g']; ring, abs_neg]
      have hpos' : ∀ x : ℝ, 0 < deriv g' x := fun x ↦ by
        have h1 : deriv g' x = deriv g (-x) := deriv_conj_neg x (hdiff_g (-x))
        rw [h1]
        exact hpos_all (-x)
      refine hgrowth hg' hbdd' hpos' ⟨-x₁, neg_pos.mpr hx₁, ?_⟩
      have hd0 : deriv g' 0 = deriv g 0 := by
        dsimp [g']
        simpa using deriv_conj_neg (0 : ℝ) (by simpa using hdiff_g 0)
      have hd1 : deriv g' (-x₁) = deriv g x₁ := by
        dsimp [g']
        simpa using deriv_conj_neg (-x₁) (by simpa using hdiff_g x₁)
      dsimp [Ψ] at hlt
      rw [hd0, hd1]
      exact hlt
    · push Not at hneg_side
      have hΨ_const : ∀ x > 0, Ψ x = Ψ 0 := fun x hx ↦ by
        have hle1 : Ψ x ≤ Ψ 0 := hpos_side x hx
        have hle2 : Ψ (-x) ≤ Ψ 0 := hneg_side (-x) (neg_neg_of_pos hx)
        have hconv0 := hconv.2 (Set.mem_univ (-x)) (Set.mem_univ x)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have hcomb : (1 / 2 : ℝ) • (-x) + (1 / 2 : ℝ) • x = 0 := by
          simp only [smul_eq_mul]; ring
        rw [hcomb] at hconv0
        simp only [smul_eq_mul] at hconv0
        dsimp [Ψ] at hle1 hle2
        dsimp [Ψ]
        linarith
      have hd_eq : Set.EqOn (deriv g) (fun _ ↦ deriv g 0) (Set.Ioi 0) := fun x hx ↦ by
        have h1 := Real.exp_injective (hΨ_const x hx)
        have h2 : Real.log (deriv g x) = Real.log (deriv g 0) := by linarith
        exact (Real.log_injOn_pos (hpos_all x) (hpos_all 0)) h2
      have hev : deriv g =ᶠ[𝓝 1] fun _ : ℝ ↦ deriv g 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds zero_lt_one, hd_eq⟩
      have hd2 : iteratedDeriv 2 g 1 = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, deriv_const]
      have hd3 : iteratedDeriv 3 g 1 = 0 := by
        have hev2 : deriv (deriv g) =ᶠ[𝓝 1] fun _ : ℝ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with y hy
          have hy_nhds : deriv g =ᶠ[𝓝 y] fun _ : ℝ ↦ deriv g 0 :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds hy, hd_eq⟩
          rw [hy_nhds.deriv_eq, deriv_const]
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hev2.deriv_eq, deriv_const]
      have hS1 : schwarzian g 1 = 0 := by
        rw [schwarzian_def, hd3, hd2]
        ring
      linarith [hg.schwarzian_lt_zero (Set.mem_univ 1) (hpos_all 1).ne']

/-- **Hyperbolicity of non-postcritical periodic points**: if $f : \mathbb{R} \to \mathbb{R}$
has negative Schwarzian on $\mathbb{R}$ and bounded displacement $|f(x) - x| \le M$, then every
periodic point $q$ ($f^{[p]}(q) = q$, $p \ge 1$) whose orbit avoids critical points and stays at
positive distance from all forward critical orbits satisfies $|(f^{[p]})'(q)| > 1$. -/
theorem HasNegSchwarzianOn.one_lt_abs_deriv_iterate_of_not_postcritical
    {f : ℝ → ℝ} {M d q : ℝ} {p : ℕ}
    (hf : HasNegSchwarzianOn f Set.univ) (hbdd : ∀ x : ℝ, |f x - x| ≤ M)
    (hp : 1 ≤ p) (hq_fix : f^[p] q = q)
    (hq_nc : ∀ k : ℕ, deriv f (f^[k] q) ≠ 0)
    (hd : 0 < d) (hsep : ∀ c : ℝ, deriv f c = 0 → ∀ m : ℕ, 1 ≤ m → d ≤ |f^[m] c - q|) :
    1 < |deriv (f^[p]) q| := by
  by_contra! hle
  have hdiff_f : ∀ x, DifferentiableAt ℝ f x :=
    fun x ↦ (hf.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
  have hfp_ne : deriv (f^[p]) q ≠ 0 := iterate_deriv_ne_zero hdiff_f q p hq_nc
  have hdiff_fp : DifferentiableAt ℝ (f^[p]) q := iterate_differentiableAt hdiff_f p q
  let p' : ℕ := if 0 < deriv (f^[p]) q then p else 2 * p
  have hp' : 1 ≤ p' := by
    dsimp [p']
    split_ifs <;> omega
  let g : ℝ → ℝ := f^[p']
  have hg : HasNegSchwarzianOn g Set.univ := hf.iterate (Set.mapsTo_univ _ _) hp'
  have hq_fix' : g q = q := by
    dsimp [g, p']
    split_ifs
    · exact hq_fix
    · rw [two_mul, Function.iterate_add_apply, hq_fix, hq_fix]
  have hderiv_g : 0 < deriv g q ∧ deriv g q ≤ 1 := by
    dsimp [g, p']
    split_ifs with hpos
    · exact ⟨hpos, (le_abs_self _).trans hle⟩
    · push Not at hpos
      have hneg : deriv (f^[p]) q < 0 := lt_of_le_of_ne hpos hfp_ne
      have hd2 : deriv (f^[2 * p]) q = deriv (f^[p]) q ^ 2 := by
        rw [two_mul, Function.iterate_add, deriv_comp q
          (by rw [hq_fix]; exact hdiff_fp) hdiff_fp, hq_fix, sq]
      rw [hd2]
      have hsq_pos : 0 < deriv (f^[p]) q ^ 2 := sq_pos_of_ne_zero hfp_ne
      have habs : |deriv (f^[p]) q| = -deriv (f^[p]) q := abs_of_neg hneg
      have hsq_le : deriv (f^[p]) q ^ 2 ≤ 1 := by nlinarith
      exact ⟨hsq_pos, hsq_le⟩
  have hbdd_g : ∀ x : ℝ, |g x - x| ≤ p' * M := fun x ↦ iterate_disp_bound hbdd p' x
  have hsep_g : ∀ c : ℝ, deriv g c = 0 → ∀ k : ℕ, 1 ≤ k → d ≤ |g^[k] c - q| := by
    intro c hcd k hk
    obtain ⟨j, hj, hfc⟩ := iterate_crit_back hdiff_f p' c hcd
    have heq : g^[k] c = f^[k * p' - j] (f^[j] c) := by
      have hle_jp : j ≤ k * p' := hj.le.trans (Nat.le_mul_of_pos_left p' hk)
      rw [← Function.iterate_mul, mul_comm p' k, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hle_jp]
    rw [heq]
    have hm : 1 ≤ k * p' - j := by
      have h1 : 1 ≤ p' - j := Nat.sub_pos_of_lt hj
      have h2 : p' - j ≤ k * p' - j := Nat.sub_le_sub_right (Nat.le_mul_of_pos_left p' hk) j
      exact h1.trans h2
    exact hsep (f^[j] c) hfc (k * p' - j) hm
  have hcont_g : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg.contDiffAt (Set.mem_univ x)).continuousAt
  have hdiff_g_all : Differentiable ℝ g :=
    fun x ↦ (hg.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
  have hcont_dg : Continuous (deriv g) := continuous_iff_continuousAt.mpr fun x ↦
    (((hg.contDiffAt (Set.mem_univ x)).derivWithin (m := 2) (by norm_num)).differentiableAt
      (by norm_num)).continuousAt
  have hleft_no_crit_lt_one : ∀ δ > 0, (∀ x ∈ Set.Ioo (q - δ) q, x < g x) →
      (∀ x ≤ q, 0 < deriv g x) → deriv g q = 1 → False := by
    intro δ hδ hgt hpos_left hq_one
    let x₀ : ℝ := q - min (δ / 2) 1
    have hx₀q : x₀ < q := by dsimp [x₀]; linarith [lt_min (half_pos hδ) zero_lt_one]
    have hx₀_mem : x₀ ∈ Set.Ioo (q - δ) q :=
      ⟨by dsimp [x₀]; linarith [min_le_left (δ / 2) 1], hx₀q⟩
    obtain ⟨c₂, hc₂, hc₂d⟩ := exists_deriv_eq_slope g hx₀q
      hcont_g.continuousOn (hdiff_g_all.differentiableOn.mono Set.Ioo_subset_Icc_self)
    have hc₂_lt : deriv g c₂ < 1 := by
      rw [hc₂d, hq_fix', div_lt_one (sub_pos.mpr hx₀q)]
      linarith [hgt x₀ hx₀_mem]
    exact not_bdd_disp_of_invSqrt_lt_on_Iic hg hpos_left hc₂.2.le le_rfl hc₂.2
      (by linarith) hc₂_lt hbdd_g
  rcases eq_or_lt_of_le hderiv_g.2 with h_eq_one | h_lt_one
  · rcases local_attracted_side_of_deriv_eq_one hg hq_fix' h_eq_one with
      ⟨δ, hδ, hgt⟩ | ⟨δ, hδ, hlt⟩
    · rcases left_fixedPt_or_no_crit hg hq_fix' hderiv_g.1 hδ hgt hd hsep_g with
        ⟨u, huq, huf, hnc_u, hgt_u⟩ | ⟨hpos_left, _⟩
      · have hfp := (hg.mono (Set.subset_univ _)).deriv_lt_one_of_fixedPt_gt hnc_u
          (Set.left_mem_Icc.mpr huq.le) (Set.right_mem_Icc.mpr huq.le) huq huf hq_fix' hgt_u
        linarith
      · exact hleft_no_crit_lt_one δ hδ hgt hpos_left h_eq_one
    · rcases right_fixedPt_or_no_crit hg hq_fix' hderiv_g.1 hδ hlt hd hsep_g with
        ⟨v, hqv, hvf, hnc_v, hlt_v⟩ | ⟨hpos_right, _⟩
      · have hfp := (hg.mono (Set.subset_univ _)).deriv_lt_one_of_fixedPt_lt hnc_v
          (Set.left_mem_Icc.mpr hqv.le) (Set.right_mem_Icc.mpr hqv.le) hqv hq_fix' hvf hlt_v
        linarith
      · let g' : ℝ → ℝ := fun x ↦ -g (-x)
        have hg' : HasNegSchwarzianOn g' Set.univ := hasNegSchwarzianOn_conj_neg hg
        have hq_fix_neg : g' (-q) = -q := by simp [g', hq_fix']
        have hbdd' : ∀ x : ℝ, |g' x - x| ≤ p' * M := fun x ↦ by
          have h1 := hbdd_g (-x)
          rwa [show g' x - x = -(g (-x) - (-x)) by dsimp [g']; ring, abs_neg]
        have hpos' : ∀ x ≤ -q, 0 < deriv g' x := fun x hx ↦ by
          have h1 : deriv g' x = deriv g (-x) := deriv_conj_neg x (hdiff_g_all (-x))
          rw [h1]
          exact hpos_right (-x) (by linarith)
        have hgt' : ∀ x ∈ Set.Ioo (-q - δ) (-q), x < g' x := fun x hx ↦ by
          have h1 := hlt (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
          dsimp [g']
          linarith
        let x₀ : ℝ := -q - min (δ / 2) 1
        have hx₀q : x₀ < -q := by dsimp [x₀]; linarith [lt_min (half_pos hδ) zero_lt_one]
        have hx₀_mem : x₀ ∈ Set.Ioo (-q - δ) (-q) :=
          ⟨by dsimp [x₀]; linarith [min_le_left (δ / 2) 1], hx₀q⟩
        have hcont_g' : Continuous g' := continuous_neg.comp (hcont_g.comp continuous_neg)
        have hdiff_g' : Differentiable ℝ g' :=
          fun x ↦ ((hdiff_g_all (-x)).comp x differentiableAt_id.neg).neg
        obtain ⟨c₂, hc₂, hc₂d⟩ := exists_deriv_eq_slope g' hx₀q
          hcont_g'.continuousOn (hdiff_g'.differentiableOn.mono Set.Ioo_subset_Icc_self)
        have hc₂_lt : deriv g' c₂ < 1 := by
          rw [hc₂d, hq_fix_neg, div_lt_one (sub_pos.mpr hx₀q)]
          linarith [hgt' x₀ hx₀_mem]
        have hdq' : deriv g' (-q) = 1 := by
          have h1 : deriv g' (-q) = deriv g q := by
            simpa [g'] using deriv_conj_neg (-q) (by simpa using hdiff_g_all q)
          linarith
        exact not_bdd_disp_of_invSqrt_lt_on_Iic hg' hpos' hc₂.2.le le_rfl hc₂.2
          (by linarith) hc₂_lt hbdd'
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      hcont_dg.continuousAt ((1 - deriv g q) / 2) (by linarith)
    have hlt_one_near : ∀ y ∈ Set.Ioo (q - δ) (q + δ), deriv g y < 1 := fun y hy ↦ by
      have hdist : dist y q < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h1 := hball hdist
      rw [Real.dist_eq, abs_lt] at h1
      linarith [h1.2]
    have hgt_left : ∀ x ∈ Set.Ioo (q - δ) q, x < g x := fun x hx ↦ by
      obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope g hx.2
        hcont_g.continuousOn (hdiff_g_all.differentiableOn.mono Set.Ioo_subset_Icc_self)
      have hξ_lt := hlt_one_near ξ ⟨hx.1.trans hξ.1, hξ.2.trans (lt_add_of_pos_right q hδ)⟩
      have hmvt : g q - g x = deriv g ξ * (q - x) := by
        rw [hξd, div_mul_cancel₀ _ (sub_ne_zero.mpr hx.2.ne')]
      nlinarith [hx.2]
    have hlt_right : ∀ x ∈ Set.Ioo q (q + δ), g x < x := fun x hx ↦ by
      obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope g hx.1
        hcont_g.continuousOn (hdiff_g_all.differentiableOn.mono Set.Ioo_subset_Icc_self)
      have hξ_lt := hlt_one_near ξ ⟨(sub_lt_self q hδ).trans hξ.1, hξ.2.trans hx.2⟩
      have hmvt : g x - g q = deriv g ξ * (x - q) := by
        rw [hξd, div_mul_cancel₀ _ (sub_ne_zero.mpr hx.1.ne')]
      nlinarith [hx.1]
    have htwo_sides : ∀ {h : ℝ → ℝ} {q₀ : ℝ}, HasNegSchwarzianOn h Set.univ →
        (∀ x : ℝ, |h x - x| ≤ p' * M) → h q₀ = q₀ → 0 < deriv h q₀ → deriv h q₀ < 1 →
        (∀ x ≤ q₀, 0 < deriv h x) →
        (∃ v > q₀, h v = v ∧ (∀ x ∈ Set.Icc q₀ v, deriv h x ≠ 0) ∧
          ∀ x ∈ Set.Ioo q₀ v, h x < x) → False := by
      intro h q₀ hh hbdd_h hfix_h hpos_q₀ hlt_q₀ hpos_left_h ⟨v, hqv, hvf, hnc_v, hlt_v⟩
      have hcont_h : Continuous h :=
        continuous_iff_continuousAt.mpr fun x ↦ (hh.contDiffAt (Set.mem_univ x)).continuousAt
      have hdiff_h : Differentiable ℝ h :=
        fun x ↦ (hh.contDiffAt (Set.mem_univ x)).differentiableAt (by norm_num)
      have hcont_dh : Continuous (deriv h) := continuous_iff_continuousAt.mpr fun x ↦
        (((hh.contDiffAt (Set.mem_univ x)).derivWithin (m := 2) (by norm_num)).differentiableAt
          (by norm_num)).continuousAt
      have hpos_v : ∀ x ≤ v, 0 < deriv h x := fun x hx ↦ by
        rcases le_or_gt x q₀ with hxq | hqx
        · exact hpos_left_h x hxq
        · by_contra! hle
          obtain ⟨w, hw, hwd⟩ := intermediate_value_Icc' hqx.le hcont_dh.continuousOn
            ⟨hle, hpos_q₀.le⟩
          exact hnc_v w ⟨hw.1, hw.2.trans hx⟩ hwd
      let xm : ℝ := (q₀ + v) / 2
      have hqxm : q₀ < xm := by dsimp [xm]; linarith
      have hxmv : xm < v := by dsimp [xm]; linarith
      have hfxm : h xm < xm := hlt_v xm ⟨hqxm, hxmv⟩
      obtain ⟨c₂, hc₂, hc₂d⟩ := exists_deriv_eq_slope h hxmv
        hcont_h.continuousOn (hdiff_h.differentiableOn.mono Set.Ioo_subset_Icc_self)
      have hc₂_gt : 1 < deriv h c₂ := by
        rw [hc₂d, hvf, one_lt_div (sub_pos.mpr hxmv)]
        linarith
      exact not_bdd_disp_of_invSqrt_lt_on_Iic hh hpos_v hqv.le hc₂.2.le
        (hqxm.trans hc₂.1) (hlt_q₀.trans hc₂_gt) hlt_q₀ hbdd_h
    rcases left_fixedPt_or_no_crit hg hq_fix' hderiv_g.1 hδ hgt_left hd hsep_g with
      ⟨u, huq, huf, hnc_u, hgt_u⟩ | ⟨hpos_left, _⟩
    · rcases right_fixedPt_or_no_crit hg hq_fix' hderiv_g.1 hδ hlt_right hd hsep_g with
        ⟨v, hqv, hvf, hnc_v, _⟩ | ⟨hpos_right, _⟩
      · have huv : u ≤ v := (huq.trans hqv).le
        have hnc_uv : ∀ x ∈ Set.Icc u v, deriv g x ≠ 0 := fun x hx ↦ by
          rcases le_total x q with hxq | hqx
          · exact hnc_u x ⟨hx.1, hxq⟩
          · exact hnc_v x ⟨hqx, hx.2⟩
        have hpos_uv : ∀ x ∈ Set.Icc u v, 0 < deriv g x := fun x hx ↦ by
          by_contra! hle
          rcases lt_trichotomy x q with hxq | rfl | hqx
          · obtain ⟨w, hw, hwd⟩ := intermediate_value_Icc hxq.le hcont_dg.continuousOn
              ⟨hle, hderiv_g.1.le⟩
            exact hnc_uv w ⟨hx.1.trans hw.1, hw.2.trans hqv.le⟩ hwd
          · linarith
          · obtain ⟨w, hw, hwd⟩ := intermediate_value_Icc' hqx.le hcont_dg.continuousOn
              ⟨hle, hderiv_g.1.le⟩
            exact hnc_uv w ⟨huq.le.trans hw.1, hw.2.trans hx.2⟩ hwd
        have hstrict_uv : StrictMonoOn g (Set.Icc u v) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc u v) hcont_g.continuousOn fun x hx ↦ ?_
          rw [interior_Icc] at hx
          exact hpos_uv x ⟨hx.1.le, hx.2.le⟩
        have hmaps_uv : Set.MapsTo g (Set.Icc u v) (Set.Icc u v) := fun x hx ↦
          ⟨huf ▸ hstrict_uv.monotoneOn (Set.left_mem_Icc.mpr huv) hx hx.1,
           hvf ▸ hstrict_uv.monotoneOn hx (Set.right_mem_Icc.mpr huv) hx.2⟩
        have habs_le : |deriv g q| ≤ 1 := by
          rw [abs_of_pos hderiv_g.1]
          exact hderiv_g.2
        obtain ⟨c, hc_uv, hcd⟩ :=
          (hg.mono (Set.subset_univ _)).exists_critical_pt_of_periodic_attracting
            le_rfl hmaps_uv (by simpa using hq_fix') (by simpa using habs_le)
            (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huq hqv
            (Or.inl ⟨by simpa using huf, by simpa using hvf⟩)
        exact hnc_uv c hc_uv (by simpa using hcd)
      · let g' : ℝ → ℝ := fun x ↦ -g (-x)
        have hg' : HasNegSchwarzianOn g' Set.univ := hasNegSchwarzianOn_conj_neg hg
        have hbdd' : ∀ x : ℝ, |g' x - x| ≤ p' * M := fun x ↦ by
          have h1 := hbdd_g (-x)
          rwa [show g' x - x = -(g (-x) - (-x)) by dsimp [g']; ring, abs_neg]
        have hq_fix_neg : g' (-q) = -q := by simp [g', hq_fix']
        have hdq' : deriv g' (-q) = deriv g q := by
          simpa [g'] using deriv_conj_neg (-q) (by simpa using hdiff_g_all q)
        have hpos_left' : ∀ x ≤ -q, 0 < deriv g' x := fun x hx ↦ by
          have h1 : deriv g' x = deriv g (-x) := deriv_conj_neg x (hdiff_g_all (-x))
          rw [h1]
          exact hpos_right (-x) (by linarith)
        have hright' : ∃ v > -q, g' v = v ∧ (∀ x ∈ Set.Icc (-q) v, deriv g' x ≠ 0) ∧
            ∀ x ∈ Set.Ioo (-q) v, g' x < x := by
          refine ⟨-u, by linarith, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · dsimp [g']
            rw [neg_neg, huf]
          · have hx' : -x ∈ Set.Icc u q := ⟨by linarith [hx.2], by linarith [hx.1]⟩
            have hdx : deriv g' x = deriv g (-x) := deriv_conj_neg x (hdiff_g_all (-x))
            exact hdx ▸ hnc_u (-x) hx'
          · have hx' : -x ∈ Set.Ioo u q := ⟨by linarith [hx.2], by linarith [hx.1]⟩
            have h1 := hgt_u (-x) hx'
            dsimp [g']
            linarith
        exact htwo_sides hg' hbdd' hq_fix_neg (hdq' ▸ hderiv_g.1) (hdq' ▸ h_lt_one)
          hpos_left' hright'
    · rcases right_fixedPt_or_no_crit hg hq_fix' hderiv_g.1 hδ hlt_right hd hsep_g with
        ⟨v, hqv, hvf, hnc_v, hlt_v⟩ | ⟨hpos_right, _⟩
      · exact htwo_sides hg hbdd_g hq_fix' hderiv_g.1 h_lt_one hpos_left
          ⟨v, hqv, hvf, hnc_v, hlt_v⟩
      · obtain ⟨c, hc⟩ := hg.exists_crit_of_bdd_disp hbdd_g
        rcases le_total c q with hcq | hqc
        · exact (hpos_left c hcq).ne' hc
        · exact (hpos_right c hqc).ne' hc

end RepellingPeriodicPoints

end Dynamics
