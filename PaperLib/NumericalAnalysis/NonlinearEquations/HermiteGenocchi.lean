module

public import PaperLib.NumericalAnalysis.NonlinearEquations.CubicHermite
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hermite--Genocchi Divided-Difference Integral Remainder

Hermite--Genocchi divided-difference integral remainder for two-point cubic Hermite interpolation
on $\mathbb{R}$ and $\mathbb{C}$ (`[RCLike 𝕜]`):

- Iterated segment integrals `divDiff1`, `divDiff2`, `divDiff3`, `divDiff4` with definitional
  `_def` lemmas;
- Last-two-node telescoping divided-difference recurrences `divDiff1_sub_eq`, `divDiff2_sub_eq`,
  `divDiff3_sub_eq`, and `divDiff4_sub_eq` on convex balls;
- Coincident-node evaluation `divDiff4_self` (`divDiff4 g z z z z z = iteratedDeriv 4 g z / 24`);
- Uniform fourth-derivative norm bound `norm_divDiff4_le` (`‖divDiff4 g z₀ z₁ z₂ z₃ z₄‖ ≤ M₄ / 24`);
- Exact Hermite--Genocchi remainder identities `sub_cubicHermitePoly_eval_eq_divDiff4` and
  `sub_hermiteInterpolant_eval_eq_divDiff4` expressing the error at `z` of two-point cubic
  Hermite interpolation at distinct nodes `y₀ ≠ y₁` as
  `(z - y₀) ^ 2 * (z - y₁) ^ 2 * divDiff4 g z y₀ y₀ y₁ y₁`, together with the quantitative bound
  `norm_sub_cubicHermitePoly_eval_le` and diagonal continuity `tendsto_divDiff4_diag`.

## Main declarations

- `NumericalAnalysis.NonlinearEquations.divDiff1`
- `NumericalAnalysis.NonlinearEquations.divDiff2`
- `NumericalAnalysis.NonlinearEquations.divDiff3`
- `NumericalAnalysis.NonlinearEquations.divDiff4`
- `NumericalAnalysis.NonlinearEquations.divDiff1_sub_eq`
- `NumericalAnalysis.NonlinearEquations.divDiff2_sub_eq`
- `NumericalAnalysis.NonlinearEquations.divDiff3_sub_eq`
- `NumericalAnalysis.NonlinearEquations.divDiff4_sub_eq`
- `NumericalAnalysis.NonlinearEquations.divDiff4_self`
- `NumericalAnalysis.NonlinearEquations.norm_divDiff4_le`
- `NumericalAnalysis.NonlinearEquations.sub_cubicHermitePoly_eval_eq_divDiff4`
- `NumericalAnalysis.NonlinearEquations.sub_hermiteInterpolant_eval_eq_divDiff4`
- `NumericalAnalysis.NonlinearEquations.norm_sub_cubicHermitePoly_eval_le`
- `NumericalAnalysis.NonlinearEquations.tendsto_divDiff4_diag`

## References

* Robert M. Corless, *Inverse Cubic Iteration*, arXiv:2007.06571 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Metric Topology
open scoped Interval

namespace NumericalAnalysis.NonlinearEquations

section HermiteGenocchi

variable {𝕜 : Type*} [RCLike 𝕜]

private def segPt (a b : 𝕜) (t : ℝ) : 𝕜 :=
  a + (t : 𝕜) * (b - a)

private lemma segPt_zero (a b : 𝕜) : segPt a b 0 = a := by simp [segPt]

private lemma segPt_one (a b : 𝕜) : segPt a b 1 = b := by simp [segPt]

private lemma mem_Icc_of_mem_uIcc01 {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    t ∈ Set.Icc (0 : ℝ) 1 := by
  rwa [Set.uIcc_of_le (zero_le_one' ℝ)] at ht

private lemma mem_Icc_of_mem_uIoc01 {t : ℝ} (ht : t ∈ Ι (0 : ℝ) 1) :
    t ∈ Set.Icc (0 : ℝ) 1 :=
  mem_Icc_of_mem_uIcc01 (Set.uIoc_subset_uIcc ht)

private lemma exists_ball_contDiffOn {f : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜} (hf : ContDiffAt 𝕜 n f x) :
    ∃ δ > 0, ContDiffOn 𝕜 n f (ball x δ) := by
  rcases hf.contDiffOn' le_rfl (by simp) with ⟨u, hu_open, hx_u, hu⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hu_open x hx_u
  exact ⟨δ, hδ_pos, hu.mono (hδ_sub.trans (by simp))⟩

private lemma segPt_mem_convex {S : Set 𝕜} (hS : Convex ℝ S) {a b : 𝕜}
    (ha : a ∈ S) (hb : b ∈ S) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segPt a b t ∈ S := by
  have hconv : segPt a b t = (1 - t) • a + t • b := by
    simp only [segPt, Algebra.smul_def, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_sub,
      RCLike.ofReal_one]
    ring
  rw [hconv]
  exact hS ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma continuous_segPt :
    Continuous (fun p : (𝕜 × 𝕜) × ℝ ↦ segPt p.1.1 p.1.2 p.2) := by
  unfold segPt
  fun_prop

private lemma hasDerivAt_segPt (a b : 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ segPt a b s) (b - a) t := by
  have h : (fun s : ℝ ↦ segPt a b s) = fun s : ℝ ↦ a + (s : 𝕜) * (b - a) := rfl
  rw [h]
  simpa using ((RCLike.ofRealCLM.hasDerivAt).mul_const (b - a)).const_add a

/-- First-order divided difference of `g : 𝕜 → 𝕜` along `(z₀, z₁)` via segment integration of
`deriv g`. -/
noncomputable def divDiff1 (g : 𝕜 → 𝕜) (z₀ z₁ : 𝕜) : 𝕜 :=
  ∫ t₁ in (0 : ℝ)..1, deriv g (z₀ + (t₁ : 𝕜) * (z₁ - z₀))

/-- Definitional unfolding of `divDiff1`. -/
theorem divDiff1_def (g : 𝕜 → 𝕜) (z₀ z₁ : 𝕜) :
    divDiff1 g z₀ z₁ = ∫ t₁ in (0 : ℝ)..1, deriv g (z₀ + (t₁ : 𝕜) * (z₁ - z₀)) :=
  rfl

/-- Diagonal evaluation `divDiff1 g z z = deriv g z`. -/
@[simp]
theorem divDiff1_self (g : 𝕜 → 𝕜) (z : 𝕜) :
    divDiff1 g z z = deriv g z := by
  simp [divDiff1_def]

/-- Second-order divided difference of `g : 𝕜 → 𝕜` on `(z₀, z₁, z₂)`. -/
noncomputable def divDiff2 (g : 𝕜 → 𝕜) (z₀ z₁ z₂ : 𝕜) : 𝕜 :=
  ∫ t₁ in (0 : ℝ)..1, (t₁ : 𝕜) *
    ∫ t₂ in (0 : ℝ)..1, iteratedDeriv 2 g
      (z₀ + (t₁ : 𝕜) * ((z₁ + (t₂ : 𝕜) * (z₂ - z₁)) - z₀))

/-- Definitional unfolding of `divDiff2`. -/
theorem divDiff2_def (g : 𝕜 → 𝕜) (z₀ z₁ z₂ : 𝕜) :
    divDiff2 g z₀ z₁ z₂ =
      ∫ t₁ in (0 : ℝ)..1, (t₁ : 𝕜) *
        ∫ t₂ in (0 : ℝ)..1, iteratedDeriv 2 g
          (z₀ + (t₁ : 𝕜) * ((z₁ + (t₂ : 𝕜) * (z₂ - z₁)) - z₀)) :=
  rfl

/-- Third-order divided difference of `g : 𝕜 → 𝕜` on `(z₀, z₁, z₂, z₃)`. -/
noncomputable def divDiff3 (g : 𝕜 → 𝕜) (z₀ z₁ z₂ z₃ : 𝕜) : 𝕜 :=
  ∫ t₁ in (0 : ℝ)..1, (t₁ : 𝕜) ^ 2 *
    ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) *
      ∫ t₃ in (0 : ℝ)..1, iteratedDeriv 3 g
        (z₀ + (t₁ : 𝕜) * ((z₁ + (t₂ : 𝕜) * ((z₂ + (t₃ : 𝕜) * (z₃ - z₂)) - z₁)) - z₀))

/-- Definitional unfolding of `divDiff3`. -/
theorem divDiff3_def (g : 𝕜 → 𝕜) (z₀ z₁ z₂ z₃ : 𝕜) :
    divDiff3 g z₀ z₁ z₂ z₃ =
      ∫ t₁ in (0 : ℝ)..1, (t₁ : 𝕜) ^ 2 *
        ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) *
          ∫ t₃ in (0 : ℝ)..1, iteratedDeriv 3 g
            (z₀ + (t₁ : 𝕜) * ((z₁ + (t₂ : 𝕜) * ((z₂ + (t₃ : 𝕜) * (z₃ - z₂)) - z₁)) - z₀)) :=
  rfl

/-- Fourth-order divided difference of `g : 𝕜 → 𝕜` on `(z₀, z₁, z₂, z₃, z₄)`. -/
noncomputable def divDiff4 (g : 𝕜 → 𝕜) (z₀ z₁ z₂ z₃ z₄ : 𝕜) : 𝕜 :=
  ∫ t₁ in (0 : ℝ)..1, (t₁ : 𝕜) ^ 3 *
    ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) ^ 2 *
      ∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) *
        ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
          (z₀ + (t₁ : 𝕜) *
            ((z₁ + (t₂ : 𝕜) * ((z₂ + (t₃ : 𝕜) * ((z₃ + (t₄ : 𝕜) * (z₄ - z₃)) - z₂)) - z₁)) -
              z₀))

/-- Definitional unfolding of `divDiff4`. -/
theorem divDiff4_def (g : 𝕜 → 𝕜) (z₀ z₁ z₂ z₃ z₄ : 𝕜) :
    divDiff4 g z₀ z₁ z₂ z₃ z₄ =
      ∫ t₁ in (0 : ℝ)..1, (t₁ : 𝕜) ^ 3 *
        ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) ^ 2 *
          ∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) *
            ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
              (z₀ + (t₁ : 𝕜) *
                ((z₁ + (t₂ : 𝕜) * ((z₂ + (t₃ : 𝕜) * ((z₃ + (t₄ : 𝕜) * (z₄ - z₃)) - z₂)) - z₁)) -
                  z₀)) :=
  rfl

private lemma continuousOn_iteratedDeriv_ball {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜} {m n : ℕ}
    (hg : ContDiffOn 𝕜 m g (ball c ρ)) (hmn : n ≤ m) :
    ContinuousOn (iteratedDeriv n g) (ball c ρ) :=
  (hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hmn) isOpen_ball.uniqueDiffOn).congr
    fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_ball hx).symm

private lemma deriv_iteratedDeriv_ball {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜} {m n : ℕ}
    (hg : ContDiffOn 𝕜 m g (ball c ρ)) (hmn : n + 1 ≤ m) {x : 𝕜} (hx : x ∈ ball c ρ) :
    HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g x) x := by
  have hdiffOn : DifferentiableOn 𝕜 (iteratedDeriv n g) (ball c ρ) :=
    (hg.differentiableOn_iteratedDerivWithin (by exact_mod_cast hmn)
      isOpen_ball.uniqueDiffOn).congr fun _ hy ↦
        (iteratedDerivWithin_of_isOpen isOpen_ball hy).symm
  rw [iteratedDeriv_succ]
  exact ((hdiffOn x hx).differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt

private lemma hasDerivAt_ball {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜} {m : ℕ}
    (hg : ContDiffOn 𝕜 m g (ball c ρ)) (hm : 1 ≤ m) {x : 𝕜} (hx : x ∈ ball c ρ) :
    HasDerivAt g (deriv g x) x := by
  simpa [iteratedDeriv_zero, iteratedDeriv_one] using deriv_iteratedDeriv_ball hg hm hx

private lemma sub_eq_mul_integral_segPt {c : 𝕜} {ρ : ℝ} {h h' : 𝕜 → 𝕜}
    (hh : ∀ z ∈ ball c ρ, HasDerivAt h (h' z) z) (hh' : ContinuousOn h' (ball c ρ))
    {u v : 𝕜} (hu : u ∈ ball c ρ) (hv : v ∈ ball c ρ) :
    h v - h u = (v - u) * ∫ t in (0 : ℝ)..1, h' (segPt u v t) := by
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, segPt u v t ∈ ball c ρ :=
    fun t ht ↦ segPt_mem_convex (convex_ball c ρ) hu hv ht
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ h (segPt u v s)) ((v - u) * h' (segPt u v t)) t := by
    intro t ht
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at ht
    have hcomp := (hh (segPt u v t) (hmem t ht)).comp t (hasDerivAt_segPt u v t)
    simpa [Function.comp_def, mul_comm] using hcomp
  have hcont : ContinuousOn (fun t : ℝ ↦ h' (segPt u v t)) (Set.Icc 0 1) :=
    hh'.comp (continuous_segPt.comp
      ((continuous_const.prodMk continuous_const).prodMk continuous_id)).continuousOn hmem
  have hint : IntervalIntegrable (fun t : ℝ ↦ (v - u) * h' (segPt u v t)) MeasureTheory.volume
      0 1 :=
    (hcont.const_mul (v - u)).intervalIntegrable_of_Icc (zero_le_one' ℝ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [segPt_one, segPt_zero, intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

private lemma continuousOn_Icc_integral {P : Type*} [MetricSpace P]
    {K : Set P} (hK : IsCompact K) {H : P → ℝ → 𝕜}
    (hH : ContinuousOn (fun q : P × ℝ ↦ H q.1 q.2) (K ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun p : P ↦ ∫ t in (0 : ℝ)..1, H p t) K := by
  intro p hp
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M ∈ upperBounds ((fun q : P × ℝ ↦ ‖H q.1 q.2‖) '' (K ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (hK.prod (isCompact_Icc (α := ℝ))).bddAbove_image hH.norm
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hcq : ContinuousOn (H q) [[(0 : ℝ), 1]] := by
      rw [Set.uIcc_of_le (zero_le_one' ℝ)]
      exact hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht ↦ ⟨hq, ht⟩)
    exact (hcq.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with q hq
    refine Eventually.of_forall fun t ht ↦ ?_
    exact hM ⟨(q, t), ⟨hq, mem_Icc_of_mem_uIoc01 ht⟩, rfl⟩
  · refine Eventually.of_forall fun t ht ↦ ?_
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := mem_Icc_of_mem_uIoc01 ht
    have hpt : ContinuousWithinAt (fun q : P × ℝ ↦ H q.1 q.2) (K ×ˢ Set.Icc (0 : ℝ) 1) (p, t) :=
      hH (p, t) ⟨hp, htIcc⟩
    have harg : ContinuousWithinAt (fun q : P ↦ (q, t)) K p :=
      (continuousWithinAt_id (x := p) (s := K)).prodMk
        (continuousWithinAt_const (x := p) (s := K) (b := t))
    have hmaps : Set.MapsTo (fun q : P ↦ (q, t)) K (K ×ˢ Set.Icc (0 : ℝ) 1) :=
      fun q hq ↦ ⟨hq, htIcc⟩
    exact ContinuousWithinAt.comp (f := fun q : P ↦ (q, t)) hpt harg hmaps

/-- First-order divided-difference identity `(z₁ - z₀) * divDiff1 g z₀ z₁ = g z₁ - g z₀` on a
convex ball `ball c ρ`. -/
theorem divDiff1_sub_eq {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜} (hg : ContDiffOn 𝕜 1 g (ball c ρ))
    {z₀ z₁ : 𝕜} (h₀ : z₀ ∈ ball c ρ) (h₁ : z₁ ∈ ball c ρ) :
    (z₁ - z₀) * divDiff1 g z₀ z₁ = g z₁ - g z₀ := by
  have hd : ∀ z ∈ ball c ρ, HasDerivAt g (deriv g z) z :=
    fun z hz ↦ hasDerivAt_ball hg le_rfl hz
  have hc : ContinuousOn (deriv g) (ball c ρ) := by
    simpa [iteratedDeriv_one] using continuousOn_iteratedDeriv_ball hg le_rfl
  exact (sub_eq_mul_integral_segPt hd hc h₀ h₁).symm

/-- Second-order divided-difference recurrence
`(z₂ - z₁) * divDiff2 g z₀ z₁ z₂ = divDiff1 g z₀ z₂ - divDiff1 g z₀ z₁` on `ball c ρ`. -/
theorem divDiff2_sub_eq {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜} (hg : ContDiffOn 𝕜 2 g (ball c ρ))
    {z₀ z₁ z₂ : 𝕜} (h₀ : z₀ ∈ ball c ρ) (h₁ : z₁ ∈ ball c ρ) (h₂ : z₂ ∈ ball c ρ) :
    (z₂ - z₁) * divDiff2 g z₀ z₁ z₂ = divDiff1 g z₀ z₂ - divDiff1 g z₀ z₁ := by
  have hd1 : ∀ z ∈ ball c ρ, HasDerivAt (deriv g) (iteratedDeriv 2 g z) z := by
    intro z hz
    simpa [iteratedDeriv_one] using deriv_iteratedDeriv_ball hg le_rfl hz
  have hc2 : ContinuousOn (iteratedDeriv 2 g) (ball c ρ) :=
    continuousOn_iteratedDeriv_ball hg le_rfl
  have hg1 : ContDiffOn 𝕜 1 g (ball c ρ) := hg.of_le (by decide)
  have hc1 : ContinuousOn (deriv g) (ball c ρ) := by
    simpa [iteratedDeriv_one] using continuousOn_iteratedDeriv_ball hg1 le_rfl
  have hint_fn : ∀ w ∈ ball c ρ, ContinuousOn (fun t : ℝ ↦ deriv g (segPt z₀ w t))
      (Set.Icc 0 1) := by
    intro w hw
    exact hc1.comp (continuous_segPt.comp
      ((continuous_const.prodMk continuous_const).prodMk continuous_id)).continuousOn
      fun t ht ↦ segPt_mem_convex (convex_ball c ρ) h₀ hw ht
  have hint1 : IntervalIntegrable (fun t₁ : ℝ ↦ deriv g (segPt z₀ z₁ t₁))
      MeasureTheory.volume 0 1 :=
    (hint_fn z₁ h₁).intervalIntegrable_of_Icc (zero_le_one' ℝ)
  have hint2 : IntervalIntegrable (fun t₁ : ℝ ↦ deriv g (segPt z₀ z₂ t₁))
      MeasureTheory.volume 0 1 :=
    (hint_fn z₂ h₂).intervalIntegrable_of_Icc (zero_le_one' ℝ)
  rw [divDiff1_def, divDiff1_def]
  change (z₂ - z₁) * divDiff2 g z₀ z₁ z₂ =
    (∫ t₁ in (0 : ℝ)..1, deriv g (segPt z₀ z₂ t₁)) -
    (∫ t₁ in (0 : ℝ)..1, deriv g (segPt z₀ z₁ t₁))
  have hpt : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1,
      deriv g (segPt z₀ z₂ t₁) - deriv g (segPt z₀ z₁ t₁) =
        (z₂ - z₁) * ((t₁ : 𝕜) * ∫ t₂ in (0 : ℝ)..1, iteratedDeriv 2 g
          (segPt z₀ (segPt z₁ z₂ t₂) t₁)) := by
    intro t₁ ht₁
    have hu : segPt z₀ z₁ t₁ ∈ ball c ρ := segPt_mem_convex (convex_ball c ρ) h₀ h₁ ht₁
    have hv : segPt z₀ z₂ t₁ ∈ ball c ρ := segPt_mem_convex (convex_ball c ρ) h₀ h₂ ht₁
    have hftc := sub_eq_mul_integral_segPt hd1 hc2 hu hv
    have hsub : segPt z₀ z₂ t₁ - segPt z₀ z₁ t₁ = (t₁ : 𝕜) * (z₂ - z₁) := by
      simp only [segPt]
      ring
    have harg : ∀ t₂ : ℝ, segPt (segPt z₀ z₁ t₁) (segPt z₀ z₂ t₁) t₂ =
        segPt z₀ (segPt z₁ z₂ t₂) t₁ := by
      intro t₂
      simp only [segPt]
      ring
    simp_rw [harg] at hftc
    rw [hftc, hsub]
    ring
  rw [← intervalIntegral.integral_sub hint2 hint1,
    intervalIntegral.integral_congr fun t₁ ht₁ ↦ hpt t₁ (mem_Icc_of_mem_uIcc01 ht₁),
    intervalIntegral.integral_const_mul]
  rfl

/-- Third-order divided-difference recurrence
`(z₃ - z₂) * divDiff3 g z₀ z₁ z₂ z₃ = divDiff2 g z₀ z₁ z₃ - divDiff2 g z₀ z₁ z₂` on `ball c ρ`. -/
theorem divDiff3_sub_eq {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜} (hg : ContDiffOn 𝕜 3 g (ball c ρ))
    {z₀ z₁ z₂ z₃ : 𝕜} (h₀ : z₀ ∈ ball c ρ) (h₁ : z₁ ∈ ball c ρ)
    (h₂ : z₂ ∈ ball c ρ) (h₃ : z₃ ∈ ball c ρ) :
    (z₃ - z₂) * divDiff3 g z₀ z₁ z₂ z₃ = divDiff2 g z₀ z₁ z₃ - divDiff2 g z₀ z₁ z₂ := by
  have hd2 : ∀ z ∈ ball c ρ, HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g z) z :=
    fun z hz ↦ deriv_iteratedDeriv_ball hg le_rfl hz
  have hc3 : ContinuousOn (iteratedDeriv 3 g) (ball c ρ) :=
    continuousOn_iteratedDeriv_ball hg le_rfl
  have hc2 : ContinuousOn (iteratedDeriv 2 g) (ball c ρ) :=
    continuousOn_iteratedDeriv_ball hg (by decide)
  have hmem3 : ∀ (w : 𝕜) (_ : w ∈ ball c ρ) (t₁ t₂ : ℝ),
      t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      segPt z₀ (segPt z₁ w t₂) t₁ ∈ ball c ρ :=
    fun w hw t₁ t₂ ht₁ ht₂ ↦
      segPt_mem_convex (convex_ball c ρ) h₀ (segPt_mem_convex (convex_ball c ρ) h₁ hw ht₂) ht₁
  have hinner_cont : ∀ w ∈ ball c ρ, ContinuousOn (fun t₁ : ℝ ↦ (t₁ : 𝕜) *
      ∫ t₂ in (0 : ℝ)..1, iteratedDeriv 2 g (segPt z₀ (segPt z₁ w t₂) t₁)) (Set.Icc 0 1) := by
    intro w hw
    refine ContinuousOn.mul RCLike.continuous_ofReal.continuousOn ?_
    refine continuousOn_Icc_integral (isCompact_Icc (α := ℝ)) ?_
    refine hc2.comp ?_ (fun p hp ↦ hmem3 w hw p.1 p.2 hp.1 hp.2)
    exact (continuous_segPt.comp
      ((continuous_const.prodMk (continuous_segPt.comp
        ((continuous_const.prodMk continuous_const).prodMk continuous_snd))).prodMk
        continuous_fst)).continuousOn
  have hint2 : IntervalIntegrable (fun t₁ : ℝ ↦ (t₁ : 𝕜) *
      ∫ t₂ in (0 : ℝ)..1, iteratedDeriv 2 g (segPt z₀ (segPt z₁ z₂ t₂) t₁))
      MeasureTheory.volume 0 1 :=
    (hinner_cont z₂ h₂).intervalIntegrable_of_Icc (zero_le_one' ℝ)
  have hint3 : IntervalIntegrable (fun t₁ : ℝ ↦ (t₁ : 𝕜) *
      ∫ t₂ in (0 : ℝ)..1, iteratedDeriv 2 g (segPt z₀ (segPt z₁ z₃ t₂) t₁))
      MeasureTheory.volume 0 1 :=
    (hinner_cont z₃ h₃).intervalIntegrable_of_Icc (zero_le_one' ℝ)
  rw [divDiff2_def, divDiff2_def]
  change (z₃ - z₂) * divDiff3 g z₀ z₁ z₂ z₃ =
    (∫ t₁ in (0 : ℝ)..1, (t₁ : 𝕜) *
      ∫ t₂ in (0 : ℝ)..1, iteratedDeriv 2 g (segPt z₀ (segPt z₁ z₃ t₂) t₁)) -
    (∫ t₁ in (0 : ℝ)..1, (t₁ : 𝕜) *
      ∫ t₂ in (0 : ℝ)..1, iteratedDeriv 2 g (segPt z₀ (segPt z₁ z₂ t₂) t₁))
  have hpt : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1,
      (t₁ : 𝕜) * (∫ t₂ in (0 : ℝ)..1, iteratedDeriv 2 g (segPt z₀ (segPt z₁ z₃ t₂) t₁)) -
        (t₁ : 𝕜) * (∫ t₂ in (0 : ℝ)..1, iteratedDeriv 2 g (segPt z₀ (segPt z₁ z₂ t₂) t₁)) =
      (z₃ - z₂) * ((t₁ : 𝕜) ^ 2 * ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) *
        ∫ t₃ in (0 : ℝ)..1, iteratedDeriv 3 g
          (segPt z₀ (segPt z₁ (segPt z₂ z₃ t₃) t₂) t₁)) := by
    intro t₁ ht₁
    have h2_int : ∀ w ∈ ball c ρ, IntervalIntegrable
        (fun t₂ : ℝ ↦ iteratedDeriv 2 g (segPt z₀ (segPt z₁ w t₂) t₁))
        MeasureTheory.volume 0 1 := by
      intro w hw
      refine ContinuousOn.intervalIntegrable_of_Icc (zero_le_one' ℝ) ?_
      refine hc2.comp ?_ (fun t₂ ht₂ ↦ hmem3 w hw t₁ t₂ ht₁ ht₂)
      exact (continuous_segPt.comp
        ((continuous_const.prodMk (continuous_segPt.comp
          ((continuous_const.prodMk continuous_const).prodMk continuous_id))).prodMk
          continuous_const)).continuousOn
    have hpt2 : ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        iteratedDeriv 2 g (segPt z₀ (segPt z₁ z₃ t₂) t₁) -
          iteratedDeriv 2 g (segPt z₀ (segPt z₁ z₂ t₂) t₁) =
        ((t₁ : 𝕜) * (z₃ - z₂)) * ((t₂ : 𝕜) * ∫ t₃ in (0 : ℝ)..1, iteratedDeriv 3 g
          (segPt z₀ (segPt z₁ (segPt z₂ z₃ t₃) t₂) t₁)) := by
      intro t₂ ht₂
      have hu := hmem3 z₂ h₂ t₁ t₂ ht₁ ht₂
      have hv := hmem3 z₃ h₃ t₁ t₂ ht₁ ht₂
      have hftc := sub_eq_mul_integral_segPt hd2 hc3 hu hv
      have hsub : segPt z₀ (segPt z₁ z₃ t₂) t₁ - segPt z₀ (segPt z₁ z₂ t₂) t₁ =
          (t₁ : 𝕜) * (t₂ : 𝕜) * (z₃ - z₂) := by
        simp only [segPt]
        ring
      have harg : ∀ t₃ : ℝ,
          segPt (segPt z₀ (segPt z₁ z₂ t₂) t₁) (segPt z₀ (segPt z₁ z₃ t₂) t₁) t₃ =
            segPt z₀ (segPt z₁ (segPt z₂ z₃ t₃) t₂) t₁ := by
        intro t₃
        simp only [segPt]
        ring
      simp_rw [harg] at hftc
      rw [hftc, hsub]
      ring
    rw [← mul_sub, ← intervalIntegral.integral_sub (h2_int z₃ h₃) (h2_int z₂ h₂),
      intervalIntegral.integral_congr fun t₂ ht₂ ↦ hpt2 t₂ (mem_Icc_of_mem_uIcc01 ht₂),
      intervalIntegral.integral_const_mul]
    ring
  rw [← intervalIntegral.integral_sub hint3 hint2,
    intervalIntegral.integral_congr fun t₁ ht₁ ↦ hpt t₁ (mem_Icc_of_mem_uIcc01 ht₁),
    intervalIntegral.integral_const_mul]
  rfl

/-- Fourth-order divided-difference recurrence
`(z₄ - z₃) * divDiff4 g z₀ z₁ z₂ z₃ z₄ = divDiff3 g z₀ z₁ z₂ z₄ - divDiff3 g z₀ z₁ z₂ z₃` on
`ball c ρ`. -/
theorem divDiff4_sub_eq {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜} (hg : ContDiffOn 𝕜 4 g (ball c ρ))
    {z₀ z₁ z₂ z₃ z₄ : 𝕜} (h₀ : z₀ ∈ ball c ρ) (h₁ : z₁ ∈ ball c ρ)
    (h₂ : z₂ ∈ ball c ρ) (h₃ : z₃ ∈ ball c ρ) (h₄ : z₄ ∈ ball c ρ) :
    (z₄ - z₃) * divDiff4 g z₀ z₁ z₂ z₃ z₄ =
      divDiff3 g z₀ z₁ z₂ z₄ - divDiff3 g z₀ z₁ z₂ z₃ := by
  have hd3 : ∀ z ∈ ball c ρ, HasDerivAt (iteratedDeriv 3 g) (iteratedDeriv 4 g z) z :=
    fun z hz ↦ deriv_iteratedDeriv_ball hg le_rfl hz
  have hc4 : ContinuousOn (iteratedDeriv 4 g) (ball c ρ) :=
    continuousOn_iteratedDeriv_ball hg le_rfl
  have hc3 : ContinuousOn (iteratedDeriv 3 g) (ball c ρ) :=
    continuousOn_iteratedDeriv_ball hg (by decide)
  have hmem4 : ∀ (w : 𝕜) (_ : w ∈ ball c ρ) (t₁ t₂ t₃ : ℝ),
      t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 → t₃ ∈ Set.Icc (0 : ℝ) 1 →
      segPt z₀ (segPt z₁ (segPt z₂ w t₃) t₂) t₁ ∈ ball c ρ :=
    fun w hw t₁ t₂ t₃ ht₁ ht₂ ht₃ ↦
      segPt_mem_convex (convex_ball c ρ) h₀ (segPt_mem_convex (convex_ball c ρ) h₁
        (segPt_mem_convex (convex_ball c ρ) h₂ hw ht₃) ht₂) ht₁
  have hinner_cont : ∀ w ∈ ball c ρ, ContinuousOn (fun t₁ : ℝ ↦ (t₁ : 𝕜) ^ 2 *
      ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) *
        ∫ t₃ in (0 : ℝ)..1, iteratedDeriv 3 g
          (segPt z₀ (segPt z₁ (segPt z₂ w t₃) t₂) t₁)) (Set.Icc 0 1) := by
    intro w hw
    refine ContinuousOn.mul (RCLike.continuous_ofReal.continuousOn.pow 2) ?_
    refine continuousOn_Icc_integral (isCompact_Icc (α := ℝ)) ?_
    refine ContinuousOn.mul (RCLike.continuous_ofReal.comp continuous_snd).continuousOn ?_
    refine continuousOn_Icc_integral ((isCompact_Icc (α := ℝ)).prod (isCompact_Icc (α := ℝ))) ?_
    refine hc3.comp ?_ (fun p hp ↦ hmem4 w hw p.1.1 p.1.2 p.2 hp.1.1 hp.1.2 hp.2)
    exact (continuous_segPt.comp
      ((continuous_const.prodMk (continuous_segPt.comp
        ((continuous_const.prodMk (continuous_segPt.comp
          ((continuous_const.prodMk continuous_const).prodMk continuous_snd))).prodMk
          (continuous_snd.comp continuous_fst)))).prodMk
        (continuous_fst.comp continuous_fst))).continuousOn
  have hint3 : IntervalIntegrable (fun t₁ : ℝ ↦ (t₁ : 𝕜) ^ 2 *
      ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) *
        ∫ t₃ in (0 : ℝ)..1, iteratedDeriv 3 g
          (segPt z₀ (segPt z₁ (segPt z₂ z₃ t₃) t₂) t₁)) MeasureTheory.volume 0 1 :=
    (hinner_cont z₃ h₃).intervalIntegrable_of_Icc (zero_le_one' ℝ)
  have hint4 : IntervalIntegrable (fun t₁ : ℝ ↦ (t₁ : 𝕜) ^ 2 *
      ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) *
        ∫ t₃ in (0 : ℝ)..1, iteratedDeriv 3 g
          (segPt z₀ (segPt z₁ (segPt z₂ z₄ t₃) t₂) t₁)) MeasureTheory.volume 0 1 :=
    (hinner_cont z₄ h₄).intervalIntegrable_of_Icc (zero_le_one' ℝ)
  rw [divDiff3_def, divDiff3_def]
  change (z₄ - z₃) * divDiff4 g z₀ z₁ z₂ z₃ z₄ =
    (∫ t₁ in (0 : ℝ)..1, (t₁ : 𝕜) ^ 2 * ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) *
      ∫ t₃ in (0 : ℝ)..1, iteratedDeriv 3 g (segPt z₀ (segPt z₁ (segPt z₂ z₄ t₃) t₂) t₁)) -
    (∫ t₁ in (0 : ℝ)..1, (t₁ : 𝕜) ^ 2 * ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) *
      ∫ t₃ in (0 : ℝ)..1, iteratedDeriv 3 g (segPt z₀ (segPt z₁ (segPt z₂ z₃ t₃) t₂) t₁))
  have hpt : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1,
      ((t₁ : 𝕜) ^ 2 * ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) *
        ∫ t₃ in (0 : ℝ)..1, iteratedDeriv 3 g (segPt z₀ (segPt z₁ (segPt z₂ z₄ t₃) t₂) t₁)) -
      ((t₁ : 𝕜) ^ 2 * ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) *
        ∫ t₃ in (0 : ℝ)..1, iteratedDeriv 3 g (segPt z₀ (segPt z₁ (segPt z₂ z₃ t₃) t₂) t₁)) =
      (z₄ - z₃) * ((t₁ : 𝕜) ^ 3 * ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) ^ 2 *
        ∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) * ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
          (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁)) := by
    intro t₁ ht₁
    have h2_int : ∀ w ∈ ball c ρ, IntervalIntegrable (fun t₂ : ℝ ↦ (t₂ : 𝕜) *
        ∫ t₃ in (0 : ℝ)..1, iteratedDeriv 3 g (segPt z₀ (segPt z₁ (segPt z₂ w t₃) t₂) t₁))
        MeasureTheory.volume 0 1 := by
      intro w hw
      have h2c : ContinuousOn (fun t₂ : ℝ ↦ (t₂ : 𝕜) *
          ∫ t₃ in (0 : ℝ)..1, iteratedDeriv 3 g (segPt z₀ (segPt z₁ (segPt z₂ w t₃) t₂) t₁))
          (Set.Icc 0 1) := by
        refine ContinuousOn.mul RCLike.continuous_ofReal.continuousOn ?_
        refine continuousOn_Icc_integral (isCompact_Icc (α := ℝ)) ?_
        refine hc3.comp ?_ (fun p hp ↦ hmem4 w hw t₁ p.1 p.2 ht₁ hp.1 hp.2)
        exact (continuous_segPt.comp
          ((continuous_const.prodMk (continuous_segPt.comp
            ((continuous_const.prodMk (continuous_segPt.comp
              ((continuous_const.prodMk continuous_const).prodMk continuous_snd))).prodMk
              continuous_fst))).prodMk continuous_const)).continuousOn
      exact h2c.intervalIntegrable_of_Icc (zero_le_one' ℝ)
    have hpt2 : ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        ((t₂ : 𝕜) * ∫ t₃ in (0 : ℝ)..1,
          iteratedDeriv 3 g (segPt z₀ (segPt z₁ (segPt z₂ z₄ t₃) t₂) t₁)) -
        ((t₂ : 𝕜) * ∫ t₃ in (0 : ℝ)..1,
          iteratedDeriv 3 g (segPt z₀ (segPt z₁ (segPt z₂ z₃ t₃) t₂) t₁)) =
        ((t₁ : 𝕜) * (z₄ - z₃)) * ((t₂ : 𝕜) ^ 2 * ∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) *
          ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
            (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁)) := by
      intro t₂ ht₂
      have h3_int : ∀ w ∈ ball c ρ, IntervalIntegrable
          (fun t₃ : ℝ ↦ iteratedDeriv 3 g (segPt z₀ (segPt z₁ (segPt z₂ w t₃) t₂) t₁))
          MeasureTheory.volume 0 1 := by
        intro w hw
        refine ContinuousOn.intervalIntegrable_of_Icc (zero_le_one' ℝ) ?_
        refine hc3.comp ?_ (fun t₃ ht₃ ↦ hmem4 w hw t₁ t₂ t₃ ht₁ ht₂ ht₃)
        exact (continuous_segPt.comp
          ((continuous_const.prodMk (continuous_segPt.comp
            ((continuous_const.prodMk (continuous_segPt.comp
              ((continuous_const.prodMk continuous_const).prodMk continuous_id))).prodMk
              continuous_const))).prodMk continuous_const)).continuousOn
      have hpt3 : ∀ t₃ ∈ Set.Icc (0 : ℝ) 1,
          iteratedDeriv 3 g (segPt z₀ (segPt z₁ (segPt z₂ z₄ t₃) t₂) t₁) -
            iteratedDeriv 3 g (segPt z₀ (segPt z₁ (segPt z₂ z₃ t₃) t₂) t₁) =
          ((t₁ : 𝕜) * (t₂ : 𝕜) * (z₄ - z₃)) * ((t₃ : 𝕜) * ∫ t₄ in (0 : ℝ)..1,
            iteratedDeriv 4 g (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁)) := by
        intro t₃ ht₃
        have hu := hmem4 z₃ h₃ t₁ t₂ t₃ ht₁ ht₂ ht₃
        have hv := hmem4 z₄ h₄ t₁ t₂ t₃ ht₁ ht₂ ht₃
        have hftc := sub_eq_mul_integral_segPt hd3 hc4 hu hv
        have hsub : segPt z₀ (segPt z₁ (segPt z₂ z₄ t₃) t₂) t₁ -
            segPt z₀ (segPt z₁ (segPt z₂ z₃ t₃) t₂) t₁ =
            (t₁ : 𝕜) * (t₂ : 𝕜) * (t₃ : 𝕜) * (z₄ - z₃) := by
          simp only [segPt]
          ring
        have harg : ∀ t₄ : ℝ,
            segPt (segPt z₀ (segPt z₁ (segPt z₂ z₃ t₃) t₂) t₁)
              (segPt z₀ (segPt z₁ (segPt z₂ z₄ t₃) t₂) t₁) t₄ =
            segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁ := by
          intro t₄
          simp only [segPt]
          ring
        simp_rw [harg] at hftc
        rw [hftc, hsub]
        ring
      rw [← mul_sub, ← intervalIntegral.integral_sub (h3_int z₄ h₄) (h3_int z₃ h₃),
        intervalIntegral.integral_congr fun t₃ ht₃ ↦ hpt3 t₃ (mem_Icc_of_mem_uIcc01 ht₃),
        intervalIntegral.integral_const_mul]
      ring
    rw [← mul_sub, ← intervalIntegral.integral_sub (h2_int z₄ h₄) (h2_int z₃ h₃),
      intervalIntegral.integral_congr fun t₂ ht₂ ↦ hpt2 t₂ (mem_Icc_of_mem_uIcc01 ht₂),
      intervalIntegral.integral_const_mul]
    ring
  rw [← intervalIntegral.integral_sub hint4 hint3,
    intervalIntegral.integral_congr fun t₁ ht₁ ↦ hpt t₁ (mem_Icc_of_mem_uIcc01 ht₁),
    intervalIntegral.integral_const_mul]
  rfl

private lemma integral_ofReal_pow (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (t : 𝕜) ^ k = ((k + 1 : ℕ) : 𝕜)⁻¹ := by
  have hne : ((k + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s : 𝕜) ^ (k + 1) / ((k + 1 : ℕ) : 𝕜)) ((t : 𝕜) ^ k) t := by
    intro t _
    have hbase : HasDerivAt (RCLike.ofRealCLM (K := 𝕜)) (RCLike.ofRealCLM (K := 𝕜) 1) t :=
      (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt
    have hpow : HasDerivAt (fun s : ℝ ↦ (s : 𝕜) ^ (k + 1))
        (((k + 1 : ℕ) : 𝕜) * (t : 𝕜) ^ (k + 1 - 1) * 1) t := by
      convert hbase.pow (k + 1) <;>
        simp [RCLike.ofRealCLM_apply, RCLike.ofReal_one]
    have hdiv : HasDerivAt (fun s : ℝ ↦ (s : 𝕜) ^ (k + 1) / ((k + 1 : ℕ) : 𝕜))
        (((k + 1 : ℕ) : 𝕜) * (t : 𝕜) ^ (k + 1 - 1) * 1 / ((k + 1 : ℕ) : 𝕜)) t :=
      hpow.div_const ((k + 1 : ℕ) : 𝕜)
    rwa [Nat.add_sub_cancel, mul_one, mul_div_cancel_left₀ _ hne] at hdiv
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t : 𝕜) ^ k) MeasureTheory.volume 0 1 :=
    (RCLike.continuous_ofReal.continuousOn.pow k).intervalIntegrable_of_Icc (zero_le_one' ℝ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [RCLike.ofReal_one, one_pow, RCLike.ofReal_zero, ne_eq, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_div, sub_zero, one_div] at hftc
  exact hftc

/-- Constant fourth-order divided difference at coincident nodes:
`divDiff4 g z z z z z = iteratedDeriv 4 g z / 24`. -/
theorem divDiff4_self (g : 𝕜 → 𝕜) (z : 𝕜) :
    divDiff4 g z z z z z = iteratedDeriv 4 g z / 24 := by
  rw [divDiff4_def]
  have hpt : ∀ t₁ t₂ t₃ t₄ : ℝ,
      z + (t₁ : 𝕜) *
        ((z + (t₂ : 𝕜) * ((z + (t₃ : 𝕜) * ((z + (t₄ : 𝕜) * (z - z)) - z)) - z)) - z) = z := by
    intro t₁ t₂ t₃ t₄
    ring
  simp_rw [hpt, intervalIntegral.integral_const, sub_zero, one_smul]
  simp_rw [intervalIntegral.integral_mul_const]
  have h1 : (∫ t : ℝ in (0 : ℝ)..1, (t : 𝕜)) = 2⁻¹ := by
    simpa using integral_ofReal_pow (𝕜 := 𝕜) 1
  have h2 : (∫ t : ℝ in (0 : ℝ)..1, (t : 𝕜) ^ 2) = 3⁻¹ := by
    simpa using integral_ofReal_pow (𝕜 := 𝕜) 2
  have h3 : (∫ t : ℝ in (0 : ℝ)..1, (t : 𝕜) ^ 3) = 4⁻¹ := by
    simpa using integral_ofReal_pow (𝕜 := 𝕜) 3
  rw [h1, h2, h3]
  ring

private lemma norm_integral_mul_pow_le_div {f : ℝ → 𝕜} (k : ℕ) {M : ℝ}
    (_hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    ‖∫ t in (0 : ℝ)..1, (t : 𝕜) ^ k * f t‖ ≤ M / ((k + 1 : ℕ) : ℝ) := by
  have hreal : (∫ t in (0 : ℝ)..1, (t : ℝ) ^ k) = ((k + 1 : ℕ) : ℝ)⁻¹ :=
    integral_ofReal_pow (𝕜 := ℝ) k
  have hpow : (∫ t : ℝ in (0 : ℝ)..1, M * t ^ k) = M / ((k + 1 : ℕ) : ℝ) := by
    rw [intervalIntegral.integral_const_mul, hreal, div_eq_mul_inv]
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ M * t ^ k) MeasureTheory.volume 0 1 :=
    (continuousOn_const.mul (continuousOn_id.pow k)).intervalIntegrable_of_Icc (zero_le_one' ℝ)
  refine (intervalIntegral.norm_integral_le_of_norm_le (zero_le_one' ℝ)
    (Eventually.of_forall fun t ht ↦ ?_) hint2).trans_eq hpow
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
  rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg ht'.1]
  exact (mul_le_mul_of_nonneg_left (hf t ht') (pow_nonneg ht'.1 k)).trans_eq (mul_comm _ _)

private lemma norm_integral_mul_pow_le {f : ℝ → 𝕜} (k : ℕ) {M : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    ‖∫ t in (0 : ℝ)..1, (t : 𝕜) ^ k * f t‖ ≤ M := by
  have h0 := norm_integral_mul_pow_le_div (𝕜 := 𝕜) k hf_cont hf
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf 0 ⟨le_rfl, zero_le_one' ℝ⟩)
  exact h0.trans (div_le_self hM (by exact_mod_cast Nat.succ_pos k))

private lemma norm_integral_le_of_le {f : ℝ → 𝕜} {M : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    ‖∫ t in (0 : ℝ)..1, f t‖ ≤ M := by
  have h0 := norm_integral_mul_pow_le (𝕜 := 𝕜) 0 hf_cont hf
  simpa only [pow_zero, one_mul] using h0

private lemma tendsto_integral_mul_pow_seq (k : ℕ) {F : ℕ → ℝ → 𝕜} {L : ℝ → 𝕜} (M : ℝ)
    (hcont : ∀ n : ℕ, ContinuousOn (F n) (Set.Icc 0 1))
    (hbnd : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F n t‖ ≤ M)
    (hlim : ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ F n t) atTop (𝓝 (L t))) :
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, (t : 𝕜) ^ k * F n t) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, (t : 𝕜) ^ k * L t)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hcq : ContinuousOn (fun t : ℝ ↦ (t : 𝕜) ^ k * F n t) [[(0 : ℝ), 1]] := by
      rw [Set.uIcc_of_le (zero_le_one' ℝ)]
      exact (RCLike.continuous_ofReal.continuousOn.pow k).mul (hcont n)
    exact (hcq.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun t ht ↦ ?_
    have ht' := mem_Icc_of_mem_uIoc01 ht
    rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg ht'.1]
    have htk : t ^ k ≤ 1 := by
      calc
        t ^ k ≤ 1 ^ k := pow_le_pow_left₀ ht'.1 ht'.2 k
        _ = 1 := one_pow k
    calc
      t ^ k * ‖F n t‖ ≤ 1 * M := mul_le_mul htk (hbnd n t ht') (norm_nonneg _) (zero_le_one' ℝ)
      _ = M := one_mul M
  · exact Eventually.of_forall fun t ht ↦ tendsto_const_nhds.mul (hlim t (mem_Icc_of_mem_uIoc01 ht))

private lemma tendsto_divDiff4_atTop {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜}
    (hg : ContDiffOn 𝕜 4 g (ball c ρ))
    {u₀ u₁ u₂ u₃ u₄ : ℕ → 𝕜} {z₀ z₁ z₂ z₃ z₄ : 𝕜}
    (hz₀ : z₀ ∈ ball c ρ) (hz₁ : z₁ ∈ ball c ρ) (hz₂ : z₂ ∈ ball c ρ)
    (hz₃ : z₃ ∈ ball c ρ) (hz₄ : z₄ ∈ ball c ρ)
    (hu₀ : Tendsto u₀ atTop (𝓝 z₀)) (hu₁ : Tendsto u₁ atTop (𝓝 z₁))
    (hu₂ : Tendsto u₂ atTop (𝓝 z₂)) (hu₃ : Tendsto u₃ atTop (𝓝 z₃))
    (hu₄ : Tendsto u₄ atTop (𝓝 z₄)) :
    Tendsto (fun n : ℕ ↦ divDiff4 g (u₀ n) (u₁ n) (u₂ n) (u₃ n) (u₄ n)) atTop
      (𝓝 (divDiff4 g z₀ z₁ z₂ z₃ z₄)) := by
  let R : ℝ := max (max (dist z₀ c) (dist z₁ c)) (max (dist z₂ c) (max (dist z₃ c) (dist z₄ c)))
  have hR_lt : R < ρ := by
    simp only [R, max_lt_iff]
    exact ⟨⟨hz₀, hz₁⟩, ⟨hz₂, hz₃, hz₄⟩⟩
  let r : ℝ := (R + ρ) / 2
  have hRr : R < r := by
    dsimp [r]
    linarith
  have hrρ : r < ρ := by
    dsimp [r]
    linarith
  have hcb_sub : closedBall c r ⊆ ball c ρ := closedBall_subset_ball hrρ
  have hc4 : ContinuousOn (iteratedDeriv 4 g) (ball c ρ) :=
    continuousOn_iteratedDeriv_ball hg le_rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M ∈ upperBounds ((fun x ↦ ‖iteratedDeriv 4 g x‖) '' closedBall c r) :=
    (isCompact_closedBall c r).bddAbove_image (hc4.mono hcb_sub).norm
  have hmem_conv : ∀ {a₀ a₁ a₂ a₃ a₄ : 𝕜} {t₁ t₂ t₃ t₄ : ℝ},
      a₀ ∈ closedBall c r → a₁ ∈ closedBall c r → a₂ ∈ closedBall c r →
        a₃ ∈ closedBall c r → a₄ ∈ closedBall c r →
        t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
        t₃ ∈ Set.Icc (0 : ℝ) 1 → t₄ ∈ Set.Icc (0 : ℝ) 1 →
        segPt a₀ (segPt a₁ (segPt a₂ (segPt a₃ a₄ t₄) t₃) t₂) t₁ ∈ closedBall c r :=
    fun ha0 ha1 ha2 ha3 ha4 ht1 ht2 ht3 ht4 ↦
      segPt_mem_convex (convex_closedBall c r) ha0
        (segPt_mem_convex (convex_closedBall c r) ha1
          (segPt_mem_convex (convex_closedBall c r) ha2
            (segPt_mem_convex (convex_closedBall c r) ha3 ha4 ht4) ht3) ht2) ht1
  have hz_cb : z₀ ∈ closedBall c r ∧ z₁ ∈ closedBall c r ∧ z₂ ∈ closedBall c r ∧
      z₃ ∈ closedBall c r ∧ z₄ ∈ closedBall c r :=
    ⟨mem_closedBall.mpr (hRr.trans_le' (le_max_of_le_left (le_max_left _ _))).le,
      mem_closedBall.mpr (hRr.trans_le' (le_max_of_le_left (le_max_right _ _))).le,
      mem_closedBall.mpr (hRr.trans_le' (le_max_of_le_right (le_max_left _ _))).le,
      mem_closedBall.mpr
        (hRr.trans_le' (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))).le,
      mem_closedBall.mpr
        (hRr.trans_le' (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))).le⟩
  have hu_ev : ∃ N : ℕ, ∀ n ≥ N,
      u₀ n ∈ closedBall c r ∧ u₁ n ∈ closedBall c r ∧ u₂ n ∈ closedBall c r ∧
        u₃ n ∈ closedBall c r ∧ u₄ n ∈ closedBall c r := by
    have b0 : z₀ ∈ ball c r := hRr.trans_le' (le_max_of_le_left (le_max_left _ _))
    have b1 : z₁ ∈ ball c r := hRr.trans_le' (le_max_of_le_left (le_max_right _ _))
    have b2 : z₂ ∈ ball c r := hRr.trans_le' (le_max_of_le_right (le_max_left _ _))
    have b3 : z₃ ∈ ball c r :=
      hRr.trans_le' (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    have b4 : z₄ ∈ ball c r :=
      hRr.trans_le' (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    rw [← eventually_atTop]
    filter_upwards [hu₀ (ball_mem_nhds z₀ (sub_pos.mpr b0)),
      hu₁ (ball_mem_nhds z₁ (sub_pos.mpr b1)), hu₂ (ball_mem_nhds z₂ (sub_pos.mpr b2)),
      hu₃ (ball_mem_nhds z₃ (sub_pos.mpr b3)), hu₄ (ball_mem_nhds z₄ (sub_pos.mpr b4))]
      with n h0 h1 h2 h3 h4
    exact ⟨mem_closedBall.mpr ((dist_triangle (u₀ n) z₀ c).trans (by linarith [mem_ball.mp h0])),
      mem_closedBall.mpr ((dist_triangle (u₁ n) z₁ c).trans (by linarith [mem_ball.mp h1])),
      mem_closedBall.mpr ((dist_triangle (u₂ n) z₂ c).trans (by linarith [mem_ball.mp h2])),
      mem_closedBall.mpr ((dist_triangle (u₃ n) z₃ c).trans (by linarith [mem_ball.mp h3])),
      mem_closedBall.mpr ((dist_triangle (u₄ n) z₄ c).trans (by linarith [mem_ball.mp h4]))⟩
  obtain ⟨N, hN⟩ := hu_ev
  rw [← tendsto_add_atTop_iff_nat N]
  let v₀ : ℕ → 𝕜 := fun n ↦ u₀ (n + N)
  let v₁ : ℕ → 𝕜 := fun n ↦ u₁ (n + N)
  let v₂ : ℕ → 𝕜 := fun n ↦ u₂ (n + N)
  let v₃ : ℕ → 𝕜 := fun n ↦ u₃ (n + N)
  let v₄ : ℕ → 𝕜 := fun n ↦ u₄ (n + N)
  have hv_cb : ∀ n : ℕ,
      v₀ n ∈ closedBall c r ∧ v₁ n ∈ closedBall c r ∧ v₂ n ∈ closedBall c r ∧
        v₃ n ∈ closedBall c r ∧ v₄ n ∈ closedBall c r :=
    fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hv0 : Tendsto v₀ atTop (𝓝 z₀) := (tendsto_add_atTop_iff_nat N).mpr hu₀
  have hv1 : Tendsto v₁ atTop (𝓝 z₁) := (tendsto_add_atTop_iff_nat N).mpr hu₁
  have hv2 : Tendsto v₂ atTop (𝓝 z₂) := (tendsto_add_atTop_iff_nat N).mpr hu₂
  have hv3 : Tendsto v₃ atTop (𝓝 z₃) := (tendsto_add_atTop_iff_nat N).mpr hu₃
  have hv4 : Tendsto v₄ atTop (𝓝 z₄) := (tendsto_add_atTop_iff_nat N).mpr hu₄
  have hc_4 : ∀ (a₀ a₁ a₂ a₃ a₄ : 𝕜) (t₁ t₂ t₃ : ℝ),
      a₀ ∈ closedBall c r → a₁ ∈ closedBall c r → a₂ ∈ closedBall c r →
        a₃ ∈ closedBall c r → a₄ ∈ closedBall c r →
        t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 → t₃ ∈ Set.Icc (0 : ℝ) 1 →
        ContinuousOn (fun t₄ : ℝ ↦ iteratedDeriv 4 g
          (segPt a₀ (segPt a₁ (segPt a₂ (segPt a₃ a₄ t₄) t₃) t₂) t₁)) (Set.Icc 0 1) := by
    intro a0 a1 a2 a3 a4 t1 t2 t3 ha0 ha1 ha2 ha3 ha4 ht1 ht2 ht3
    refine hc4.comp ?_ fun t₄ ht₄ ↦ hcb_sub (hmem_conv ha0 ha1 ha2 ha3 ha4 ht1 ht2 ht3 ht₄)
    unfold segPt
    fun_prop
  have hc_3 : ∀ (a₀ a₁ a₂ a₃ a₄ : 𝕜) (t₁ t₂ : ℝ),
      a₀ ∈ closedBall c r → a₁ ∈ closedBall c r → a₂ ∈ closedBall c r →
        a₃ ∈ closedBall c r → a₄ ∈ closedBall c r →
        t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
        ContinuousOn (fun t₃ : ℝ ↦ ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
          (segPt a₀ (segPt a₁ (segPt a₂ (segPt a₃ a₄ t₄) t₃) t₂) t₁)) (Set.Icc 0 1) := by
    intro a0 a1 a2 a3 a4 t1 t2 ha0 ha1 ha2 ha3 ha4 ht1 ht2
    refine continuousOn_Icc_integral (isCompact_Icc (α := ℝ)) ?_
    refine hc4.comp ?_ fun p hp ↦ hcb_sub (hmem_conv ha0 ha1 ha2 ha3 ha4 ht1 ht2 hp.1 hp.2)
    unfold segPt
    fun_prop
  have hc_2 : ∀ (a₀ a₁ a₂ a₃ a₄ : 𝕜) (t₁ : ℝ),
      a₀ ∈ closedBall c r → a₁ ∈ closedBall c r → a₂ ∈ closedBall c r →
        a₃ ∈ closedBall c r → a₄ ∈ closedBall c r → t₁ ∈ Set.Icc (0 : ℝ) 1 →
        ContinuousOn (fun t₂ : ℝ ↦ ∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) ^ 1 *
          ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
            (segPt a₀ (segPt a₁ (segPt a₂ (segPt a₃ a₄ t₄) t₃) t₂) t₁)) (Set.Icc 0 1) := by
    intro a0 a1 a2 a3 a4 t1 ha0 ha1 ha2 ha3 ha4 ht1
    refine continuousOn_Icc_integral (isCompact_Icc (α := ℝ)) ?_
    refine ContinuousOn.mul (RCLike.continuous_ofReal.comp continuous_snd |>.pow 1).continuousOn ?_
    refine continuousOn_Icc_integral ((isCompact_Icc (α := ℝ)).prod (isCompact_Icc (α := ℝ))) ?_
    refine hc4.comp ?_ fun p hp ↦
      hcb_sub (hmem_conv ha0 ha1 ha2 ha3 ha4 ht1 hp.1.1 hp.1.2 hp.2)
    unfold segPt
    fun_prop
  have hbnd_base : ∀ (n : ℕ) {t₁ t₂ t₃ t₄ : ℝ},
      t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      t₃ ∈ Set.Icc (0 : ℝ) 1 → t₄ ∈ Set.Icc (0 : ℝ) 1 →
      ‖iteratedDeriv 4 g (segPt (v₀ n) (segPt (v₁ n) (segPt (v₂ n)
        (segPt (v₃ n) (v₄ n) t₄) t₃) t₂) t₁)‖ ≤ M := by
    intro n t₁ t₂ t₃ t₄ ht₁ ht₂ ht₃ ht₄
    exact hM (Set.mem_image_of_mem _ (hmem_conv (hv_cb n).1 (hv_cb n).2.1 (hv_cb n).2.2.1
      (hv_cb n).2.2.2.1 (hv_cb n).2.2.2.2 ht₁ ht₂ ht₃ ht₄))
  have hlim4 : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, ∀ t₃ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ ∫ t₄ in (0 : ℝ)..1, (t₄ : 𝕜) ^ 0 * iteratedDeriv 4 g
        (segPt (v₀ n) (segPt (v₁ n) (segPt (v₂ n) (segPt (v₃ n) (v₄ n) t₄) t₃) t₂) t₁))
        atTop (𝓝 (∫ t₄ in (0 : ℝ)..1, (t₄ : 𝕜) ^ 0 * iteratedDeriv 4 g
          (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁))) := by
    intro t₁ ht₁ t₂ ht₂ t₃ ht₃
    refine tendsto_integral_mul_pow_seq 0 M ?_
      (fun n t₄ ht₄ ↦ hbnd_base n ht₁ ht₂ ht₃ ht₄) ?_
    · exact fun n ↦ hc_4 _ _ _ _ _ t₁ t₂ t₃ (hv_cb n).1 (hv_cb n).2.1 (hv_cb n).2.2.1
        (hv_cb n).2.2.2.1 (hv_cb n).2.2.2.2 ht₁ ht₂ ht₃
    · intro t₄ ht₄
      have hmemz : segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁ ∈ ball c ρ :=
        hcb_sub (hmem_conv hz_cb.1 hz_cb.2.1 hz_cb.2.2.1 hz_cb.2.2.2.1 hz_cb.2.2.2.2
          ht₁ ht₂ ht₃ ht₄)
      refine (hc4.continuousAt (isOpen_ball.mem_nhds hmemz)).tendsto.comp ?_
      simp only [segPt]
      exact hv0.add (tendsto_const_nhds.mul ((hv1.add (tendsto_const_nhds.mul
        ((hv2.add (tendsto_const_nhds.mul ((hv3.add (tendsto_const_nhds.mul
          (hv4.sub hv3))).sub hv2))).sub hv1))).sub hv0))
  have hlim3 : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ ∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) ^ 1 *
        ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g (segPt (v₀ n) (segPt (v₁ n)
          (segPt (v₂ n) (segPt (v₃ n) (v₄ n) t₄) t₃) t₂) t₁))
        atTop (𝓝 (∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) ^ 1 *
          ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
            (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁))) := by
    intro t₁ ht₁ t₂ ht₂
    refine tendsto_integral_mul_pow_seq 1 M ?_ ?_ ?_
    · exact fun n ↦ hc_3 _ _ _ _ _ t₁ t₂ (hv_cb n).1 (hv_cb n).2.1 (hv_cb n).2.2.1
        (hv_cb n).2.2.2.1 (hv_cb n).2.2.2.2 ht₁ ht₂
    · exact fun n t₃ ht₃ ↦ norm_integral_le_of_le (𝕜 := 𝕜)
        (hc_4 _ _ _ _ _ t₁ t₂ t₃ (hv_cb n).1 (hv_cb n).2.1 (hv_cb n).2.2.1
          (hv_cb n).2.2.2.1 (hv_cb n).2.2.2.2 ht₁ ht₂ ht₃)
        (fun t₄ ht₄ ↦ hbnd_base n ht₁ ht₂ ht₃ ht₄)
    · exact fun t₃ ht₃ ↦ by simpa using hlim4 t₁ ht₁ t₂ ht₂ t₃ ht₃
  have hlim2 : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) ^ 2 *
        ∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) ^ 1 * ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
          (segPt (v₀ n) (segPt (v₁ n) (segPt (v₂ n)
            (segPt (v₃ n) (v₄ n) t₄) t₃) t₂) t₁))
        atTop (𝓝 (∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) ^ 2 *
          ∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) ^ 1 * ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
            (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁))) := by
    intro t₁ ht₁
    refine tendsto_integral_mul_pow_seq 2 M ?_ ?_ ?_
    · exact fun n ↦ hc_2 _ _ _ _ _ t₁ (hv_cb n).1 (hv_cb n).2.1 (hv_cb n).2.2.1
        (hv_cb n).2.2.2.1 (hv_cb n).2.2.2.2 ht₁
    · intro n t₂ ht₂
      refine norm_integral_mul_pow_le (𝕜 := 𝕜) 1
        (hc_3 _ _ _ _ _ t₁ t₂ (hv_cb n).1 (hv_cb n).2.1 (hv_cb n).2.2.1
          (hv_cb n).2.2.2.1 (hv_cb n).2.2.2.2 ht₁ ht₂)
        (fun t₃ ht₃ ↦ norm_integral_le_of_le (𝕜 := 𝕜)
          (hc_4 _ _ _ _ _ t₁ t₂ t₃ (hv_cb n).1 (hv_cb n).2.1 (hv_cb n).2.2.1
            (hv_cb n).2.2.2.1 (hv_cb n).2.2.2.2 ht₁ ht₂ ht₃)
          (fun t₄ ht₄ ↦ hbnd_base n ht₁ ht₂ ht₃ ht₄))
    · exact fun t₂ ht₂ ↦ hlim3 t₁ ht₁ t₂ ht₂
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ t₁ in (0 : ℝ)..1, (t₁ : 𝕜) ^ 3 *
      ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) ^ 2 * ∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) ^ 1 *
        ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
          (segPt (v₀ n) (segPt (v₁ n) (segPt (v₂ n)
            (segPt (v₃ n) (v₄ n) t₄) t₃) t₂) t₁))
      atTop (𝓝 (∫ t₁ in (0 : ℝ)..1, (t₁ : 𝕜) ^ 3 *
        ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) ^ 2 * ∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) ^ 1 *
          ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
            (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁))) := by
    refine tendsto_integral_mul_pow_seq 3 M ?_ ?_ hlim2
    · intro n
      refine continuousOn_Icc_integral (isCompact_Icc (α := ℝ)) ?_
      refine ContinuousOn.mul
        ((RCLike.continuous_ofReal.comp continuous_snd).pow 2).continuousOn ?_
      refine continuousOn_Icc_integral ((isCompact_Icc (α := ℝ)).prod (isCompact_Icc (α := ℝ))) ?_
      refine ContinuousOn.mul
        ((RCLike.continuous_ofReal.comp continuous_snd).pow 1).continuousOn ?_
      refine continuousOn_Icc_integral
        (((isCompact_Icc (α := ℝ)).prod (isCompact_Icc (α := ℝ))).prod (isCompact_Icc (α := ℝ))) ?_
      refine hc4.comp ?_ fun p hp ↦
        hcb_sub (hmem_conv (hv_cb n).1 (hv_cb n).2.1 (hv_cb n).2.2.1
          (hv_cb n).2.2.2.1 (hv_cb n).2.2.2.2 hp.1.1.1 hp.1.1.2 hp.1.2 hp.2)
      unfold segPt
      fun_prop
    · intro n t₁ ht₁
      refine norm_integral_mul_pow_le (𝕜 := 𝕜) 2
        (hc_2 _ _ _ _ _ t₁ (hv_cb n).1 (hv_cb n).2.1 (hv_cb n).2.2.1
          (hv_cb n).2.2.2.1 (hv_cb n).2.2.2.2 ht₁)
        (fun t₂ ht₂ ↦ norm_integral_mul_pow_le (𝕜 := 𝕜) 1
          (hc_3 _ _ _ _ _ t₁ t₂ (hv_cb n).1 (hv_cb n).2.1 (hv_cb n).2.2.1
            (hv_cb n).2.2.2.1 (hv_cb n).2.2.2.2 ht₁ ht₂)
          (fun t₃ ht₃ ↦ norm_integral_le_of_le (𝕜 := 𝕜)
            (hc_4 _ _ _ _ _ t₁ t₂ t₃ (hv_cb n).1 (hv_cb n).2.1 (hv_cb n).2.2.1
              (hv_cb n).2.2.2.1 (hv_cb n).2.2.2.2 ht₁ ht₂ ht₃)
            (fun t₄ ht₄ ↦ hbnd_base n ht₁ ht₂ ht₃ ht₄)))
  simpa only [divDiff4_def, segPt, pow_one, v₀, v₁, v₂, v₃, v₄] using hlim1

private noncomputable def dd1 (z₀ z₁ g₀ g₁ : 𝕜) : 𝕜 := (g₁ - g₀) / (z₁ - z₀)

private noncomputable def dd2 (z₀ z₁ z₂ g₀ g₁ g₂ : 𝕜) : 𝕜 :=
  (dd1 z₀ z₂ g₀ g₂ - dd1 z₀ z₁ g₀ g₁) / (z₂ - z₁)

private noncomputable def dd3 (z₀ z₁ z₂ z₃ g₀ g₁ g₂ g₃ : 𝕜) : 𝕜 :=
  (dd2 z₀ z₁ z₃ g₀ g₁ g₃ - dd2 z₀ z₁ z₂ g₀ g₁ g₂) / (z₃ - z₂)

private noncomputable def dd4 (z₀ z₁ z₂ z₃ z₄ g₀ g₁ g₂ g₃ g₄ : 𝕜) : 𝕜 :=
  (dd3 z₀ z₁ z₂ z₄ g₀ g₁ g₂ g₄ - dd3 z₀ z₁ z₂ z₃ g₀ g₁ g₂ g₃) / (z₄ - z₃)

private lemma divDiff_step_eq {a b x y : 𝕜} (hab : a ≠ b) (h : (b - a) * x = y) :
    x = y / (b - a) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hab.symm) ((mul_comm _ _).trans h)

private lemma divDiff4_eq_dd4 {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜}
    (hg : ContDiffOn 𝕜 4 g (ball c ρ))
    {z₀ z₁ z₂ z₃ z₄ : 𝕜} (h₀ : z₀ ∈ ball c ρ) (h₁ : z₁ ∈ ball c ρ)
    (h₂ : z₂ ∈ ball c ρ) (h₃ : z₃ ∈ ball c ρ) (h₄ : z₄ ∈ ball c ρ)
    (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h03 : z₀ ≠ z₃) (h04 : z₀ ≠ z₄)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h14 : z₁ ≠ z₄)
    (h23 : z₂ ≠ z₃) (h24 : z₂ ≠ z₄) (h34 : z₃ ≠ z₄) :
    divDiff4 g z₀ z₁ z₂ z₃ z₄ =
      dd4 z₀ z₁ z₂ z₃ z₄ (g z₀) (g z₁) (g z₂) (g z₃) (g z₄) := by
  have hg1 : ContDiffOn 𝕜 1 g (ball c ρ) := hg.of_le (by decide)
  have hg2 : ContDiffOn 𝕜 2 g (ball c ρ) := hg.of_le (by decide)
  have hg3 : ContDiffOn 𝕜 3 g (ball c ρ) := hg.of_le (by decide)
  have e1 : ∀ {a b : 𝕜}, a ∈ ball c ρ → b ∈ ball c ρ → a ≠ b →
      divDiff1 g a b = dd1 a b (g a) (g b) :=
    fun ha hb hab ↦ divDiff_step_eq hab (divDiff1_sub_eq hg1 ha hb)
  have e2 : ∀ {a b d : 𝕜}, a ∈ ball c ρ → b ∈ ball c ρ → d ∈ ball c ρ →
      a ≠ b → a ≠ d → b ≠ d → divDiff2 g a b d = dd2 a b d (g a) (g b) (g d) := by
    intro a b d ha hb hd hab had hbd
    rw [divDiff_step_eq hbd (divDiff2_sub_eq hg2 ha hb hd), e1 ha hd had, e1 ha hb hab]
    rfl
  have e3 : ∀ {a b d e : 𝕜}, a ∈ ball c ρ → b ∈ ball c ρ → d ∈ ball c ρ → e ∈ ball c ρ →
      a ≠ b → a ≠ d → a ≠ e → b ≠ d → b ≠ e → d ≠ e →
      divDiff3 g a b d e = dd3 a b d e (g a) (g b) (g d) (g e) := by
    intro a b d e ha hb hd he hab had hae hbd hbe hde
    rw [divDiff_step_eq hde (divDiff3_sub_eq hg3 ha hb hd he),
      e2 ha hb he hab hae hbe, e2 ha hb hd hab had hbd]
    rfl
  rw [divDiff_step_eq h34 (divDiff4_sub_eq hg h₀ h₁ h₂ h₃ h₄),
    e3 h₀ h₁ h₂ h₄ h01 h02 h04 h12 h14 h24, e3 h₀ h₁ h₂ h₃ h01 h02 h03 h12 h13 h23]
  rfl

private lemma dd4_num_eq (y₀ y₁ h g₀ gy₀ gy₁ s₀ s₁ : 𝕜) :
    let u₀ := y₀ + h
    let u₁ := y₁ + h
    let n12 := y₀ * s₀ - gy₀ + g₀
    let n13 := y₀ * (gy₁ - g₀) - y₁ * (gy₀ - g₀)
    let n14 := y₀ * (gy₁ + h * s₁ - g₀) - u₁ * (gy₀ - g₀)
    let n123 := n13 * u₀ - n12 * (y₁ * (y₁ - y₀))
    let n124 := n14 * u₀ - n12 * (u₁ * (u₁ - y₀))
    let P₀ := (y₁ - 3 * y₀ - h) * gy₀ + y₀ * (y₀ - y₁ - h) * s₀
    let P₁ := (y₀ - 3 * y₁ - h) * gy₁ + y₁ * (y₁ - y₀ - h) * s₁
    n124 * (y₁ * (y₁ - y₀) * (y₁ - u₀)) - n123 * (u₁ * (u₁ - y₀) * (u₁ - u₀)) =
      -(g₀ * ((y₀ - y₁) * (y₀ - y₁ - h) * (u₀ - y₁)) +
          P₀ * (y₁ * u₁) - P₁ * (y₀ * u₀)) * ((y₁ - y₀) * h) := by
  dsimp only
  ring

private lemma dd4_h_eq (y₀ y₁ h g₀ gy₀ gy₁ s₀ s₁ : 𝕜)
    (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy : y₀ ≠ y₁) (hh : h ≠ 0)
    (h0h : y₀ + h ≠ 0) (h1h : y₁ + h ≠ 0) (hy0h : y₀ + h ≠ y₁) (hy1h : y₁ + h ≠ y₀) :
    dd4 0 y₀ (y₀ + h) y₁ (y₁ + h) g₀ gy₀ (gy₀ + h * s₀) gy₁ (gy₁ + h * s₁) =
      g₀ / (y₀ * (y₀ + h) * y₁ * (y₁ + h)) +
        ((y₁ - 3 * y₀ - h) * gy₀ + y₀ * (y₀ - y₁ - h) * s₀) /
          (y₀ * (y₀ + h) * (y₀ - y₁) * (y₀ - y₁ - h) * (y₀ + h - y₁)) +
        ((y₀ - 3 * y₁ - h) * gy₁ + y₁ * (y₁ - y₀ - h) * s₁) /
          (y₁ * (y₁ + h) * (y₁ - y₀) * (y₁ - y₀ - h) * (y₁ + h - y₀)) := by
  have d1 : y₀ - y₁ ≠ 0 := sub_ne_zero.mpr hy
  have d2 : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.symm
  have d3 : y₀ + h - y₁ ≠ 0 := sub_ne_zero.mpr hy0h
  have d4 : y₁ + h - y₀ ≠ 0 := sub_ne_zero.mpr hy1h
  have d5 : y₀ - y₁ - h ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hy1h (by linear_combination -heq))
  have d6 : y₁ - y₀ - h ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hy0h (by linear_combination -heq))
  have hd2_012 : dd2 0 y₀ (y₀ + h) g₀ gy₀ (gy₀ + h * s₀) =
      (y₀ * s₀ - gy₀ + g₀) / (y₀ * (y₀ + h)) := by
    simp only [dd2, dd1, sub_zero, add_sub_cancel_left]
    field_simp [hy₀, h0h, hh]
    ring
  have hd2_013 : dd2 0 y₀ y₁ g₀ gy₀ gy₁ =
      (y₀ * (gy₁ - g₀) - y₁ * (gy₀ - g₀)) / (y₀ * y₁ * (y₁ - y₀)) := by
    simp only [dd2, dd1, sub_zero]
    field_simp [hy₀, hy₁, d2]
  have hd2_014 : dd2 0 y₀ (y₁ + h) g₀ gy₀ (gy₁ + h * s₁) =
      (y₀ * (gy₁ + h * s₁ - g₀) - (y₁ + h) * (gy₀ - g₀)) /
        (y₀ * (y₁ + h) * (y₁ + h - y₀)) := by
    simp only [dd2, dd1, sub_zero]
    field_simp [hy₀, h1h, d4]
  have hd3_0123 : dd3 0 y₀ (y₀ + h) y₁ g₀ gy₀ (gy₀ + h * s₀) gy₁ =
      ((y₀ * (gy₁ - g₀) - y₁ * (gy₀ - g₀)) * (y₀ + h) -
        (y₀ * s₀ - gy₀ + g₀) * (y₁ * (y₁ - y₀))) /
        (y₀ * (y₀ + h) * y₁ * (y₁ - y₀) * (y₁ - (y₀ + h))) := by
    rw [dd3, hd2_013, hd2_012]
    field_simp [hy₀, h0h, hy₁, d2, d6]
  have hd3_0124 : dd3 0 y₀ (y₀ + h) (y₁ + h) g₀ gy₀ (gy₀ + h * s₀) (gy₁ + h * s₁) =
      ((y₀ * (gy₁ + h * s₁ - g₀) - (y₁ + h) * (gy₀ - g₀)) * (y₀ + h) -
        (y₀ * s₀ - gy₀ + g₀) * ((y₁ + h) * (y₁ + h - y₀))) /
        (y₀ * (y₀ + h) * (y₁ + h) * (y₁ + h - y₀) * (y₁ + h - (y₀ + h))) := by
    rw [dd3, hd2_014, hd2_012]
    have d7 : y₁ + h - (y₀ + h) ≠ 0 := by
      convert d2 using 1
      ring
    field_simp [hy₀, h0h, h1h, d4, d7]
  set u₀ := y₀ + h
  set u₁ := y₁ + h
  set n12 := y₀ * s₀ - gy₀ + g₀
  set n13 := y₀ * (gy₁ - g₀) - y₁ * (gy₀ - g₀)
  set n14 := y₀ * (gy₁ + h * s₁ - g₀) - u₁ * (gy₀ - g₀)
  set n123 := n13 * u₀ - n12 * (y₁ * (y₁ - y₀))
  set n124 := n14 * u₀ - n12 * (u₁ * (u₁ - y₀))
  set P₀ := (y₁ - 3 * y₀ - h) * gy₀ + y₀ * (y₀ - y₁ - h) * s₀
  set P₁ := (y₀ - 3 * y₁ - h) * gy₁ + y₁ * (y₁ - y₀ - h) * s₁
  have d6' : y₁ - u₀ ≠ 0 := by
    convert d6 using 1
    ring
  have d7 : u₁ - u₀ ≠ 0 := by
    convert d2 using 1
    ring
  have hdd4_sub : dd3 0 y₀ u₀ u₁ g₀ gy₀ (gy₀ + h * s₀) (gy₁ + h * s₁) -
      dd3 0 y₀ u₀ y₁ g₀ gy₀ (gy₀ + h * s₀) gy₁ =
      (n124 * (y₁ * (y₁ - y₀) * (y₁ - u₀)) - n123 * (u₁ * (u₁ - y₀) * (u₁ - u₀))) /
        (y₀ * u₀ * y₁ * u₁ * (y₁ - y₀) * (u₁ - y₀) * (y₁ - u₀) * (u₁ - u₀)) := by
    rw [hd3_0124, hd3_0123]
    field_simp [hy₀, hy₁, h0h, h1h, d2, d4, d6', d7]
  have hrhs_comb : g₀ / (y₀ * u₀ * y₁ * u₁) +
      P₀ / (y₀ * u₀ * (y₀ - y₁) * (y₀ - y₁ - h) * (u₀ - y₁)) +
      P₁ / (y₁ * u₁ * (y₁ - y₀) * (y₁ - y₀ - h) * (u₁ - y₀)) =
      (g₀ * ((y₀ - y₁) * (y₀ - y₁ - h) * (u₀ - y₁)) + P₀ * (y₁ * u₁) - P₁ * (y₀ * u₀)) /
        (y₀ * u₀ * y₁ * u₁ * (y₀ - y₁) * (y₀ - y₁ - h) * (u₀ - y₁)) := by
    field_simp [hy₀, hy₁, h0h, h1h, d1, d2, d3, d4, d5, d6]
    ring
  have hu1_y1 : u₁ - y₁ = h := add_sub_cancel_left y₁ h
  rw [dd4, hu1_y1, hdd4_sub, hrhs_comb]
  have hnum := dd4_num_eq y₀ y₁ h g₀ gy₀ gy₁ s₀ s₁
  rw [div_div, div_eq_div_iff]
  · calc
      (n124 * (y₁ * (y₁ - y₀) * (y₁ - u₀)) - n123 * (u₁ * (u₁ - y₀) * (u₁ - u₀))) *
          (y₀ * u₀ * y₁ * u₁ * (y₀ - y₁) * (y₀ - y₁ - h) * (u₀ - y₁))
        = -(g₀ * ((y₀ - y₁) * (y₀ - y₁ - h) * (u₀ - y₁)) + P₀ * (y₁ * u₁) - P₁ * (y₀ * u₀)) *
            ((y₁ - y₀) * h) *
            (y₀ * u₀ * y₁ * u₁ * (y₀ - y₁) * (y₀ - y₁ - h) * (u₀ - y₁)) := by rw [hnum]
      _ = (g₀ * ((y₀ - y₁) * (y₀ - y₁ - h) * (u₀ - y₁)) + P₀ * (y₁ * u₁) - P₁ * (y₀ * u₀)) *
            (y₀ * u₀ * y₁ * u₁ * (y₁ - y₀) * (u₁ - y₀) * (y₁ - u₀) * (u₁ - u₀) * h) := by
          simp only [u₀, u₁]
          ring
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hy₀ h0h) hy₁) h1h) d2) d4) d6') d7) hh
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hy₀ h0h) hy₁) h1h) d1) d5) d3

private lemma divDiff4HermiteLim_eq_expr (y₀ y₁ g₀ gy₀ gy₁ s₀ s₁ : 𝕜)
    (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy : y₀ ≠ y₁) :
    (g₀ - (cubicHermitePoly y₀ y₁ gy₀ gy₁ s₀ s₁).eval 0) / (y₀ ^ 2 * y₁ ^ 2) =
      g₀ / (y₀ * y₀ * y₁ * y₁) +
        ((y₁ - 3 * y₀) * gy₀ + y₀ * (y₀ - y₁) * s₀) /
          (y₀ * y₀ * (y₀ - y₁) * (y₀ - y₁) * (y₀ - y₁)) +
        ((y₀ - 3 * y₁) * gy₁ + y₁ * (y₁ - y₀) * s₁) /
          (y₁ * y₁ * (y₁ - y₀) * (y₁ - y₀) * (y₁ - y₀)) := by
  have d1 : y₀ - y₁ ≠ 0 := sub_ne_zero.mpr hy
  have d2 : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.symm
  simp only [cubicHermitePoly_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  field_simp [hy₀, hy₁, d1, d2]
  ring

private lemma sub_cubicHermitePoly_eval_zero_eq_divDiff4 {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜}
    (hg : ContDiffOn 𝕜 4 g (ball c ρ)) (h0 : (0 : 𝕜) ∈ ball c ρ)
    {y₀ y₁ : 𝕜} (hy₀ : y₀ ∈ ball c ρ) (hy₁ : y₁ ∈ ball c ρ) (hy : y₀ ≠ y₁) :
    g 0 - (cubicHermitePoly y₀ y₁ (g y₀) (g y₁) (deriv g y₀) (deriv g y₁)).eval 0 =
      y₀ ^ 2 * y₁ ^ 2 * divDiff4 g 0 y₀ y₀ y₁ y₁ := by
  rcases eq_or_ne y₀ 0 with rfl | hy₀_ne
  · simp
  rcases eq_or_ne y₁ 0 with rfl | hy₁_ne
  · rw [eval_cubicHermitePoly_right hy]
    ring
  let r_seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let h : ℕ → 𝕜 := fun n ↦ (r_seq n : 𝕜)
  have hr_pos : ∀ n : ℕ, 0 < r_seq n := fun n ↦ inv_pos.mpr (by positivity)
  have hh_ne : ∀ n : ℕ, h n ≠ 0 := fun n ↦ RCLike.ofReal_ne_zero.mpr (hr_pos n).ne'
  have hr_base : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hr_tend : Tendsto r_seq atTop (𝓝 (0 : ℝ)) := by
    have hshift := (tendsto_add_atTop_iff_nat 1).mpr hr_base
    refine hshift.congr fun n ↦ ?_
    simp [r_seq, Nat.cast_add, Nat.cast_one]
  have hh_tend : Tendsto h atTop (𝓝 (0 : 𝕜)) := by
    simpa only [h, Function.comp_def, RCLike.ofReal_zero] using
      (RCLike.continuous_ofReal.tendsto 0).comp hr_tend
  have hy₀h_tend : Tendsto (fun n ↦ y₀ + h n) atTop (𝓝 y₀) := by
    simpa using tendsto_const_nhds.add hh_tend
  have hy₁h_tend : Tendsto (fun n ↦ y₁ + h n) atTop (𝓝 y₁) := by
    simpa using tendsto_const_nhds.add hh_tend
  have hL : Tendsto (fun n : ℕ ↦ divDiff4 g 0 y₀ (y₀ + h n) y₁ (y₁ + h n)) atTop
      (𝓝 (divDiff4 g 0 y₀ y₀ y₁ y₁)) :=
    tendsto_divDiff4_atTop hg h0 hy₀ hy₀ hy₁ hy₁ tendsto_const_nhds tendsto_const_nhds
      hy₀h_tend tendsto_const_nhds hy₁h_tend
  have hs_tend : ∀ {y : 𝕜}, y ∈ ball c ρ →
      Tendsto (fun n : ℕ ↦ (g (y + h n) - g y) / h n) atTop (𝓝 (deriv g y)) := by
    intro y hy_mem
    have hd : HasDerivAt g (deriv g y) y := hasDerivAt_ball hg (by decide) hy_mem
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd
    have hnhds : Tendsto (fun n : ℕ ↦ y + h n) atTop (𝓝[≠] y) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using tendsto_const_nhds.add hh_tend,
        Eventually.of_forall fun n heq ↦ ?_⟩
      simp only [Set.mem_singleton_iff, add_eq_left] at heq
      exact hh_ne n heq
    refine (hslope.comp hnhds).congr fun n ↦ ?_
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hs₀ : Tendsto (fun n : ℕ ↦ (g (y₀ + h n) - g y₀) / h n) atTop (𝓝 (deriv g y₀)) :=
    hs_tend hy₀
  have hs₁ : Tendsto (fun n : ℕ ↦ (g (y₁ + h n) - g y₁) / h n) atTop (𝓝 (deriv g y₁)) :=
    hs_tend hy₁
  set expr : 𝕜 → 𝕜 → 𝕜 → 𝕜 := fun w u₀ u₁ ↦
    g 0 / (y₀ * (y₀ + w) * y₁ * (y₁ + w)) +
      ((y₁ - 3 * y₀ - w) * g y₀ + y₀ * (y₀ - y₁ - w) * u₀) /
        (y₀ * (y₀ + w) * (y₀ - y₁) * (y₀ - y₁ - w) * (y₀ + w - y₁)) +
      ((y₀ - 3 * y₁ - w) * g y₁ + y₁ * (y₁ - y₀ - w) * u₁) /
        (y₁ * (y₁ + w) * (y₁ - y₀) * (y₁ - y₀ - w) * (y₁ + w - y₀))
  have hexpr_tend : Tendsto (fun n : ℕ ↦
      expr (h n) ((g (y₀ + h n) - g y₀) / h n) ((g (y₁ + h n) - g y₁) / h n)) atTop
      (𝓝 (expr 0 (deriv g y₀) (deriv g y₁))) := by
    have d1 : y₀ - y₁ ≠ 0 := sub_ne_zero.mpr hy
    have d2 : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.symm
    have hden0 : Tendsto (fun n : ℕ ↦ y₀ * (y₀ + h n) * y₁ * (y₁ + h n)) atTop
        (𝓝 (y₀ * (y₀ + 0) * y₁ * (y₁ + 0))) := by
      simpa using ((tendsto_const_nhds.mul hy₀h_tend).mul tendsto_const_nhds).mul hy₁h_tend
    have ha : Tendsto (fun n : ℕ ↦ g 0 / (y₀ * (y₀ + h n) * y₁ * (y₁ + h n))) atTop
        (𝓝 (g 0 / (y₀ * (y₀ + 0) * y₁ * (y₁ + 0)))) :=
      tendsto_const_nhds.div hden0 (by simp [hy₀_ne, hy₁_ne])
    have hb0 : Tendsto (fun n : ℕ ↦
        ((y₁ - 3 * y₀ - h n) * g y₀ + y₀ * (y₀ - y₁ - h n) * ((g (y₀ + h n) - g y₀) / h n)) /
          (y₀ * (y₀ + h n) * (y₀ - y₁) * (y₀ - y₁ - h n) * (y₀ + h n - y₁))) atTop
        (𝓝 (((y₁ - 3 * y₀ - 0) * g y₀ + y₀ * (y₀ - y₁ - 0) * deriv g y₀) /
          (y₀ * (y₀ + 0) * (y₀ - y₁) * (y₀ - y₁ - 0) * (y₀ + 0 - y₁)))) := by
      refine Tendsto.div ?_ ?_ (by simp [hy₀_ne, d1])
      · exact ((tendsto_const_nhds.sub hh_tend).mul tendsto_const_nhds).add
          ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hh_tend)).mul hs₀)
      · simpa using ((((tendsto_const_nhds.mul hy₀h_tend).mul tendsto_const_nhds).mul
          (tendsto_const_nhds.sub hh_tend)).mul (hy₀h_tend.sub tendsto_const_nhds))
    have hb1 : Tendsto (fun n : ℕ ↦
        ((y₀ - 3 * y₁ - h n) * g y₁ + y₁ * (y₁ - y₀ - h n) * ((g (y₁ + h n) - g y₁) / h n)) /
          (y₁ * (y₁ + h n) * (y₁ - y₀) * (y₁ - y₀ - h n) * (y₁ + h n - y₀))) atTop
        (𝓝 (((y₀ - 3 * y₁ - 0) * g y₁ + y₁ * (y₁ - y₀ - 0) * deriv g y₁) /
          (y₁ * (y₁ + 0) * (y₁ - y₀) * (y₁ - y₀ - 0) * (y₁ + 0 - y₀)))) := by
      refine Tendsto.div ?_ ?_ (by simp [hy₁_ne, d2])
      · exact ((tendsto_const_nhds.sub hh_tend).mul tendsto_const_nhds).add
          ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hh_tend)).mul hs₁)
      · simpa using ((((tendsto_const_nhds.mul hy₁h_tend).mul tendsto_const_nhds).mul
          (tendsto_const_nhds.sub hh_tend)).mul (hy₁h_tend.sub tendsto_const_nhds))
    exact (ha.add hb0).add hb1
  have hev : ∀ᶠ n in atTop,
      divDiff4 g 0 y₀ (y₀ + h n) y₁ (y₁ + h n) =
        expr (h n) ((g (y₀ + h n) - g y₀) / h n) ((g (y₁ + h n) - g y₁) / h n) := by
    have hmem0 : ∀ᶠ n in atTop, y₀ + h n ∈ ball c ρ := hy₀h_tend (isOpen_ball.mem_nhds hy₀)
    have hmem1 : ∀ᶠ n in atTop, y₁ + h n ∈ ball c ρ := hy₁h_tend (isOpen_ball.mem_nhds hy₁)
    have hne0 : ∀ᶠ n in atTop, y₀ + h n ≠ 0 := hy₀h_tend (isOpen_ne.mem_nhds hy₀_ne)
    have hne1 : ∀ᶠ n in atTop, y₁ + h n ≠ 0 := hy₁h_tend (isOpen_ne.mem_nhds hy₁_ne)
    have hne01 : ∀ᶠ n in atTop, y₀ + h n ≠ y₁ := hy₀h_tend (isOpen_ne.mem_nhds hy)
    have hne10 : ∀ᶠ n in atTop, y₁ + h n ≠ y₀ := hy₁h_tend (isOpen_ne.mem_nhds hy.symm)
    filter_upwards [hmem0, hmem1, hne0, hne1, hne01, hne10] with n hm0 hm1 hn0 hn1 hn01 hn10
    set s0 : 𝕜 := (g (y₀ + h n) - g y₀) / h n
    set s1 : 𝕜 := (g (y₁ + h n) - g y₁) / h n
    have hadd0 : g (y₀ + h n) = g y₀ + h n * s0 := by
      simp only [s0]
      field_simp [hh_ne n]
      ring
    have hadd1 : g (y₁ + h n) = g y₁ + h n * s1 := by
      simp only [s1]
      field_simp [hh_ne n]
      ring
    have hy0_yh : y₀ ≠ y₀ + h n := fun eq_ ↦ hh_ne n (by linear_combination -eq_)
    have hy1_yh : y₁ ≠ y₁ + h n := fun eq_ ↦ hh_ne n (by linear_combination -eq_)
    have hy0h_y1h : y₀ + h n ≠ y₁ + h n := fun eq_ ↦ hy (by linear_combination eq_)
    have hd_all : divDiff4 g 0 y₀ (y₀ + h n) y₁ (y₁ + h n) =
        dd4 0 y₀ (y₀ + h n) y₁ (y₁ + h n)
          (g 0) (g y₀) (g (y₀ + h n)) (g y₁) (g (y₁ + h n)) :=
      divDiff4_eq_dd4 hg h0 hy₀ hm0 hy₁ hm1 hy₀_ne.symm hn0.symm hy₁_ne.symm hn1.symm
        hy0_yh hy hn10.symm hn01 hy0h_y1h hy1_yh
    rw [hd_all, hadd0, hadd1]
    exact dd4_h_eq y₀ y₁ (h n) (g 0) (g y₀) (g y₁) s0 s1
      hy₀_ne hy₁_ne hy (hh_ne n) hn0 hn1 hn01 hn10
  have heq : divDiff4 g 0 y₀ y₀ y₁ y₁ = expr 0 (deriv g y₀) (deriv g y₁) :=
    tendsto_nhds_unique (hL.congr' hev) hexpr_tend
  dsimp only [expr] at heq
  simp only [add_zero, sub_zero] at heq
  rw [← divDiff4HermiteLim_eq_expr y₀ y₁ (g 0) (g y₀) (g y₁) (deriv g y₀) (deriv g y₁)
    hy₀_ne hy₁_ne hy] at heq
  rw [heq]
  have hprod : y₀ ^ 2 * y₁ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hy₀_ne) (pow_ne_zero 2 hy₁_ne)
  exact (mul_div_cancel₀ _ hprod).symm

/-- Hermite--Genocchi remainder identity for two-point cubic Hermite interpolation: for any `C^4`
function `g` on `ball c ρ` and `z, y₀, y₁ ∈ ball c ρ` with `y₀ ≠ y₁`,
`g z - (cubicHermitePoly y₀ y₁ (g y₀) (g y₁) (deriv g y₀) (deriv g y₁)).eval z =`
`(z - y₀) ^ 2 * (z - y₁) ^ 2 * divDiff4 g z y₀ y₀ y₁ y₁`. -/
theorem sub_cubicHermitePoly_eval_eq_divDiff4 {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜}
    (hg : ContDiffOn 𝕜 4 g (ball c ρ)) {z y₀ y₁ : 𝕜}
    (hz : z ∈ ball c ρ) (hy₀ : y₀ ∈ ball c ρ) (hy₁ : y₁ ∈ ball c ρ) (hy : y₀ ≠ y₁) :
    g z - (cubicHermitePoly y₀ y₁ (g y₀) (g y₁) (deriv g y₀) (deriv g y₁)).eval z =
      (z - y₀) ^ 2 * (z - y₁) ^ 2 * divDiff4 g z y₀ y₀ y₁ y₁ := by
  let gt : 𝕜 → 𝕜 := fun w ↦ g (w + z)
  have hmaps : Set.MapsTo (fun w : 𝕜 ↦ w + z) (ball (c - z) ρ) (ball c ρ) := by
    intro w hw
    simpa [mem_ball, dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm] using hw
  have hgt_cd : ContDiffOn 𝕜 4 gt (ball (c - z) ρ) :=
    hg.comp (contDiffOn_id.add contDiffOn_const) hmaps
  have h0_mem : (0 : 𝕜) ∈ ball (c - z) ρ := by
    simpa [mem_ball, dist_eq_norm] using hz
  have hy₀_mem : y₀ - z ∈ ball (c - z) ρ := by
    simpa [mem_ball, dist_eq_norm, sub_sub_sub_cancel_right] using hy₀
  have hy₁_mem : y₁ - z ∈ ball (c - z) ρ := by
    simpa [mem_ball, dist_eq_norm, sub_sub_sub_cancel_right] using hy₁
  have hy_sub : y₀ - z ≠ y₁ - z := sub_left_inj.ne.mpr hy
  have h0 := sub_cubicHermitePoly_eval_zero_eq_divDiff4 hgt_cd h0_mem hy₀_mem hy₁_mem hy_sub
  have hgt0 : gt 0 = g z := by simp [gt]
  have hgt_y₀ : gt (y₀ - z) = g y₀ := by simp [gt]
  have hgt_y₁ : gt (y₁ - z) = g y₁ := by simp [gt]
  have hd_y₀ : deriv gt (y₀ - z) = deriv g y₀ := by
    rw [deriv_comp_add_const, sub_add_cancel]
  have hd_y₁ : deriv gt (y₁ - z) = deriv g y₁ := by
    rw [deriv_comp_add_const, sub_add_cancel]
  have hpoly :
      (cubicHermitePoly (y₀ - z) (y₁ - z) (gt (y₀ - z)) (gt (y₁ - z))
        (deriv gt (y₀ - z)) (deriv gt (y₁ - z))).eval 0 =
      (cubicHermitePoly y₀ y₁ (g y₀) (g y₁) (deriv g y₀) (deriv g y₁)).eval z := by
    rw [hgt_y₀, hgt_y₁, hd_y₀, hd_y₁]
    simp only [cubicHermitePoly_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    have hd : (y₁ - z) - (y₀ - z) = y₁ - y₀ := by ring
    have ha : (0 : 𝕜) - (y₀ - z) = z - y₀ := by ring
    rw [hd, ha]
  have hdd : divDiff4 gt 0 (y₀ - z) (y₀ - z) (y₁ - z) (y₁ - z) =
      divDiff4 g z y₀ y₀ y₁ y₁ := by
    simp only [divDiff4_def, gt, iteratedDeriv_comp_add_const]
    congr 1 with t₁
    congr 1
    congr 1 with t₂
    congr 1
    congr 1 with t₃
    congr 1
    congr 1 with t₄
    congr 1
    ring
  rw [hgt0, hpoly, hdd] at h0
  rw [h0]
  ring

/-- Hermite--Genocchi remainder identity stated directly on `Lagrange.hermiteInterpolant` at
distinct nodes `![y₀, y₁]`. -/
theorem sub_hermiteInterpolant_eval_eq_divDiff4 {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜}
    (hg : ContDiffOn 𝕜 4 g (ball c ρ)) {z y₀ y₁ : 𝕜}
    (hz : z ∈ ball c ρ) (hy₀ : y₀ ∈ ball c ρ) (hy₁ : y₁ ∈ ball c ρ) (hy : y₀ ≠ y₁) :
    g z - (Lagrange.hermiteInterpolant ![y₀, y₁] ![g y₀, g y₁] ![deriv g y₀, deriv g y₁]).eval z =
      (z - y₀) ^ 2 * (z - y₁) ^ 2 * divDiff4 g z y₀ y₀ y₁ y₁ := by
  rw [← cubicHermitePoly_eq_hermiteInterpolant hy]
  exact sub_cubicHermitePoly_eval_eq_divDiff4 hg hz hy₀ hy₁ hy

/-- Uniform fourth-derivative bound on `divDiff4 g z₀ z₁ z₂ z₃ z₄` for any five nodes in
`ball c ρ`, assuming `ContDiffOn 𝕜 4 g (ball c ρ)` and `‖iteratedDeriv 4 g z‖ ≤ M₄`. -/
theorem norm_divDiff4_le {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜}
    (hg : ContDiffOn 𝕜 4 g (ball c ρ))
    {z₀ z₁ z₂ z₃ z₄ : 𝕜} (h₀ : z₀ ∈ ball c ρ) (h₁ : z₁ ∈ ball c ρ)
    (h₂ : z₂ ∈ ball c ρ) (h₃ : z₃ ∈ ball c ρ) (h₄ : z₄ ∈ ball c ρ)
    {M₄ : ℝ} (hM₄ : ∀ z ∈ ball c ρ, ‖iteratedDeriv 4 g z‖ ≤ M₄) :
    ‖divDiff4 g z₀ z₁ z₂ z₃ z₄‖ ≤ M₄ / 24 := by
  have hc4 : ContinuousOn (iteratedDeriv 4 g) (ball c ρ) :=
    continuousOn_iteratedDeriv_ball hg le_rfl
  have hmem : ∀ {t₁ t₂ t₃ t₄ : ℝ},
      t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      t₃ ∈ Set.Icc (0 : ℝ) 1 → t₄ ∈ Set.Icc (0 : ℝ) 1 →
      segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁ ∈ ball c ρ :=
    fun ht₁ ht₂ ht₃ ht₄ ↦
      segPt_mem_convex (convex_ball c ρ) h₀
        (segPt_mem_convex (convex_ball c ρ) h₁
          (segPt_mem_convex (convex_ball c ρ) h₂
            (segPt_mem_convex (convex_ball c ρ) h₃ h₄ ht₄) ht₃) ht₂) ht₁
  have h4 : ∀ t₁ t₂ t₃ : ℝ,
      t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 → t₃ ∈ Set.Icc (0 : ℝ) 1 →
      ‖∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
        (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁)‖ ≤ M₄ := by
    intro t₁ t₂ t₃ ht₁ ht₂ ht₃
    have hc : ContinuousOn (fun t₄ : ℝ ↦ iteratedDeriv 4 g
        (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁)) (Set.Icc 0 1) := by
      refine hc4.comp ?_ fun t₄ ht₄ ↦ hmem ht₁ ht₂ ht₃ ht₄
      unfold segPt
      fun_prop
    exact norm_integral_le_of_le (𝕜 := 𝕜) hc (fun t₄ ht₄ ↦ hM₄ _ (hmem ht₁ ht₂ ht₃ ht₄))
  have h3 : ∀ t₁ t₂ : ℝ, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      ‖∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) * ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
        (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁)‖ ≤ M₄ / 2 := by
    intro t₁ t₂ ht₁ ht₂
    have hc : ContinuousOn (fun t₃ : ℝ ↦ ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
        (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁)) (Set.Icc 0 1) := by
      refine continuousOn_Icc_integral (isCompact_Icc (α := ℝ)) ?_
      refine hc4.comp ?_ fun p hp ↦ hmem ht₁ ht₂ hp.1 hp.2
      unfold segPt
      fun_prop
    have h0 := norm_integral_mul_pow_le_div (𝕜 := 𝕜) 1 hc
      (fun t₃ ht₃ ↦ h4 t₁ t₂ t₃ ht₁ ht₂ ht₃)
    have h2eq : (M₄ / ((1 + 1 : ℕ) : ℝ)) = M₄ / 2 := by
      push_cast
      ring
    simpa only [pow_one] using h0.trans_eq h2eq
  have h2 : ∀ t₁ : ℝ, t₁ ∈ Set.Icc (0 : ℝ) 1 →
      ‖∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) ^ 2 * ∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) *
        ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
          (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁)‖ ≤ M₄ / 6 := by
    intro t₁ ht₁
    have hc : ContinuousOn (fun t₂ : ℝ ↦ ∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) *
        ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
          (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁)) (Set.Icc 0 1) := by
      refine continuousOn_Icc_integral (isCompact_Icc (α := ℝ)) ?_
      refine ContinuousOn.mul (RCLike.continuous_ofReal.comp continuous_snd).continuousOn ?_
      refine continuousOn_Icc_integral ((isCompact_Icc (α := ℝ)).prod (isCompact_Icc (α := ℝ))) ?_
      refine hc4.comp ?_ fun p hp ↦ hmem ht₁ hp.1.1 hp.1.2 hp.2
      unfold segPt
      fun_prop
    have h0 := norm_integral_mul_pow_le_div (𝕜 := 𝕜) 2 hc (fun t₂ ht₂ ↦ h3 t₁ t₂ ht₁ ht₂)
    have h6eq : ((M₄ / 2) / ((2 + 1 : ℕ) : ℝ)) = M₄ / 6 := by
      push_cast
      ring
    exact h0.trans_eq h6eq
  have hc1 : ContinuousOn (fun t₁ : ℝ ↦ ∫ t₂ in (0 : ℝ)..1, (t₂ : 𝕜) ^ 2 *
      ∫ t₃ in (0 : ℝ)..1, (t₃ : 𝕜) * ∫ t₄ in (0 : ℝ)..1, iteratedDeriv 4 g
        (segPt z₀ (segPt z₁ (segPt z₂ (segPt z₃ z₄ t₄) t₃) t₂) t₁)) (Set.Icc 0 1) := by
    refine continuousOn_Icc_integral (isCompact_Icc (α := ℝ)) ?_
    refine ContinuousOn.mul (RCLike.continuous_ofReal.comp continuous_snd |>.pow 2).continuousOn ?_
    refine continuousOn_Icc_integral ((isCompact_Icc (α := ℝ)).prod (isCompact_Icc (α := ℝ))) ?_
    refine ContinuousOn.mul (RCLike.continuous_ofReal.comp continuous_snd).continuousOn ?_
    refine continuousOn_Icc_integral
      (((isCompact_Icc (α := ℝ)).prod (isCompact_Icc (α := ℝ))).prod (isCompact_Icc (α := ℝ))) ?_
    refine hc4.comp ?_ fun p hp ↦ hmem hp.1.1.1 hp.1.1.2 hp.1.2 hp.2
    unfold segPt
    fun_prop
  have h1 := norm_integral_mul_pow_le_div (𝕜 := 𝕜) 3 hc1 h2
  have h24eq : ((M₄ / 6) / ((3 + 1 : ℕ) : ℝ)) = M₄ / 24 := by
    push_cast
    ring
  exact h1.trans_eq h24eq

/-- Quantitative fourth-derivative Hermite--Genocchi error bound on `ball c ρ`:
`‖g z - (cubicHermitePoly y₀ y₁ (g y₀) (g y₁) (deriv g y₀) (deriv g y₁)).eval z‖ ≤`
`(M₄ / 24) * ‖z - y₀‖ ^ 2 * ‖z - y₁‖ ^ 2`. -/
theorem norm_sub_cubicHermitePoly_eval_le {c : 𝕜} {ρ : ℝ} {g : 𝕜 → 𝕜}
    (hg : ContDiffOn 𝕜 4 g (ball c ρ)) {z y₀ y₁ : 𝕜}
    (hz : z ∈ ball c ρ) (hy₀ : y₀ ∈ ball c ρ) (hy₁ : y₁ ∈ ball c ρ) (hy : y₀ ≠ y₁)
    {M₄ : ℝ} (hM₄ : ∀ w ∈ ball c ρ, ‖iteratedDeriv 4 g w‖ ≤ M₄) :
    ‖g z - (cubicHermitePoly y₀ y₁ (g y₀) (g y₁) (deriv g y₀) (deriv g y₁)).eval z‖ ≤
      (M₄ / 24) * ‖z - y₀‖ ^ 2 * ‖z - y₁‖ ^ 2 := by
  have h1 : ‖divDiff4 g z y₀ y₀ y₁ y₁‖ ≤ M₄ / 24 :=
    norm_divDiff4_le hg hz hy₀ hy₀ hy₁ hy₁ hM₄
  rw [sub_cubicHermitePoly_eval_eq_divDiff4 hg hz hy₀ hy₁ hy, norm_mul, norm_mul, norm_pow,
    norm_pow]
  calc
    ‖z - y₀‖ ^ 2 * ‖z - y₁‖ ^ 2 * ‖divDiff4 g z y₀ y₀ y₁ y₁‖
      ≤ ‖z - y₀‖ ^ 2 * ‖z - y₁‖ ^ 2 * (M₄ / 24) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = (M₄ / 24) * ‖z - y₀‖ ^ 2 * ‖z - y₁‖ ^ 2 := by ring

/-- Continuity of the diagonal divided difference `divDiff4 g z₀ y₀ y₀ y₁ y₁` at `(z₀, z₀)`:
when `ContDiffAt 𝕜 4 g z₀`, `divDiff4 g z₀ y₀ y₀ y₁ y₁ → iteratedDeriv 4 g z₀ / 24` as
`(y₀, y₁) → (z₀, z₀)`. -/
theorem tendsto_divDiff4_diag {g : 𝕜 → 𝕜} {z₀ : 𝕜} (hg : ContDiffAt 𝕜 4 g z₀) :
    Tendsto (fun p : 𝕜 × 𝕜 ↦ divDiff4 g z₀ p.1 p.1 p.2 p.2) (𝓝 (z₀, z₀))
      (𝓝 (iteratedDeriv 4 g z₀ / 24)) := by
  obtain ⟨ρ, hρ_pos, hρ⟩ := exists_ball_contDiffOn hg
  rw [← divDiff4_self g z₀]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  by_contra hnot
  obtain ⟨u, hu⟩ : ∃ u : ℕ → 𝕜 × 𝕜,
      Tendsto u atTop (𝓝 (z₀, z₀)) ∧
        ∀ n, dist (divDiff4 g z₀ (u n).1 (u n).1 (u n).2 (u n).2)
          (divDiff4 g z₀ z₀ z₀ z₀ z₀) ≥ ε := by
    have hmem : ∀ n : ℕ, ∃ p : 𝕜 × 𝕜,
        dist p (z₀, z₀) < 1 / ((n : ℝ) + 1) ∧
          ¬ dist (divDiff4 g z₀ p.1 p.1 p.2 p.2) (divDiff4 g z₀ z₀ z₀ z₀ z₀) < ε := by
      intro n
      by_contra hex
      push Not at hex
      apply hnot
      exact Filter.eventually_iff_exists_mem.mpr ⟨ball (z₀, z₀) (1 / ((n : ℝ) + 1)),
        ball_mem_nhds (z₀, z₀) (by positivity), fun p hp ↦ hex p hp⟩
    choose u hu_dist hu_ge using hmem
    refine ⟨u, ?_, fun n ↦ le_of_not_gt (hu_ge n)⟩
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ (hu_dist n).trans ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
  have hz₀ : z₀ ∈ ball z₀ ρ := mem_ball_self hρ_pos
  have hu1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 z₀) :=
    continuous_fst.continuousAt.tendsto.comp hu.1
  have hu2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 z₀) :=
    continuous_snd.continuousAt.tendsto.comp hu.1
  have hlim := tendsto_divDiff4_atTop hρ hz₀ hz₀ hz₀ hz₀ hz₀ tendsto_const_nhds hu1 hu1 hu2 hu2
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  exact (hu.2 N).not_gt hN

end HermiteGenocchi

end NumericalAnalysis.NonlinearEquations
