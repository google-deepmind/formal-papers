module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Global Convergence of Scalar Newton–Raphson and Averaged Iterations

One-dimensional convergence and monotonicity theory for midpoint-averaged
fixed-point iterations and global scalar Newton–Raphson iterations on compact real intervals:

1. **Averaged fixed-point iteration (`averagedIter`) and scalar Newton–Raphson iteration
   (`scalarNewtonStep`, `scalarNewtonIter`)**:
   explicit recursive definitions $x_{n+1} = \frac{1}{2}(x_n + f(x_n))$ and
   $x_{n+1} = x_n - f(x_n) / f'_s(x_n)$, `@[simp, grind =]` step identities, interior/global
   derivative reductions (`scalarNewtonStep_eq_of_mem_nhds`,
   `scalarNewtonStep_eq_of_differentiableAt`), and reflection symmetries.
2. **One-sided endpoint derivative limits and interval derivative continuity**:
   for a function $f$ that is differentiable on $(a, c)$ with monotone or antitone derivative
   $f'$ on $(a, c)$ and one-sided derivatives at the endpoints, $f'$ converges to $f'(a+)$ at
   $a^+$ and to $f'(c-)$ at $c^-$, yielding `ContinuousOn (derivWithin f (Set.Icc a c))
   (Set.Icc a c)`.
3. **Monotone global convergence of midpoint-averaged fixed-point iterations**:
   if $f : [a, c] \to \mathbb{R}$ is continuous on $[a, c]$, differentiable on $(a, c)$ with
   $f'(x) \ge -1$, satisfies $f(x) > x$ on $[a, c)$, and $f(c) = c$, then `averagedIter f x₀` is
   monotone increasing in $[a, c]$ and converges to $c$ for every $x_0 \in [a, c]$ (and dually
   antitone convergence on $[c, b]$ when $f(x) < x$ on $(c, b]$).
4. **Global scalar Newton–Raphson convergence and monotonicity**:
   if $a < c$, $c$ is the unique root of $f$ in $[a, c]$, $f$ is twice differentiable on $(a, c)$
   with $f(x) f''(x) \ge 0$ on $(a, c)$, $f(x) f'_{[a,c]}(x) < 0$ on $[a, c)$, and $f'(c-) \ne 0$,
   then $f'_{[a,c]}$ is continuous and nonvanishing on $[a, c]$, and for every $x_0 \in [a, c]$
   the Newton–Raphson sequence `scalarNewtonIter f (Set.Icc a c) x₀` stays in $[a, c]$, is
   monotone increasing, and converges to $c$ (with the dual antitone convergence theorem on
   $[c, b]$ when $f(x) f'_{[c,b]}(x) > 0$ on $(c, b]$ and $f'(c+) \ne 0$).

## Main declarations

- `NumericalAnalysis.NonlinearEquations.averagedIter`,
  `NumericalAnalysis.NonlinearEquations.averagedIter_def`,
  `NumericalAnalysis.NonlinearEquations.averagedIter_zero`,
  `NumericalAnalysis.NonlinearEquations.averagedIter_succ`,
  `NumericalAnalysis.NonlinearEquations.averagedIter_neg_conj`
- `NumericalAnalysis.NonlinearEquations.scalarNewtonStep`,
  `NumericalAnalysis.NonlinearEquations.scalarNewtonStep_def`,
  `NumericalAnalysis.NonlinearEquations.scalarNewtonStep_apply`,
  `NumericalAnalysis.NonlinearEquations.scalarNewtonStep_eq_of_mem_nhds`,
  `NumericalAnalysis.NonlinearEquations.scalarNewtonStep_eq_of_differentiableAt`,
  `NumericalAnalysis.NonlinearEquations.scalarNewtonIter`,
  `NumericalAnalysis.NonlinearEquations.scalarNewtonIter_def`,
  `NumericalAnalysis.NonlinearEquations.scalarNewtonIter_zero`,
  `NumericalAnalysis.NonlinearEquations.scalarNewtonIter_succ`,
  `NumericalAnalysis.NonlinearEquations.scalarNewtonIter_comp_neg`
- `NumericalAnalysis.NonlinearEquations.tendsto_deriv_nhdsWithin_Ioi_of_monotoneOn`,
  `NumericalAnalysis.NonlinearEquations.tendsto_deriv_nhdsWithin_Iio_of_monotoneOn`,
  `NumericalAnalysis.NonlinearEquations.continuousOn_derivWithin_Icc_of_monotoneOn`,
  `NumericalAnalysis.NonlinearEquations.continuousOn_derivWithin_Icc_of_antitoneOn`
- `NumericalAnalysis.NonlinearEquations.monotoneOn_half_id_add_of_deriv_ge_neg_one`,
  `NumericalAnalysis.NonlinearEquations.averagedIter_mem_Icc_left`,
  `NumericalAnalysis.NonlinearEquations.monotone_averagedIter_left`,
  `NumericalAnalysis.NonlinearEquations.tendsto_averagedIter_of_deriv_ge_neg_one_left`,
  `NumericalAnalysis.NonlinearEquations.averagedIter_mem_Icc_right`,
  `NumericalAnalysis.NonlinearEquations.antitone_averagedIter_right`,
  `NumericalAnalysis.NonlinearEquations.tendsto_averagedIter_of_deriv_ge_neg_one_right`
- `NumericalAnalysis.NonlinearEquations.continuousOn_derivWithin_Icc_and_ne_zero_left`,
  `NumericalAnalysis.NonlinearEquations.scalarNewtonIter_mem_Icc_left`,
  `NumericalAnalysis.NonlinearEquations.monotone_scalarNewtonIter_left`,
  `NumericalAnalysis.NonlinearEquations.tendsto_scalarNewtonIter_of_second_deriv_mul_nonneg_left`,
  `NumericalAnalysis.NonlinearEquations.continuousOn_derivWithin_Icc_and_ne_zero_right`,
  `NumericalAnalysis.NonlinearEquations.scalarNewtonIter_mem_Icc_right`,
  `NumericalAnalysis.NonlinearEquations.antitone_scalarNewtonIter_right`,
  `NumericalAnalysis.NonlinearEquations.tendsto_scalarNewtonIter_of_second_deriv_mul_nonneg_right`

## References

* Hassan Khandani, *A convergence condition for Newton-Raphson method*, arXiv:2112.04898 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology

namespace NumericalAnalysis.NonlinearEquations

/-! ### 1. Averaged Fixed-Point and Scalar Newton–Raphson Iterates -/

section IterDefs

/-- Midpoint-averaged fixed-point iteration `x_{n+1} = (x_n + f(x_n)) / 2` starting at `x₀`. -/
@[expose] noncomputable def averagedIter (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) : ℝ :=
  (fun x ↦ (x + f x) / 2)^[n] x₀

lemma averagedIter_def (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    averagedIter f x₀ n = (fun x ↦ (x + f x) / 2)^[n] x₀ := rfl

@[simp, grind =]
lemma averagedIter_zero (f : ℝ → ℝ) (x₀ : ℝ) :
    averagedIter f x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma averagedIter_succ (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    averagedIter f x₀ (n + 1) = (averagedIter f x₀ n + f (averagedIter f x₀ n)) / 2 :=
  Function.iterate_succ_apply' (fun x ↦ (x + f x) / 2) n x₀

/-- Reflection conjugation for `averagedIter` under `t ↦ -f (-t)`. -/
theorem averagedIter_neg_conj (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    averagedIter (fun t ↦ -f (-t)) (-x₀) n = -averagedIter f x₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [averagedIter_succ, ih, neg_neg, averagedIter_succ]
    ring

/-- One scalar Newton–Raphson step `x - f(x) / derivWithin f s x` relative to `s : Set ℝ`. -/
@[expose] noncomputable def scalarNewtonStep (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) : ℝ :=
  x - f x / derivWithin f s x

lemma scalarNewtonStep_def (f : ℝ → ℝ) (s : Set ℝ) :
    scalarNewtonStep f s = fun x ↦ x - f x / derivWithin f s x := rfl

@[simp, grind =]
lemma scalarNewtonStep_apply (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) :
    scalarNewtonStep f s x = x - f x / derivWithin f s x := rfl

/-- When `s` is a neighborhood of `x`, `scalarNewtonStep f s x` uses the ordinary derivative
`deriv f x`. -/
theorem scalarNewtonStep_eq_of_mem_nhds {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} (hs : s ∈ 𝓝 x) :
    scalarNewtonStep f s x = x - f x / deriv f x := by
  rw [scalarNewtonStep_apply, derivWithin_of_mem_nhds hs]

/-- When `f` is differentiable at `x` and `s` has unique derivatives within `s` at `x`,
`scalarNewtonStep f s x` uses the ordinary derivative `deriv f x`. -/
theorem scalarNewtonStep_eq_of_differentiableAt {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hs : UniqueDiffWithinAt ℝ s x) :
    scalarNewtonStep f s x = x - f x / deriv f x := by
  rw [scalarNewtonStep_apply, hf.derivWithin hs]

/-- Scalar Newton–Raphson sequence `x_{n+1} = x_n - f(x_n) / derivWithin f s (x_n)`. -/
@[expose] noncomputable def scalarNewtonIter (f : ℝ → ℝ) (s : Set ℝ) (x₀ : ℝ) (n : ℕ) : ℝ :=
  (scalarNewtonStep f s)^[n] x₀

lemma scalarNewtonIter_def (f : ℝ → ℝ) (s : Set ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarNewtonIter f s x₀ n = (scalarNewtonStep f s)^[n] x₀ := rfl

@[simp, grind =]
lemma scalarNewtonIter_zero (f : ℝ → ℝ) (s : Set ℝ) (x₀ : ℝ) :
    scalarNewtonIter f s x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma scalarNewtonIter_succ (f : ℝ → ℝ) (s : Set ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarNewtonIter f s x₀ (n + 1) =
      scalarNewtonIter f s x₀ n -
        f (scalarNewtonIter f s x₀ n) / derivWithin f s (scalarNewtonIter f s x₀ n) :=
  Function.iterate_succ_apply' (scalarNewtonStep f s) n x₀

private lemma derivWithin_comp_neg_Icc (f : ℝ → ℝ) {c b : ℝ} (hcb : c < b) (t : ℝ) :
    derivWithin (fun u ↦ f (-u)) (Set.Icc (-b) (-c)) t =
      -derivWithin f (Set.Icc c b) (-t) := by
  have hlt : -b < -c := by linarith
  by_cases ht_mem : t ∈ Set.Icc (-b) (-c)
  · by_cases hdiff : DifferentiableWithinAt ℝ f (Set.Icc c b) (-t)
    · have hneg : HasDerivWithinAt (fun u : ℝ ↦ -u) (-1 : ℝ) (Set.Icc (-b) (-c)) t :=
        (hasDerivAt_neg t).hasDerivWithinAt
      have hcomp : HasDerivWithinAt (fun u ↦ f (-u))
          (derivWithin f (Set.Icc c b) (-t) * (-1)) (Set.Icc (-b) (-c)) t := by
        refine hdiff.hasDerivWithinAt.comp t hneg ?_
        intro u hu
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [hcomp.derivWithin (uniqueDiffOn_Icc hlt t ht_mem)]
      ring
    · have hndiff : ¬ DifferentiableWithinAt ℝ (fun u ↦ f (-u)) (Set.Icc (-b) (-c)) t := by
        intro hcomp
        apply hdiff
        have hneg : HasDerivWithinAt (fun u : ℝ ↦ -u) (-1 : ℝ) (Set.Icc c b) (-t) :=
          (hasDerivAt_neg (-t)).hasDerivWithinAt
        have hcomp' : HasDerivWithinAt (fun u ↦ f (-u))
            (derivWithin (fun u ↦ f (-u)) (Set.Icc (-b) (-c)) (-(-t)))
            (Set.Icc (-b) (-c)) (-(-t)) := by
          simpa using hcomp.hasDerivWithinAt
        have h2 := hcomp'.comp (-t) hneg (fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        have h2_eq : ((fun u ↦ f (-u)) ∘ fun u : ℝ ↦ -u) = f := by ext u; simp
        rw [h2_eq] at h2
        exact h2.differentiableWithinAt
      rw [derivWithin_zero_of_not_differentiableWithinAt hndiff,
        derivWithin_zero_of_not_differentiableWithinAt hdiff, neg_zero]
  · have hnt_mem : -t ∉ Set.Icc c b := fun h ↦ ht_mem ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [derivWithin_zero_of_notMem_closure (by simpa [closure_Icc] using ht_mem),
      derivWithin_zero_of_notMem_closure (by simpa [closure_Icc] using hnt_mem), neg_zero]

/-- Reflection conjugation for `scalarNewtonIter` under `t ↦ f (-t)`. -/
theorem scalarNewtonIter_comp_neg (f : ℝ → ℝ) {c b : ℝ} (hcb : c < b) (x₀ : ℝ) (n : ℕ) :
    scalarNewtonIter (fun t ↦ f (-t)) (Set.Icc (-b) (-c)) (-x₀) n =
      -scalarNewtonIter f (Set.Icc c b) x₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scalarNewtonIter_succ, ih, derivWithin_comp_neg_Icc f hcb, neg_neg, scalarNewtonIter_succ]
    ring

end IterDefs

/-! ### 2. One-Sided Endpoint Derivative Limits and Continuity on `[a, c]` -/

section EndpointDerivative

private lemma Icc_eventuallyEq_Ici {a c : ℝ} (hac : a < c) :
    Set.Icc a c =ᶠ[𝓝 a] Set.Ici a := by
  filter_upwards [Iic_mem_nhds hac] with x (hx : x ≤ c)
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩

private lemma Icc_eventuallyEq_Iic {a c : ℝ} (hac : a < c) :
    Set.Icc a c =ᶠ[𝓝 c] Set.Iic c := by
  filter_upwards [Ici_mem_nhds hac] with x (hx : a ≤ x)
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

private lemma deriv_neg_fun (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun u ↦ -f u) x = -deriv f x := by
  change deriv (-f) x = -deriv f x
  exact deriv.neg

private lemma derivWithin_neg_fun (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) :
    derivWithin (fun u ↦ -f u) s x = -derivWithin f s x := by
  change derivWithin (-f) s x = -derivWithin f s x
  exact derivWithin.neg

/-- If `a < c`, `f` is right-differentiable at `a`, differentiable on `(a, c)`, and `deriv f` is
monotone non-decreasing on `(a, c)`, then `deriv f` converges to the right derivative
`derivWithin f (Set.Ici a) a` as `x → a⁺`. -/
theorem tendsto_deriv_nhdsWithin_Ioi_of_monotoneOn {f : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (ha : DifferentiableWithinAt ℝ f (Set.Ici a) a)
    (hf : DifferentiableOn ℝ f (Set.Ioo a c))
    (hmono : MonotoneOn (deriv f) (Set.Ioo a c)) :
    Tendsto (deriv f) (𝓝[>] a) (𝓝 (derivWithin f (Set.Ici a) a)) := by
  set d := derivWithin f (Set.Ici a) a
  have hd : HasDerivWithinAt f d (Set.Ici a) a := ha.hasDerivWithinAt
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hdiff_eq : Set.Ici a \ {a} = Set.Ioi a := by
    ext x
    simp [lt_iff_le_and_ne]
  rw [hdiff_eq] at hslope
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hslope_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (ε / 2) (half_pos hε)
  set m := min c (a + δ₁)
  have hm1 : m ≤ c := min_le_left c (a + δ₁)
  have hm2 : m ≤ a + δ₁ := min_le_right c (a + δ₁)
  have ham : a < m := lt_min hac (by linarith)
  set z := (a + m) / 2
  have haz : a < z := by dsimp [z]; linarith
  have hzc : z < c := by dsimp [z]; linarith
  have hzδ₁ : z < a + δ₁ := by dsimp [z]; linarith
  have hz_bound : |(f z - f a) / (z - a) - d| < ε / 2 := by
    have hdist : dist z a < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr haz)]
      linarith
    have hs := hslope_bound haz hdist
    simpa only [slope_def_field, Real.dist_eq] using hs
  have hcont_a : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
    ha.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono a Ioi_subset_Ici_self)
  have hlim_sec : Tendsto (fun x ↦ (f z - f x) / (z - x)) (𝓝[>] a)
      (𝓝 ((f z - f a) / (z - a))) := by
    refine Tendsto.div (tendsto_const_nhds.sub hcont_a)
      (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)) (sub_ne_zero.mpr haz.ne')
  obtain ⟨δ₂, hδ₂, hsec_bound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hlim_sec (ε / 2) (half_pos hε)
  refine ⟨min δ₂ (z - a), lt_min hδ₂ (sub_pos.mpr haz), fun x hx hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx)] at hdist
  have hxz : x < z := lt_of_lt_of_le hdist (min_le_right δ₂ (z - a)) |> fun h ↦ by linarith
  have hxδ₂ : dist x a < δ₂ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx)]
    exact lt_of_lt_of_le hdist (min_le_left δ₂ (z - a))
  have hxc : x < c := lt_trans hxz hzc
  set y := (a + x) / 2
  have hay : a < y := by dsimp [y]; linarith [mem_Ioi.mp hx]
  have hyx : y < x := by dsimp [y]; linarith [mem_Ioi.mp hx]
  have hyc : y < c := lt_trans hyx hxc
  have hyδ₁ : y < a + δ₁ := by linarith
  have hcont_ay : ContinuousOn f (Set.Icc a y) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hau
    · exact ha.continuousWithinAt.mono Icc_subset_Ici_self
    · have hu_diff : DifferentiableAt ℝ f u :=
        (hf u ⟨hau, lt_of_le_of_lt hu.2 hyc⟩).differentiableAt
          (Ioo_mem_nhds hau (lt_of_le_of_lt hu.2 hyc))
      exact hu_diff.continuousAt.continuousWithinAt
  have hdiff_ay : DifferentiableOn ℝ f (Set.Ioo a y) :=
    hf.mono (fun u hu ↦ ⟨hu.1, lt_trans hu.2 hyc⟩)
  obtain ⟨η, hη, hη_eq⟩ := exists_deriv_eq_slope f hay hcont_ay hdiff_ay
  have hη_mem : η ∈ Set.Ioo a c := ⟨hη.1, lt_trans hη.2 hyc⟩
  have hx_mem : x ∈ Set.Ioo a c := ⟨hx, hxc⟩
  have hderiv_lower : d - ε < deriv f x := by
    have hy_dist : dist y a < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hay)]
      linarith
    have hy_slope : |(f y - f a) / (y - a) - d| < ε / 2 := by
      simpa only [slope_def_field, Real.dist_eq] using hslope_bound hay hy_dist
    have h1 : d - ε < (f y - f a) / (y - a) := by
      linarith [(abs_lt.mp hy_slope).1]
    have h2 : deriv f η ≤ deriv f x := hmono hη_mem hx_mem (le_of_lt (lt_trans hη.2 hyx))
    linarith
  have hcont_xz : ContinuousOn f (Set.Icc x z) :=
    hf.continuousOn.mono (fun u hu ↦ ⟨lt_of_lt_of_le hx hu.1, lt_of_le_of_lt hu.2 hzc⟩)
  have hdiff_xz : DifferentiableOn ℝ f (Set.Ioo x z) :=
    hf.mono (fun u hu ↦ ⟨lt_trans hx hu.1, lt_trans hu.2 hzc⟩)
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f hxz hcont_xz hdiff_xz
  have hξ_mem : ξ ∈ Set.Ioo a c := ⟨lt_trans hx hξ.1, lt_trans hξ.2 hzc⟩
  have hderiv_upper : deriv f x < d + ε := by
    have h1 : deriv f x ≤ deriv f ξ := hmono hx_mem hξ_mem (le_of_lt hξ.1)
    have hsec : |(f z - f x) / (z - x) - (f z - f a) / (z - a)| < ε / 2 := by
      simpa only [Real.dist_eq] using hsec_bound hx hxδ₂
    have h2 : (f z - f x) / (z - x) < (f z - f a) / (z - a) + ε / 2 := by
      linarith [(abs_lt.mp hsec).2]
    have h3 : (f z - f a) / (z - a) < d + ε / 2 := by
      linarith [(abs_lt.mp hz_bound).2]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma deriv_neg_comp_neg {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f (-t)) :
    deriv (fun u ↦ -f (-u)) t = deriv f (-t) := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1 : ℝ) t := hasDerivAt_neg t
  have h2 : HasDerivAt (fun u ↦ f (-u)) (deriv f (-t) * (-1)) t := hf.hasDerivAt.comp t h1
  simpa using h2.neg.deriv

private lemma deriv_comp_neg {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f (-t)) :
    deriv (fun u ↦ f (-u)) t = -deriv f (-t) := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1 : ℝ) t := hasDerivAt_neg t
  have h2 : HasDerivAt (fun u ↦ f (-u)) (deriv f (-t) * (-1)) t := hf.hasDerivAt.comp t h1
  simpa using h2.deriv

private lemma derivWithin_comp_neg_Ici {f : ℝ → ℝ} {c : ℝ}
    (hc : DifferentiableWithinAt ℝ f (Set.Iic c) c) :
    derivWithin (fun u ↦ f (-u)) (Set.Ici (-c)) (-c) = -derivWithin f (Set.Iic c) c := by
  have h1 : HasDerivWithinAt (fun u : ℝ ↦ -u) (-1 : ℝ) (Set.Ici (-c)) (-c) :=
    (hasDerivAt_neg (-c)).hasDerivWithinAt
  have hc' : HasDerivWithinAt f (derivWithin f (Set.Iic c) c) (Set.Iic c) (-(-c)) := by
    simpa using hc.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun u ↦ f (-u)) (derivWithin f (Set.Iic c) c * (-1))
      (Set.Ici (-c)) (-c) :=
    hc'.comp (-c) h1 (fun u hu ↦ by simp only [mem_Ici, mem_Iic] at hu ⊢; linarith)
  have h3 := h2.derivWithin (uniqueDiffWithinAt_Ici (-c))
  simpa using h3

/-- If `a < c`, `f` is left-differentiable at `c`, differentiable on `(a, c)`, and `deriv f` is
monotone non-decreasing on `(a, c)`, then `deriv f` converges to the left derivative
`derivWithin f (Set.Iic c) c` as `x → c⁻`. -/
theorem tendsto_deriv_nhdsWithin_Iio_of_monotoneOn {f : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (hc : DifferentiableWithinAt ℝ f (Set.Iic c) c)
    (hf : DifferentiableOn ℝ f (Set.Ioo a c))
    (hmono : MonotoneOn (deriv f) (Set.Ioo a c)) :
    Tendsto (deriv f) (𝓝[<] c) (𝓝 (derivWithin f (Set.Iic c) c)) := by
  let g : ℝ → ℝ := fun u ↦ f (-u)
  have hlt : -c < -a := by linarith
  have hg_a : DifferentiableWithinAt ℝ g (Set.Ici (-c)) (-c) := by
    have h1 : HasDerivWithinAt (fun u : ℝ ↦ -u) (-1 : ℝ) (Set.Ici (-c)) (-c) :=
      (hasDerivAt_neg (-c)).hasDerivWithinAt
    have hc' : HasDerivWithinAt f (derivWithin f (Set.Iic c) c) (Set.Iic c) (-(-c)) := by
      simpa using hc.hasDerivWithinAt
    refine (hc'.comp (-c) h1 ?_).differentiableWithinAt
    intro u hu
    simp only [mem_Ici, mem_Iic] at hu ⊢
    linarith
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo (-c) (-a)) := by
    intro u hu
    have hfu : DifferentiableAt ℝ f (-u) :=
      (hf (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).differentiableAt
        (Ioo_mem_nhds (by linarith [hu.2]) (by linarith [hu.1]))
    exact (hfu.hasDerivAt.comp u (hasDerivAt_neg u)).differentiableAt.differentiableWithinAt
  have hg_mono : MonotoneOn (deriv g) (Set.Ioo (-c) (-a)) := by
    intro u hu v hv huv
    have hu1 : a < -u := by linarith [hu.2]
    have hu2 : -u < c := by linarith [hu.1]
    have hv1 : a < -v := by linarith [hv.2]
    have hv2 : -v < c := by linarith [hv.1]
    have hfu : DifferentiableAt ℝ f (-u) := (hf (-u) ⟨hu1, hu2⟩).differentiableAt
      (Ioo_mem_nhds hu1 hu2)
    have hfv : DifferentiableAt ℝ f (-v) := (hf (-v) ⟨hv1, hv2⟩).differentiableAt
      (Ioo_mem_nhds hv1 hv2)
    rw [deriv_comp_neg hfu, deriv_comp_neg hfv]
    exact neg_le_neg (hmono ⟨hv1, hv2⟩ ⟨hu1, hu2⟩ (by linarith))
  have hlim := tendsto_deriv_nhdsWithin_Ioi_of_monotoneOn hlt hg_a hg_diff hg_mono
  rw [derivWithin_comp_neg_Ici hc] at hlim
  have hlim_neg : Tendsto (fun u ↦ -deriv g u) (𝓝[>] (-c)) (𝓝 (derivWithin f (Set.Iic c) c)) := by
    simpa using hlim.neg
  have hneg_tendsto : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] c) (𝓝[>] (-c)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [mem_Iio, mem_Ioi] at hx ⊢
    linarith
  have hcomp := hlim_neg.comp hneg_tendsto
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hac] with x hx
  have hfx : DifferentiableAt ℝ f x := (hf x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
  have hfx' : DifferentiableAt ℝ f (-(-x)) := by simpa using hfx
  change -deriv g (-x) = deriv f x
  rw [deriv_comp_neg hfx']
  simp

/-- If `a < c`, `f` is right-differentiable at `a`, left-differentiable at `c`, differentiable on
`(a, c)`, and `deriv f` is continuous and monotone non-decreasing on `(a, c)`, then
`derivWithin f (Set.Icc a c)` is continuous on `[a, c]`. -/
theorem continuousOn_derivWithin_Icc_of_monotoneOn {f : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (ha : DifferentiableWithinAt ℝ f (Set.Ici a) a)
    (hc : DifferentiableWithinAt ℝ f (Set.Iic c) c)
    (hf : DifferentiableOn ℝ f (Set.Ioo a c))
    (hderiv_cont : ContinuousOn (deriv f) (Set.Ioo a c))
    (hmono : MonotoneOn (deriv f) (Set.Ioo a c)) :
    ContinuousOn (derivWithin f (Set.Icc a c)) (Set.Icc a c) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hax | hax
  · rw [← hax, ContinuousWithinAt,
      nhdsWithin_eq_iff_eventuallyEqSet.mpr (Icc_eventuallyEq_Ici hac)]
    have hval : derivWithin f (Set.Icc a c) a = derivWithin f (Set.Ici a) a :=
      derivWithin_congr_set (Icc_eventuallyEq_Ici hac)
    have hins : Set.Ici a = insert a (Set.Ioi a) := by
      ext y
      simp [le_iff_eq_or_lt]
    rw [hins, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds _ _, ?_⟩
    rw [hval]
    have hlim := tendsto_deriv_nhdsWithin_Ioi_of_monotoneOn hac ha hf hmono
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hac] with y hy
    exact (derivWithin_of_mem_nhds
      (mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)).symm
  · rcases eq_or_lt_of_le hx.2 with hxc | hxc
    · rw [hxc, ContinuousWithinAt,
        nhdsWithin_eq_iff_eventuallyEqSet.mpr (Icc_eventuallyEq_Iic hac)]
      have hval : derivWithin f (Set.Icc a c) c = derivWithin f (Set.Iic c) c :=
        derivWithin_congr_set (Icc_eventuallyEq_Iic hac)
      have hins : Set.Iic c = insert c (Set.Iio c) := by
        ext y
        simp [le_iff_eq_or_lt]
      rw [hins, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds _ _, ?_⟩
      rw [hval]
      have hlim := tendsto_deriv_nhdsWithin_Iio_of_monotoneOn hac hc hf hmono
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hac] with y hy
      exact (derivWithin_of_mem_nhds
        (mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)).symm
    · have hcat : ContinuousAt (deriv f) x := (hderiv_cont x ⟨hax, hxc⟩).continuousAt
        (Ioo_mem_nhds hax hxc)
      have heq : derivWithin f (Set.Icc a c) =ᶠ[𝓝 x] deriv f := by
        filter_upwards [Ioo_mem_nhds hax hxc] with y hy
        exact derivWithin_of_mem_nhds
          (mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)
      exact (hcat.congr heq.symm).continuousWithinAt

/-- If `a < c`, `f` is right-differentiable at `a`, left-differentiable at `c`, differentiable on
`(a, c)`, and `deriv f` is continuous and antitone on `(a, c)`, then
`derivWithin f (Set.Icc a c)` is continuous on `[a, c]`. -/
theorem continuousOn_derivWithin_Icc_of_antitoneOn {f : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (ha : DifferentiableWithinAt ℝ f (Set.Ici a) a)
    (hc : DifferentiableWithinAt ℝ f (Set.Iic c) c)
    (hf : DifferentiableOn ℝ f (Set.Ioo a c))
    (hderiv_cont : ContinuousOn (deriv f) (Set.Ioo a c))
    (hanti : AntitoneOn (deriv f) (Set.Ioo a c)) :
    ContinuousOn (derivWithin f (Set.Icc a c)) (Set.Icc a c) := by
  have hmono : MonotoneOn (deriv (fun u ↦ -f u)) (Set.Ioo a c) := by
    intro u hu v hv huv
    rw [deriv_neg_fun, deriv_neg_fun]
    exact neg_le_neg (hanti hu hv huv)
  have hcont_neg_deriv : ContinuousOn (deriv (fun u ↦ -f u)) (Set.Ioo a c) := by
    have heq : deriv (fun u ↦ -f u) = fun u ↦ -deriv f u := by ext u; exact deriv_neg_fun f u
    rw [heq]
    exact hderiv_cont.neg
  have hcont_neg : ContinuousOn (derivWithin (fun u ↦ -f u) (Set.Icc a c)) (Set.Icc a c) :=
    continuousOn_derivWithin_Icc_of_monotoneOn hac ha.neg hc.neg hf.neg hcont_neg_deriv hmono
  have heq : derivWithin f (Set.Icc a c) =
      fun u ↦ -derivWithin (fun v ↦ -f v) (Set.Icc a c) u := by
    ext u
    rw [derivWithin_neg_fun, neg_neg]
  rw [heq]
  exact hcont_neg.neg

end EndpointDerivative

/-! ### 3. Monotone Global Convergence of Midpoint-Averaged Iterations -/

section AveragedFixedPoint

/-- If `f` is continuous on `[a, c]`, differentiable on `(a, c)`, and `deriv f x ≥ -1` on `(a, c)`,
then `x ↦ (x + f x) / 2` is monotone non-decreasing on `[a, c]`. -/
theorem monotoneOn_half_id_add_of_deriv_ge_neg_one {f : ℝ → ℝ} (a c : ℝ)
    (hf_cont : ContinuousOn f (Set.Icc a c))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a c))
    (hf_deriv : ∀ x ∈ Set.Ioo a c, -1 ≤ deriv f x) :
    MonotoneOn (fun x ↦ (x + f x) / 2) (Set.Icc a c) := by
  rcases le_total c a with hca | hac
  · intro x hx y hy hxy
    have heq : x = y := le_antisymm hxy (le_trans hy.2 (le_trans hca hx.1))
    subst heq
    exact le_rfl
  · rcases eq_or_lt_of_le hac with rfl | _
    · intro x hx y hy hxy
      have heq : x = y := le_antisymm hxy (le_trans hy.2 hx.1)
      subst heq
      exact le_rfl
    · refine monotoneOn_of_deriv_nonneg (convex_Icc a c) ?_ ?_ ?_
      · exact (continuousOn_id.add hf_cont).div_const 2
      · rw [interior_Icc]
        exact (differentiableOn_id.add hf_diff).div_const 2
      · rw [interior_Icc]
        intro x hx
        have hfx : DifferentiableAt ℝ f x :=
          (hf_diff x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
        have hd : HasDerivAt (fun u ↦ (u + f u) / 2) ((1 + deriv f x) / 2) x :=
          ((hasDerivAt_id x).add hfx.hasDerivAt).div_const 2
        rw [hd.deriv]
        linarith [hf_deriv x hx]

/-- Along the midpoint-averaged iteration `averagedIter f x₀` starting in `[a, c]`, all iterates
remain in `[a, c]`. -/
theorem averagedIter_mem_Icc_left {f : ℝ → ℝ} (a c : ℝ) {x₀ : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a c))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a c))
    (hf_deriv : ∀ x ∈ Set.Ioo a c, -1 ≤ deriv f x)
    (hf_gt : ∀ x ∈ Set.Ico a c, x < f x)
    (hc_fix : f c = c)
    (hx₀ : x₀ ∈ Set.Icc a c) (n : ℕ) :
    averagedIter f x₀ n ∈ Set.Icc a c := by
  have hmono := monotoneOn_half_id_add_of_deriv_ge_neg_one a c hf_cont hf_diff hf_deriv
  have hc_mem : c ∈ Set.Icc a c := right_mem_Icc.mpr (le_trans hx₀.1 hx₀.2)
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
    rw [averagedIter_succ]
    set x := averagedIter f x₀ n
    have hle_c : (x + f x) / 2 ≤ c := by
      have h1 := hmono ih hc_mem ih.2
      have h2 : (c + f c) / 2 = c := by rw [hc_fix]; ring
      linarith
    have hge_a : a ≤ (x + f x) / 2 := by
      rcases eq_or_lt_of_le ih.2 with hxc | hxc
      · rw [hxc, hc_fix]
        linarith [ih.1]
      · have hgt := hf_gt x ⟨ih.1, hxc⟩
        linarith [ih.1]
    exact ⟨hge_a, hle_c⟩

/-- The midpoint-averaged iteration `averagedIter f x₀` is monotone increasing on `[a, c]`. -/
theorem monotone_averagedIter_left {f : ℝ → ℝ} (a c : ℝ) {x₀ : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a c))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a c))
    (hf_deriv : ∀ x ∈ Set.Ioo a c, -1 ≤ deriv f x)
    (hf_gt : ∀ x ∈ Set.Ico a c, x < f x)
    (hc_fix : f c = c)
    (hx₀ : x₀ ∈ Set.Icc a c) :
    Monotone (averagedIter f x₀) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hn := averagedIter_mem_Icc_left a c hf_cont hf_diff hf_deriv hf_gt hc_fix hx₀ n
  rw [averagedIter_succ]
  rcases eq_or_lt_of_le hn.2 with hxc | hxc
  · rw [hxc, hc_fix]
    linarith
  · linarith [hf_gt (averagedIter f x₀ n) ⟨hn.1, hxc⟩]

/-- Global convergence of midpoint-averaged fixed-point iteration `x_{n+1} = (x_n + f(x_n)) / 2`
to the unique fixed point `c` on `[a, c]`. -/
theorem tendsto_averagedIter_of_deriv_ge_neg_one_left {f : ℝ → ℝ} (a c : ℝ) {x₀ : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a c))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a c))
    (hf_deriv : ∀ x ∈ Set.Ioo a c, -1 ≤ deriv f x)
    (hf_gt : ∀ x ∈ Set.Ico a c, x < f x)
    (hc_fix : f c = c)
    (hx₀ : x₀ ∈ Set.Icc a c) :
    Tendsto (averagedIter f x₀) atTop (𝓝 c) := by
  have hmem := averagedIter_mem_Icc_left a c hf_cont hf_diff hf_deriv hf_gt hc_fix hx₀
  have hmono := monotone_averagedIter_left a c hf_cont hf_diff hf_deriv hf_gt hc_fix hx₀
  have hbdd : BddAbove (Set.range (averagedIter f x₀)) :=
    ⟨c, by rintro _ ⟨n, rfl⟩; exact (hmem n).2⟩
  set L := ⨆ n, averagedIter f x₀ n
  have hlim : Tendsto (averagedIter f x₀) atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hL_ge : a ≤ L := le_trans hx₀.1 (le_ciSup hbdd 0)
  have hL_le : L ≤ c := ciSup_le fun n ↦ (hmem n).2
  have hL_mem : L ∈ Set.Icc a c := ⟨hL_ge, hL_le⟩
  let g : ℝ → ℝ := fun x ↦ (x + f x) / 2
  have hg_cont : ContinuousWithinAt g (Set.Icc a c) L :=
    ((continuousOn_id.add hf_cont).div_const 2) L hL_mem
  have hg_lim : Tendsto (fun n ↦ g (averagedIter f x₀ n)) atTop (𝓝 (g L)) :=
    hg_cont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall hmem))
  have hshift : Tendsto (fun n ↦ g (averagedIter f x₀ n)) atTop (𝓝 L) := by
    simpa only [g, Function.comp_def, averagedIter_succ] using
      hlim.comp (tendsto_add_atTop_nat 1)
  have hgL : g L = L := tendsto_nhds_unique hg_lim hshift
  have hfL : f L = L := by
    change (L + f L) / 2 = L at hgL
    linarith
  have hLc : L = c := by
    by_contra hne
    have hlt : L < c := lt_of_le_of_ne hL_le hne
    have hgt := hf_gt L ⟨hL_ge, hlt⟩
    linarith
  rwa [hLc] at hlim

/-- Along the midpoint-averaged iteration `averagedIter f x₀` starting in `[c, b]`, all iterates
remain in `[c, b]`. -/
theorem averagedIter_mem_Icc_right {f : ℝ → ℝ} (c b : ℝ) {x₀ : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc c b))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo c b))
    (hf_deriv : ∀ x ∈ Set.Ioo c b, -1 ≤ deriv f x)
    (hf_lt : ∀ x ∈ Set.Ioc c b, f x < x)
    (hc_fix : f c = c)
    (hx₀ : x₀ ∈ Set.Icc c b) (n : ℕ) :
    averagedIter f x₀ n ∈ Set.Icc c b := by
  let g : ℝ → ℝ := fun t ↦ -f (-t)
  have hg_cont : ContinuousOn g (Set.Icc (-b) (-c)) := by
    refine ContinuousOn.neg (hf_cont.comp continuous_neg.continuousOn ?_)
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo (-b) (-c)) := by
    intro t ht
    have hft : DifferentiableAt ℝ f (-t) :=
      (hf_diff (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).differentiableAt
        (Ioo_mem_nhds (by linarith [ht.2]) (by linarith [ht.1]))
    exact (hft.hasDerivAt.comp t (hasDerivAt_neg t)).neg.differentiableAt.differentiableWithinAt
  have hg_deriv : ∀ t ∈ Set.Ioo (-b) (-c), -1 ≤ deriv g t := by
    intro t ht
    have hft : DifferentiableAt ℝ f (-t) :=
      (hf_diff (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).differentiableAt
        (Ioo_mem_nhds (by linarith [ht.2]) (by linarith [ht.1]))
    rw [deriv_neg_comp_neg hft]
    exact hf_deriv (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg_gt : ∀ t ∈ Set.Ico (-b) (-c), t < g t := by
    intro t ht
    have hlt := hf_lt (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    change t < -f (-t)
    linarith
  have hgc : g (-c) = -c := by simp [g, hc_fix]
  have hnx₀ : -x₀ ∈ Set.Icc (-b) (-c) := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  have hmem := averagedIter_mem_Icc_left (-b) (-c) hg_cont hg_diff hg_deriv hg_gt hgc hnx₀ n
  rw [averagedIter_neg_conj] at hmem
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- The midpoint-averaged iteration `averagedIter f x₀` is antitone (monotone decreasing) on
`[c, b]`. -/
theorem antitone_averagedIter_right {f : ℝ → ℝ} (c b : ℝ) {x₀ : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc c b))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo c b))
    (hf_deriv : ∀ x ∈ Set.Ioo c b, -1 ≤ deriv f x)
    (hf_lt : ∀ x ∈ Set.Ioc c b, f x < x)
    (hc_fix : f c = c)
    (hx₀ : x₀ ∈ Set.Icc c b) :
    Antitone (averagedIter f x₀) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hn := averagedIter_mem_Icc_right c b hf_cont hf_diff hf_deriv hf_lt hc_fix hx₀ n
  rw [averagedIter_succ]
  rcases eq_or_lt_of_le hn.1 with hcx | hcx
  · rw [← hcx, hc_fix]
    linarith
  · linarith [hf_lt (averagedIter f x₀ n) ⟨hcx, hn.2⟩]

/-- Global convergence of midpoint-averaged fixed-point iteration `x_{n+1} = (x_n + f(x_n)) / 2`
to the unique fixed point `c` on `[c, b]`. -/
theorem tendsto_averagedIter_of_deriv_ge_neg_one_right {f : ℝ → ℝ} (c b : ℝ) {x₀ : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc c b))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo c b))
    (hf_deriv : ∀ x ∈ Set.Ioo c b, -1 ≤ deriv f x)
    (hf_lt : ∀ x ∈ Set.Ioc c b, f x < x)
    (hc_fix : f c = c)
    (hx₀ : x₀ ∈ Set.Icc c b) :
    Tendsto (averagedIter f x₀) atTop (𝓝 c) := by
  let g : ℝ → ℝ := fun t ↦ -f (-t)
  have hg_cont : ContinuousOn g (Set.Icc (-b) (-c)) := by
    refine ContinuousOn.neg (hf_cont.comp continuous_neg.continuousOn ?_)
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo (-b) (-c)) := by
    intro t ht
    have hft : DifferentiableAt ℝ f (-t) :=
      (hf_diff (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).differentiableAt
        (Ioo_mem_nhds (by linarith [ht.2]) (by linarith [ht.1]))
    exact (hft.hasDerivAt.comp t (hasDerivAt_neg t)).neg.differentiableAt.differentiableWithinAt
  have hg_deriv : ∀ t ∈ Set.Ioo (-b) (-c), -1 ≤ deriv g t := by
    intro t ht
    have hft : DifferentiableAt ℝ f (-t) :=
      (hf_diff (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).differentiableAt
        (Ioo_mem_nhds (by linarith [ht.2]) (by linarith [ht.1]))
    rw [deriv_neg_comp_neg hft]
    exact hf_deriv (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg_gt : ∀ t ∈ Set.Ico (-b) (-c), t < g t := by
    intro t ht
    have hlt := hf_lt (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    change t < -f (-t)
    linarith
  have hgc : g (-c) = -c := by simp [g, hc_fix]
  have hnx₀ : -x₀ ∈ Set.Icc (-b) (-c) := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  have hlim := tendsto_averagedIter_of_deriv_ge_neg_one_left (-b) (-c) hg_cont hg_diff hg_deriv
    hg_gt hgc hnx₀
  have hlim_neg : Tendsto (fun n ↦ -averagedIter g (-x₀) n) atTop (𝓝 c) := by
    simpa using hlim.neg
  simpa [g, averagedIter_neg_conj] using hlim_neg

end AveragedFixedPoint

/-! ### 4. Global Scalar Newton–Raphson Convergence and Monotonicity -/

section GlobalNewton

private lemma continuousOn_Icc_of_endpoint_deriv {f : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (ha : DifferentiableWithinAt ℝ f (Set.Ici a) a)
    (hc : DifferentiableWithinAt ℝ f (Set.Iic c) c)
    (hf : DifferentiableOn ℝ f (Set.Ioo a c)) :
    ContinuousOn f (Set.Icc a c) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hax | hax
  · rw [← hax, ContinuousWithinAt,
      nhdsWithin_eq_iff_eventuallyEqSet.mpr (Icc_eventuallyEq_Ici hac)]
    exact ha.continuousWithinAt
  · rcases eq_or_lt_of_le hx.2 with hxc | hxc
    · rw [hxc, ContinuousWithinAt,
        nhdsWithin_eq_iff_eventuallyEqSet.mpr (Icc_eventuallyEq_Iic hac)]
      exact hc.continuousWithinAt
    · have hfx : DifferentiableAt ℝ f x := (hf x ⟨hax, hxc⟩).differentiableAt (Ioo_mem_nhds hax hxc)
      exact hfx.continuousAt.continuousWithinAt

private lemma sign_const_on_Ico {f : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (hf_cont : ContinuousOn f (Set.Icc a c))
    (hf_ne : ∀ x ∈ Set.Ico a c, f x ≠ 0) :
    (∀ x ∈ Set.Ico a c, 0 < f x) ∨ (∀ x ∈ Set.Ico a c, f x < 0) := by
  have hcont_ico : ContinuousOn f (Set.Ico a c) := hf_cont.mono Ico_subset_Icc_self
  rcases lt_or_gt_of_ne (hf_ne a (left_mem_Ico.mpr hac)) with ha_neg | ha_pos
  · right
    intro x hx
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with hzero | hx_pos
    · exact hf_ne x hx hzero.symm
    · have hmem : (0 : ℝ) ∈ Set.Ioo (f a) (f x) := ⟨ha_neg, hx_pos⟩
      obtain ⟨y, hy, hy0⟩ := isPreconnected_Ico.intermediate_value (left_mem_Ico.mpr hac) hx
        hcont_ico (Ioo_subset_Icc_self hmem)
      exact hf_ne y hy hy0
  · left
    intro x hx
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with hzero | hx_neg
    · exact hf_ne x hx hzero
    · have hmem : (0 : ℝ) ∈ Set.Ioo (f x) (f a) := ⟨hx_neg, ha_pos⟩
      obtain ⟨y, hy, hy0⟩ := isPreconnected_Ico.intermediate_value hx (left_mem_Ico.mpr hac)
        hcont_ico (Ioo_subset_Icc_self hmem)
      exact hf_ne y hy hy0

private lemma derivWithin_Icc_ne_zero_and_continuousOn_left_pos {f : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (hf_cont : ContinuousOn f (Set.Icc a c))
    (ha : DifferentiableWithinAt ℝ f (Set.Ici a) a)
    (hc : DifferentiableWithinAt ℝ f (Set.Iic c) c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a c))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a c))
    (hf_pos : ∀ x ∈ Set.Ico a c, 0 < f x)
    (h_prod2 : ∀ x ∈ Set.Ioo a c, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ico a c, f x * derivWithin f (Set.Icc a c) x < 0)
    (h_deriv_left : derivWithin f (Set.Iic c) c ≠ 0) :
    ContinuousOn (derivWithin f (Set.Icc a c)) (Set.Icc a c) ∧
      ∀ x ∈ Set.Icc a c, derivWithin f (Set.Icc a c) x ≠ 0 := by
  have hmono : MonotoneOn (deriv f) (Set.Ioo a c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo a c) hf_diff2.continuousOn
      (by rw [interior_Ioo]; exact hf_diff2) ?_
    rw [interior_Ioo]
    intro x hx
    have hfx : 0 < f x := hf_pos x (Ioo_subset_Ico_self hx)
    have hp : 0 ≤ f x * deriv (deriv f) x := h_prod2 x hx
    exact nonneg_of_mul_nonneg_right hp hfx
  have hcont_deriv : ContinuousOn (derivWithin f (Set.Icc a c)) (Set.Icc a c) :=
    continuousOn_derivWithin_Icc_of_monotoneOn hac ha hc hf_diff hf_diff2.continuousOn hmono
  refine ⟨hcont_deriv, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hxc
  · have hval : derivWithin f (Set.Icc a x) x = derivWithin f (Set.Iic x) x :=
      derivWithin_congr_set (Icc_eventuallyEq_Iic hac)
    rw [hval]
    exact h_deriv_left
  · have hfx : 0 < f x := hf_pos x ⟨hx.1, hxc⟩
    have hp : f x * derivWithin f (Set.Icc a c) x < 0 := h_prod1 x ⟨hx.1, hxc⟩
    intro hzero
    rw [hzero, mul_zero] at hp
    exact lt_irrefl 0 hp

/-- Under the left-interval Newton–Raphson hypotheses on `[a, c]`, the interval derivative
`derivWithin f (Set.Icc a c)` is continuous and nonvanishing on all of `[a, c]`. -/
theorem continuousOn_derivWithin_Icc_and_ne_zero_left {f : ℝ → ℝ} (a c : ℝ) (hac : a < c)
    (hc_unique : ∀ x ∈ Set.Icc a c, f x = 0 → x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a c))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a c))
    (h_prod2 : ∀ x ∈ Set.Ioo a c, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ico a c, f x * derivWithin f (Set.Icc a c) x < 0)
    (h_deriv_left : derivWithin f (Set.Iic c) c ≠ 0) :
    ContinuousOn (derivWithin f (Set.Icc a c)) (Set.Icc a c) ∧
      ∀ x ∈ Set.Icc a c, derivWithin f (Set.Icc a c) x ≠ 0 := by
  have ha_ne : derivWithin f (Set.Ici a) a ≠ 0 := by
    have hval : derivWithin f (Set.Icc a c) a = derivWithin f (Set.Ici a) a :=
      derivWithin_congr_set (Icc_eventuallyEq_Ici hac)
    have hp := h_prod1 a (left_mem_Ico.mpr hac)
    rw [hval] at hp
    intro hzero
    rw [hzero, mul_zero] at hp
    exact lt_irrefl 0 hp
  have ha_diff : DifferentiableWithinAt ℝ f (Set.Ici a) a := by
    by_contra h
    exact ha_ne (derivWithin_zero_of_not_differentiableWithinAt h)
  have hc_diff : DifferentiableWithinAt ℝ f (Set.Iic c) c := by
    by_contra h
    exact h_deriv_left (derivWithin_zero_of_not_differentiableWithinAt h)
  have hf_cont : ContinuousOn f (Set.Icc a c) :=
    continuousOn_Icc_of_endpoint_deriv hac ha_diff hc_diff hf_diff
  have hf_ne : ∀ x ∈ Set.Ico a c, f x ≠ 0 := fun x hx hzero ↦
    hx.2.ne (hc_unique x (Ico_subset_Icc_self hx) hzero)
  rcases sign_const_on_Ico hac hf_cont hf_ne with hf_pos | hf_neg
  · exact derivWithin_Icc_ne_zero_and_continuousOn_left_pos hac hf_cont ha_diff hc_diff hf_diff
      hf_diff2 hf_pos h_prod2 h_prod1 h_deriv_left
  · have h_neg_diff : DifferentiableOn ℝ (fun u ↦ -f u) (Set.Ioo a c) := hf_diff.neg
    have h_neg_diff2 : DifferentiableOn ℝ (deriv (fun u ↦ -f u)) (Set.Ioo a c) := by
      have heq : deriv (fun u ↦ -f u) = fun u ↦ -deriv f u := by ext u; exact deriv_neg_fun f u
      rw [heq]
      exact hf_diff2.neg
    have h_neg_prod2 : ∀ x ∈ Set.Ioo a c, 0 ≤ (-f x) * deriv (deriv (fun u ↦ -f u)) x := by
      intro x hx
      have heq : deriv (fun u ↦ -f u) = fun u ↦ -deriv f u := by ext u; exact deriv_neg_fun f u
      rw [heq, deriv_neg_fun]
      simpa using h_prod2 x hx
    have h_neg_prod1 :
        ∀ x ∈ Set.Ico a c, (-f x) * derivWithin (fun u ↦ -f u) (Set.Icc a c) x < 0 := by
      intro x hx
      rw [derivWithin_neg_fun]
      simpa using h_prod1 x hx
    have h_neg_left : derivWithin (fun u ↦ -f u) (Set.Iic c) c ≠ 0 := by
      rw [derivWithin_neg_fun]
      exact neg_ne_zero.mpr h_deriv_left
    obtain ⟨hcont_neg, hne_neg⟩ := derivWithin_Icc_ne_zero_and_continuousOn_left_pos hac
      hf_cont.neg ha_diff.neg hc_diff.neg h_neg_diff h_neg_diff2
      (fun x hx ↦ neg_pos.mpr (hf_neg x hx)) h_neg_prod2 h_neg_prod1 h_neg_left
    have heq : derivWithin f (Set.Icc a c) =
        fun u ↦ -derivWithin (fun v ↦ -f v) (Set.Icc a c) u := by
      ext u
      rw [derivWithin_neg_fun, neg_neg]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [heq]
      exact hcont_neg.neg
    · rw [heq]
      exact neg_ne_zero.mpr (hne_neg x hx)

private lemma scalarNewtonIter_eq_averagedIter_left {f : ℝ → ℝ} {a c x₀ : ℝ} (n : ℕ) :
    scalarNewtonIter f (Set.Icc a c) x₀ n =
      averagedIter (fun x ↦ x - 2 * f x / derivWithin f (Set.Icc a c) x) x₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [scalarNewtonIter_succ, ih, averagedIter_succ]
    ring

private lemma aux_averaged_hypotheses_left {f : ℝ → ℝ} {a c : ℝ} (hac : a < c)
    (hc_root : f c = 0)
    (hc_unique : ∀ x ∈ Set.Icc a c, f x = 0 → x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a c))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a c))
    (h_prod2 : ∀ x ∈ Set.Ioo a c, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ico a c, f x * derivWithin f (Set.Icc a c) x < 0)
    (h_deriv_left : derivWithin f (Set.Iic c) c ≠ 0) :
    let F : ℝ → ℝ := fun x ↦ x - 2 * f x / derivWithin f (Set.Icc a c) x;
    ContinuousOn F (Set.Icc a c) ∧
      DifferentiableOn ℝ F (Set.Ioo a c) ∧
      (∀ x ∈ Set.Ioo a c, -1 ≤ deriv F x) ∧
      (∀ x ∈ Set.Ico a c, x < F x) ∧
      F c = c := by
  intro F
  obtain ⟨hderiv_cont, hderiv_ne⟩ := continuousOn_derivWithin_Icc_and_ne_zero_left a c hac hc_unique
    hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_left
  have ha_ne : derivWithin f (Set.Ici a) a ≠ 0 := by
    have hval : derivWithin f (Set.Icc a c) a = derivWithin f (Set.Ici a) a :=
      derivWithin_congr_set (Icc_eventuallyEq_Ici hac)
    have hp := h_prod1 a (left_mem_Ico.mpr hac)
    rw [hval] at hp
    intro hzero
    rw [hzero, mul_zero] at hp
    exact lt_irrefl 0 hp
  have ha_diff : DifferentiableWithinAt ℝ f (Set.Ici a) a := by
    by_contra h
    exact ha_ne (derivWithin_zero_of_not_differentiableWithinAt h)
  have hc_diff : DifferentiableWithinAt ℝ f (Set.Iic c) c := by
    by_contra h
    exact h_deriv_left (derivWithin_zero_of_not_differentiableWithinAt h)
  have hf_cont : ContinuousOn f (Set.Icc a c) :=
    continuousOn_Icc_of_endpoint_deriv hac ha_diff hc_diff hf_diff
  have hF_cont : ContinuousOn F (Set.Icc a c) :=
    continuousOn_id.sub ((continuousOn_const.mul hf_cont).div hderiv_cont hderiv_ne)
  have hF_hasDeriv : ∀ x ∈ Set.Ioo a c,
      HasDerivAt F (-1 + 2 * (f x * deriv (deriv f) x) / (deriv f x) ^ 2) x := by
    intro x hx
    have hfx : HasDerivAt f (deriv f x) x :=
      ((hf_diff x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
    have hdfx : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
      ((hf_diff2 x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
    have hne : deriv f x ≠ 0 := by
      have h1 := hderiv_ne x (Ioo_subset_Icc_self hx)
      rwa [derivWithin_of_mem_nhds
        (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)] at h1
    have hdiv : HasDerivAt (fun y ↦ 2 * f y / deriv f y)
        ((2 * deriv f x * deriv f x - 2 * f x * deriv (deriv f) x) / (deriv f x) ^ 2) x :=
      (hfx.const_mul 2).div hdfx hne
    have hsub : HasDerivAt (fun y ↦ y - 2 * f y / deriv f y)
        (1 - (2 * deriv f x * deriv f x - 2 * f x * deriv (deriv f) x) / (deriv f x) ^ 2) x :=
      (hasDerivAt_id x).fun_sub hdiv
    have hval : (1 : ℝ) - (2 * deriv f x * deriv f x - 2 * f x * deriv (deriv f) x) /
        (deriv f x) ^ 2 = -1 + 2 * (f x * deriv (deriv f) x) / (deriv f x) ^ 2 := by
      field_simp [hne]
      ring
    rw [hval] at hsub
    refine hsub.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    simp only [F]
    rw [derivWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)]
  refine ⟨hF_cont, fun x hx ↦ (hF_hasDeriv x hx).differentiableAt.differentiableWithinAt,
    fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · rw [(hF_hasDeriv x hx).deriv]
    have hnonneg : 0 ≤ 2 * (f x * deriv (deriv f) x) / (deriv f x) ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (h_prod2 x hx)) (sq_nonneg _)
    linarith
  · have hp : f x * derivWithin f (Set.Icc a c) x < 0 := h_prod1 x hx
    have hne : derivWithin f (Set.Icc a c) x ≠ 0 := hderiv_ne x (Ico_subset_Icc_self hx)
    have hdiv_neg : f x / derivWithin f (Set.Icc a c) x < 0 := by
      have hsq : 0 < (derivWithin f (Set.Icc a c) x) ^ 2 := sq_pos_of_ne_zero hne
      have heq : f x / derivWithin f (Set.Icc a c) x =
          (f x * derivWithin f (Set.Icc a c) x) / (derivWithin f (Set.Icc a c) x) ^ 2 := by
        field_simp [hne]
      rw [heq]
      exact div_neg_of_neg_of_pos hp hsq
    change x < x - 2 * f x / derivWithin f (Set.Icc a c) x
    rw [mul_div_assoc]
    linarith
  · simp [F, hc_root]

/-- Along the scalar Newton–Raphson iteration on `[a, c]`, every iterate stays in `[a, c]`. -/
theorem scalarNewtonIter_mem_Icc_left {f : ℝ → ℝ} (a c : ℝ) {x₀ : ℝ} (hac : a < c)
    (hc_root : f c = 0)
    (hc_unique : ∀ x ∈ Set.Icc a c, f x = 0 → x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a c))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a c))
    (h_prod2 : ∀ x ∈ Set.Ioo a c, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ico a c, f x * derivWithin f (Set.Icc a c) x < 0)
    (h_deriv_left : derivWithin f (Set.Iic c) c ≠ 0)
    (hx₀ : x₀ ∈ Set.Icc a c) (n : ℕ) :
    scalarNewtonIter f (Set.Icc a c) x₀ n ∈ Set.Icc a c := by
  obtain ⟨hF_cont, hF_diff, hF_deriv, hF_gt, hFc⟩ := aux_averaged_hypotheses_left hac hc_root
    hc_unique hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_left
  rw [scalarNewtonIter_eq_averagedIter_left]
  exact averagedIter_mem_Icc_left a c hF_cont hF_diff hF_deriv hF_gt hFc hx₀ n

/-- Along the scalar Newton–Raphson iteration on `[a, c]`, the iterate sequence is monotone
increasing. -/
theorem monotone_scalarNewtonIter_left {f : ℝ → ℝ} (a c : ℝ) {x₀ : ℝ} (hac : a < c)
    (hc_root : f c = 0)
    (hc_unique : ∀ x ∈ Set.Icc a c, f x = 0 → x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a c))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a c))
    (h_prod2 : ∀ x ∈ Set.Ioo a c, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ico a c, f x * derivWithin f (Set.Icc a c) x < 0)
    (h_deriv_left : derivWithin f (Set.Iic c) c ≠ 0)
    (hx₀ : x₀ ∈ Set.Icc a c) :
    Monotone (scalarNewtonIter f (Set.Icc a c) x₀) := by
  obtain ⟨hF_cont, hF_diff, hF_deriv, hF_gt, hFc⟩ := aux_averaged_hypotheses_left hac hc_root
    hc_unique hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_left
  have heq : scalarNewtonIter f (Set.Icc a c) x₀ =
      averagedIter (fun x ↦ x - 2 * f x / derivWithin f (Set.Icc a c) x) x₀ := by
    ext n
    exact scalarNewtonIter_eq_averagedIter_left n
  rw [heq]
  exact monotone_averagedIter_left a c hF_cont hF_diff hF_deriv hF_gt hFc hx₀

/-- Global convergence of the scalar Newton–Raphson sequence to the unique root `c` on `[a, c]`
for every starting point `x₀ ∈ [a, c]`. -/
theorem tendsto_scalarNewtonIter_of_second_deriv_mul_nonneg_left {f : ℝ → ℝ} (a c : ℝ) {x₀ : ℝ}
    (hac : a < c)
    (hc_root : f c = 0)
    (hc_unique : ∀ x ∈ Set.Icc a c, f x = 0 → x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a c))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a c))
    (h_prod2 : ∀ x ∈ Set.Ioo a c, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ico a c, f x * derivWithin f (Set.Icc a c) x < 0)
    (h_deriv_left : derivWithin f (Set.Iic c) c ≠ 0)
    (hx₀ : x₀ ∈ Set.Icc a c) :
    Tendsto (scalarNewtonIter f (Set.Icc a c) x₀) atTop (𝓝 c) := by
  obtain ⟨hF_cont, hF_diff, hF_deriv, hF_gt, hFc⟩ := aux_averaged_hypotheses_left hac hc_root
    hc_unique hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_left
  have heq : scalarNewtonIter f (Set.Icc a c) x₀ =
      averagedIter (fun x ↦ x - 2 * f x / derivWithin f (Set.Icc a c) x) x₀ := by
    ext n
    exact scalarNewtonIter_eq_averagedIter_left n
  rw [heq]
  exact tendsto_averagedIter_of_deriv_ge_neg_one_left a c hF_cont hF_diff hF_deriv hF_gt hFc hx₀

private lemma derivWithin_comp_neg_Iic {f : ℝ → ℝ} {c : ℝ}
    (hc : DifferentiableWithinAt ℝ f (Set.Ici c) c) :
    derivWithin (fun u ↦ f (-u)) (Set.Iic (-c)) (-c) = -derivWithin f (Set.Ici c) c := by
  have h1 : HasDerivWithinAt (fun u : ℝ ↦ -u) (-1 : ℝ) (Set.Iic (-c)) (-c) :=
    (hasDerivAt_neg (-c)).hasDerivWithinAt
  have hc' : HasDerivWithinAt f (derivWithin f (Set.Ici c) c) (Set.Ici c) (-(-c)) := by
    simpa using hc.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun u ↦ f (-u)) (derivWithin f (Set.Ici c) c * (-1))
      (Set.Iic (-c)) (-c) :=
    hc'.comp (-c) h1 (fun u hu ↦ by simp only [mem_Iic, mem_Ici] at hu ⊢; linarith)
  have h3 := h2.derivWithin (uniqueDiffWithinAt_Iic (-c))
  simpa using h3

private lemma reflected_newton_hypotheses {f : ℝ → ℝ} {c b : ℝ} (hcb : c < b)
    (hc_unique : ∀ x ∈ Set.Icc c b, f x = 0 → x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo c b))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo c b))
    (h_prod2 : ∀ x ∈ Set.Ioo c b, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ioc c b, 0 < f x * derivWithin f (Set.Icc c b) x)
    (h_deriv_right : derivWithin f (Set.Ici c) c ≠ 0) :
    let g : ℝ → ℝ := fun t ↦ f (-t);
    -b < -c ∧
      (∀ t ∈ Set.Icc (-b) (-c), g t = 0 → t = -c) ∧
      DifferentiableOn ℝ g (Set.Ioo (-b) (-c)) ∧
      DifferentiableOn ℝ (deriv g) (Set.Ioo (-b) (-c)) ∧
      (∀ t ∈ Set.Ioo (-b) (-c), 0 ≤ g t * deriv (deriv g) t) ∧
      (∀ t ∈ Set.Ico (-b) (-c), g t * derivWithin g (Set.Icc (-b) (-c)) t < 0) ∧
      derivWithin g (Set.Iic (-c)) (-c) ≠ 0 := by
  intro g
  have hlt : -b < -c := by linarith
  have hg_unique : ∀ t ∈ Set.Icc (-b) (-c), g t = 0 → t = -c := by
    intro t ht hgt
    have h1 := hc_unique (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hgt
    linarith
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo (-b) (-c)) := by
    intro t ht
    have hft : DifferentiableAt ℝ f (-t) :=
      (hf_diff (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).differentiableAt
        (Ioo_mem_nhds (by linarith [ht.2]) (by linarith [ht.1]))
    exact (hft.hasDerivAt.comp t (hasDerivAt_neg t)).differentiableAt.differentiableWithinAt
  have hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Ioo (-b) (-c)) := by
    intro t ht
    have hmem : Set.Ioo (-b) (-c) ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hd2 : DifferentiableAt ℝ (deriv f) (-t) :=
      (hf_diff2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).differentiableAt
        (Ioo_mem_nhds (by linarith [ht.2]) (by linarith [ht.1]))
    have hhas : HasDerivAt (fun u ↦ -deriv f (-u)) (-(deriv (deriv f) (-t) * (-1))) t :=
      (hd2.hasDerivAt.comp t (hasDerivAt_neg t)).neg
    have heq : deriv g =ᶠ[𝓝 t] fun u ↦ -deriv f (-u) := by
      filter_upwards [hmem] with u hu
      have hfu : DifferentiableAt ℝ f (-u) :=
        (hf_diff (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).differentiableAt
          (Ioo_mem_nhds (by linarith [hu.2]) (by linarith [hu.1]))
      exact deriv_comp_neg hfu
    exact (hhas.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  have hg_prod2 : ∀ t ∈ Set.Ioo (-b) (-c), 0 ≤ g t * deriv (deriv g) t := by
    intro t ht
    have hmem : Set.Ioo (-b) (-c) ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hd2 : DifferentiableAt ℝ (deriv f) (-t) :=
      (hf_diff2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).differentiableAt
        (Ioo_mem_nhds (by linarith [ht.2]) (by linarith [ht.1]))
    have hhas : HasDerivAt (fun u ↦ -deriv f (-u)) (-(deriv (deriv f) (-t) * (-1))) t :=
      (hd2.hasDerivAt.comp t (hasDerivAt_neg t)).neg
    have heq : deriv g =ᶠ[𝓝 t] fun u ↦ -deriv f (-u) := by
      filter_upwards [hmem] with u hu
      have hfu : DifferentiableAt ℝ f (-u) :=
        (hf_diff (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).differentiableAt
          (Ioo_mem_nhds (by linarith [hu.2]) (by linarith [hu.1]))
      exact deriv_comp_neg hfu
    have hd2g : deriv (deriv g) t = deriv (deriv f) (-t) := by
      rw [(hhas.congr_of_eventuallyEq heq).deriv]
      ring
    change 0 ≤ f (-t) * deriv (deriv g) t
    rw [hd2g]
    exact h_prod2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg_prod1 : ∀ t ∈ Set.Ico (-b) (-c), g t * derivWithin g (Set.Icc (-b) (-c)) t < 0 := by
    intro t ht
    change f (-t) * derivWithin (fun u ↦ f (-u)) (Set.Icc (-b) (-c)) t < 0
    rw [derivWithin_comp_neg_Icc f hcb]
    have hp := h_prod1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    linarith
  have hc_diff : DifferentiableWithinAt ℝ f (Set.Ici c) c := by
    by_contra h
    exact h_deriv_right (derivWithin_zero_of_not_differentiableWithinAt h)
  have hg_left : derivWithin g (Set.Iic (-c)) (-c) ≠ 0 := by
    change derivWithin (fun u ↦ f (-u)) (Set.Iic (-c)) (-c) ≠ 0
    rw [derivWithin_comp_neg_Iic hc_diff]
    exact neg_ne_zero.mpr h_deriv_right
  exact ⟨hlt, hg_unique, hg_diff, hg_diff2, hg_prod2, hg_prod1, hg_left⟩

/-- Under the right-interval Newton–Raphson hypotheses on `[c, b]`, the interval derivative
`derivWithin f (Set.Icc c b)` is continuous and nonvanishing on all of `[c, b]`. -/
theorem continuousOn_derivWithin_Icc_and_ne_zero_right {f : ℝ → ℝ} (c b : ℝ) (hcb : c < b)
    (hc_unique : ∀ x ∈ Set.Icc c b, f x = 0 → x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo c b))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo c b))
    (h_prod2 : ∀ x ∈ Set.Ioo c b, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ioc c b, 0 < f x * derivWithin f (Set.Icc c b) x)
    (h_deriv_right : derivWithin f (Set.Ici c) c ≠ 0) :
    ContinuousOn (derivWithin f (Set.Icc c b)) (Set.Icc c b) ∧
      ∀ x ∈ Set.Icc c b, derivWithin f (Set.Icc c b) x ≠ 0 := by
  obtain ⟨hlt, hg_unique, hg_diff, hg_diff2, hg_prod2, hg_prod1, hg_left⟩ :=
    reflected_newton_hypotheses hcb hc_unique hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_right
  obtain ⟨hcont_g, hne_g⟩ := continuousOn_derivWithin_Icc_and_ne_zero_left (-b) (-c) hlt hg_unique
    hg_diff hg_diff2 hg_prod2 hg_prod1 hg_left
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have heq : derivWithin f (Set.Icc c b) =
        fun x ↦ -derivWithin (fun t ↦ f (-t)) (Set.Icc (-b) (-c)) (-x) := by
      ext x
      have h1 := derivWithin_comp_neg_Icc f hcb (-x)
      simp only [neg_neg] at h1
      linarith
    rw [heq]
    refine ContinuousOn.neg (hcont_g.comp continuous_neg.continuousOn ?_)
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · have h1 := hne_g (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h2 : derivWithin (fun u ↦ f (-u)) (Set.Icc (-b) (-c)) (-x) =
        -derivWithin f (Set.Icc c b) x := by
      simpa using derivWithin_comp_neg_Icc f hcb (-x)
    change derivWithin (fun u ↦ f (-u)) (Set.Icc (-b) (-c)) (-x) ≠ 0 at h1
    rw [h2] at h1
    exact neg_ne_zero.mp h1

/-- Along the scalar Newton–Raphson iteration on `[c, b]`, every iterate stays in `[c, b]`. -/
theorem scalarNewtonIter_mem_Icc_right {f : ℝ → ℝ} (c b : ℝ) {x₀ : ℝ} (hcb : c < b)
    (hc_root : f c = 0)
    (hc_unique : ∀ x ∈ Set.Icc c b, f x = 0 → x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo c b))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo c b))
    (h_prod2 : ∀ x ∈ Set.Ioo c b, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ioc c b, 0 < f x * derivWithin f (Set.Icc c b) x)
    (h_deriv_right : derivWithin f (Set.Ici c) c ≠ 0)
    (hx₀ : x₀ ∈ Set.Icc c b) (n : ℕ) :
    scalarNewtonIter f (Set.Icc c b) x₀ n ∈ Set.Icc c b := by
  obtain ⟨hlt, hg_unique, hg_diff, hg_diff2, hg_prod2, hg_prod1, hg_left⟩ :=
    reflected_newton_hypotheses hcb hc_unique hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_right
  have hgc : (fun t ↦ f (-t)) (-c) = 0 := by simp [hc_root]
  have hnx₀ : -x₀ ∈ Set.Icc (-b) (-c) := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  have hmem := scalarNewtonIter_mem_Icc_left (-b) (-c) hlt hgc hg_unique hg_diff hg_diff2
    hg_prod2 hg_prod1 hg_left hnx₀ n
  rw [scalarNewtonIter_comp_neg f hcb] at hmem
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Along the scalar Newton–Raphson iteration on `[c, b]`, the iterate sequence is antitone
(monotone decreasing). -/
theorem antitone_scalarNewtonIter_right {f : ℝ → ℝ} (c b : ℝ) {x₀ : ℝ} (hcb : c < b)
    (hc_root : f c = 0)
    (hc_unique : ∀ x ∈ Set.Icc c b, f x = 0 → x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo c b))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo c b))
    (h_prod2 : ∀ x ∈ Set.Ioo c b, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ioc c b, 0 < f x * derivWithin f (Set.Icc c b) x)
    (h_deriv_right : derivWithin f (Set.Ici c) c ≠ 0)
    (hx₀ : x₀ ∈ Set.Icc c b) :
    Antitone (scalarNewtonIter f (Set.Icc c b) x₀) := by
  obtain ⟨hlt, hg_unique, hg_diff, hg_diff2, hg_prod2, hg_prod1, hg_left⟩ :=
    reflected_newton_hypotheses hcb hc_unique hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_right
  have hgc : (fun t ↦ f (-t)) (-c) = 0 := by simp [hc_root]
  have hnx₀ : -x₀ ∈ Set.Icc (-b) (-c) := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  have hmono := monotone_scalarNewtonIter_left (-b) (-c) hlt hgc hg_unique hg_diff hg_diff2
    hg_prod2 hg_prod1 hg_left hnx₀
  intro m n hmn
  have h1 := hmono hmn
  rw [scalarNewtonIter_comp_neg f hcb, scalarNewtonIter_comp_neg f hcb] at h1
  linarith

/-- Global convergence of the scalar Newton–Raphson sequence to the unique root `c` on `[c, b]`
for every starting point `x₀ ∈ [c, b]`. -/
theorem tendsto_scalarNewtonIter_of_second_deriv_mul_nonneg_right {f : ℝ → ℝ} (c b : ℝ) {x₀ : ℝ}
    (hcb : c < b)
    (hc_root : f c = 0)
    (hc_unique : ∀ x ∈ Set.Icc c b, f x = 0 → x = c)
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo c b))
    (hf_diff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo c b))
    (h_prod2 : ∀ x ∈ Set.Ioo c b, 0 ≤ f x * deriv (deriv f) x)
    (h_prod1 : ∀ x ∈ Set.Ioc c b, 0 < f x * derivWithin f (Set.Icc c b) x)
    (h_deriv_right : derivWithin f (Set.Ici c) c ≠ 0)
    (hx₀ : x₀ ∈ Set.Icc c b) :
    Tendsto (scalarNewtonIter f (Set.Icc c b) x₀) atTop (𝓝 c) := by
  obtain ⟨hlt, hg_unique, hg_diff, hg_diff2, hg_prod2, hg_prod1, hg_left⟩ :=
    reflected_newton_hypotheses hcb hc_unique hf_diff hf_diff2 h_prod2 h_prod1 h_deriv_right
  have hgc : (fun t ↦ f (-t)) (-c) = 0 := by simp [hc_root]
  have hnx₀ : -x₀ ∈ Set.Icc (-b) (-c) := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  have hlim := tendsto_scalarNewtonIter_of_second_deriv_mul_nonneg_left (-b) (-c) hlt hgc
    hg_unique hg_diff hg_diff2 hg_prod2 hg_prod1 hg_left hnx₀
  have hlim_neg :
      Tendsto (fun n ↦ -scalarNewtonIter (fun t ↦ f (-t)) (Set.Icc (-b) (-c)) (-x₀) n)
        atTop (𝓝 c) := by
    simpa using hlim.neg
  simpa [scalarNewtonIter_comp_neg f hcb] using hlim_neg

end GlobalNewton

end NumericalAnalysis.NonlinearEquations
