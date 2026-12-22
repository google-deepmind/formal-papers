module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Fourth-Order Inverse-Function Higher-Derivative Chain Rule

Explicit formulas for the first four derivatives of a local inverse $g$ of a $C^4$ function
$f : \mathbb{k} \to \mathbb{k}$ at $0 = f(r)$ around a simple root $r$ ($f'(r) \neq 0$) over
`[RCLike 𝕜]`, together with local inverse existence, uniform fourth-derivative bounds, and
neighborhood inclusions:

1. `iteratedDeriv_one_localInverse`: $g'(0) = f'(r)^{-1}$.
2. `iteratedDeriv_two_localInverse`: $g''(0) = -f''(r) / f'(r)^3$.
3. `iteratedDeriv_three_localInverse`:
   $g'''(0) = (3 f''(r)^2 - f'(r) f'''(r)) / f'(r)^5$.
4. `iteratedDeriv_four_localInverse`:
   $g^{(4)}(0) = (-f^{(4)}(r) f'(r)^2 + 10 f'(r) f''(r) f'''(r) - 15 f''(r)^3) / f'(r)^7$.
5. `exists_localInverse_contDiff4`: construction of a $C^4$ local inverse $g$ on $B(0, \rho)$
   with a uniform bound $\sup_{y \in B(0, \rho)} \|g^{(4)}(y)\| \le M_4$, mapping $B(r, \delta)$
   into $B(0, \rho)$ with $g(f(x)) = x$ and $f(g(y)) = y$.

## Main declarations

- `NumericalAnalysis.NonlinearEquations.iteratedDeriv_one_localInverse`
- `NumericalAnalysis.NonlinearEquations.iteratedDeriv_two_localInverse`
- `NumericalAnalysis.NonlinearEquations.iteratedDeriv_three_localInverse`
- `NumericalAnalysis.NonlinearEquations.iteratedDeriv_four_localInverse`
- `NumericalAnalysis.NonlinearEquations.exists_localInverse_contDiff4`

## References

* Robert M. Corless, *Inverse Cubic Iteration*, arXiv:2007.06571 (2020) (source licensed under
  CC BY 4.0).
-/

open Filter Metric Topology

namespace NumericalAnalysis.NonlinearEquations

section InverseFunctionDerivatives

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma exists_ball_contDiffOn {f : 𝕜 → 𝕜} {n : ℕ} {x : 𝕜} (hf : ContDiffAt 𝕜 n f x) :
    ∃ δ > 0, ContDiffOn 𝕜 n f (ball x δ) := by
  rcases hf.contDiffOn' le_rfl (by simp) with ⟨u, hu_open, hx_u, hu⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hu_open x hx_u
  exact ⟨δ, hδ_pos, hu.mono (hδ_sub.trans (by simp))⟩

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

private lemma localInverse_deriv_formulas {f g : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hf' : deriv f r ≠ 0)
    (hg : ContDiffAt 𝕜 4 g 0) (hg0 : g 0 = r) (hfg : ∀ᶠ y in 𝓝 0, f (g y) = y) :
    iteratedDeriv 1 g 0 = (deriv f r)⁻¹ ∧
      iteratedDeriv 2 g 0 = -iteratedDeriv 2 f r / deriv f r ^ 3 ∧
      iteratedDeriv 3 g 0 =
        (3 * iteratedDeriv 2 f r ^ 2 - deriv f r * iteratedDeriv 3 f r) / deriv f r ^ 5 ∧
      iteratedDeriv 4 g 0 =
        (-iteratedDeriv 4 f r * deriv f r ^ 2 +
          10 * deriv f r * iteratedDeriv 2 f r * iteratedDeriv 3 f r -
          15 * iteratedDeriv 2 f r ^ 3) / deriv f r ^ 7 := by
  obtain ⟨δ, hδ_pos, hf_on⟩ := exists_ball_contDiffOn hf
  obtain ⟨ρ₁, hρ₁_pos, hg_on⟩ := exists_ball_contDiffOn hg
  obtain ⟨ρ₂, hρ₂_pos, hinv⟩ := Metric.eventually_nhds_iff_ball.mp hfg
  have hgc : Tendsto g (𝓝 (0 : 𝕜)) (𝓝 r) := hg0 ▸ hg.continuousAt
  obtain ⟨ρ₃, hρ₃_pos, hg_ball⟩ : ∃ ρ₃ > 0, ∀ ⦃y : 𝕜⦄, dist y 0 < ρ₃ → dist (g y) r < δ :=
    Metric.tendsto_nhds_nhds.mp hgc δ hδ_pos
  have hg1_on : ContDiffOn 𝕜 1 f (ball r δ) := hf_on.of_le (by decide)
  have hf'_cont : ContinuousAt (deriv f) r := by
    have h1 : ContinuousAt (iteratedDeriv 1 f) r :=
      (continuousOn_iteratedDeriv_ball hg1_on le_rfl).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
    simpa only [iteratedDeriv_one] using h1
  have hf'_g0 : ContinuousAt (deriv f) (g 0) := by rwa [hg0]
  obtain ⟨ρ₄, hρ₄_pos, hf'_ne⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hf'_g0.comp hg.continuousAt).eventually_ne (by simpa [hg0] using hf'))
  let ρ : ℝ := min (min ρ₁ ρ₂) (min ρ₃ ρ₄)
  have hρ_pos : 0 < ρ := lt_min (lt_min hρ₁_pos hρ₂_pos) (lt_min hρ₃_pos hρ₄_pos)
  have hy_in : ∀ y ∈ ball (0 : 𝕜) ρ,
      y ∈ ball (0 : 𝕜) ρ₁ ∧ y ∈ ball (0 : 𝕜) ρ₂ ∧ g y ∈ ball r δ ∧ deriv f (g y) ≠ 0 := by
    intro y hy
    have hρ1 : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hρ2 : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hρ3 : ρ ≤ ρ₃ := (min_le_right _ _).trans (min_le_left _ _)
    have hρ4 : ρ ≤ ρ₄ := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ball_subset_ball hρ1 hy, ball_subset_ball hρ2 hy, ?_,
      hf'_ne y (ball_subset_ball hρ4 hy)⟩
    have hy3 : dist y 0 < ρ₃ := (mem_ball.mp hy).trans_le hρ3
    simpa [hg0, dist_eq_norm] using hg_ball (by simpa [dist_eq_norm] using hy3)
  have hg_d1 : ∀ y ∈ ball (0 : 𝕜) ρ, HasDerivAt g (deriv g y) y :=
    fun y hy ↦ hasDerivAt_ball hg_on (by decide) (hy_in y hy).1
  have hf_d1 : ∀ y ∈ ball (0 : 𝕜) ρ, HasDerivAt f (deriv f (g y)) (g y) :=
    fun y hy ↦ hasDerivAt_ball hf_on (by decide) (hy_in y hy).2.2.1
  have hf_d2 : ∀ y ∈ ball (0 : 𝕜) ρ, HasDerivAt (deriv f) (iteratedDeriv 2 f (g y)) (g y) :=
    fun y hy ↦ by
      have h1 := deriv_iteratedDeriv_ball hf_on (n := 1) (by decide) (hy_in y hy).2.2.1
      simpa [iteratedDeriv_one] using h1
  have hf_d3 : ∀ y ∈ ball (0 : 𝕜) ρ,
      HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f (g y)) (g y) :=
    fun y hy ↦ deriv_iteratedDeriv_ball hf_on (by decide) (hy_in y hy).2.2.1
  have hf_d4 : ∀ y ∈ ball (0 : 𝕜) ρ,
      HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f (g y)) (g y) :=
    fun y hy ↦ deriv_iteratedDeriv_ball hf_on (by decide) (hy_in y hy).2.2.1
  have hg1_eq : ∀ y ∈ ball (0 : 𝕜) ρ, iteratedDeriv 1 g y = (deriv f (g y))⁻¹ := by
    intro y hy
    have hcomp : HasDerivAt (fun z ↦ f (g z)) (deriv f (g y) * deriv g y) y :=
      (hf_d1 y hy).comp y (hg_d1 y hy)
    have hev : (fun z ↦ f (g z)) =ᶠ[𝓝 y] id :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ hinv z (hy_in z hz).2.1
    have h1 : deriv f (g y) * deriv g y = 1 := by
      have hderiv := (hev.deriv_eq).symm.trans hcomp.deriv
      simpa using hderiv.symm
    rw [iteratedDeriv_one]
    exact eq_inv_of_mul_eq_one_right h1
  let G₂ : 𝕜 → 𝕜 := fun y ↦ -iteratedDeriv 2 f (g y) / deriv f (g y) ^ 3
  have hG₂_deriv : ∀ y ∈ ball (0 : 𝕜) ρ, HasDerivAt (fun z ↦ (deriv f (g z))⁻¹) (G₂ y) y := by
    intro y hy
    have hne : deriv f (g y) ≠ 0 := (hy_in y hy).2.2.2
    have hcomp : HasDerivAt (fun z ↦ deriv f (g z)) (iteratedDeriv 2 f (g y) * deriv g y) y :=
      (hf_d2 y hy).comp y (hg_d1 y hy)
    have hinv_d : HasDerivAt (fun z ↦ (deriv f (g z))⁻¹)
        (-(iteratedDeriv 2 f (g y) * deriv g y) / deriv f (g y) ^ 2) y := by
      convert hcomp.inv hne
    have hg1y : deriv g y = (deriv f (g y))⁻¹ := by
      simpa [iteratedDeriv_one] using hg1_eq y hy
    convert hinv_d using 1
    simp only [G₂, hg1y]
    field_simp [hne]
  have hg2_eq : ∀ y ∈ ball (0 : 𝕜) ρ, iteratedDeriv 2 g y = G₂ y := by
    intro y hy
    have hev : iteratedDeriv 1 g =ᶠ[𝓝 y] fun z ↦ (deriv f (g z))⁻¹ :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hg1_eq
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (hG₂_deriv y hy).deriv
  let G₃ : 𝕜 → 𝕜 := fun y ↦
    (3 * iteratedDeriv 2 f (g y) ^ 2 - deriv f (g y) * iteratedDeriv 3 f (g y)) /
      deriv f (g y) ^ 5
  have hG₃_deriv : ∀ y ∈ ball (0 : 𝕜) ρ, HasDerivAt G₂ (G₃ y) y := by
    intro y hy
    have hne : deriv f (g y) ≠ 0 := (hy_in y hy).2.2.2
    have d2c : HasDerivAt (fun z ↦ iteratedDeriv 2 f (g z))
        (iteratedDeriv 3 f (g y) * deriv g y) y :=
      (hf_d3 y hy).comp y (hg_d1 y hy)
    have d1c : HasDerivAt (fun z ↦ deriv f (g z))
        (iteratedDeriv 2 f (g y) * deriv g y) y :=
      (hf_d2 y hy).comp y (hg_d1 y hy)
    have hnum : HasDerivAt (fun z ↦ -iteratedDeriv 2 f (g z))
        (-(iteratedDeriv 3 f (g y) * deriv g y)) y := d2c.neg
    have hden : HasDerivAt (fun z ↦ deriv f (g z) ^ 3)
        (3 * deriv f (g y) ^ 2 * (iteratedDeriv 2 f (g y) * deriv g y)) y := by
      convert d1c.pow 3
    have hdiv : HasDerivAt G₂
        ((-(iteratedDeriv 3 f (g y) * deriv g y) * deriv f (g y) ^ 3 -
          -iteratedDeriv 2 f (g y) *
            (3 * deriv f (g y) ^ 2 * (iteratedDeriv 2 f (g y) * deriv g y))) /
          (deriv f (g y) ^ 3) ^ 2) y := by
      convert hnum.div hden (pow_ne_zero 3 hne)
    have hg1y : deriv g y = (deriv f (g y))⁻¹ := by
      simpa [iteratedDeriv_one] using hg1_eq y hy
    convert hdiv using 1
    simp only [G₃, hg1y]
    field_simp [hne]
    ring
  have hg3_eq : ∀ y ∈ ball (0 : 𝕜) ρ, iteratedDeriv 3 g y = G₃ y := by
    intro y hy
    have hev : iteratedDeriv 2 g =ᶠ[𝓝 y] G₂ :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hg2_eq
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (hG₃_deriv y hy).deriv
  let G₄ : 𝕜 → 𝕜 := fun y ↦
    (-iteratedDeriv 4 f (g y) * deriv f (g y) ^ 2 +
      10 * deriv f (g y) * iteratedDeriv 2 f (g y) * iteratedDeriv 3 f (g y) -
      15 * iteratedDeriv 2 f (g y) ^ 3) / deriv f (g y) ^ 7
  have hG₄_deriv : ∀ y ∈ ball (0 : 𝕜) ρ, HasDerivAt G₃ (G₄ y) y := by
    intro y hy
    have hne : deriv f (g y) ≠ 0 := (hy_in y hy).2.2.2
    have d2_comp : HasDerivAt (fun z ↦ iteratedDeriv 2 f (g z))
        (iteratedDeriv 3 f (g y) * deriv g y) y :=
      (hf_d3 y hy).comp y (hg_d1 y hy)
    have d1_comp : HasDerivAt (fun z ↦ deriv f (g z))
        (iteratedDeriv 2 f (g y) * deriv g y) y :=
      (hf_d2 y hy).comp y (hg_d1 y hy)
    have d3_comp : HasDerivAt (fun z ↦ iteratedDeriv 3 f (g z))
        (iteratedDeriv 4 f (g y) * deriv g y) y :=
      (hf_d4 y hy).comp y (hg_d1 y hy)
    have hnum : HasDerivAt
        (fun z ↦ 3 * iteratedDeriv 2 f (g z) ^ 2 - deriv f (g z) * iteratedDeriv 3 f (g z))
        (3 * (2 * iteratedDeriv 2 f (g y) * (iteratedDeriv 3 f (g y) * deriv g y)) -
          ((iteratedDeriv 2 f (g y) * deriv g y) * iteratedDeriv 3 f (g y) +
            deriv f (g y) * (iteratedDeriv 4 f (g y) * deriv g y))) y := by
      convert ((d2_comp.pow 2).const_mul 3).sub (d1_comp.mul d3_comp) using 1
      ring
    have hden : HasDerivAt (fun z ↦ deriv f (g z) ^ 5)
        (5 * deriv f (g y) ^ 4 * (iteratedDeriv 2 f (g y) * deriv g y)) y := by
      convert d1_comp.pow 5
    have hdiv : HasDerivAt G₃
        (((3 * (2 * iteratedDeriv 2 f (g y) * (iteratedDeriv 3 f (g y) * deriv g y)) -
            ((iteratedDeriv 2 f (g y) * deriv g y) * iteratedDeriv 3 f (g y) +
              deriv f (g y) * (iteratedDeriv 4 f (g y) * deriv g y))) * deriv f (g y) ^ 5 -
          (3 * iteratedDeriv 2 f (g y) ^ 2 - deriv f (g y) * iteratedDeriv 3 f (g y)) *
            (5 * deriv f (g y) ^ 4 * (iteratedDeriv 2 f (g y) * deriv g y))) /
          (deriv f (g y) ^ 5) ^ 2) y := by
      convert hnum.div hden (pow_ne_zero 5 hne)
    have hg1y : deriv g y = (deriv f (g y))⁻¹ := by
      simpa [iteratedDeriv_one] using hg1_eq y hy
    convert hdiv using 1
    simp only [G₄, hg1y]
    field_simp [hne]
    ring
  have h0_mem : (0 : 𝕜) ∈ ball (0 : 𝕜) ρ := mem_ball_self hρ_pos
  have hg4_eq : iteratedDeriv 4 g 0 = G₄ 0 := by
    have hev : iteratedDeriv 3 g =ᶠ[𝓝 0] G₃ :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0_mem) hg3_eq
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (hG₄_deriv 0 h0_mem).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hg0] using hg1_eq 0 h0_mem
  · simpa [G₂, hg0] using hg2_eq 0 h0_mem
  · simpa [G₃, hg0] using hg3_eq 0 h0_mem
  · simpa [G₄, hg0] using hg4_eq

/-- First derivative of a local inverse `g` of `f` at `0` (`g 0 = r`):
`iteratedDeriv 1 g 0 = (deriv f r)⁻¹`. -/
public theorem iteratedDeriv_one_localInverse {f g : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hf' : deriv f r ≠ 0)
    (hg : ContDiffAt 𝕜 4 g 0) (hg0 : g 0 = r) (hfg : ∀ᶠ y in 𝓝 0, f (g y) = y) :
    iteratedDeriv 1 g 0 = (deriv f r)⁻¹ :=
  (localInverse_deriv_formulas hf hf' hg hg0 hfg).1

/-- Second derivative of a local inverse `g` of `f` at `0` (`g 0 = r`):
`iteratedDeriv 2 g 0 = -iteratedDeriv 2 f r / deriv f r ^ 3`. -/
public theorem iteratedDeriv_two_localInverse {f g : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hf' : deriv f r ≠ 0)
    (hg : ContDiffAt 𝕜 4 g 0) (hg0 : g 0 = r) (hfg : ∀ᶠ y in 𝓝 0, f (g y) = y) :
    iteratedDeriv 2 g 0 = -iteratedDeriv 2 f r / deriv f r ^ 3 :=
  (localInverse_deriv_formulas hf hf' hg hg0 hfg).2.1

/-- Third derivative of a local inverse `g` of `f` at `0` (`g 0 = r`):
`iteratedDeriv 3 g 0 =`
`(3 * iteratedDeriv 2 f r ^ 2 - deriv f r * iteratedDeriv 3 f r) / deriv f r ^ 5`. -/
public theorem iteratedDeriv_three_localInverse {f g : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hf' : deriv f r ≠ 0)
    (hg : ContDiffAt 𝕜 4 g 0) (hg0 : g 0 = r) (hfg : ∀ᶠ y in 𝓝 0, f (g y) = y) :
    iteratedDeriv 3 g 0 =
      (3 * iteratedDeriv 2 f r ^ 2 - deriv f r * iteratedDeriv 3 f r) / deriv f r ^ 5 :=
  (localInverse_deriv_formulas hf hf' hg hg0 hfg).2.2.1

/-- Fourth derivative of a local inverse `g` of `f` at `0` (`g 0 = r`):
`iteratedDeriv 4 g 0 =`
`(-iteratedDeriv 4 f r * deriv f r ^ 2 +`
`10 * deriv f r * iteratedDeriv 2 f r * iteratedDeriv 3 f r -`
`15 * iteratedDeriv 2 f r ^ 3) / deriv f r ^ 7`. -/
public theorem iteratedDeriv_four_localInverse {f g : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hf' : deriv f r ≠ 0)
    (hg : ContDiffAt 𝕜 4 g 0) (hg0 : g 0 = r) (hfg : ∀ᶠ y in 𝓝 0, f (g y) = y) :
    iteratedDeriv 4 g 0 =
      (-iteratedDeriv 4 f r * deriv f r ^ 2 +
        10 * deriv f r * iteratedDeriv 2 f r * iteratedDeriv 3 f r -
        15 * iteratedDeriv 2 f r ^ 3) / deriv f r ^ 7 :=
  (localInverse_deriv_formulas hf hf' hg hg0 hfg).2.2.2

/-- Existence of a `C^4` local inverse `g` near `0` for any `f : 𝕜 → 𝕜` that is `C^4` at a
simple root `r` (`f r = 0`, `deriv f r ≠ 0`), together with uniform fourth-derivative bounds and
local inverse neighborhoods. -/
public theorem exists_localInverse_contDiff4 {f : 𝕜 → 𝕜} {r : 𝕜}
    (hf : ContDiffAt 𝕜 4 f r) (hfr : f r = 0) (hf' : deriv f r ≠ 0) :
    ∃ (g : 𝕜 → 𝕜) (ρ δ M₄ : ℝ),
      0 < ρ ∧ 0 < δ ∧ 0 < M₄ ∧
      g 0 = r ∧
      ContDiffOn 𝕜 4 g (ball 0 ρ) ∧
      (∀ y ∈ ball 0 ρ, f (g y) = y ∧ deriv f (g y) ≠ 0 ∧ deriv g y = (deriv f (g y))⁻¹) ∧
      (∀ y ∈ ball 0 ρ, ‖iteratedDeriv 4 g y‖ ≤ M₄) ∧
      (∀ x ∈ ball r δ, f x ∈ ball 0 ρ ∧ g (f x) = x ∧ deriv f x ≠ 0) ∧
      iteratedDeriv 4 g 0 =
        (-iteratedDeriv 4 f r * deriv f r ^ 2 +
          10 * deriv f r * iteratedDeriv 2 f r * iteratedDeriv 3 f r -
          15 * iteratedDeriv 2 f r ^ 3) / deriv f r ^ 7 := by
  let f'E : 𝕜 ≃L[𝕜] 𝕜 := ContinuousLinearEquiv.unitsEquivAut 𝕜 (Units.mk0 (deriv f r) hf')
  have hf'E_deriv : HasFDerivAt f (f'E : 𝕜 →L[𝕜] 𝕜) r := by
    have hs : HasStrictDerivAt f (deriv f r) r := hf.hasStrictDerivAt_deriv (by decide)
    exact hs.hasDerivAt.hasFDerivAt
  let g : 𝕜 → 𝕜 := hf.localInverse hf'E_deriv (by simp)
  have hg_contDiff : ContDiffAt 𝕜 4 g 0 := by
    have hcd : ContDiffAt 𝕜 4 g (f r) := hf.to_localInverse hf'E_deriv (by simp)
    rwa [hfr] at hcd
  have hg0 : g 0 = r := by
    have h0 : g (f r) = r := hf.localInverse_apply_image hf'E_deriv (by simp)
    rwa [hfr] at h0
  have hsF : HasStrictFDerivAt f (f'E : 𝕜 →L[𝕜] 𝕜) r := hf.hasStrictFDerivAt hf'E_deriv (by simp)
  have hfg : ∀ᶠ y in 𝓝 0, f (g y) = y := by
    have hright : ∀ᶠ y in 𝓝 (f r), f (g y) = y := hsF.eventually_right_inverse
    rwa [hfr] at hright
  have hgf : ∀ᶠ x in 𝓝 r, g (f x) = x := hsF.eventually_left_inverse
  obtain ⟨δ₀, hδ₀_pos, hf_on⟩ := exists_ball_contDiffOn hf
  obtain ⟨δ₁, hδ₁_pos, hgf_ball⟩ := Metric.eventually_nhds_iff_ball.mp hgf
  have hg1_on : ContDiffOn 𝕜 1 f (ball r δ₀) := hf_on.of_le (by decide)
  have hf'_cont : ContinuousAt (deriv f) r := by
    have h1 : ContinuousAt (iteratedDeriv 1 f) r :=
      (continuousOn_iteratedDeriv_ball hg1_on le_rfl).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos))
    simpa only [iteratedDeriv_one] using h1
  obtain ⟨δ₂, hδ₂_pos, hf'_ne⟩ := Metric.eventually_nhds_iff_ball.mp (hf'_cont.eventually_ne hf')
  let δ_base : ℝ := min δ₀ (min δ₁ δ₂)
  have hδ_base_pos : 0 < δ_base := lt_min hδ₀_pos (lt_min hδ₁_pos hδ₂_pos)
  obtain ⟨ρ₁, hρ₁_pos, hg_on⟩ := exists_ball_contDiffOn hg_contDiff
  obtain ⟨ρ₂, hρ₂_pos, hfg_ball⟩ := Metric.eventually_nhds_iff_ball.mp hfg
  have hgc : Tendsto g (𝓝 (0 : 𝕜)) (𝓝 r) := hg0 ▸ hg_contDiff.continuousAt
  obtain ⟨ρ₃, hρ₃_pos, hg_map⟩ := Metric.tendsto_nhds_nhds.mp hgc δ_base hδ_base_pos
  let ρ : ℝ := min (ρ₁ / 2) (min ρ₂ ρ₃)
  have hρ_pos : 0 < ρ := lt_min (half_pos hρ₁_pos) (lt_min hρ₂_pos hρ₃_pos)
  have hcb_sub : closedBall (0 : 𝕜) ρ ⊆ ball (0 : 𝕜) ρ₁ :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hρ₁_pos))
  have hg_on_ρ : ContDiffOn 𝕜 4 g (ball 0 ρ) := hg_on.mono (ball_subset_closedBall.trans hcb_sub)
  have hc4 : ContinuousOn (iteratedDeriv 4 g) (ball 0 ρ₁) :=
    continuousOn_iteratedDeriv_ball hg_on le_rfl
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : 𝕜) ρ).bddAbove_image (hc4.mono hcb_sub).norm
  let M₄ : ℝ := max M₀ 0 + 1
  have hM₄_pos : 0 < M₄ := lt_of_le_of_lt (le_max_right M₀ 0) (lt_add_one _)
  have hM₄_bnd : ∀ y ∈ ball (0 : 𝕜) ρ, ‖iteratedDeriv 4 g y‖ ≤ M₄ := by
    intro y hy
    exact (hM₀ ⟨y, ball_subset_closedBall hy, rfl⟩).trans
      ((le_max_left M₀ 0).trans (le_add_of_nonneg_right zero_le_one))
  have hg_props : ∀ y ∈ ball (0 : 𝕜) ρ,
      f (g y) = y ∧ deriv f (g y) ≠ 0 ∧ deriv g y = (deriv f (g y))⁻¹ := by
    intro y hy
    have hρ_le2 : ρ ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hρ_le3 : ρ ≤ ρ₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hy2 : y ∈ ball (0 : 𝕜) ρ₂ := ball_subset_ball hρ_le2 hy
    have hy3 : dist y 0 < ρ₃ := (mem_ball.mp hy).trans_le hρ_le3
    have hgy_in : g y ∈ ball r δ_base := by
      simpa [hg0, dist_eq_norm] using hg_map (by simpa [dist_eq_norm] using hy3)
    have hδ_le0 : δ_base ≤ δ₀ := min_le_left _ _
    have hδ_le2 : δ_base ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
    have hgy_δ0 : g y ∈ ball r δ₀ := ball_subset_ball hδ_le0 hgy_in
    have hgy_δ2 : g y ∈ ball r δ₂ := ball_subset_ball hδ_le2 hgy_in
    have hfg_y : f (g y) = y := hfg_ball y hy2
    have hf'_y : deriv f (g y) ≠ 0 := hf'_ne (g y) hgy_δ2
    have hcomp := (hasDerivAt_ball hf_on (by decide) hgy_δ0).comp y
      (hasDerivAt_ball hg_on (by decide) (ball_subset_closedBall.trans hcb_sub hy))
    have hev : (fun z ↦ f (g z)) =ᶠ[𝓝 y] id :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy2) hfg_ball
    have h1 : deriv f (g y) * deriv g y = 1 := by
      simpa using ((hev.deriv_eq).symm.trans hcomp.deriv).symm
    exact ⟨hfg_y, hf'_y, eq_inv_of_mul_eq_one_right h1⟩
  have hfc : Tendsto f (𝓝 r) (𝓝 (0 : 𝕜)) := hfr ▸ (hf.differentiableAt (by decide)).continuousAt
  obtain ⟨δ, hδ_pos, hf_map⟩ := Metric.tendsto_nhds_nhds.mp hfc ρ hρ_pos
  let δ' : ℝ := min δ δ_base
  have hδ'_pos : 0 < δ' := lt_min hδ_pos hδ_base_pos
  have hx_props : ∀ x ∈ ball r δ', f x ∈ ball 0 ρ ∧ g (f x) = x ∧ deriv f x ≠ 0 := by
    intro x hx
    have hx_δ : dist x r < δ := (mem_ball.mp hx).trans_le (min_le_left _ _)
    have hx_base : x ∈ ball r δ_base := ball_subset_ball (min_le_right _ _) hx
    have hδ_le1 : δ_base ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le2 : δ_base ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨?_,
      hgf_ball x (ball_subset_ball hδ_le1 hx_base),
      hf'_ne x (ball_subset_ball hδ_le2 hx_base)⟩
    simpa [hfr, dist_eq_norm] using hf_map (by simpa [dist_eq_norm] using hx_δ)
  exact ⟨g, ρ, δ', M₄, hρ_pos, hδ'_pos, hM₄_pos, hg0, hg_on_ρ, hg_props, hM₄_bnd, hx_props,
    iteratedDeriv_four_localInverse hf hf' hg_contDiff hg0 hfg⟩

end InverseFunctionDerivatives

end NumericalAnalysis.NonlinearEquations
