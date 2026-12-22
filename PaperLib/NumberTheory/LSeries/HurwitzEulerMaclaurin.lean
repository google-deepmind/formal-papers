module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.ZetaValues

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Euler–Maclaurin Continuation and Derivatives of the Positively Shifted Hurwitz Zeta Function

This module defines the positively shifted Hurwitz zeta function `HurwitzZeta.hurwitzZetaPos` for
all real shifts $x > 0$ and complex $s \in \mathbb{C}$, establishes its Euler–Maclaurin analytic
continuation to $\{s \in \mathbb{C} : \mathrm{Re}(s) > 1 - M,\, s \neq 1\}$, evaluates its values
at non-positive integers in terms of Bernoulli polynomials, and computes the $x$-smoothness and
$(k+1)$-st $x$-derivative of $\partial_s \zeta(s, x)\big|_{s = 1 - k}$ for integers $k \ge 1$.

## Main declarations

- `HurwitzZeta.hurwitzZetaPos`, `HurwitzZeta.hurwitzZetaPos_def`,
  `HurwitzZeta.hurwitzZetaPos_of_nonpos`: positively shifted Hurwitz zeta function $\zeta(s, x)$
  on $x > 0$ (extended by `0` for $x \le 0$).
- `HurwitzZeta.hurwitzZetaPos_eq_hurwitzZeta`, `HurwitzZeta.hurwitzZetaPos_one`,
  `HurwitzZeta.hurwitzZetaPos_add_one`: reduction to `HurwitzZeta.hurwitzZeta` on $(0, 1]$,
  specialization to `riemannZeta`, and unit shift $\zeta(s, x + 1) = \zeta(s, x) - x^{-s}$.
- `HurwitzZeta.hasSum_hurwitzZetaPos_of_one_lt_re`, `HurwitzZeta.differentiableAt_hurwitzZetaPos`,
  `HurwitzZeta.hurwitzZetaPos_conj`: Dirichlet series representation for $\mathrm{Re}(s) > 1$,
  complex differentiability away from $s = 1$, and Schwarz reflection symmetry.
- `HurwitzZeta.hurwitzZetaPos_eulerMaclaurin`, `HurwitzZeta.hurwitzZetaPos_neg_nat`:
  Euler–Maclaurin continuation formula of order $M \ge 1$ on $\mathrm{Re}(s) > 1 - M$ ($s \neq 1$)
  and Bernoulli polynomial evaluation $\zeta(-n, x) = -B_{n+1}(x) / (n + 1)$ for all
  $n \in \mathbb{N}$.
- `HurwitzZeta.deriv_hurwitzZetaPos_one_sub_im_eq_zero`,
  `HurwitzZeta.contDiffOn_deriv_hurwitzZetaPos_one_sub`,
  `HurwitzZeta.iteratedDeriv_deriv_hurwitzZetaPos_one_sub`,
  `HurwitzZeta.hasSum_hurwitzZetaPos_two`: reality, $C^\infty$ / real-analytic regularity on
  $(0, \infty)$, $(k+1)$-st derivative identity in $x$, and series representation at $s = 2$.

## References

* Joshua W. E. Farrell, *Wallis-type products with polynomial exponents and the Dirichlet beta
  function at negative integers*, arXiv:2608.29741 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace HurwitzZeta

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

section DefinitionAndBasics

private lemma one_le_natCeil_of_pos {x : ℝ} (hx : 0 < x) : 1 ≤ Nat.ceil x :=
  Nat.one_le_iff_ne_zero.mpr fun h ↦ by linarith [Nat.ceil_eq_zero.mp h]

private lemma sub_natCeil_sub_one_mem_Ioc {x : ℝ} (hx : 0 < x) :
    x - ((Nat.ceil x - 1 : ℕ) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [Nat.cast_sub (one_le_natCeil_of_pos hx), Nat.cast_one]
  exact ⟨by linarith [Nat.ceil_lt_add_one hx.le], by linarith [Nat.le_ceil x]⟩

/-- The positively shifted Hurwitz zeta function $\zeta(s, x)$ for real shifts $x > 0$ and
complex $s \in \mathbb{C}$, defined by reducing $x \mapsto x - (\lceil x \rceil - 1) \in (0, 1]$
and subtracting the initial $\lceil x \rceil - 1$ Dirichlet terms; extended by `0` for $x \le 0$.
-/
noncomputable def hurwitzZetaPos (x : ℝ) (s : ℂ) : ℂ :=
  if 0 < x then
    let m : ℕ := Nat.ceil x - 1
    hurwitzZeta ((x - (m : ℝ) : ℝ) : UnitAddCircle) s -
      ∑ k ∈ Finset.range m, ((x - (m : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (-s)
  else 0

/-- Definitional unfolding of `HurwitzZeta.hurwitzZetaPos`. -/
theorem hurwitzZetaPos_def (x : ℝ) (s : ℂ) :
    hurwitzZetaPos x s =
      if 0 < x then
        let m : ℕ := Nat.ceil x - 1
        hurwitzZeta ((x - (m : ℝ) : ℝ) : UnitAddCircle) s -
          ∑ k ∈ Finset.range m, ((x - (m : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (-s)
      else 0 := by rfl

/-- Domain guard: `HurwitzZeta.hurwitzZetaPos x s = 0` whenever $x \le 0$. -/
@[simp] theorem hurwitzZetaPos_of_nonpos {x : ℝ} (hx : x ≤ 0) (s : ℂ) :
    hurwitzZetaPos x s = 0 := by
  rw [hurwitzZetaPos_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

private lemma hurwitzZetaPos_eq_of_pos {x : ℝ} (hx : 0 < x) (s : ℂ) :
    hurwitzZetaPos x s =
      hurwitzZeta ((x - ((Nat.ceil x - 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) s -
        ∑ k ∈ Finset.range (Nat.ceil x - 1),
          ((x - ((Nat.ceil x - 1 : ℕ) : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (-s) := by
  rw [hurwitzZetaPos_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- On $x \in (0, 1]$, `HurwitzZeta.hurwitzZetaPos x s` agrees with
`HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s`. -/
theorem hurwitzZetaPos_eq_hurwitzZeta {x : ℝ} (hx : x ∈ Set.Ioc 0 1) (s : ℂ) :
    hurwitzZetaPos x s = hurwitzZeta (x : UnitAddCircle) s := by
  have hceil : Nat.ceil x = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hx.2)) (one_le_natCeil_of_pos hx.1)
  rw [hurwitzZetaPos_eq_of_pos hx.1, hceil]; simp

/-- Specialization at $x = 1$: `HurwitzZeta.hurwitzZetaPos 1 s = riemannZeta s`. -/
@[simp] theorem hurwitzZetaPos_one (s : ℂ) : hurwitzZetaPos 1 s = riemannZeta s := by
  rw [hurwitzZetaPos_eq_hurwitzZeta ⟨zero_lt_one, le_rfl⟩ s,
    show ((1 : ℝ) : UnitAddCircle) = 0 by simp, hurwitzZeta_zero]

/-- Unit shift identity for $x > 0$ and all $s \in \mathbb{C}$:
$\zeta(s, x + 1) = \zeta(s, x) - x^{-s}$. -/
theorem hurwitzZetaPos_add_one {x : ℝ} (hx : 0 < x) (s : ℂ) :
    hurwitzZetaPos (x + 1) s = hurwitzZetaPos x s - (x : ℂ) ^ (-s) := by
  have h1 : 1 ≤ Nat.ceil x := one_le_natCeil_of_pos hx
  have hceil : Nat.ceil (x + 1) - 1 = (Nat.ceil x - 1) + 1 := by
    rw [Nat.ceil_add_one hx.le]; omega
  rw [hurwitzZetaPos_eq_of_pos (by linarith : 0 < x + 1), hurwitzZetaPos_eq_of_pos hx, hceil]
  set m : ℕ := Nat.ceil x - 1
  rw [show x + 1 - (((m + 1 : ℕ) : ℝ)) = x - (m : ℝ) by push_cast; ring, Finset.sum_range_succ,
    show ((x - (m : ℝ) + (m : ℝ) : ℝ) : ℂ) = (x : ℂ) by congr 1; ring]; ring

/-- Dirichlet series representation of `HurwitzZeta.hurwitzZetaPos x s` for $x > 0$ and
$\mathrm{Re}(s) > 1$: $\sum_{n = 0}^{\infty} (n + x)^{-s} = \zeta(s, x)$. -/
theorem hasSum_hurwitzZetaPos_of_one_lt_re {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + x) ^ s) (hurwitzZetaPos x s) := by
  set m : ℕ := Nat.ceil x - 1
  set x₀ : ℝ := x - (m : ℝ)
  have hx₀ : x₀ ∈ Set.Ioc (0 : ℝ) 1 := sub_natCeil_sub_one_mem_Ioc hx
  have hbase : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + x₀) ^ s) (hurwitzZeta (x₀ : UnitAddCircle) s) :=
    (hasSum_hurwitzZeta_of_one_lt_re ⟨hx₀.1.le, hx₀.2⟩ hs).congr_fun fun n ↦ by simp
  have hshift := (hasSum_nat_add_iff' m).mpr hbase
  have hfin : (∑ k ∈ Finset.range m, 1 / ((k : ℂ) + (x₀ : ℂ)) ^ s) =
      ∑ k ∈ Finset.range m, ((x - (m : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (-s) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [one_div, cpow_neg]; congr 2; push_cast [x₀]; ring
  rw [hfin, ← hurwitzZetaPos_eq_of_pos hx s] at hshift
  exact hshift.congr_fun fun n ↦ by congr 2; push_cast [x₀]; ring

/-- Complex differentiability of $s \mapsto \zeta(s, x)$ away from $s = 1$ for every $x > 0$. -/
theorem differentiableAt_hurwitzZetaPos {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (hurwitzZetaPos x) s := by
  rw [show hurwitzZetaPos x = fun z : ℂ ↦
      hurwitzZeta ((x - ((Nat.ceil x - 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) z -
        ∑ k ∈ Finset.range (Nat.ceil x - 1),
          ((x - ((Nat.ceil x - 1 : ℕ) : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (-z) from
    funext (hurwitzZetaPos_eq_of_pos hx)]
  refine (differentiableAt_hurwitzZeta _ hs).sub (DifferentiableAt.fun_sum fun k _ ↦ ?_)
  have hx₀ : 0 < x - ((Nat.ceil x - 1 : ℕ) : ℝ) := (sub_natCeil_sub_one_mem_Ioc hx).1
  exact differentiableAt_id.neg.const_cpow (Or.inl (ofReal_ne_zero.mpr (by positivity)))

private lemma isPreconnected_re_gt_compl_one {a : ℝ} (ha : a < 1) :
    IsPreconnected {s : ℂ | a < s.re ∧ s ≠ 1} := by
  let cGt (f : ℂ →L[ℝ] ℝ) (b : ℝ) := convex_halfSpace_gt f.toLinearMap.isLinear b
  let cLt (f : ℂ →L[ℝ] ℝ) (b : ℝ) := convex_halfSpace_lt f.toLinearMap.isLinear b
  let U₁ : Set ℂ := {s | a < s.re ∧ 0 < s.im}
  let U₂ : Set ℂ := {s | a < s.re ∧ s.im < 0}
  let U₃ : Set ℂ := {s | 1 < s.re}
  let U₄ : Set ℂ := {s | a < s.re ∧ s.re < 1}
  have h1 : IsPreconnected U₁ := ((cGt reCLM a).inter (cGt imCLM 0)).isPreconnected
  have h2 : IsPreconnected U₂ := ((cGt reCLM a).inter (cLt imCLM 0)).isPreconnected
  have h3 : IsPreconnected U₃ := (cGt reCLM 1).isPreconnected
  have h4 : IsPreconnected U₄ := ((cGt reCLM a).inter (cLt reCLM 1)).isPreconnected
  have hU : ((U₁ ∪ U₃) ∪ U₂) ∪ U₄ = {s : ℂ | a < s.re ∧ s ≠ 1} := by
    ext s; simp only [mem_union, mem_ofPred_eq, U₁, U₂, U₃, U₄]
    refine ⟨?_, fun ⟨hs, hne⟩ ↦ ?_⟩
    · rintro (((⟨h, h0⟩ | h) | ⟨h, h0⟩) | ⟨h, h0⟩) <;>
        [exact ⟨h, fun e ↦ by simp [e] at h0⟩; exact ⟨ha.trans h, fun e ↦ by simp [e] at h⟩;
         exact ⟨h, fun e ↦ by simp [e] at h0⟩; exact ⟨h, fun e ↦ by simp [e] at h0⟩]
    · rcases lt_trichotomy s.im 0 with hi | hi | hi
      · exact Or.inl (Or.inr ⟨hs, hi⟩)
      · rcases lt_trichotomy s.re 1 with hr | hr | hr
        · exact Or.inr ⟨hs, hr⟩
        · exact absurd (Complex.ext hr hi) hne
        · exact Or.inl (Or.inl (Or.inr hr))
      · exact Or.inl (Or.inl (Or.inl ⟨hs, hi⟩))
  rw [← hU]
  exact ((h1.union' (⟨2 + I, ⟨by simp; linarith, by simp⟩, by simp [U₃]⟩ :
      (U₁ ∩ U₃).Nonempty) h3).union'
    (⟨2 - I, Or.inr (by simp [U₃]), ⟨by simp; linarith, by simp⟩⟩ :
      ((U₁ ∪ U₃) ∩ U₂).Nonempty) h2).union'
    (⟨((a + 1) / 2 : ℝ) + I, Or.inl (Or.inl ⟨by simp; linarith, by simp⟩),
      ⟨by simp; linarith, by simp; linarith⟩⟩ : (((U₁ ∪ U₃) ∪ U₂) ∩ U₄).Nonempty) h4

private lemma isPreconnected_compl_one : IsPreconnected ({1}ᶜ : Set ℂ) := by
  have hU : (⋃ n : ℕ, {s : ℂ | -(n : ℝ) < s.re ∧ s ≠ 1}) = ({1}ᶜ : Set ℂ) := by
    ext s; simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hs⟩ ↦ hs, fun hs ↦ ⟨Nat.ceil (-s.re) + 1,
      by have := Nat.le_ceil (-s.re); push_cast; linarith, hs⟩⟩
  rw [← hU]
  exact isPreconnected_iUnion
    ⟨2, mem_iInter.mpr fun n ↦ ⟨by simp; linarith [Nat.cast_nonneg (α := ℝ) n], by norm_num⟩⟩
    fun n ↦ isPreconnected_re_gt_compl_one (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma hurwitzZetaPos_conj_of_ne_one {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 1) :
    hurwitzZetaPos x (starRingEnd ℂ s) = starRingEnd ℂ (hurwitzZetaPos x s) := by
  have hg_an : AnalyticOnNhd ℂ
      (fun z ↦ starRingEnd ℂ (hurwitzZetaPos x (starRingEnd ℂ z))) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦ (differentiableAt_conj_conj_iff.mpr <|
      differentiableAt_hurwitzZetaPos hx <|
        (map_ne_one_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hz).differentiableWithinAt)
      isOpen_compl_singleton
  have hf_an : AnalyticOnNhd ℂ (hurwitzZetaPos x) {1}ᶜ := DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (differentiableAt_hurwitzZetaPos hx hz).differentiableWithinAt)
    isOpen_compl_singleton
  have heq : Set.EqOn (fun z ↦ starRingEnd ℂ (hurwitzZetaPos x (starRingEnd ℂ z)))
      (hurwitzZetaPos x) {1}ᶜ := by
    refine hg_an.eqOn_of_preconnected_of_eventuallyEq hf_an isPreconnected_compl_one
      (by simp : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)) <| Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : 1 < (2 : ℂ).re))
        fun z hz ↦ ?_
    have hz1 : 1 < z.re := hz
    have hz' : 1 < (starRingEnd ℂ z).re := by simpa using hz1
    rw [(hasSum_hurwitzZetaPos_of_one_lt_re hx hz').tsum_eq.symm,
      (hasSum_hurwitzZetaPos_of_one_lt_re hx hz1).tsum_eq.symm, Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    have hpos : 0 < (n : ℝ) + x := by positivity
    have harg : (((n : ℝ) + x : ℝ) : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hpos.le]; exact Real.pi_ne_zero.symm
    have hcast : ((n : ℂ) + (x : ℂ)) = (((n : ℝ) + x : ℝ) : ℂ) := by push_cast; rfl
    rw [map_div₀, map_one, hcast, ← Complex.conj_cpow _ _ harg, Complex.conj_ofReal]
  have h := congrArg (starRingEnd ℂ) (heq hs)
  rwa [Complex.conj_conj] at h

private lemma hurwitzZeta_conj_one {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioc (0 : ℝ) 1) :
    starRingEnd ℂ (hurwitzZeta (x₀ : UnitAddCircle) 1) = hurwitzZeta (x₀ : UnitAddCircle) 1 := by
  let f : ℂ → ℂ := fun z ↦ hurwitzZeta (x₀ : UnitAddCircle) z - 1 / (z - 1) / Gammaℝ z
  have hf_lim : Tendsto (fun σ : ℝ ↦ f (σ : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (hurwitzZeta (x₀ : UnitAddCircle) 1)) :=
    (tendsto_hurwitzZeta_sub_one_div_nhds_one (x₀ : UnitAddCircle)).comp
      (Continuous.continuousWithinAt Complex.continuous_ofReal)
  have hf_conj : ∀ σ ∈ Set.Ioi (1 : ℝ), starRingEnd ℂ (f (σ : ℂ)) = f (σ : ℂ) := fun σ hσ ↦ by
    have hconj : starRingEnd ℂ (hurwitzZeta (x₀ : UnitAddCircle) (σ : ℂ)) =
        hurwitzZeta (x₀ : UnitAddCircle) (σ : ℂ) := by
      have h := hurwitzZetaPos_conj_of_ne_one hx₀.1 (ofReal_ne_one.mpr (ne_of_gt hσ))
      rw [hurwitzZetaPos_eq_hurwitzZeta hx₀, hurwitzZetaPos_eq_hurwitzZeta hx₀] at h
      simpa using h.symm
    have hgam : starRingEnd ℂ (Gammaℝ (σ : ℂ)) = Gammaℝ (σ : ℂ) := by
      rw [← Complex.Gammaℝ_conj, Complex.conj_ofReal]
    simp only [f, map_sub, map_div₀, map_one, hconj, hgam, Complex.conj_ofReal]
  exact tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp hf_lim) <|
    hf_lim.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun σ hσ ↦ (hf_conj σ hσ).symm)

/-- Schwarz reflection symmetry for $x > 0$ and all $s \in \mathbb{C}$:
$\zeta(\overline{s}, x) = \overline{\zeta(s, x)}$. -/
@[simp] theorem hurwitzZetaPos_conj {x : ℝ} (hx : 0 < x) (s : ℂ) :
    hurwitzZetaPos x (starRingEnd ℂ s) = starRingEnd ℂ (hurwitzZetaPos x s) := by
  rcases eq_or_ne s 1 with rfl | hs
  · rw [map_one, hurwitzZetaPos_eq_of_pos hx 1, map_sub,
      hurwitzZeta_conj_one (sub_natCeil_sub_one_mem_Ioc hx), map_sum]
    exact congrArg (_ - ·) <| Finset.sum_congr rfl fun _ _ ↦ by
      rw [cpow_neg_one, map_inv₀, Complex.conj_ofReal]
  · exact hurwitzZetaPos_conj_of_ne_one hx hs

end DefinitionAndBasics

section EulerMaclaurin

private noncomputable def bernoulliFractBound (M : ℕ) : ℝ :=
  max 1 (sSup ((fun u : ℝ ↦ |bernoulliFun M u|) '' Set.Icc 0 1))

private lemma bernoulliFractBound_pos (M : ℕ) : 0 < bernoulliFractBound M :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma abs_bernoulliFun_fract_le (M : ℕ) (t : ℝ) :
    |bernoulliFun M (Int.fract t)| ≤ bernoulliFractBound M :=
  (le_csSup (isCompact_Icc.bddAbove_image
    (continuous_abs.comp (continuous_bernoulliFun M)).continuousOn)
    ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩).trans (le_max_right _ _)

private lemma norm_bernoulliFun_fract_le (M : ℕ) (t : ℝ) :
    ‖(bernoulliFun M (Int.fract t) : ℂ)‖ ≤ bernoulliFractBound M := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_bernoulliFun_fract_le M t

private lemma integrableOn_Ioi_add_rpow {x : ℝ} (hx : 0 < x) {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ ↦ (t + x) ^ (-p)) (Set.Ioi 0) := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (t + x) ^ (1 - p) / (1 - p)) ((t + x) ^ (-p)) t := fun t ht ↦ by
    have hpos : 0 < t + x := by linarith [mem_Ici.mp ht]
    have hinner : HasDerivAt (fun y : ℝ ↦ y + x) 1 t := by
      simpa using (hasDerivAt_id t).add_const x
    convert (hinner.rpow_const (Or.inl hpos.ne') (p := 1 - p)).div_const (1 - p) using 1
    simp only [show (1 - p) - 1 = -p by ring]; field_simp [(by linarith : 1 - p ≠ 0)]
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun t ht ↦ Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _) <| by
      simpa [neg_sub] using ((tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := x)))).div_const (1 - p)

private lemma aestronglyMeasurable_bernoulliFract (M : ℕ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (bernoulliFun M (Int.fract t) : ℂ))
      (volume.restrict (Set.Ioi 0)) :=
  (Complex.continuous_ofReal.comp (continuous_bernoulliFun M)).measurable.comp
    measurable_fract |>.aestronglyMeasurable

private lemma continuousOn_ofReal_add_cpow {x : ℝ} (hx : 0 < x) (z : ℂ) :
    ContinuousOn (fun t : ℝ ↦ ((t + x : ℝ) : ℂ) ^ z) (Set.Ici 0) :=
  ContinuousOn.cpow_const
    (Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).continuousOn
    fun t ht ↦ Complex.mem_slitPlane_iff.mpr
      (Or.inl (by simpa using add_pos_of_nonneg_of_pos (mem_Ici.mp ht) hx))

private lemma re_dist_lt_of_mem_ball {z z₀ : ℂ} {ε : ℝ} (hz : z ∈ Metric.ball z₀ ε) :
    |z.re - z₀.re| < ε := by
  have h := Complex.abs_re_le_norm (z - z₀)
  rw [Complex.sub_re, ← dist_eq_norm] at h
  exact lt_of_le_of_lt h (Metric.mem_ball.mp hz)

private lemma integrableOn_Ioi_bernoulli_mul_cpow {M : ℕ} {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : 1 < z.re) :
    IntegrableOn (fun t : ℝ ↦
      (bernoulliFun M (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-z)) (Set.Ioi 0) := by
  have hmeas := (aestronglyMeasurable_bernoulliFract M).mul
    (((continuousOn_ofReal_add_cpow hx (-z)).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi)
  refine Integrable.mono' ((integrableOn_Ioi_add_rpow hx hz).const_mul (bernoulliFractBound M))
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hpos : 0 < t + x := add_pos (mem_Ioi.mp ht) hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  exact mul_le_mul_of_nonneg_right (norm_bernoulliFun_fract_le M t) (Real.rpow_nonneg hpos.le _)

private lemma tendsto_integral_Ioi_bernoulli (M : ℕ) {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : 1 < z.re) :
    Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..(N : ℝ),
        (bernoulliFun M (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-z)) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        (bernoulliFun M (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-z))) :=
  intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_Ioi_bernoulli_mul_cpow hx hz) tendsto_natCast_atTop_atTop

private lemma ae_fract_eq_sub_nat (n : ℕ) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (n : ℝ) ((n + 1 : ℕ) : ℝ) → Int.fract t = t - n := by
  filter_upwards [show ∀ᵐ t ∂(volume : Measure ℝ), t ≠ ((n + 1 : ℕ) : ℝ) by rw [ae_iff]; simp]
    with t hne ht
  rw [uIoc_of_le (by push_cast; linarith)] at ht
  have hlt : t < (n : ℝ) + 1 := by
    have hle' := ht.2; push_cast at hle' hne; exact lt_of_le_of_ne hle' hne
  rw [Int.fract, Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht.1.le, by exact_mod_cast hlt⟩,
    Int.cast_natCast]

private lemma intervalIntegral_bernoulliFract_eq (M n : ℕ) (f : ℝ → ℂ) :
    (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (bernoulliFun M (Int.fract t) : ℂ) * f t) =
      ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (bernoulliFun M (t - n) : ℂ) * f t :=
  intervalIntegral.integral_congr_ae <| (ae_fract_eq_sub_nat n).mono fun _ h ht ↦ by rw [h ht]

private lemma uIcc_nat_succ_subset_Ici (n : ℕ) :
    uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Ici 0 := fun _ ht ↦ by
  rw [uIcc_of_le (by push_cast; linarith)] at ht
  exact (Nat.cast_nonneg (α := ℝ) n).trans ht.1

private lemma intervalIntegrable_bernoulliFract_mul_cpow (M : ℕ) {x : ℝ} (hx : 0 < x) (z : ℂ)
    (n : ℕ) :
    IntervalIntegrable
      (fun t : ℝ ↦ (bernoulliFun M (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-z))
      volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (bernoulliFun M (t - n) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-z))
      (uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    (Complex.continuous_ofReal.comp
      ((continuous_bernoulliFun M).comp (continuous_id.sub continuous_const))).continuousOn.mul
      ((continuousOn_ofReal_add_cpow hx (-z)).mono (uIcc_nat_succ_subset_Ici n))
  refine hcont.intervalIntegrable.congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  exact (ae_fract_eq_sub_nat n).mono fun _ h ht ↦ by simp only [h ht]

private lemma intervalIntegrable_bernoulliFract_mul_cpow_zero (M : ℕ) {x : ℝ} (hx : 0 < x)
    (z : ℂ) (N : ℕ) :
    IntervalIntegrable
      (fun t : ℝ ↦ (bernoulliFun M (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-z))
      volume (0 : ℝ) (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih => exact ih.trans (intervalIntegrable_bernoulliFract_mul_cpow M hx z N)

private lemma hasDerivAt_ofReal_add_cpow {x : ℝ} (hx : 0 < x) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u : ℝ ↦ ((u + x : ℝ) : ℂ) ^ z) (z * ((t + x : ℝ) : ℂ) ^ (z - 1)) t := by
  have hmem : ((t : ℂ) + (x : ℂ)) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using add_pos_of_nonneg_of_pos ht hx))
  convert (((hasDerivAt_id (t : ℂ)).add_const (x : ℂ)).cpow_const hmem (c := z)).comp_ofReal
    using 1 <;> simp [ofReal_add]

private lemma eulerMaclaurin_base_step {x : ℝ} (hx : 0 < x) {s : ℂ} (hs1 : s ≠ 1) (n : ℕ) :
    ((n + x : ℝ) : ℂ) ^ (-s) =
      ((((n : ℝ) + x : ℝ) : ℂ) ^ (1 - s) - ((((n + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ (1 - s)) /
          (s - 1) +
        (1 / 2 : ℂ) *
          ((((n : ℝ) + x : ℝ) : ℂ) ^ (-s) - ((((n + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ (-s)) -
        s * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          (bernoulliFun 1 (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-(s + 1)) := by
  have hsub := uIcc_nat_succ_subset_Ici n
  let u : ℝ → ℂ := fun t ↦ (bernoulliFun 1 (t - n) : ℂ)
  let v : ℝ → ℂ := fun t ↦ ((t + x : ℝ) : ℂ) ^ (-s)
  let v' : ℝ → ℂ := fun t ↦ (-s) * ((t + x : ℝ) : ℂ) ^ (-(s + 1))
  have hu : ∀ t ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt u 1 t := fun t _ ↦ by
    simpa [u, bernoulliFun_one] using
      (((hasDerivAt_id t).sub_const (n : ℝ)).sub_const (1 / 2 : ℝ)).ofReal_comp
  have hv : ∀ t ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ), HasDerivAt v (v' t) t := fun t ht ↦ by
    convert hasDerivAt_ofReal_add_cpow hx (-s) (hsub ht) using 1
    simp [v', show -s - 1 = -(s + 1) by ring]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv intervalIntegrable_const
    ((continuousOn_const.mul ((continuousOn_ofReal_add_cpow hx _).mono hsub)).intervalIntegrable)
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hint_v : (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), v t) =
      ((((n : ℝ) + x : ℝ) : ℂ) ^ (1 - s) - ((((n + 1 : ℕ) : ℝ) + x : ℝ) : ℂ) ^ (1 - s)) /
        (s - 1) := by
    have hF : ∀ t ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun y : ℝ ↦ ((y + x : ℝ) : ℂ) ^ (1 - s) / (1 - s)) (v t) t := fun t ht ↦ by
      convert (hasDerivAt_ofReal_add_cpow hx (1 - s) (hsub ht)).div_const (1 - s) using 1
      simp [v, show (1 - s) - 1 = -s by ring]; field_simp [h1s]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuousOn_ofReal_add_cpow hx _).mono hsub).intervalIntegrable]
    field_simp [h1s, hs1']; ring
  have hLHS : (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), u t * v' t) =
      (-s) * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        (bernoulliFun 1 (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-(s + 1)) := by
    rw [intervalIntegral_bernoulliFract_eq 1 n (fun t ↦ ((t + x : ℝ) : ℂ) ^ (-(s + 1))),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [u, v']; ring
  have hu_n : u (n : ℝ) = -(1 / 2 : ℂ) := by simp [u, bernoulliFun_one]
  have hu_succ : u ((n + 1 : ℕ) : ℝ) = (1 / 2 : ℂ) := by simp [u, bernoulliFun_one]; norm_num
  simp_rw [one_mul] at hibp; rw [hLHS, hu_succ, hu_n, hint_v] at hibp; simp only [v] at hibp
  linear_combination -hibp

private lemma eulerMaclaurin_base_fin (N : ℕ) {x : ℝ} (hx : 0 < x) {s : ℂ} (hs1 : s ≠ 1) :
    (∑ n ∈ Finset.range N, ((n + x : ℝ) : ℂ) ^ (-s)) =
      ((x : ℂ) ^ (1 - s) - ((N + x : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        (1 / 2 : ℂ) * ((x : ℂ) ^ (-s) - ((N + x : ℝ) : ℂ) ^ (-s)) -
        s * ∫ t in (0 : ℝ)..(N : ℝ),
          (bernoulliFun 1 (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-(s + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep := eulerMaclaurin_base_step hx hs1 N
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_bernoulliFract_mul_cpow_zero 1 hx (s + 1) N)
      (intervalIntegrable_bernoulliFract_mul_cpow 1 hx (s + 1) N)
    rw [Finset.sum_range_succ, ih]
    rw [show (((N + 1 : ℕ) : ℝ) + x) = (N : ℝ) + 1 + x by push_cast; ring] at hstep ⊢
    rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by push_cast; ring] at hstep hsplit ⊢
    linear_combination hstep - s * hsplit

private lemma eulerMaclaurin_step_unit (M : ℕ) (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) (s : ℂ)
    (N : ℕ) :
    (∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ),
        (bernoulliFun M (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-(s + M))) =
      ((_root_.bernoulli (M + 1) : ℚ) : ℂ) / ((M + 1 : ℕ) : ℂ) *
          ((((N + 1 : ℕ) + x : ℝ) : ℂ) ^ (-(s + M)) - ((N + x : ℝ) : ℂ) ^ (-(s + M))) +
        (s + (M : ℂ)) / ((M + 1 : ℕ) : ℂ) *
          ∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ),
            (bernoulliFun (M + 1) (Int.fract t) : ℂ) *
              ((t + x : ℝ) : ℂ) ^ (-(s + (M + 1 : ℕ))) := by
  have hsub := uIcc_nat_succ_subset_Ici N
  let u : ℝ → ℂ := fun t ↦ (bernoulliFun (M + 1) (t - N) : ℂ) / ((M + 1 : ℕ) : ℂ)
  let u' : ℝ → ℂ := fun t ↦ (bernoulliFun M (t - N) : ℂ)
  let v : ℝ → ℂ := fun t ↦ ((t + x : ℝ) : ℂ) ^ (-(s + M))
  let v' : ℝ → ℂ := fun t ↦ -(s + (M : ℂ)) * ((t + x : ℝ) : ℂ) ^ (-(s + (M + 1 : ℕ)))
  have hu : ∀ t ∈ uIcc (N : ℝ) ((N + 1 : ℕ) : ℝ), HasDerivAt u (u' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ bernoulliFun (M + 1) (y - N) / ((M + 1 : ℕ) : ℝ))
        (bernoulliFun M (t - N)) t := by
      simpa only [Function.comp_def, id_eq, mul_one, Nat.cast_add, Nat.cast_one] using
        (antideriv_bernoulliFun M (t - N)).comp t ((hasDerivAt_id t).sub_const _)
    simpa [u, u', ofReal_div] using h1.ofReal_comp
  have hv : ∀ t ∈ uIcc (N : ℝ) ((N + 1 : ℕ) : ℝ), HasDerivAt v (v' t) t := fun t ht ↦ by
    convert hasDerivAt_ofReal_add_cpow hx (-(s + M)) (hsub ht) using 1
    simp only [v']; congr 2; push_cast; ring
  have hu'_int : IntervalIntegrable u' volume (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
    (Complex.continuous_ofReal.comp ((continuous_bernoulliFun M).comp
      (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hv'_int : IntervalIntegrable v' volume (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
    (continuousOn_const.mul ((continuousOn_ofReal_add_cpow hx _).mono hsub)).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have huN : u (N : ℝ) = ((_root_.bernoulli (M + 1) : ℚ) : ℂ) / ((M + 1 : ℕ) : ℂ) := by
    simp [u, bernoulliFun_eval_zero]
  have huN1 : u ((N + 1 : ℕ) : ℝ) =
      ((_root_.bernoulli (M + 1) : ℚ) : ℂ) / ((M + 1 : ℕ) : ℂ) := by
    simp [u, bernoulliFun_endpoints_eq_of_ne_one (by omega : M + 1 ≠ 1), bernoulliFun_eval_zero]
  have hRHS_int : (∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ), u t * v' t) =
      -((s + (M : ℂ)) / ((M + 1 : ℕ) : ℂ)) * ∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ),
        (bernoulliFun (M + 1) (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-(s + (M + 1 : ℕ))) := by
    rw [intervalIntegral_bernoulliFract_eq (M + 1) N
      (fun t ↦ ((t + x : ℝ) : ℂ) ^ (-(s + (M + 1 : ℕ)))), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [u, v']; ring
  linear_combination (intervalIntegral_bernoulliFract_eq M N v) + hibp - hRHS_int +
    congrArg (· * v ((N + 1 : ℕ) : ℝ)) huN1 - congrArg (· * v (N : ℝ)) huN

private lemma eulerMaclaurin_step_fin (M : ℕ) (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) (s : ℂ) (N : ℕ) :
    (∫ t in (0 : ℝ)..(N : ℝ),
        (bernoulliFun M (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-(s + M))) =
      ((_root_.bernoulli (M + 1) : ℚ) : ℂ) / ((M + 1 : ℕ) : ℂ) *
          (((N + x : ℝ) : ℂ) ^ (-(s + M)) - (x : ℂ) ^ (-(s + M))) +
        (s + (M : ℂ)) / ((M + 1 : ℕ) : ℂ) *
          ∫ t in (0 : ℝ)..(N : ℝ),
            (bernoulliFun (M + 1) (Int.fract t) : ℂ) *
              ((t + x : ℝ) : ℂ) ^ (-(s + (M + 1 : ℕ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_bernoulliFract_mul_cpow_zero M hx (s + M) N)
      (intervalIntegrable_bernoulliFract_mul_cpow M hx (s + M) N)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_bernoulliFract_mul_cpow_zero (M + 1) hx (s + (M + 1 : ℕ)) N)
      (intervalIntegrable_bernoulliFract_mul_cpow (M + 1) hx (s + (M + 1 : ℕ)) N)
    rw [← hsplit1, ← hsplit2, ih, eulerMaclaurin_step_unit M hM hx s N]; push_cast; ring

private lemma tendsto_natCast_add_cpow_zero {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun N : ℕ ↦ ((N + x : ℝ) : ℂ) ^ z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero,
    show (fun N : ℕ ↦ ‖((N + x : ℝ) : ℂ) ^ z‖) = fun N : ℕ ↦ ((N : ℝ) + x) ^ z.re from
      funext fun N ↦ Complex.norm_cpow_eq_rpow_re_of_pos (by positivity) z]
  simpa [Function.comp_def, neg_neg] using (tendsto_rpow_neg_atTop (by linarith : 0 < -z.re)).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := x)))

private lemma eulerMaclaurin_step_Ioi {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hsre : (1 : ℝ) - (M : ℝ) < s.re) :
    (∫ t in Set.Ioi (0 : ℝ),
        (bernoulliFun M (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-(s + M))) =
      -((_root_.bernoulli (M + 1) : ℚ) : ℂ) / ((M + 1 : ℕ) : ℂ) * (x : ℂ) ^ (-(s + M)) +
        (s + (M : ℂ)) / ((M + 1 : ℕ) : ℂ) *
          ∫ t in Set.Ioi (0 : ℝ),
            (bernoulliFun (M + 1) (Int.fract t) : ℂ) *
              ((t + x : ℝ) : ℂ) ^ (-(s + (M + 1 : ℕ))) := by
  have hL := (tendsto_integral_Ioi_bernoulli M hx (by simp; linarith : 1 < (s + M).re)).congr
    (fun N ↦ eulerMaclaurin_step_fin M hM hx s N)
  have hR := (((tendsto_natCast_add_cpow_zero hx (by simp; linarith : (-(s + M)).re < 0)).sub
    (tendsto_const_nhds (x := (x : ℂ) ^ (-(s + M))))).const_mul
      (((_root_.bernoulli (M + 1) : ℚ) : ℂ) / ((M + 1 : ℕ) : ℂ))).add
    ((tendsto_integral_Ioi_bernoulli (M + 1) hx
      (by simp; linarith : 1 < (s + (M + 1 : ℕ)).re)).const_mul
        ((s + (M : ℂ)) / ((M + 1 : ℕ) : ℂ)))
  exact tendsto_nhds_unique hL (by convert hR using 2; ring)

private noncomputable def eulerMaclaurinRHS (M : ℕ) (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * (x : ℂ) ^ (-s) +
    ∑ r ∈ Finset.Ico 1 M,
      ((_root_.bernoulli (r + 1) : ℚ) : ℂ) / ((r + 1).factorial : ℂ) *
        (∏ j ∈ Finset.range r, (s + j)) * (x : ℂ) ^ (-(s + r)) -
    (∏ j ∈ Finset.range M, (s + j)) / (M.factorial : ℂ) *
      ∫ t in Set.Ioi (0 : ℝ),
        (bernoulliFun M (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-(s + M))

private lemma hurwitzZetaPos_eq_eulerMaclaurinRHS_of_one_lt_re {M : ℕ} (hM : 1 ≤ M) {x : ℝ}
    (hx : 0 < x) {s : ℂ} (hs : 1 < s.re) :
    hurwitzZetaPos x s = eulerMaclaurinRHS M x s := by
  induction M, hM using Nat.le_induction with
  | base =>
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    have hsum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((n + x : ℝ) : ℂ) ^ (-s)) atTop
        (𝓝 (hurwitzZetaPos x s)) :=
      (hasSum_hurwitzZetaPos_of_one_lt_re hx hs).tendsto_sum_nat.congr fun N ↦
        Finset.sum_congr rfl fun n _ ↦ by rw [one_div, cpow_neg]; congr 2; push_cast; ring
    have hR := ((((tendsto_const_nhds (x := (x : ℂ) ^ (1 - s))).sub
      (tendsto_natCast_add_cpow_zero hx (by simp; linarith : (1 - s).re < 0))).div_const
        (s - 1)).add (((tendsto_const_nhds (x := (x : ℂ) ^ (-s))).sub
          (tendsto_natCast_add_cpow_zero hx (by simp; linarith : (-s).re < 0))).const_mul
            (1 / 2 : ℂ))).sub
      ((tendsto_integral_Ioi_bernoulli 1 hx (by simp; linarith : 1 < (s + 1).re)).const_mul s)
    exact tendsto_nhds_unique hsum
      ((by convert hR using 2; simp [eulerMaclaurinRHS] : Tendsto _ atTop _).congr
        fun N ↦ (eulerMaclaurin_base_fin N hx hs1).symm)
  | succ M hM ih =>
    rw [ih]
    have hstep := eulerMaclaurin_step_Ioi hM hx (by linarith : (1 : ℝ) - (M : ℝ) < s.re)
    simp only [eulerMaclaurinRHS]
    rw [hstep, Finset.sum_Ico_succ_top hM, Finset.prod_range_succ, Nat.factorial_succ]
    have hMfac : (M.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero M
    have hM1 : ((M + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
    rw [show (((M + 1) * M.factorial : ℕ) : ℂ) = ((M + 1 : ℕ) : ℂ) * (M.factorial : ℂ) by
      push_cast; rfl]
    field_simp [hMfac, hM1]
    rw [show ((M + 1 : ℕ) : ℂ) = (M : ℂ) + 1 by push_cast; ring]; ring

private lemma differentiableAt_eulerMaclaurinIntegral (M : ℕ) {x : ℝ} (hx : 0 < x) {s₀ : ℂ}
    (hs₀ : (1 : ℝ) - (M : ℝ) < s₀.re) :
    DifferentiableAt ℂ (fun s : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ),
      (bernoulliFun M (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-(s + M))) s₀ := by
  let δ : ℝ := (s₀.re - (1 - (M : ℝ))) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let ε : ℝ := δ / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let F : ℂ → ℝ → ℂ := fun s t ↦
    (bernoulliFun M (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-(s + M))
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    -((Real.log (t + x) : ℂ) * (bernoulliFun M (Int.fract t) : ℂ) *
      ((t + x : ℝ) : ℂ) ^ (-(s + M)))
  let C : ℝ := bernoulliFractBound M * max (4 / δ) (|Real.log x| * x ^ (-(s₀.re + δ + M)))
  let bound : ℝ → ℝ := fun t ↦ C * (t + x) ^ (-(1 + δ / 2))
  have hpow_meas : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ ↦ ((t + x : ℝ) : ℂ) ^ z)
      (volume.restrict (Set.Ioi 0)) := fun z ↦
    ((continuousOn_ofReal_add_cpow hx z).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi 0)) :=
    Filter.Eventually.of_forall fun s ↦
      (aestronglyMeasurable_bernoulliFract M).mul (hpow_meas (-(s + M)))
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi 0)) := by
    have hlog := Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
        fun t ht ↦ (add_pos (mem_Ioi.mp ht) hx).ne')
    exact ((hlog.aestronglyMeasurable measurableSet_Ioi).mul
      (aestronglyMeasurable_bernoulliFract M) |>.mul (hpow_meas (-(s₀ + M)))).neg
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ s ∈ Metric.ball s₀ ε,
      ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have hpos : 0 < t + x := add_pos (mem_Ioi.mp ht) hx
    have hre_dist := abs_lt.mp (re_dist_lt_of_mem_ball hs)
    have hs_lo : 1 + δ < s.re + (M : ℝ) := by dsimp [δ, ε] at *; linarith
    have hs_hi : s.re + (M : ℝ) ≤ s₀.re + δ + (M : ℝ) := by dsimp [ε] at *; linarith
    have hnorm : ‖F' s t‖ ≤
        bernoulliFractBound M * (|Real.log (t + x)| * (t + x) ^ (-(s.re + M))) := by
      dsimp [F']
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re, Complex.add_re,
        Complex.natCast_re, Complex.norm_real, Real.norm_eq_abs,
        mul_comm |Real.log (t + x)|, mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_bernoulliFun_fract_le M t) (by positivity)
    dsimp only [bound, C]; rw [mul_assoc]
    refine hnorm.trans (mul_le_mul_of_nonneg_left ?_ (bernoulliFractBound_pos M).le)
    rcases le_or_gt 1 (t + x) with hge1 | hlt1
    · have hpow_pos : 0 < (t + x) ^ (δ / 2) := Real.rpow_pos_of_pos hpos _
      have hlog_le : |Real.log (t + x)| ≤ (4 / δ) * (t + x) ^ (δ / 2) := by
        rw [abs_of_nonneg (Real.log_nonneg hge1), show Real.log (t + x) =
          (2 / δ) * Real.log ((t + x) ^ (δ / 2)) by rw [Real.log_rpow hpos]; field_simp [hδ.ne']]
        exact ((mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpow_pos)
          (by positivity)).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))).trans
            (mul_le_mul_of_nonneg_right (by gcongr; norm_num) hpow_pos.le)
      have hpow_le := Real.rpow_le_rpow_of_exponent_le hge1 (by linarith : -(s.re + M) ≤ -(1 + δ))
      refine ((mul_le_mul hlog_le hpow_le (Real.rpow_nonneg hpos.le _) (by positivity)).trans_eq
        (show ((4 / δ) * (t + x) ^ (δ / 2)) * (t + x) ^ (-(1 + δ)) =
            (4 / δ) * (t + x) ^ (-(1 + δ / 2)) by
          rw [mul_assoc, ← Real.rpow_add hpos]; congr 2; ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le _))
    · have hxt : x < t + x := by linarith [mem_Ioi.mp ht]
      have hlog_le : |Real.log (t + x)| ≤ |Real.log x| := by
        rw [abs_of_nonpos (Real.log_nonpos hpos.le hlt1.le),
          abs_of_nonpos (Real.log_nonpos hx.le (hxt.trans hlt1).le)]
        exact neg_le_neg (Real.log_le_log hx hxt.le)
      have hpow1 : (t + x) ^ (-(s.re + M)) ≤ x ^ (-(s.re + M)) := by
        rw [Real.rpow_neg hpos.le, Real.rpow_neg hx.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx _)
          (Real.rpow_le_rpow hx.le hxt.le (by linarith))
      have hpow2 := Real.rpow_le_rpow_of_exponent_ge hx (hxt.trans hlt1).le
        (by linarith : -(s₀.re + δ + M) ≤ -(s.re + M))
      have hone_le : 1 ≤ (t + x) ^ (-(1 + δ / 2)) := by
        rw [Real.rpow_neg hpos.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hpos _)).mpr
          (Real.rpow_le_one hpos.le hlt1.le (by linarith))
      refine ((mul_le_mul hlog_le (hpow1.trans hpow2) (Real.rpow_nonneg hpos.le _)
        (abs_nonneg _)).trans (le_mul_of_one_le_right (by positivity) hone_le)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hpos.le _))
  have hdiff : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ s ∈ Metric.ball s₀ ε,
      HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have hpos : 0 < t + x := add_pos (mem_Ioi.mp ht) hx
    have hc : ((t + x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
    exact ((((hasDerivAt_id s).add_const (M : ℂ)).neg.const_cpow (Or.inl hc)).const_mul
      (bernoulliFun M (Int.fract t) : ℂ)).congr_deriv
      (by simp only [F', id_eq, Pi.neg_apply]; rw [← Complex.ofReal_log hpos.le]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε)
    hF_meas (integrableOn_Ioi_bernoulli_mul_cpow hx (by simp; linarith)) hF'_meas hbound
    ((integrableOn_Ioi_add_rpow hx (by linarith : 1 < 1 + δ / 2)).const_mul C)
    hdiff).2.differentiableAt

private lemma differentiable_prod_range_add (r : ℕ) :
    Differentiable ℂ (fun w : ℂ ↦ ∏ j ∈ Finset.range r, (w + (j : ℂ))) := by
  induction r with
  | zero => simp [differentiable_const]
  | succ r ih => simp_rw [Finset.prod_range_succ]; exact ih.mul (differentiable_id.add_const _)

/-- Euler–Maclaurin analytic continuation of `HurwitzZeta.hurwitzZetaPos x s` of order $M \ge 1$
to $\{s \in \mathbb{C} : \mathrm{Re}(s) > 1 - M,\, s \neq 1\}$. -/
theorem hurwitzZetaPos_eulerMaclaurin {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x)
    {s : ℂ} (hsre : (1 : ℝ) - (M : ℝ) < s.re) (hs1 : s ≠ 1) :
    hurwitzZetaPos x s =
      (x : ℂ) ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * (x : ℂ) ^ (-s) +
        ∑ r ∈ Finset.Ico 1 M,
          ((_root_.bernoulli (r + 1) : ℚ) : ℂ) / ((r + 1).factorial : ℂ) *
            (∏ j ∈ Finset.range r, (s + j)) * (x : ℂ) ^ (-(s + r)) -
        (∏ j ∈ Finset.range M, (s + j)) / (M.factorial : ℂ) *
          ∫ t in Set.Ioi (0 : ℝ),
            (bernoulliFun M (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-(s + M)) := by
  let U : Set ℂ := {z : ℂ | (1 : ℝ) - (M : ℝ) < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hf_an : AnalyticOnNhd ℂ (hurwitzZetaPos x) U := DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (differentiableAt_hurwitzZetaPos hx hz.2).differentiableWithinAt) hU_open
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hg_an : AnalyticOnNhd ℂ (eulerMaclaurinRHS M x) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU_open
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (x : ℂ) ^ (1 - w) / (w - 1)) z :=
      ((differentiableAt_id.const_sub 1).const_cpow (Or.inl hxC)).div
        (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz.2)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 2 : ℂ) * (x : ℂ) ^ (-w)) z :=
      (differentiableAt_id.neg.const_cpow (Or.inl hxC)).const_mul (1 / 2 : ℂ)
    have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ ∑ r ∈ Finset.Ico 1 M,
        ((_root_.bernoulli (r + 1) : ℚ) : ℂ) / ((r + 1).factorial : ℂ) *
          (∏ j ∈ Finset.range r, (w + j)) * (x : ℂ) ^ (-(w + r))) z :=
      DifferentiableAt.fun_sum fun r _ ↦ (((differentiable_prod_range_add r) z).const_mul _).mul
        ((differentiableAt_id.add_const (r : ℂ)).neg.const_cpow (Or.inl hxC))
    have h4 : DifferentiableAt ℂ (fun w : ℂ ↦ (∏ j ∈ Finset.range M, (w + j)) /
          (M.factorial : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
            (bernoulliFun M (Int.fract t) : ℂ) * ((t + x : ℝ) : ℂ) ^ (-(w + M))) z :=
      (((differentiable_prod_range_add M) z).div_const (M.factorial : ℂ)).mul
        (differentiableAt_eulerMaclaurinIntegral M hx hz.1)
    exact ((h1.add h2).add h3).sub h4 |>.differentiableWithinAt
  have hev : hurwitzZetaPos x =ᶠ[𝓝 (2 : ℂ)] eulerMaclaurinRHS M x :=
    Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : 1 < (2 : ℂ).re))
      fun _ hz ↦ hurwitzZetaPos_eq_eulerMaclaurinRHS_of_one_lt_re hM hx hz
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an
    (isPreconnected_re_gt_compl_one (by linarith))
    ⟨by simp; linarith, by norm_num⟩ hev ⟨hsre, hs1⟩

private lemma prod_range_neg_nat_add_mul_factorial {n r : ℕ} (hr : r ≤ n) :
    (∏ j ∈ Finset.range r, (-(n : ℂ) + (j : ℂ))) * ((n - r).factorial : ℂ) =
      (-1 : ℂ) ^ r * (n.factorial : ℂ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ n := Nat.le_of_succ_le hr
    have hdiff : n - r = (n - (r + 1)) + 1 := by omega
    have hfac : ((n - r).factorial : ℂ) = ((n - r : ℕ) : ℂ) * ((n - (r + 1)).factorial : ℂ) := by
      conv_lhs => rw [hdiff, Nat.factorial_succ]
      push_cast [← hdiff]; ring
    have hneg : -(n : ℂ) + (r : ℂ) = -((n - r : ℕ) : ℂ) := by rw [Nat.cast_sub hr']; ring
    rw [Finset.prod_range_succ, mul_assoc, hneg, neg_mul, mul_neg, ← hfac, ih hr', pow_succ]; ring

/-- Value of `HurwitzZeta.hurwitzZetaPos x (-n)` at every non-positive integer $-n$
($n \in \mathbb{N}$) for all $x > 0$: $\zeta(-n, x) = -B_{n+1}(x) / (n + 1)$. -/
theorem hurwitzZetaPos_neg_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    hurwitzZetaPos x (-n) = -((bernoulliFun (n + 1) x : ℂ) / ((n : ℂ) + 1)) := by
  have hsre : (1 : ℝ) - ((n + 2 : ℕ) : ℝ) < (-(n : ℂ)).re := by push_cast; simp; linarith
  have hs1 : (-(n : ℂ)) ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hprod_zero : ∀ m : ℕ, n < m → (∏ j ∈ Finset.range m, (-(n : ℂ) + (j : ℂ))) = 0 :=
    fun m hm ↦ Finset.prod_eq_zero (Finset.mem_range.mpr hm) (by simp)
  rw [hurwitzZetaPos_eulerMaclaurin (by omega : 1 ≤ n + 2) hx hsre hs1,
    hprod_zero (n + 2) (by omega), zero_div, zero_mul, sub_zero]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hterm1 : (x : ℂ) ^ (1 - -(n : ℂ)) / (-(n : ℂ) - 1) =
      -((x : ℂ) ^ (n + 1) / ((n : ℂ) + 1)) := by
    rw [show 1 - -(n : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast]
    field_simp [hn1, (show (-(n : ℂ) - 1) ≠ 0 from fun h ↦ hn1 (by linear_combination -h))]; ring
  have hterm2 : (1 / 2 : ℂ) * (x : ℂ) ^ (-(-(n : ℂ))) = (1 / 2 : ℂ) * (x : ℂ) ^ n := by
    rw [neg_neg, cpow_natCast]
  have hsum_split : (∑ r ∈ Finset.Ico 1 (n + 2),
      ((_root_.bernoulli (r + 1) : ℚ) : ℂ) / ((r + 1).factorial : ℂ) *
        (∏ j ∈ Finset.range r, (-(n : ℂ) + (j : ℂ))) * (x : ℂ) ^ (-(-(n : ℂ) + r))) =
      ∑ r ∈ Finset.Ico 1 (n + 1),
        -((((n + 1).choose (r + 1) : ℕ) : ℂ) * ((_root_.bernoulli (r + 1) : ℚ) : ℂ) *
          (x : ℂ) ^ (n - r) / ((n : ℂ) + 1)) := by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), hprod_zero (n + 1) (by omega),
      mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2
    have hpow : (x : ℂ) ^ (-(-(n : ℂ) + (r : ℂ))) = (x : ℂ) ^ (n - r) := by
      rw [show -(-(n : ℂ) + (r : ℂ)) = ((n - r : ℕ) : ℂ) by rw [Nat.cast_sub hrn]; ring,
        cpow_natCast]
    have hchoose : (((n + 1).choose (r + 1) : ℕ) : ℂ) * ((r + 1).factorial : ℂ) *
        ((n - r).factorial : ℂ) = ((n + 1).factorial : ℂ) := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : r + 1 ≤ n + 1)
      rw [show (n + 1) - (r + 1) = n - r by omega] at this; exact_mod_cast this
    have hfac_n1 : ((n + 1).factorial : ℂ) = ((n : ℂ) + 1) * (n.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hcoeff : ((_root_.bernoulli (r + 1) : ℚ) : ℂ) / ((r + 1).factorial : ℂ) *
        (∏ j ∈ Finset.range r, (-(n : ℂ) + (j : ℂ))) =
        (-1 : ℂ) ^ r * (((n + 1).choose (r + 1) : ℕ) : ℂ) *
          ((_root_.bernoulli (r + 1) : ℚ) : ℂ) / ((n : ℂ) + 1) := by
      have hrfac : ((r + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r + 1)
      have hnrfac : ((n - r).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - r)
      rw [div_mul_eq_mul_div, div_eq_div_iff hrfac hn1]
      apply mul_right_cancel₀ hnrfac
      rw [show ((_root_.bernoulli (r + 1) : ℚ) : ℂ) *
          (∏ j ∈ Finset.range r, (-(n : ℂ) + (j : ℂ))) * ((n : ℂ) + 1) *
          ((n - r).factorial : ℂ) = ((_root_.bernoulli (r + 1) : ℚ) : ℂ) * ((n : ℂ) + 1) *
            ((∏ j ∈ Finset.range r, (-(n : ℂ) + (j : ℂ))) * ((n - r).factorial : ℂ)) by ring,
        prod_range_neg_nat_add_mul_factorial hrn,
        show ((_root_.bernoulli (r + 1) : ℚ) : ℂ) * ((n : ℂ) + 1) *
          ((-1 : ℂ) ^ r * (n.factorial : ℂ)) = (-1 : ℂ) ^ r *
            ((_root_.bernoulli (r + 1) : ℚ) : ℂ) * (((n : ℂ) + 1) * (n.factorial : ℂ)) by ring,
        ← hfac_n1, ← hchoose]; ring
    have hsign : (-1 : ℂ) ^ r * ((_root_.bernoulli (r + 1) : ℚ) : ℂ) =
        -((_root_.bernoulli (r + 1) : ℚ) : ℂ) := by
      rcases Nat.even_or_odd r with ⟨m, rfl⟩ | hodd
      · have hr1 : 1 ≤ m + m := (Finset.mem_Ico.mp hr).1
        simp [_root_.bernoulli_eq_zero_of_odd (n := m + m + 1) ⟨m, by omega⟩ (by omega)]
      · rw [hodd.neg_one_pow]; ring
    rw [hpow, hcoeff, show (-1 : ℂ) ^ r * (((n + 1).choose (r + 1) : ℕ) : ℂ) *
        ((_root_.bernoulli (r + 1) : ℚ) : ℂ) / ((n : ℂ) + 1) * (x : ℂ) ^ (n - r) =
      (((n + 1).choose (r + 1) : ℕ) : ℂ) *
        ((-1 : ℂ) ^ r * ((_root_.bernoulli (r + 1) : ℚ) : ℂ)) *
        (x : ℂ) ^ (n - r) / ((n : ℂ) + 1) by ring, hsign]; ring
  rw [hterm1, hterm2, hsum_split, show (bernoulliFun (n + 1) x : ℂ) =
      ∑ k ∈ Finset.range (n + 2), (((n + 1).choose k : ℕ) : ℂ) *
        ((_root_.bernoulli k : ℚ) : ℂ) * (x : ℂ) ^ (n + 1 - k) by
      rw [bernoulliFun_eq_sum_bernoulli]; push_cast; rfl,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hsum_shift : (∑ k ∈ Finset.range n, (((n + 1).choose (k + 2) : ℕ) : ℂ) *
      ((_root_.bernoulli (k + 2) : ℚ) : ℂ) * (x : ℂ) ^ (n + 1 - (k + 2))) =
      ∑ r ∈ Finset.Ico 1 (n + 1), (((n + 1).choose (r + 1) : ℕ) : ℂ) *
        ((_root_.bernoulli (r + 1) : ℚ) : ℂ) * (x : ℂ) ^ (n - r) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < n := Finset.mem_range.mp hk
    rw [show k + 2 = 1 + k + 1 by omega, show n + 1 - (1 + k + 1) = n - (1 + k) by omega]
  simp only [Nat.choose_zero_right, Nat.cast_one, _root_.bernoulli_zero, Rat.cast_one, one_mul,
    Nat.sub_zero, Nat.add_sub_cancel_right, add_div]
  simp_rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [← hsum_shift, show (((n + 1).choose 1 : ℕ) : ℂ) = (n : ℂ) + 1 by
      rw [Nat.choose_one_right]; push_cast; ring,
    show ((_root_.bernoulli 1 : ℚ) : ℂ) = -(1 / 2 : ℂ) by norm_num]
  set S : ℂ := ∑ k ∈ Finset.range n, (((n + 1).choose (k + 2) : ℕ) : ℂ) *
    ((_root_.bernoulli (k + 2) : ℚ) : ℂ) * (x : ℂ) ^ (n + 1 - (k + 2))
  field_simp [hn1]; ring

end EulerMaclaurin

section DerivativesAtOneSub

private lemma hasDerivAt_clm_comp_ofReal (L : ℂ →L[ℝ] ℝ) {f : ℂ → ℂ} {f' : ℂ} {y : ℝ}
    (hf : HasDerivAt f f' (y : ℂ)) : HasDerivAt (fun u : ℝ ↦ L (f (u : ℂ))) (L f') y := by
  convert (L.hasFDerivAt.comp y hf.comp_ofReal.hasFDerivAt).hasDerivAt using 1 <;> [rfl; simp]

/-- For every integer $k \ge 1$ and $x > 0$, the $s$-derivative $\partial_s \zeta(s, x)$ at
$s = 1 - k$ has imaginary part $0$. -/
theorem deriv_hurwitzZetaPos_one_sub_im_eq_zero {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    (deriv (hurwitzZetaPos x) (1 - (k : ℂ))).im = 0 := by
  let s₀ : ℝ := 1 - (k : ℝ)
  have hs₀C : (s₀ : ℂ) = 1 - (k : ℂ) := by push_cast [s₀]; rfl
  have hs1 : (s₀ : ℂ) ≠ 1 := by
    rw [hs₀C]
    exact fun h ↦ Nat.cast_ne_zero.mpr (by omega) (by linear_combination -h : (k : ℂ) = 0)
  have hd := hasDerivAt_clm_comp_ofReal Complex.imCLM
    (differentiableAt_hurwitzZetaPos hx hs1).hasDerivAt
  have him : (fun t : ℝ ↦ Complex.imCLM (hurwitzZetaPos x (t : ℂ))) = fun _ ↦ (0 : ℝ) :=
    funext fun t ↦ by
      have hc := hurwitzZetaPos_conj hx (t : ℂ); rw [Complex.conj_ofReal] at hc
      simpa [Complex.imCLM_apply] using Complex.conj_eq_iff_im.mp hc.symm
  rw [him] at hd; simpa [hs₀C, Complex.imCLM_apply] using hd.unique (hasDerivAt_const s₀ (0 : ℝ))

private noncomputable def complexBernoulliInvPow (M m : ℕ) (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (bernoulliFun M (Int.fract t) : ℂ) * (((t : ℂ) + z) ^ m)⁻¹

private noncomputable def realBernoulliInvPow (M m : ℕ) (y : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), bernoulliFun M (Int.fract t) * ((t + y) ^ m)⁻¹

private lemma integrableOn_Ioi_complexBernoulliInvPow (M : ℕ) {m : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ (bernoulliFun M (Int.fract t) : ℂ) * (((t : ℂ) + z) ^ m)⁻¹)
      (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (((t : ℂ) + z) ^ m)⁻¹) (Set.Ioi 0) :=
    ContinuousOn.inv₀ ((Complex.continuous_ofReal.continuousOn.add continuousOn_const).pow m)
      fun t ht ↦ pow_ne_zero m fun h0 ↦ by
        have := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
        linarith [mem_Ioi.mp ht]
  refine Integrable.mono'
    ((integrableOn_Ioi_add_rpow hz (Nat.one_lt_cast.mpr (by omega : 1 < m))).const_mul
      (bernoulliFractBound M))
    ((aestronglyMeasurable_bernoulliFract M).mul
      (hcont.aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hpos : 0 < t + z.re := add_pos (mem_Ioi.mp ht) hz
  have hpow : (t + z.re) ^ m ≤ ‖((t : ℂ) + z) ^ m‖ := by
    rw [norm_pow]
    exact pow_le_pow_left₀ hpos.le (by simpa using Complex.re_le_norm ((t : ℂ) + z)) m
  rw [norm_mul, norm_inv, Real.rpow_neg hpos.le, Real.rpow_natCast]
  exact mul_le_mul (norm_bernoulliFun_fract_le M t)
    (inv_anti₀ (pow_pos hpos m) hpow) (by positivity) (bernoulliFractBound_pos M).le

private lemma realBernoulliInvPow_eq_re (M m : ℕ) (hm : 2 ≤ m) {y : ℝ} (hy : 0 < y) :
    realBernoulliInvPow M m y = (complexBernoulliInvPow M m (y : ℂ)).re := by
  have hint := integrableOn_Ioi_complexBernoulliInvPow M hm (z := (y : ℂ)) (by simpa using hy)
  rw [realBernoulliInvPow, complexBernoulliInvPow, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  have hcast : ((t : ℂ) + (y : ℂ)) ^ m = ((((t + y) ^ m : ℝ) : ℂ)) := by push_cast; rfl
  simp only [Complex.reCLM_apply, hcast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private lemma hasDerivAt_complexBernoulliInvPow (M : ℕ) {m : ℕ} (hm : 2 ≤ m) {z₀ : ℂ}
    (hz₀ : 0 < z₀.re) :
    HasDerivAt (complexBernoulliInvPow M m)
      (-(m : ℂ) * complexBernoulliInvPow M (m + 1) z₀) z₀ := by
  let ε : ℝ := z₀.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let F : ℂ → ℝ → ℂ := fun z t ↦ (bernoulliFun M (Int.fract t) : ℂ) * (((t : ℂ) + z) ^ m)⁻¹
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    -(m : ℂ) * (bernoulliFun M (Int.fract t) : ℂ) * (((t : ℂ) + z) ^ (m + 1))⁻¹
  let bound : ℝ → ℝ := fun t ↦ (m : ℝ) * bernoulliFractBound M * (t + ε) ^ (-((m + 1 : ℕ) : ℝ))
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) :=
    Filter.Eventually.of_forall fun z ↦ (aestronglyMeasurable_bernoulliFract M).mul
      (((Complex.continuous_ofReal.add continuous_const).pow m).measurable.inv
        |>.aestronglyMeasurable)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi 0)) := by
    simpa [F', mul_assoc] using (integrableOn_Ioi_complexBernoulliInvPow M
      (by omega : 2 ≤ m + 1) hz₀).1.const_mul (-(m : ℂ))
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ z ∈ Metric.ball z₀ ε,
      ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have hre : ε < z.re := by
      have := (abs_lt.mp (re_dist_lt_of_mem_ball hz)).1; dsimp [ε] at *; linarith
    have hpos : 0 < t + ε := add_pos (mem_Ioi.mp ht) hε
    have hpow : (t + ε) ^ (m + 1) ≤ ‖((t : ℂ) + z) ^ (m + 1)‖ := by
      rw [norm_pow]; refine pow_le_pow_left₀ hpos.le ?_ (m + 1)
      exact (show t + ε ≤ ((t : ℂ) + z).re by simp; linarith).trans (Complex.re_le_norm _)
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast, norm_inv,
      Real.rpow_neg hpos.le, Real.rpow_natCast, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_bernoulliFun_fract_le M t) (inv_anti₀ (pow_pos hpos _) hpow)
        (by positivity) (bernoulliFractBound_pos M).le) (Nat.cast_nonneg m)
  have hdiff : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ z ∈ Metric.ball z₀ ε,
      HasDerivAt (F · t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have hre : 0 < z.re := by
      have := (abs_lt.mp (re_dist_lt_of_mem_ball hz)).1; dsimp [ε] at *; linarith
    have hne : (t : ℂ) + z ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
      linarith [mem_Ioi.mp ht]
    have hmul := ((((hasDerivAt_id z).const_add (t : ℂ)).fun_pow m).fun_inv
      (pow_ne_zero m hne)).const_mul (bernoulliFun M (Int.fract t) : ℂ)
    convert hmul using 1
    · rfl
    · simp only [id_eq, F']
      rw [show (((t : ℂ) + z) ^ (m + 1))⁻¹ = ((t : ℂ) + z) ^ (m - 1) / (((t : ℂ) + z) ^ m) ^ 2 by
        rw [inv_eq_one_div, div_eq_div_iff (pow_ne_zero (m + 1) hne)
          (pow_ne_zero 2 (pow_ne_zero m hne)), one_mul, ← pow_mul, ← pow_add,
          show m - 1 + (m + 1) = m * 2 by omega]]; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hε)
    hF_meas (integrableOn_Ioi_complexBernoulliInvPow M hm hz₀) hF'_meas hbound
    ((integrableOn_Ioi_add_rpow hε (Nat.one_lt_cast.mpr (by omega : 1 < m + 1))).const_mul _)
    hdiff).2
  rwa [← show -(m : ℂ) * complexBernoulliInvPow M (m + 1) z₀ = ∫ t in Set.Ioi 0, F' z₀ t from by
    dsimp [complexBernoulliInvPow, F']; rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)] at hd

private lemma contDiffOn_realBernoulliInvPow (M m : ℕ) (hm : 2 ≤ m) :
    ContDiffOn ℝ ⊤ (realBernoulliInvPow M m) (Set.Ioi 0) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have han : AnalyticOnNhd ℂ (complexBernoulliInvPow M m) U := DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hasDerivAt_complexBernoulliInvPow M hm
      hz).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)
  have hanR : AnalyticOnNhd ℝ (fun y : ℝ ↦ (complexBernoulliInvPow M m (y : ℂ)).re) (Set.Ioi 0) :=
    (Complex.reCLM.analyticOnNhd Set.univ).comp
      ((han.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticOnNhd (Set.Ioi 0))
        fun _ hy ↦ by simpa [U] using mem_Ioi.mp hy) fun _ _ ↦ mem_univ _
  exact (hanR.contDiffOn (uniqueDiffOn_Ioi 0)).congr fun _ hy ↦
    realBernoulliInvPow_eq_re M m hm (mem_Ioi.mp hy)

private lemma hasDerivAt_realBernoulliInvPow (M m : ℕ) (hm : 2 ≤ m) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (realBernoulliInvPow M m) (-(m : ℝ) * realBernoulliInvPow M (m + 1) y) y := by
  have hd := hasDerivAt_clm_comp_ofReal Complex.reCLM
    (hasDerivAt_complexBernoulliInvPow M hm (by simpa using hy : 0 < (y : ℂ).re))
  rw [Complex.reCLM_apply, show (-(m : ℂ) * complexBernoulliInvPow M (m + 1) (y : ℂ)).re =
      -(m : ℝ) * (complexBernoulliInvPow M (m + 1) (y : ℂ)).re by simp [Complex.mul_re],
    ← realBernoulliInvPow_eq_re M (m + 1) (by omega) hy] at hd
  exact hd.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy) fun _ hu ↦ realBernoulliInvPow_eq_re M m hm hu)

private lemma iteratedDeriv_realBernoulliInvPow (M m n : ℕ) (hm : 2 ≤ m) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (realBernoulliInvPow M m) x =
      (-1 : ℝ) ^ n * (∏ j ∈ Finset.range n, ((m + j : ℕ) : ℝ)) *
        realBernoulliInvPow M (m + n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (realBernoulliInvPow M m) =ᶠ[𝓝 x] fun y ↦ (-1 : ℝ) ^ n *
        (∏ j ∈ Finset.range n, ((m + j : ℕ) : ℝ)) * realBernoulliInvPow M (m + n) y :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun _ hy ↦ ih hy
    have hd := hasDerivAt_realBernoulliInvPow M (m + n) (by omega) hx
    rw [hev.deriv_eq, deriv_const_mul _ hd.differentiableAt, hd.deriv, Finset.prod_range_succ,
      pow_succ, show m + (n + 1) = (m + n) + 1 by omega]; push_cast; ring

private noncomputable def prodAdd (r : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range r, (s + (j : ℂ))

private lemma prodAdd_one_sub_mul_factorial {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k - 1) :
    prodAdd r (1 - (k : ℂ)) * ((k - 1 - r).factorial : ℂ) =
      (-1 : ℂ) ^ r * ((k - 1).factorial : ℂ) := by
  simpa only [prodAdd, show 1 - (k : ℂ) = -((k - 1 : ℕ) : ℂ) by rw [Nat.cast_sub hk]; ring] using
    prod_range_neg_nat_add_mul_factorial hr

private lemma prodAdd_k_eq {k : ℕ} (hk : 1 ≤ k) (s : ℂ) :
    prodAdd k s = prodAdd (k - 1) s * (s + ((k - 1 : ℕ) : ℂ)) := by
  conv_lhs => rw [prodAdd, show k = (k - 1) + 1 by omega, Finset.prod_range_succ]
  rfl

private lemma prodAdd_k_eval {k : ℕ} (hk : 1 ≤ k) : prodAdd k (1 - (k : ℂ)) = 0 := by
  rw [prodAdd_k_eq hk, show 1 - (k : ℂ) + ((k - 1 : ℕ) : ℂ) = 0 by rw [Nat.cast_sub hk]; ring,
    mul_zero]

private lemma hasDerivAt_prodAdd_succ_of_eq_zero {r : ℕ} {s₀ d : ℂ}
    (h0 : prodAdd r s₀ = 0) (hd : HasDerivAt (prodAdd r) d s₀) :
    HasDerivAt (prodAdd (r + 1)) (d * (s₀ + (r : ℂ))) s₀ := by
  rw [show prodAdd (r + 1) = fun s : ℂ ↦ prodAdd r s * (s + (r : ℂ)) from
    funext fun s ↦ Finset.prod_range_succ _ r]
  convert hd.fun_mul ((hasDerivAt_id s₀).add_const (r : ℂ)) using 1 <;>
    [rfl; simp only [id_eq, h0, zero_mul, add_zero]]

private lemma hasDerivAt_prodAdd_k {k : ℕ} (hk : 1 ≤ k) :
    HasDerivAt (prodAdd k) ((-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ)) (1 - (k : ℂ)) := by
  rw [show prodAdd k = fun s : ℂ ↦ prodAdd (k - 1) s * (s + ((k - 1 : ℕ) : ℂ)) from
    funext (prodAdd_k_eq hk)]
  have hd1 := ((differentiable_prod_range_add (k - 1)) (1 - (k : ℂ))).hasDerivAt
  have hzero : 1 - (k : ℂ) + ((k - 1 : ℕ) : ℂ) = 0 := by rw [Nat.cast_sub hk]; ring
  have hval := prodAdd_one_sub_mul_factorial hk (le_refl (k - 1))
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one] at hval
  convert hd1.fun_mul ((hasDerivAt_id (1 - (k : ℂ))).add_const ((k - 1 : ℕ) : ℂ)) using 1 <;>
    [rfl; (simp only [id_eq, hzero, mul_zero, zero_add, mul_one]; exact hval.symm)]

private lemma prodAdd_k1_eval {k : ℕ} (hk : 1 ≤ k) : prodAdd (k + 1) (1 - (k : ℂ)) = 0 := by
  rw [prodAdd, Finset.prod_range_succ]; exact mul_eq_zero_of_left (prodAdd_k_eval hk) _

private lemma prodAdd_k2_eval {k : ℕ} (hk : 1 ≤ k) : prodAdd (k + 2) (1 - (k : ℂ)) = 0 := by
  rw [prodAdd, Finset.prod_range_succ]; exact mul_eq_zero_of_left (prodAdd_k1_eval hk) _

private lemma hasDerivAt_prodAdd_k1 {k : ℕ} (hk : 1 ≤ k) :
    HasDerivAt (prodAdd (k + 1))
      ((-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ)) (1 - (k : ℂ)) := by
  convert hasDerivAt_prodAdd_succ_of_eq_zero (prodAdd_k_eval hk) (hasDerivAt_prodAdd_k hk)
    using 1; ring

private lemma hasDerivAt_prodAdd_k2 {k : ℕ} (hk : 1 ≤ k) :
    HasDerivAt (prodAdd (k + 2))
      (2 * (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ)) (1 - (k : ℂ)) := by
  convert hasDerivAt_prodAdd_succ_of_eq_zero (prodAdd_k1_eval hk) (hasDerivAt_prodAdd_k1 hk)
    using 1; push_cast; ring

private noncomputable def emTermCoeff (r : ℕ) : ℝ :=
  ((_root_.bernoulli (r + 1) : ℚ) : ℝ) / ((r + 1).factorial : ℝ)

private noncomputable def negOnePowFac (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ)

private noncomputable def derivSubTerm (k r : ℕ) (y : ℝ) : ℝ :=
  emTermCoeff r *
    ((deriv (prodAdd r) (1 - (k : ℂ))).re * y ^ (k - 1 - r) -
      (-1 : ℝ) ^ r * ((k - 1).factorial : ℝ) / ((k - 1 - r).factorial : ℝ) *
        (y ^ (k - 1 - r) * Real.log y))

private noncomputable def derivOneSubFormula (k : ℕ) (y : ℝ) : ℝ :=
  (y ^ k * Real.log y / (k : ℝ) - y ^ k / (k : ℝ) ^ 2) -
    (1 / 2 : ℝ) * (y ^ (k - 1) * Real.log y) + (∑ r ∈ Finset.Ico 1 k, derivSubTerm k r y) +
    emTermCoeff k * negOnePowFac k * y⁻¹ + emTermCoeff (k + 1) * negOnePowFac k * (y ^ 2)⁻¹ -
    (2 * negOnePowFac k / ((k + 2).factorial : ℝ)) * realBernoulliInvPow (k + 2) 3 y

private lemma emTermCoeff_ofReal (r : ℕ) :
    (emTermCoeff r : ℂ) = ((_root_.bernoulli (r + 1) : ℚ) : ℂ) / ((r + 1).factorial : ℂ) := by
  simp only [emTermCoeff, Complex.ofReal_div, Complex.ofReal_ratCast, Complex.ofReal_natCast]

private lemma negOnePowFac_ofReal (k : ℕ) :
    (negOnePowFac k : ℂ) = (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) := by
  simp only [negOnePowFac, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one, ofReal_natCast]

private lemma hasDerivAt_emVanishTerm {k r m : ℕ} {y : ℝ} (hy : 0 < y) {s₀ : ℂ}
    (hP0 : prodAdd r s₀ = 0) (hdP : HasDerivAt (prodAdd r) (negOnePowFac k : ℂ) s₀)
    (hexp : -(s₀ + (r : ℂ)) = -((m : ℕ) : ℂ)) :
    HasDerivAt (fun s : ℂ ↦ (emTermCoeff r : ℂ) * (prodAdd r s * (y : ℂ) ^ (-(s + r))))
      (((emTermCoeff r * negOnePowFac k * (y ^ m)⁻¹ : ℝ) : ℂ)) s₀ := by
  have hdY := ((hasDerivAt_id s₀).add_const (r : ℂ)).neg.const_cpow
    (Or.inl (ofReal_ne_zero.mpr hy.ne'))
  convert (hdP.fun_mul hdY).const_mul (emTermCoeff r : ℂ) using 1
  · rfl
  · simp only [id_eq, Pi.neg_apply, hP0, zero_mul, add_zero, hexp, cpow_neg, cpow_natCast]
    push_cast; ring

private lemma deriv_hurwitzZetaPos_one_sub_eq_formula {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    (deriv (hurwitzZetaPos y) (1 - (k : ℂ))).re = derivOneSubFormula k y := by
  let s₀ : ℂ := 1 - (k : ℂ)
  have hs₀U : s₀ ∈ {z : ℂ | (1 : ℝ) - ((k + 2 : ℕ) : ℝ) < z.re ∧ z ≠ 1} :=
    ⟨by simp only [s₀, Complex.sub_re, Complex.one_re, Complex.natCast_re]; push_cast; linarith,
      fun h ↦ Nat.cast_ne_zero.mpr (by omega) (by linear_combination -h : (k : ℂ) = 0)⟩
  have hev : hurwitzZetaPos y =ᶠ[𝓝 s₀] eulerMaclaurinRHS (k + 2) y := Filter.eventuallyEq_of_mem
    (((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton).mem_nhds
      hs₀U) fun z hz ↦ hurwitzZetaPos_eulerMaclaurin (by omega : 1 ≤ k + 2) hy hz.1 hz.2
  rw [hev.deriv_eq]
  have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hlog : Complex.log (y : ℂ) = (Real.log y : ℂ) := (Complex.ofReal_log hy.le).symm
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : HasDerivAt (fun s : ℂ ↦ (y : ℂ) ^ (1 - s) / (s - 1))
      (((y ^ k * Real.log y / (k : ℝ) - y ^ k / (k : ℝ) ^ 2 : ℝ) : ℂ)) s₀ := by
    convert (((hasDerivAt_id s₀).const_sub 1).const_cpow (Or.inl hyC)).fun_div
      ((hasDerivAt_id s₀).sub_const 1)
      (show s₀ - 1 ≠ 0 by simp only [s₀]; intro h; apply hkC; linear_combination -h) using 1
    · rfl
    · simp only [id_eq]; rw [show 1 - s₀ = (k : ℂ) by dsimp [s₀]; ring,
        show s₀ - 1 = -(k : ℂ) by dsimp [s₀]; ring, cpow_natCast, hlog]
      push_cast; field_simp [hkC]
  have hd2 : HasDerivAt (fun s : ℂ ↦ (1 / 2 : ℂ) * (y : ℂ) ^ (-s))
      (((-(1 / 2 : ℝ) * (y ^ (k - 1) * Real.log y) : ℝ) : ℂ)) s₀ := by
    convert ((hasDerivAt_id s₀).neg.const_cpow (Or.inl hyC)).const_mul (1 / 2 : ℂ) using 1
    · rfl
    · simp only [id_eq, Pi.neg_apply]
      rw [show -s₀ = ((k - 1 : ℕ) : ℂ) by dsimp [s₀]; rw [Nat.cast_sub hk]; ring,
        cpow_natCast, hlog]; push_cast; ring
  have hd3_lt : ∀ r ∈ Finset.Ico 1 k, HasDerivAt
      (fun s : ℂ ↦ (emTermCoeff r : ℂ) * (prodAdd r s * (y : ℂ) ^ (-(s + r))))
      ((emTermCoeff r : ℂ) * (((y ^ (k - 1 - r) : ℝ) : ℂ) * deriv (prodAdd r) s₀ -
        (((-1 : ℝ) ^ r * ((k - 1).factorial : ℝ) / ((k - 1 - r).factorial : ℝ) *
          (y ^ (k - 1 - r) * Real.log y) : ℝ) : ℂ))) s₀ := fun r hr ↦ by
    have hrk : r ≤ k - 1 := by have := (Finset.mem_Ico.mp hr).2; omega
    have hdP : HasDerivAt (prodAdd r) (deriv (prodAdd r) s₀) s₀ :=
      ((differentiable_prod_range_add r) s₀).hasDerivAt
    have hdY := ((hasDerivAt_id s₀).add_const (r : ℂ)).neg.const_cpow (Or.inl hyC)
    convert (hdP.fun_mul hdY).const_mul (emTermCoeff r : ℂ) using 1
    · rfl
    · simp only [id_eq, Pi.neg_apply]
      have hfac : ((k - 1 - r).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hPval : prodAdd r s₀ =
          (-1 : ℂ) ^ r * ((k - 1).factorial : ℂ) / ((k - 1 - r).factorial : ℂ) :=
        (eq_div_iff hfac).mpr (prodAdd_one_sub_mul_factorial hk hrk)
      rw [show -(s₀ + (r : ℂ)) = ((k - 1 - r : ℕ) : ℂ) by
          dsimp [s₀]; rw [Nat.cast_sub hrk, Nat.cast_sub hk]; ring,
        cpow_natCast, hlog, hPval]; push_cast; ring
  have hd3_k := hasDerivAt_emVanishTerm (m := 1) (s₀ := s₀) hy (prodAdd_k_eval hk)
    (by simpa only [negOnePowFac_ofReal] using hasDerivAt_prodAdd_k hk) (by dsimp [s₀]; ring)
  have hd3_k1 := hasDerivAt_emVanishTerm (m := 2) (s₀ := s₀) hy (prodAdd_k1_eval hk)
    (by simpa only [negOnePowFac_ofReal] using hasDerivAt_prodAdd_k1 hk)
    (by dsimp [s₀]; push_cast; ring)
  have hd3 := ((HasDerivAt.fun_sum hd3_lt).fun_add hd3_k).fun_add hd3_k1
  have hd4 : HasDerivAt (fun s : ℂ ↦ prodAdd (k + 2) s / ((k + 2).factorial : ℂ) *
      ∫ t in Set.Ioi (0 : ℝ), (bernoulliFun (k + 2) (Int.fract t) : ℂ) *
        ((t + y : ℝ) : ℂ) ^ (-(s + (k + 2 : ℕ))))
      (((2 * negOnePowFac k / ((k + 2).factorial : ℝ) : ℝ) : ℂ) *
        complexBernoulliInvPow (k + 2) 3 (y : ℂ)) s₀ := by
    have hI := (differentiableAt_eulerMaclaurinIntegral (k + 2) hy hs₀U.1).hasDerivAt
    convert ((hasDerivAt_prodAdd_k2 hk).div_const ((k + 2).factorial : ℂ)).fun_mul hI using 1
    rw [prodAdd_k2_eval hk, zero_div, zero_mul, add_zero]; push_cast [negOnePowFac]
    refine congrArg₂ (· * ·) (by ring)
      (integral_congr_ae <| Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [show -(1 - (k : ℂ) + ((k : ℂ) + 2)) = -((3 : ℕ) : ℂ) by push_cast; ring,
      cpow_neg, cpow_natCast]
  have hrhs_eq : eulerMaclaurinRHS (k + 2) y = fun s : ℂ ↦
      (y : ℂ) ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * (y : ℂ) ^ (-s) +
        ((∑ r ∈ Finset.Ico 1 k, (emTermCoeff r : ℂ) * (prodAdd r s * (y : ℂ) ^ (-(s + r)))) +
          (emTermCoeff k : ℂ) * (prodAdd k s * (y : ℂ) ^ (-(s + k))) +
          (emTermCoeff (k + 1) : ℂ) *
            (prodAdd (k + 1) s * (y : ℂ) ^ (-(s + ((k + 1 : ℕ) : ℂ))))) -
        prodAdd (k + 2) s / ((k + 2).factorial : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
          (bernoulliFun (k + 2) (Int.fract t) : ℂ) * ((t + y : ℝ) : ℂ) ^ (-(s + (k + 2 : ℕ))) :=
    funext fun s ↦ by
      simp only [eulerMaclaurinRHS, prodAdd, emTermCoeff_ofReal, mul_assoc,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), Finset.sum_Ico_succ_top hk]
  have hre_term : ∀ r, ((emTermCoeff r : ℂ) *
      (((y ^ (k - 1 - r) : ℝ) : ℂ) * deriv (prodAdd r) s₀ -
        (((-1 : ℝ) ^ r * ((k - 1).factorial : ℝ) / ((k - 1 - r).factorial : ℝ) *
          (y ^ (k - 1 - r) * Real.log y) : ℝ) : ℂ))).re = derivSubTerm k r y := fun r ↦ by
    simp only [Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, derivSubTerm]; ring
  rw [hrhs_eq, (((hd1.fun_add hd2).fun_add hd3).fun_sub hd4).deriv]
  simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, hre_term, Complex.ofReal_re,
    Complex.re_ofReal_mul, pow_one]
  rw [← realBernoulliInvPow_eq_re (k + 2) 3 (by omega) hy]; dsimp only [derivOneSubFormula]; ring

private lemma contDiffOn_log_Ioi : ContDiffOn ℝ ⊤ Real.log (Set.Ioi 0) :=
  (Real.contDiffOn_log (n := ⊤)).mono fun _ hy ↦ (mem_Ioi.mp hy).ne'

private lemma contDiffOn_inv_pow_Ioi (a : ℕ) :
    ContDiffOn ℝ ⊤ (fun y : ℝ ↦ (y ^ a)⁻¹) (Set.Ioi 0) :=
  ((contDiffOn_id (𝕜 := ℝ)).pow a).inv fun _ hy ↦ pow_ne_zero a (mem_Ioi.mp hy).ne'

private lemma contDiffOn_derivSubTerm (k r : ℕ) :
    ContDiffOn ℝ ⊤ (derivSubTerm k r) (Set.Ioi 0) :=
  contDiffOn_const.mul ((contDiffOn_const.mul (contDiffOn_id.pow (k - 1 - r))).sub
    (contDiffOn_const.mul ((contDiffOn_id.pow (k - 1 - r)).mul contDiffOn_log_Ioi)))

private lemma contDiffOn_derivOneSubFormula (k : ℕ) :
    ContDiffOn ℝ ⊤ (derivOneSubFormula k) (Set.Ioi 0) := by
  have h1 := (((contDiffOn_id.pow k).mul contDiffOn_log_Ioi).div_const (k : ℝ)).sub
    ((contDiffOn_id.pow k).div_const ((k : ℝ) ^ 2))
  have h2 := contDiffOn_const (c := (1 / 2 : ℝ)).mul
    ((contDiffOn_id.pow (k - 1)).mul contDiffOn_log_Ioi)
  have h3 := ContDiffOn.sum fun r (_ : r ∈ Finset.Ico 1 k) ↦ contDiffOn_derivSubTerm k r
  have h4 : ContDiffOn ℝ ⊤ (fun y : ℝ ↦ emTermCoeff k * negOnePowFac k * y⁻¹) (Set.Ioi 0) := by
    simpa only [pow_one] using contDiffOn_const.mul (contDiffOn_inv_pow_Ioi 1)
  have h5 : ContDiffOn ℝ ⊤ (fun y : ℝ ↦ emTermCoeff (k + 1) * negOnePowFac k * (y ^ 2)⁻¹)
      (Set.Ioi 0) := contDiffOn_const.mul (contDiffOn_inv_pow_Ioi 2)
  have h6 := contDiffOn_const (c := 2 * negOnePowFac k / ((k + 2).factorial : ℝ)).mul
    (contDiffOn_realBernoulliInvPow (k + 2) 3 (by omega))
  exact ((((h1.sub h2).add h3).add h4).add h5).sub h6

/-- Smoothness ($C^\infty$ / real-analytic) in $x \in (0, \infty)$ of
$\mathrm{Re}\,\partial_s \zeta(s, x)\big|_{s = 1 - k}$ for integers $k \ge 1$. -/
theorem contDiffOn_deriv_hurwitzZetaPos_one_sub (k : ℕ) (hk : 1 ≤ k) :
    ContDiffOn ℝ ⊤ (fun x : ℝ ↦ (deriv (hurwitzZetaPos x) (1 - (k : ℂ))).re) (Set.Ioi 0) :=
  (contDiffOn_derivOneSubFormula k).congr fun _ hy ↦
    deriv_hurwitzZetaPos_one_sub_eq_formula hk (mem_Ioi.mp hy)

private lemma hasDerivAt_inv_pow (a : ℕ) (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ (y ^ a)⁻¹) (-(a : ℝ) * ((x ^ (a + 1))⁻¹)) x := by
  convert (hasDerivAt_pow a x).inv (pow_ne_zero a hx.ne') using 1
  rw [show (x ^ a) ^ 2 = x ^ (a - 1) * x ^ (a + 1) by rw [← pow_mul, ← pow_add]; congr 1; omega]
  field_simp [hx.ne']

private lemma iteratedDeriv_inv_pow (a d : ℕ) (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv d (fun y : ℝ ↦ (y ^ a)⁻¹) x =
      (-1 : ℝ) ^ d * (∏ j ∈ Finset.range d, ((a + j : ℕ) : ℝ)) * ((x ^ (a + d))⁻¹) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv d (fun y : ℝ ↦ (y ^ a)⁻¹) =ᶠ[𝓝 x] fun y ↦
        (-1 : ℝ) ^ d * (∏ j ∈ Finset.range d, ((a + j : ℕ) : ℝ)) * ((y ^ (a + d))⁻¹) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun _ hy ↦ ih hy
    have hd := hasDerivAt_inv_pow (a + d) (by omega) hx
    rw [hev.deriv_eq, deriv_const_mul _ hd.differentiableAt, hd.deriv,
      Finset.prod_range_succ, pow_succ, show a + (d + 1) = (a + d) + 1 by omega]; push_cast; ring

private lemma iteratedDeriv_succ_pow_mul_log (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (m + 1) (fun y : ℝ ↦ y ^ m * Real.log y) x = (m.factorial : ℝ) * x⁻¹ := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hev : deriv (fun y : ℝ ↦ y ^ (m + 1) * Real.log y) =ᶠ[𝓝 x]
        fun y ↦ ((m + 1 : ℕ) : ℝ) * (y ^ m * Real.log y) + y ^ m := by
      refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ ?_
      have hd := (hasDerivAt_pow (m + 1) y).fun_mul (Real.hasDerivAt_log (mem_Ioi.mp hy).ne')
      rw [hd.deriv]; simp only [Nat.add_sub_cancel]; field_simp [(mem_Ioi.mp hy).ne']; ring
    have hf1 : ContDiffAt ℝ (((m + 1 : ℕ) : WithTop ℕ∞))
        (fun y : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (y ^ m * Real.log y)) x :=
      ((contDiffOn_const.mul ((contDiffOn_id.pow m).mul contDiffOn_log_Ioi)).of_le
        le_top).contDiffAt (Ioi_mem_nhds hx)
    have hf2 : ContDiffAt ℝ (((m + 1 : ℕ) : WithTop ℕ∞)) (fun y : ℝ ↦ y ^ m) x :=
      ((contDiffOn_id.pow m).of_le le_top).contDiffAt (Ioi_mem_nhds hx)
    rw [(hev.iteratedDeriv (m + 1)).eq_of_nhds, iteratedDeriv_fun_add hf1 hf2,
      iteratedDeriv_const_mul_field, iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self m), Nat.cast_zero, zero_mul,
      add_zero, ih hx, Nat.factorial_succ]; push_cast; ring

private lemma iteratedDeriv_add_succ_pow_mul_log (m d : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (m + 1 + d) (fun y : ℝ ↦ y ^ m * Real.log y) x =
      (-1 : ℝ) ^ d * (m.factorial : ℝ) * (d.factorial : ℝ) * ((x ^ (1 + d))⁻¹) := by
  induction d generalizing x with
  | zero => simp [iteratedDeriv_succ_pow_mul_log m hx]
  | succ d ih =>
    rw [show m + 1 + (d + 1) = (m + 1 + d) + 1 by omega, iteratedDeriv_succ]
    have hev : iteratedDeriv (m + 1 + d) (fun y : ℝ ↦ y ^ m * Real.log y) =ᶠ[𝓝 x]
        fun y ↦ (-1 : ℝ) ^ d * (m.factorial : ℝ) * (d.factorial : ℝ) * ((y ^ (1 + d))⁻¹) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun _ hy ↦ ih hy
    have hd1 := hasDerivAt_inv_pow (1 + d) (by omega) hx
    rw [hev.deriv_eq, deriv_const_mul _ hd1.differentiableAt, hd1.deriv,
      Nat.factorial_succ, pow_succ, show 1 + (d + 1) = (1 + d) + 1 by omega]; push_cast; ring

private lemma iteratedDeriv_pow_mul_log {m n : ℕ} (hm : m < n) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (fun y : ℝ ↦ y ^ m * Real.log y) x =
      (-1 : ℝ) ^ (n - m - 1) * (m.factorial : ℝ) * ((n - m - 1).factorial : ℝ) *
        ((x ^ (n - m))⁻¹) := by
  rw [show n = m + 1 + (n - m - 1) by omega, iteratedDeriv_add_succ_pow_mul_log m (n - m - 1) hx,
    show m + 1 + (n - m - 1) - m - 1 = n - m - 1 by omega,
    show m + 1 + (n - m - 1) - m = 1 + (n - m - 1) by omega]

private lemma mul_prod_add_range_real (a n : ℕ) :
    (a.factorial : ℝ) * ∏ j ∈ Finset.range n, ((a + 1 + j : ℕ) : ℝ) =
      ((a + n).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show a + (n + 1) = (a + n) + 1 by omega,
      Nat.factorial_succ (a + n)]; push_cast; ring

private lemma hurwitzZetaPos_two_re_eq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (hurwitzZetaPos x 2).re =
      x⁻¹ + (1 / 2 : ℝ) * (x ^ 2)⁻¹ +
        (∑ r ∈ Finset.Ico 1 (k + 2), ((_root_.bernoulli (r + 1) : ℚ) : ℝ) * ((x ^ (r + 2))⁻¹)) -
        ((k + 3 : ℕ) : ℝ) * realBernoulliInvPow (k + 2) (k + 4) x := by
  have hem2 := congrArg Complex.re (hurwitzZetaPos_eulerMaclaurin (by omega : 1 ≤ k + 2) hx
    (by simp; linarith : (1 : ℝ) - ((k + 2 : ℕ) : ℝ) < (2 : ℂ).re) (by norm_num : (2 : ℂ) ≠ 1))
  have hprod2 : ∀ m : ℕ, (∏ j ∈ Finset.range m, ((2 : ℂ) + j)) =
      ((m + 1).factorial : ℂ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ (m + 1)]; push_cast; ring
  have ht1 : ((x : ℂ) ^ (1 - (2 : ℂ)) / ((2 : ℂ) - 1)).re = x⁻¹ := by
    rw [show (1 - (2 : ℂ)) = (-1 : ℂ) by norm_num, show ((2 : ℂ) - 1) = 1 by norm_num,
      div_one, cpow_neg_one, ← Complex.ofReal_inv, Complex.ofReal_re]
  have ht2 : ((1 / 2 : ℂ) * (x : ℂ) ^ (-(2 : ℂ))).re = (1 / 2 : ℝ) * (x ^ 2)⁻¹ := by
    rw [show (-(2 : ℂ)) = -((2 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast,
      ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hsum : (∑ r ∈ Finset.Ico 1 (k + 2),
      ((_root_.bernoulli (r + 1) : ℚ) : ℂ) / ((r + 1).factorial : ℂ) *
        (∏ j ∈ Finset.range r, ((2 : ℂ) + j)) * (x : ℂ) ^ (-((2 : ℂ) + r))).re =
      ∑ r ∈ Finset.Ico 1 (k + 2), ((_root_.bernoulli (r + 1) : ℚ) : ℝ) * ((x ^ (r + 2))⁻¹) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hprod2 r, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      show -((2 : ℂ) + (r : ℂ)) = -((r + 2 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast,
      ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hrem : ((∏ j ∈ Finset.range (k + 2), ((2 : ℂ) + j)) / ((k + 2).factorial : ℂ) *
      ∫ t in Set.Ioi (0 : ℝ), (bernoulliFun (k + 2) (Int.fract t) : ℂ) *
        ((t + x : ℝ) : ℂ) ^ (-((2 : ℂ) + ((k + 2 : ℕ) : ℂ)))).re =
      ((k + 3 : ℕ) : ℝ) * realBernoulliInvPow (k + 2) (k + 4) x := by
    have hratio : (∏ j ∈ Finset.range (k + 2), ((2 : ℂ) + j)) / ((k + 2).factorial : ℂ) =
        (((k + 3 : ℕ) : ℝ) : ℂ) := by
      rw [hprod2 (k + 2), Nat.factorial_succ (k + 2)]; push_cast
      rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]; ring
    have hint_eq : (∫ t in Set.Ioi (0 : ℝ), (bernoulliFun (k + 2) (Int.fract t) : ℂ) *
        ((t + x : ℝ) : ℂ) ^ (-((2 : ℂ) + ((k + 2 : ℕ) : ℂ)))) =
        complexBernoulliInvPow (k + 2) (k + 4) (x : ℂ) := integral_congr_ae <|
      Filter.Eventually.of_forall fun t ↦ by
        dsimp only
        rw [show -((2 : ℂ) + ((k + 2 : ℕ) : ℂ)) = -((k + 4 : ℕ) : ℂ) by push_cast; ring,
          cpow_neg, cpow_natCast, ofReal_add]
    rw [hratio, hint_eq, Complex.re_ofReal_mul,
      realBernoulliInvPow_eq_re (k + 2) (k + 4) (by omega) hx]
  rw [hem2]; simp only [Complex.sub_re, Complex.add_re] at *; linarith

private lemma iteratedDeriv_derivSubTerm {k r : ℕ} (hrk : r < k) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (k + 1) (derivSubTerm k r) x =
      ((k - 1).factorial : ℝ) * ((_root_.bernoulli (r + 1) : ℚ) : ℝ) * ((x ^ (r + 2))⁻¹) := by
  let N : WithTop ℕ∞ := ((k + 1 : ℕ) : WithTop ℕ∞)
  have hA : ContDiffAt ℝ N (fun y : ℝ ↦
      (deriv (prodAdd r) (1 - (k : ℂ))).re * y ^ (k - 1 - r)) x :=
    contDiffAt_const.mul
      (((contDiffOn_id.pow (k - 1 - r)).of_le le_top).contDiffAt (Ioi_mem_nhds hx))
  have hB : ContDiffAt ℝ N (fun y : ℝ ↦ (-1 : ℝ) ^ r * ((k - 1).factorial : ℝ) /
      ((k - 1 - r).factorial : ℝ) * (y ^ (k - 1 - r) * Real.log y)) x :=
    contDiffAt_const.mul ((((contDiffOn_id.pow (k - 1 - r)).mul
      contDiffOn_log_Ioi).of_le le_top).contDiffAt (Ioi_mem_nhds hx))
  rw [show derivSubTerm k r = fun y : ℝ ↦ emTermCoeff r *
      (((deriv (prodAdd r) (1 - (k : ℂ))).re * y ^ (k - 1 - r)) -
        ((-1 : ℝ) ^ r * ((k - 1).factorial : ℝ) / ((k - 1 - r).factorial : ℝ) *
          (y ^ (k - 1 - r) * Real.log y))) from rfl,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hA hB,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_pow,
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k - 1 - r < k + 1), Nat.cast_zero,
    zero_mul, mul_zero, zero_sub, iteratedDeriv_pow_mul_log (by omega : k - 1 - r < k + 1) hx,
    show k + 1 - (k - 1 - r) - 1 = r + 1 by omega, show k + 1 - (k - 1 - r) = r + 2 by omega]
  have hpow1 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r + 1) = -1 := by
    rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega, pow_add, pow_mul]; norm_num
  simp only [emTermCoeff]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1 - r)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))]; rw [mul_assoc, hpow1]; ring

private lemma negOnePow_sub_one_mul_add_one (k : ℕ) (hk : 1 ≤ k) :
    (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
  rw [← pow_add, show k - 1 + (k + 1) = 2 * k by omega, pow_mul]; norm_num

private lemma iteratedDeriv_emVanishTerm (a k : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hk : 1 ≤ k)
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (k + 1)
        (fun y : ℝ ↦ emTermCoeff (k + a - 1) * negOnePowFac k * (y ^ a)⁻¹) x =
      ((k - 1).factorial : ℝ) * ((_root_.bernoulli (k + a) : ℚ) : ℝ) *
        ((x ^ (a + k + 1))⁻¹) := by
  have hfac1 : ((a - 1).factorial : ℝ) = 1 := by interval_cases a <;> simp
  have hprod := mul_prod_add_range_real (a - 1) (k + 1)
  simp only [hfac1, one_mul, show a - 1 + (k + 1) = k + a by omega,
    show ∀ i : ℕ, a - 1 + 1 + i = a + i from fun i ↦ by omega] at hprod
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_inv_pow a (k + 1) ha1 hx, hprod,
    show a + (k + 1) = a + k + 1 by omega]
  simp only [emTermCoeff, negOnePowFac, show k + a - 1 + 1 = k + a by omega]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + a))]
  rw [mul_assoc, negOnePow_sub_one_mul_add_one k hk, mul_one]

/-- For every integer $k \ge 1$ and $x > 0$, the $(k+1)$-st derivative in $x$ of
$\mathrm{Re}\,\partial_s \zeta(s, x)\big|_{s = 1 - k}$ equals $(k-1)!\,\mathrm{Re}\,\zeta(2, x)$.
-/
theorem iteratedDeriv_deriv_hurwitzZetaPos_one_sub {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (k + 1) (fun y : ℝ ↦ (deriv (hurwitzZetaPos y) (1 - (k : ℂ))).re) x =
      ((k - 1).factorial : ℝ) * (hurwitzZetaPos x 2).re := by
  have hev : (fun y : ℝ ↦ (deriv (hurwitzZetaPos y) (1 - (k : ℂ))).re) =ᶠ[𝓝 x]
      derivOneSubFormula k :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun _ hy ↦
      deriv_hurwitzZetaPos_one_sub_eq_formula hk hy
  rw [(hev.iteratedDeriv (k + 1)).eq_of_nhds]
  let N : WithTop ℕ∞ := ((k + 1 : ℕ) : WithTop ℕ∞)
  have hc_pow : ∀ m : ℕ, ContDiffAt ℝ N (fun y : ℝ ↦ y ^ m) x :=
    fun m ↦ ((contDiffOn_id.pow m).of_le le_top).contDiffAt (Ioi_mem_nhds hx)
  have hc_pow_log : ∀ m : ℕ, ContDiffAt ℝ N (fun y : ℝ ↦ y ^ m * Real.log y) x := fun m ↦
    (((contDiffOn_id.pow m).mul contDiffOn_log_Ioi).of_le le_top).contDiffAt (Ioi_mem_nhds hx)
  have hc_inv : ∀ a : ℕ, ContDiffAt ℝ N (fun y : ℝ ↦ (y ^ a)⁻¹) x := fun a ↦
    ((contDiffOn_inv_pow_Ioi a).of_le le_top).contDiffAt (Ioi_mem_nhds hx)
  have h1a := (hc_pow_log k).div_const (k : ℝ)
  have h1b := (hc_pow k).div_const ((k : ℝ) ^ 2)
  have h1 := h1a.sub h1b
  have h2 := contDiffAt_const (c := (1 / 2 : ℝ)).mul (hc_pow_log (k - 1))
  have h3i : ∀ r ∈ Finset.Ico 1 k, ContDiffAt ℝ N (derivSubTerm k r) x := fun r _ ↦
    ((contDiffOn_derivSubTerm k r).of_le le_top).contDiffAt (Ioi_mem_nhds hx)
  have h3 := ContDiffAt.sum h3i
  have h4 : ContDiffAt ℝ N (fun y : ℝ ↦ emTermCoeff k * negOnePowFac k * y⁻¹) x := by
    simpa only [pow_one] using contDiffAt_const.mul (hc_inv 1)
  have h5 := contDiffAt_const (c := emTermCoeff (k + 1) * negOnePowFac k).mul (hc_inv 2)
  have h6 : ContDiffAt ℝ N (fun y : ℝ ↦
      (2 * negOnePowFac k / ((k + 2).factorial : ℝ)) * realBernoulliInvPow (k + 2) 3 y) x :=
    contDiffAt_const.mul (((contDiffOn_realBernoulliInvPow (k + 2) 3 (by omega)).of_le
      le_top).contDiffAt (Ioi_mem_nhds hx))
  rw [show derivOneSubFormula k = fun y : ℝ ↦
      (y ^ k * Real.log y / (k : ℝ) - y ^ k / (k : ℝ) ^ 2) -
        (1 / 2 : ℝ) * (y ^ (k - 1) * Real.log y) + (∑ r ∈ Finset.Ico 1 k, derivSubTerm k r y) +
        emTermCoeff k * negOnePowFac k * y⁻¹ + emTermCoeff (k + 1) * negOnePowFac k * (y ^ 2)⁻¹ -
        (2 * negOnePowFac k / ((k + 2).factorial : ℝ)) * realBernoulliInvPow (k + 2) 3 y from rfl,
    iteratedDeriv_fun_sub ((((h1.sub h2).add h3).add h4).add h5) h6,
    iteratedDeriv_fun_add (((h1.sub h2).add h3).add h4) h5,
    iteratedDeriv_fun_add ((h1.sub h2).add h3) h4, iteratedDeriv_fun_add (h1.sub h2) h3,
    iteratedDeriv_fun_sub h1 h2, iteratedDeriv_fun_sub h1a h1b, iteratedDeriv_fun_sum h3i]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1a : iteratedDeriv (k + 1) (fun y : ℝ ↦ y ^ k * Real.log y / (k : ℝ)) x =
      ((k - 1).factorial : ℝ) * x⁻¹ := by
    simp_rw [div_eq_inv_mul]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_mul_log (Nat.lt_succ_self k) hx,
      show k + 1 - k - 1 = 0 by omega, show k + 1 - k = 1 by omega,
      show k = (k - 1) + 1 by omega, Nat.factorial_succ]; push_cast; field_simp [hk0]; ring
  have ht1b : iteratedDeriv (k + 1) (fun y : ℝ ↦ y ^ k / (k : ℝ) ^ 2) x = 0 := by
    simp_rw [div_eq_inv_mul]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self k)]; simp
  have ht2 : iteratedDeriv (k + 1) (fun y : ℝ ↦ (1 / 2 : ℝ) * (y ^ (k - 1) * Real.log y)) x =
      -((k - 1).factorial : ℝ) * ((1 / 2 : ℝ) * (x ^ 2)⁻¹) := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_mul_log (by omega : k - 1 < k + 1) hx,
      show k + 1 - (k - 1) - 1 = 1 by omega, show k + 1 - (k - 1) = 2 by omega]; norm_num; ring
  have ht4 : iteratedDeriv (k + 1) (fun y : ℝ ↦ emTermCoeff k * negOnePowFac k * y⁻¹) x =
      ((k - 1).factorial : ℝ) * ((_root_.bernoulli (k + 1) : ℚ) : ℝ) * ((x ^ (k + 2))⁻¹) := by
    simpa only [pow_one, show k + 1 - 1 = k by omega, show 1 + k + 1 = k + 2 by omega] using
      iteratedDeriv_emVanishTerm 1 k le_rfl (by omega) hk hx
  have ht5 : iteratedDeriv (k + 1)
      (fun y : ℝ ↦ emTermCoeff (k + 1) * negOnePowFac k * (y ^ 2)⁻¹) x =
      ((k - 1).factorial : ℝ) * ((_root_.bernoulli (k + 2) : ℚ) : ℝ) *
        ((x ^ ((k + 1) + 2))⁻¹) := by
    simpa only [show k + 2 - 1 = k + 1 by omega, show 2 + k + 1 = k + 1 + 2 by omega] using
      iteratedDeriv_emVanishTerm 2 k (by omega) le_rfl hk hx
  have ht6 : iteratedDeriv (k + 1) (fun y : ℝ ↦ (2 * negOnePowFac k /
      ((k + 2).factorial : ℝ)) * realBernoulliInvPow (k + 2) 3 y) x =
      ((k - 1).factorial : ℝ) * ((k + 3 : ℕ) : ℝ) * realBernoulliInvPow (k + 2) (k + 4) x := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_realBernoulliInvPow (k + 2) 3 (k + 1)
      (by omega) hx, show 3 + (k + 1) = k + 4 by omega]
    have hprod := mul_prod_add_range_real 2 (k + 1)
    rw [Nat.factorial_two, Nat.cast_ofNat, show 2 + (k + 1) = (k + 2) + 1 by omega,
      Nat.factorial_succ (k + 2)] at hprod
    have hfac : ((k + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [negOnePowFac]
    calc (2 * ((-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ)) / ((k + 2).factorial : ℝ)) *
          ((-1 : ℝ) ^ (k + 1) * (∏ j ∈ Finset.range (k + 1), ((3 + j : ℕ) : ℝ)) *
            realBernoulliInvPow (k + 2) (k + 4) x)
        = ((k - 1).factorial : ℝ) * ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k + 1)) *
            (2 * ∏ j ∈ Finset.range (k + 1), ((2 + 1 + j : ℕ) : ℝ)) /
            ((k + 2).factorial : ℝ) * realBernoulliInvPow (k + 2) (k + 4) x := by
          simp only [show ∀ j : ℕ, ((2 + 1 + j : ℕ) : ℝ) = ((3 + j : ℕ) : ℝ) from
            fun _ ↦ by push_cast; ring]; ring
      _ = _ := by
          rw [negOnePow_sub_one_mul_add_one k hk, mul_one, hprod]; push_cast
          field_simp [hfac]; ring
  have ht3 : ∀ r ∈ Finset.Ico 1 k, iteratedDeriv (k + 1) (derivSubTerm k r) x =
      ((k - 1).factorial : ℝ) * ((_root_.bernoulli (r + 1) : ℚ) : ℝ) * ((x ^ (r + 2))⁻¹) :=
    fun r hr ↦ iteratedDeriv_derivSubTerm (Finset.mem_Ico.mp hr).2 hx
  rw [ht1a, ht1b, sub_zero, ht2, Finset.sum_congr rfl ht3, ht4, ht5, ht6,
    hurwitzZetaPos_two_re_eq k hx, Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1),
    Finset.sum_Ico_succ_top hk]
  simp only [mul_sub, mul_add, Finset.mul_sum]; ring

/-- Series representation of $\mathrm{Re}\,\zeta(2, x)$ for $x > 0$:
$\sum_{m = 0}^{\infty} (x + m)^{-2} = \mathrm{Re}\,\zeta(2, x)$. -/
theorem hasSum_hurwitzZetaPos_two {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℕ ↦ 1 / (x + (m : ℝ)) ^ 2) (hurwitzZetaPos x 2).re := by
  refine (Complex.reCLM.hasSum (hasSum_hurwitzZetaPos_of_one_lt_re hx
    (by simp : 1 < (2 : ℂ).re))).congr_fun fun m ↦ ?_
  have hcast : (1 / ((m : ℂ) + (x : ℂ)) ^ (2 : ℂ)) = (((1 / (x + (m : ℝ)) ^ 2 : ℝ) : ℂ)) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]; push_cast; ring
  rw [Complex.reCLM_apply, hcast, Complex.ofReal_re]

end DerivativesAtOneSub

end HurwitzZeta
