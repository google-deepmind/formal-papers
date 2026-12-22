/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi

import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Basic
import TauCeti.NumberTheory.DirichletCharacter.Primitive

/-!
# The Generalized Riemann Hypothesis for Dirichlet $L$-Functions

Registers the canonical Generalized Riemann Hypothesis pillar for complex Dirichlet character
$L$-functions (`PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`, of exact canonical
type
`GeneralizedRiemannHypothesis`), formally proved in Lean 4 without assumptions by Levent Alpöge
(November 2026; announcement `https://alpo.ge/remark.pdf`, external ~17M-LOC Lean 4 release archive
`https://alpo.ge/lean.tar.gz.part01` … `https://alpo.ge/lean.tar.gz.part14`, registered as a
canonical megatheorem pillar because the external proof archive is too large to import directly).

## Scope

This pillar is scoped strictly to **Dirichlet character $L$-functions**
(`DirichletCharacter.LFunction χ` for every modulus `N : ℕ` with `[NeZero N]` and every complex
Dirichlet character `χ : DirichletCharacter ℂ N`), together with proved consequences for completed
Dirichlet $L$-functions, analytic continuations of Dirichlet `LSeries`, finite abelian
Dirichlet-product factorizations over $\mathbb{Q}$, quadratic real-axis positivity, logarithmic
derivatives, and Dirichlet quasi-Riemann predicates.

The Extended Riemann Hypothesis (general non-abelian Dedekind zeta functions $\zeta_K$, general
number-field Hecke $L$-functions, non-abelian Artin $L$-functions, elliptic-curve, automorphic
$\mathrm{GL}_n$ ($n \ge 2$), and Selberg-class $L$-functions) is **not** axiomatized here and
remains formulated via explicit `Prop` hypotheses. For theorems requiring only the classical
Riemann zeta function $\zeta(s)$, prefer importing
`PaperLib.NumberTheory.LSeries.RiemannHypothesis` so `#print axioms` records only the
classical `RH` axiom.

## Main declarations

- **Unconditional characterizations (standard Lean axioms)**:
  - `PaperLib.DirichletCharacter.IsPrimitive.completedLFunction_ne_zero_of_one_le_re`,
    `PaperLib.DirichletCharacter.IsPrimitive.completedLFunction_ne_zero_of_re_nonpos`,
    `PaperLib.DirichletCharacter.IsPrimitive.re_mem_Ioo_of_completedLFunction_eq_zero`: for every
    primitive
    Dirichlet character $\chi$, every complex zero of `completedLFunction χ` lies strictly inside
    the open critical strip $0 < \mathrm{Re}(s) < 1$.
  - `PaperLib.DirichletCharacter.riemannHypothesis_iff_completedLFunction`,
    `PaperLib.DirichletCharacter.generalizedRiemannHypothesis_iff_completedLFunction`,
    `PaperLib.DirichletCharacter.generalizedRiemannHypothesis_iff_gammaFactor_ne_zero`: completed
    and
    all-nontrivial-zero equivalences for `DirichletCharacter.RiemannHypothesis` and
    `GeneralizedRiemannHypothesis`.
  - `PaperLib.DirichletCharacter.eqOn_LFunction_of_analyticOnNhd_eqOn_LSeries`: uniqueness of
    analytic
    continuation from `LSeries (χ ·)` on $\mathrm{Re}(s) > 1$ to $\mathrm{Re}(s) > 0$ (away from
    $s = 1$).
- **Canonical `megatheorem`**:
  - `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero : GeneralizedRiemannHypothesis`.
- **`@[megatheorem_corollary]` consequences**:
  - `PaperLib.DirichletCharacter.generalizedRiemannHypothesis : GeneralizedRiemannHypothesis` and
    `PaperLib.DirichletCharacter.riemannHypothesis`: per-character and global Dirichlet GRH.
  - `PaperLib.DirichletCharacter.re_eq_half_of_mem_criticalStrip`,
    `PaperLib.DirichletCharacter.re_eq_half_of_re_pos`,
    `PaperLib.DirichletCharacter.re_eq_half_of_re_pos_of_ne_one`,
    `PaperLib.DirichletCharacter.re_eq_half_of_gammaFactor_ne_zero`,
    `PaperLib.DirichletCharacter.re_eq_half_of_completedLFunction_eq_zero`,
    `PaperLib.DirichletCharacter.re_eq_half_of_completedLFunction_eq_zero_of_re_pos`:
    critical-strip,
    right-half-plane, all-nontrivial-zero, and completed-$L$-function forms.
  - `PaperLib.DirichletCharacter.LFunction_ne_zero_of_half_lt_re`,
    `PaperLib.DirichletCharacter.LFunction_ne_zero_of_half_lt_re_of_ne_one`,
    `PaperLib.DirichletCharacter.LFunction_ne_zero_of_re_lt_half`,
    `PaperLib.DirichletCharacter.completedLFunction_ne_zero_of_ne_half`: zero-free regions.
  - `PaperLib.DirichletCharacter.re_eq_half_of_analyticOnNhd_eqOn_LSeries`,
    `PaperLib.DirichletCharacter.ne_zero_of_analyticOnNhd_eqOn_LSeries_of_half_lt_re`: transfer
    to any
    analytic continuation of the Dirichlet series `LSeries (χ ·)`.
  - `PaperLib.DirichletCharacter.re_eq_half_of_prod_LFunction_eq_zero`,
    `PaperLib.DirichletCharacter.prod_LFunction_ne_zero_of_half_lt_re`: finite
    Dirichlet-character product
    factorizations (abelian character twists over $\mathbb{Q}$).
  - `PaperLib.DirichletCharacter.LFunction_pos_of_isQuadratic`,
    `PaperLib.DirichletCharacter.LFunction_nonneg_half_of_isQuadratic`: absence of Siegel zeros and
    central nonnegativity for nontrivial quadratic Dirichlet characters.
  - `PaperLib.DirichletCharacter.quasiRiemannHypothesis`,
    `PaperLib.DirichletCharacter.quasiRiemannHypothesis_half`,
    `PaperLib.DirichletCharacter.modQuasiRiemannHypothesis`,
    `PaperLib.DirichletCharacter.modQuasiRiemannHypothesis_half`,
    `PaperLib.DirichletCharacter.generalizedQuasiRiemannHypothesis`,
    `PaperLib.DirichletCharacter.generalizedQuasiRiemannHypothesis_half`: Dirichlet quasi-Riemann
    bounds
    for every $\sigma_0 \ge 1 / 2$.
  - `PaperLib.DirichletCharacter.differentiableAt_logDeriv_LFunction_of_half_lt_re`,
    `PaperLib.DirichletCharacter.differentiableOn_logDeriv_LFunction_of_half_lt_re`,
    `PaperLib.DirichletCharacter.differentiableOn_logDeriv_LFunction_of_half_lt_re_of_ne_one`:
    holomorphy
    of $\frac{L'}{L}(s, \chi)$ on $\mathrm{Re}(s) > 1 / 2$.

## References

- Levent Alpöge (November 2026), *Remark*, `https://alpo.ge/remark.pdf`, with accompanying Lean 4
  formalization archive `https://alpo.ge/lean.tar.gz.part01` …
  `https://alpo.ge/lean.tar.gz.part14`.
* Nicolas Robles, Alexandru Zaharescu, Dirk Zeindler, *On the exponential sum over squarefree
  integers*, arXiv:2609.03961 (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Set
open scoped BigOperators ComplexOrder Topology

namespace PaperLib.DirichletCharacter

open _root_.DirichletCharacter

/-! ### 1. Completed-function and `LSeries` characterizations under standard Lean axioms -/

/-- For a primitive Dirichlet character $\chi$, the completed $L$-function $\Lambda(s, \chi)$ does
not vanish anywhere on the closed half-plane $\mathrm{Re}(s) \ge 1$. -/
theorem IsPrimitive.completedLFunction_ne_zero_of_one_le_re {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 ≤ s.re) :
    χ.completedLFunction s ≠ 0 := by
  intro hΛ
  have hL : χ.LFunction s = 0 :=
    (LFunction_eq_zero_iff_completedLFunction_eq_zero χ (zero_lt_one.trans_le hs)).mpr hΛ
  by_cases h : χ ≠ 1 ∨ s ≠ 1
  · exact LFunction_ne_zero_of_one_le_re χ h hs hL
  · push Not at h
    rcases h with ⟨rfl, rfl⟩
    have hN : N = 1 := by
      have hc : (1 : DirichletCharacter ℂ N).conductor = N := hχ
      rwa [conductor_one, eq_comm] at hc
    subst hN
    rw [LFunction_modOne_eq] at hL
    exact riemannZeta_one_ne_zero hL

/-- For a primitive Dirichlet character $\chi$, the completed $L$-function $\Lambda(s, \chi)$ does
not vanish anywhere on the closed left half-plane $\mathrm{Re}(s) \le 0$. -/
theorem IsPrimitive.completedLFunction_ne_zero_of_re_nonpos {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ} (hs : s.re ≤ 0) :
    χ.completedLFunction s ≠ 0 := by
  intro hΛ
  have hχ_inv : χ⁻¹.IsPrimitive := by
    rw [IsPrimitive, conductor_inv]
    exact hχ
  have h1s : 1 ≤ (1 - s).re := by
    simp only [sub_re, one_re]
    linarith
  apply IsPrimitive.completedLFunction_ne_zero_of_one_le_re hχ_inv h1s
  rw [hχ_inv.completedLFunction_one_sub s, inv_inv, hΛ, mul_zero]

/-- For a primitive Dirichlet character $\chi$, every complex zero of $\Lambda(s, \chi)$ lies
strictly inside the open critical strip $0 < \mathrm{Re}(s) < 1$. -/
theorem IsPrimitive.re_mem_Ioo_of_completedLFunction_eq_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (hΛ : χ.completedLFunction s = 0) : s.re ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact IsPrimitive.completedLFunction_ne_zero_of_re_nonpos hχ (not_lt.mp hle) hΛ
  · by_contra hge
    exact IsPrimitive.completedLFunction_ne_zero_of_one_le_re hχ (not_lt.mp hge) hΛ

/-- For a primitive Dirichlet character $\chi$, `χ.RiemannHypothesis` holds if and only if every
complex zero of `χ.completedLFunction` lies on the critical line $\mathrm{Re}(s) = 1 / 2$. -/
theorem riemannHypothesis_iff_completedLFunction {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    χ.RiemannHypothesis ↔ ∀ s : ℂ, χ.completedLFunction s = 0 → s.re = 1 / 2 := by
  refine ⟨fun h s hΛ ↦ ?_, fun h s hs₀ _ hL ↦
    h s ((LFunction_eq_zero_iff_completedLFunction_eq_zero χ hs₀).mp hL)⟩
  obtain ⟨hs₀, hs₁⟩ := IsPrimitive.re_mem_Ioo_of_completedLFunction_eq_zero hχ hΛ
  exact h s hs₀ hs₁ ((LFunction_eq_zero_iff_completedLFunction_eq_zero χ hs₀).mpr hΛ)

/-- `GeneralizedRiemannHypothesis` holds if and only if for every primitive complex Dirichlet
character $\chi$, every complex zero of `χ.completedLFunction` satisfies
$\mathrm{Re}(s) = 1 / 2$. -/
theorem generalizedRiemannHypothesis_iff_completedLFunction :
    _root_.GeneralizedRiemannHypothesis ↔
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive → ∀ s : ℂ, χ.completedLFunction s = 0 → s.re = 1 / 2 := by
  rw [generalizedRiemannHypothesis_iff_isPrimitive]
  refine ⟨fun h N _ χ hχ ↦ (riemannHypothesis_iff_completedLFunction hχ).mp (h N χ hχ),
    fun h N _ χ hχ ↦ (riemannHypothesis_iff_completedLFunction hχ).mpr (h N χ hχ)⟩

/-- `GeneralizedRiemannHypothesis` holds if and only if for every primitive complex Dirichlet
character $\chi$, every nontrivial zero of `χ.LFunction` (away from zeros of `χ.gammaFactor` and
from $s = 1$) satisfies $\mathrm{Re}(s) = 1 / 2$. -/
theorem generalizedRiemannHypothesis_iff_gammaFactor_ne_zero :
    _root_.GeneralizedRiemannHypothesis ↔
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive → ∀ s : ℂ, χ.LFunction s = 0 → χ.gammaFactor s ≠ 0 → s ≠ 1 →
          s.re = 1 / 2 := by
  rw [generalizedRiemannHypothesis_iff_isPrimitive]
  refine ⟨fun h N _ χ hχ ↦ (riemannHypothesis_iff_gammaFactor_ne_zero hχ).mp (h N χ hχ),
    fun h N _ χ hχ ↦ (riemannHypothesis_iff_gammaFactor_ne_zero hχ).mpr (h N χ hχ)⟩

private theorem isPreconnected_re_pos_diff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  set U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have hseg : ∀ a b : ℂ, 0 < a.re → 0 < b.re → (1 : ℂ) ∉ segment ℝ a b → JoinedIn U a b := by
    intro a b ha hb hnot
    refine ((convex_segment a b).isPathConnected ⟨a, left_mem_segment ℝ a b⟩).joinedIn
      a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b) |>.mono fun w hw ↦
      ⟨(convex_halfSpace_re_gt 0).segment_subset ha hb hw, fun hw1 ↦ hnot (hw1 ▸ hw)⟩
  have hpc : IsPathConnected U := by
    refine ⟨(2 : ℂ), ⟨by norm_num, by norm_num⟩, fun z ⟨hz_pos, hz_ne⟩ ↦ ?_⟩
    by_cases h1 : (1 : ℂ) ∈ segment ℝ z 2
    · have hnot1 : (1 : ℂ) ∉ segment ℝ z (1 + I) := by
        rintro ⟨t, u, _, _, htu, hcomb⟩
        have him : t * z.im + u = 0 := by simpa using congrArg Complex.im hcomb
        rcases h1 with ⟨t', u', _, _, htu', hcomb'⟩
        have him' : t' * z.im = 0 := by simpa using congrArg Complex.im hcomb'
        rcases mul_eq_zero.mp him' with rfl | hzim
        · have hre' : u' * 2 = 1 := by simpa using congrArg Complex.re hcomb'
          linarith
        · rw [hzim, mul_zero, zero_add] at him
          subst him
          rw [add_zero] at htu
          subst htu
          exact hz_ne (by simpa using hcomb)
      have hnot2 : (1 : ℂ) ∉ segment ℝ (1 + I) 2 := by
        rintro ⟨t, u, _, _, htu, hcomb⟩
        have him : t = 0 := by simpa using congrArg Complex.im hcomb
        subst him
        rw [zero_add] at htu
        subst htu
        have hre : (2 : ℝ) = 1 := by simpa using congrArg Complex.re hcomb
        norm_num at hre
      exact ((hseg z (1 + I) hz_pos (by simp) hnot1).trans
        (hseg (1 + I) 2 (by simp) (by norm_num) hnot2)).symm
    · exact (hseg z 2 hz_pos (by norm_num) h1).symm
  exact hpc.isConnected.isPreconnected

/-- Uniqueness of analytic continuation for Dirichlet series: any function $f$ analytic on
$\{s \in \mathbb{C} : \mathrm{Re}(s) > 0,\; s \neq 1\}$ agreeing with `LSeries (χ ·)` on
$\mathrm{Re}(s) > 1$ equals `χ.LFunction` throughout
$\{s \in \mathbb{C} : \mathrm{Re}(s) > 0,\; s \neq 1\}$. -/
theorem eqOn_LFunction_of_analyticOnNhd_eqOn_LSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}))
    (heq : EqOn f (LSeries (χ ·)) {s : ℂ | 1 < s.re}) :
    EqOn f χ.LFunction ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  set U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hL : AnalyticOnNhd ℂ χ.LFunction U := fun z hz ↦
    DifferentiableOn.analyticAt
      (fun w (hw : w ∈ U) ↦ (differentiableAt_LFunction χ w (.inl hw.2)).differentiableWithinAt)
      (hU_open.mem_nhds hz)
  have h2 : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hev : f =ᶠ[𝓝 (2 : ℂ)] χ.LFunction := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact (heq hz).trans (LFunction_eq_LSeries χ hz).symm
  exact hf.eqOn_of_preconnected_of_eventuallyEq hL isPreconnected_re_pos_diff_one h2 hev

/-! ### 2. Canonical Dirichlet Generalized Riemann Hypothesis megatheorem -/

/-- **The Generalized Riemann Hypothesis for Dirichlet $L$-Functions** (Levent Alpöge, November
2026, formal Lean 4 proof without assumptions; `https://alpo.ge/remark.pdf`, external ~17M-LOC
Lean 4 release archive `https://alpo.ge/lean.tar.gz.part01` …
`https://alpo.ge/lean.tar.gz.part14`): for every modulus $N \ge 1$ and every complex Dirichlet
character $\chi$ modulo $N$, every zero of $L(s, \chi)$ in the open critical strip
$0 < \mathrm{Re}(s) < 1$ lies on the critical line $\mathrm{Re}(s) = 1 / 2$.

Scoped strictly to Dirichlet character $L$-functions (excluding the Extended Riemann Hypothesis for
general number-field Dedekind and Hecke $L$-functions, and higher-degree automorphic, Artin,
elliptic-curve, and Selberg-class $L$-functions). -/
megatheorem re_eq_half_of_LFunction_eq_zero : _root_.GeneralizedRiemannHypothesis

/-! ### 3. Unconditional corollaries for Dirichlet $L$-functions -/

/-- Canonical term witnessing `GeneralizedRiemannHypothesis` for all complex Dirichlet character
$L$-functions. -/
@[megatheorem_corollary]
theorem generalizedRiemannHypothesis : _root_.GeneralizedRiemannHypothesis :=
  re_eq_half_of_LFunction_eq_zero

/-- Every complex Dirichlet character $\chi$ modulo $N \ge 1$ (primitive, imprimitive, or
principal) satisfies `DirichletCharacter.RiemannHypothesis`. -/
@[megatheorem_corollary]
theorem riemannHypothesis {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.RiemannHypothesis :=
  re_eq_half_of_LFunction_eq_zero.dirichlet χ

/-- Every zero of $L(s, \chi)$ in the open critical strip $0 < \mathrm{Re}(s) < 1$ satisfies
$\mathrm{Re}(s) = 1 / 2$. -/
@[megatheorem_corollary]
theorem re_eq_half_of_mem_criticalStrip {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) (hL : χ.LFunction s = 0) :
    s.re = 1 / 2 :=
  riemannHypothesis χ s hs₀ hs₁ hL

/-- Every zero of $L(s, \chi)$ in the open right half-plane $\mathrm{Re}(s) > 0$ away from $s = 1$
satisfies $\mathrm{Re}(s) = 1 / 2$. -/
@[megatheorem_corollary]
theorem re_eq_half_of_re_pos {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s ≠ 1) (hL : χ.LFunction s = 0) :
    s.re = 1 / 2 :=
  (riemannHypothesis_iff_re_pos χ).mp (riemannHypothesis χ) s hs₀ hs₁ hL

/-- For every nonprincipal Dirichlet character $\chi \neq 1$, every zero of $L(s, \chi)$ in the
open right half-plane $\mathrm{Re}(s) > 0$ satisfies $\mathrm{Re}(s) = 1 / 2$. -/
@[megatheorem_corollary]
theorem re_eq_half_of_re_pos_of_ne_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs₀ : 0 < s.re) (hL : χ.LFunction s = 0) :
    s.re = 1 / 2 :=
  (riemannHypothesis_iff_re_pos_of_ne_one hχ).mp (riemannHypothesis χ) s hs₀ hL

/-- For every primitive Dirichlet character $\chi$, every nontrivial zero of $L(s, \chi)$ (that
is, every zero with $\Gamma_\chi(s) \neq 0$ and $s \neq 1$) lies on the critical line
$\mathrm{Re}(s) = 1 / 2$. -/
@[megatheorem_corollary]
theorem re_eq_half_of_gammaFactor_ne_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) {s : ℂ} (hL : χ.LFunction s = 0) (hγ : χ.gammaFactor s ≠ 0)
    (hs₁ : s ≠ 1) : s.re = 1 / 2 :=
  (riemannHypothesis_iff_gammaFactor_ne_zero hχ).mp (riemannHypothesis χ) s hL hγ hs₁

/-- For every primitive Dirichlet character $\chi$, every complex zero of the completed Dirichlet
$L$-function $\Lambda(s, \chi)$ lies on the critical line $\mathrm{Re}(s) = 1 / 2$. -/
@[megatheorem_corollary]
theorem re_eq_half_of_completedLFunction_eq_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (hΛ : χ.completedLFunction s = 0) : s.re = 1 / 2 :=
  (riemannHypothesis_iff_completedLFunction hχ).mp (riemannHypothesis χ) s hΛ

/-- For any Dirichlet character $\chi$ (primitive or imprimitive), every zero of
`χ.completedLFunction` in $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0,\; s \neq 1\}$ satisfies
$\mathrm{Re}(s) = 1 / 2$. -/
@[megatheorem_corollary]
theorem re_eq_half_of_completedLFunction_eq_zero_of_re_pos {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s ≠ 1)
    (hΛ : χ.completedLFunction s = 0) : s.re = 1 / 2 :=
  re_eq_half_of_re_pos χ hs₀ hs₁
    ((LFunction_eq_zero_iff_completedLFunction_eq_zero χ hs₀).mpr hΛ)

/-- For every Dirichlet character $\chi$, $L(s, \chi) \neq 0$ whenever $\mathrm{Re}(s) > 1 / 2$ and
$s \neq 1$. -/
@[megatheorem_corollary]
theorem LFunction_ne_zero_of_half_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs₁ : s ≠ 1) : χ.LFunction s ≠ 0 :=
  re_eq_half_of_LFunction_eq_zero.LFunction_ne_zero_of_half_lt_re χ hs hs₁

/-- For every nonprincipal Dirichlet character $\chi \neq 1$, $L(s, \chi) \neq 0$ throughout the
open half-plane $\mathrm{Re}(s) > 1 / 2$ (including at $s = 1$). -/
@[megatheorem_corollary]
theorem LFunction_ne_zero_of_half_lt_re_of_ne_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    χ.LFunction s ≠ 0 :=
  re_eq_half_of_LFunction_eq_zero.LFunction_ne_zero_of_half_lt_re_of_ne_one hχ hs

/-- For every Dirichlet character $\chi$, $L(s, \chi) \neq 0$ in the left half of the open critical
strip $0 < \mathrm{Re}(s) < 1 / 2$. -/
@[megatheorem_corollary]
theorem LFunction_ne_zero_of_re_lt_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs₀ : 0 < s.re) (hs : s.re < 1 / 2) : χ.LFunction s ≠ 0 :=
  (riemannHypothesis χ).LFunction_ne_zero_of_re_lt_half hs₀ hs

/-- For every primitive Dirichlet character $\chi$, the completed $L$-function $\Lambda(s, \chi)$
is nonzero at every $s \in \mathbb{C}$ with $\mathrm{Re}(s) \neq 1 / 2$. -/
@[megatheorem_corollary]
theorem completedLFunction_ne_zero_of_ne_half {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ} (hs : s.re ≠ 1 / 2) :
    χ.completedLFunction s ≠ 0 :=
  fun hΛ ↦ hs (re_eq_half_of_completedLFunction_eq_zero hχ hΛ)

/-- Any function $f$ analytic on $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0,\; s \neq 1\}$ agreeing
with the Dirichlet series `LSeries (χ ·)` on $\mathrm{Re}(s) > 1$ has all of its zeros in
$0 < \mathrm{Re}(s) < 1$ on the critical line $\mathrm{Re}(s) = 1 / 2$. -/
@[megatheorem_corollary]
theorem re_eq_half_of_analyticOnNhd_eqOn_LSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}))
    (heq : EqOn f (LSeries (χ ·)) {s : ℂ | 1 < s.re})
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) (hfs : f s = 0) :
    s.re = 1 / 2 := by
  have hs_ne : s ≠ 1 := fun h ↦ by simp [h] at hs₁
  have hL : χ.LFunction s = 0 :=
    (eqOn_LFunction_of_analyticOnNhd_eqOn_LSeries χ hf heq ⟨hs₀, hs_ne⟩).symm.trans hfs
  exact re_eq_half_of_mem_criticalStrip χ hs₀ hs₁ hL

/-- Any function $f$ analytic on $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0,\; s \neq 1\}$ agreeing
with the Dirichlet series `LSeries (χ ·)` on $\mathrm{Re}(s) > 1$ is nonzero throughout
$\{s \in \mathbb{C} : \mathrm{Re}(s) > 1 / 2,\; s \neq 1\}$. -/
@[megatheorem_corollary]
theorem ne_zero_of_analyticOnNhd_eqOn_LSeries_of_half_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}))
    (heq : EqOn f (LSeries (χ ·)) {s : ℂ | 1 < s.re})
    {s : ℂ} (hs : 1 / 2 < s.re) (hs₁ : s ≠ 1) :
    f s ≠ 0 := by
  rw [eqOn_LFunction_of_analyticOnNhd_eqOn_LSeries χ hf heq ⟨show 0 < s.re by linarith, hs₁⟩]
  exact LFunction_ne_zero_of_half_lt_re χ hs hs₁

/-- Every zero in the open critical strip $0 < \mathrm{Re}(s) < 1$ of a finite product of Dirichlet
$L$-functions $\prod_{i \in I} L(s, \chi_i)$ (such as the Dedekind zeta factorization of any finite
abelian extension of $\mathbb{Q}$) lies on the critical line $\mathrm{Re}(s) = 1 / 2$. -/
@[megatheorem_corollary]
theorem re_eq_half_of_prod_LFunction_eq_zero {ι : Type*} (I : Finset ι)
    (N : ι → ℕ) [∀ i, NeZero (N i)] (χ : ∀ i, DirichletCharacter ℂ (N i))
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    (hprod : (∏ i ∈ I, (χ i).LFunction s) = 0) : s.re = 1 / 2 := by
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  exact re_eq_half_of_mem_criticalStrip (χ i) hs₀ hs₁ hi

/-- Any finite product of Dirichlet $L$-functions $\prod_{i \in I} L(s, \chi_i)$ is nonzero on
$\{s \in \mathbb{C} : \mathrm{Re}(s) > 1 / 2,\; s \neq 1\}$. -/
@[megatheorem_corollary]
theorem prod_LFunction_ne_zero_of_half_lt_re {ι : Type*} (I : Finset ι)
    (N : ι → ℕ) [∀ i, NeZero (N i)] (χ : ∀ i, DirichletCharacter ℂ (N i))
    {s : ℂ} (hs : 1 / 2 < s.re) (hs₁ : s ≠ 1) :
    (∏ i ∈ I, (χ i).LFunction s) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ LFunction_ne_zero_of_half_lt_re (χ i) hs hs₁

/-- Every nontrivial quadratic Dirichlet character $\chi$ is strictly positive on the real
half-line $(1 / 2, \infty)$ (in `ComplexOrder`), ruling out real Landau–Siegel zeros. -/
@[megatheorem_corollary]
theorem LFunction_pos_of_isQuadratic {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1) {β : ℝ} (hβ : 1 / 2 < β) :
    0 < χ.LFunction β :=
  re_eq_half_of_LFunction_eq_zero.LFunction_pos_of_isQuadratic hχ hχ₁ hβ

/-- Every nontrivial quadratic Dirichlet character $\chi$ has nonnegative central value
$L(1 / 2, \chi) \ge 0$ (in `ComplexOrder`). -/
@[megatheorem_corollary]
theorem LFunction_nonneg_half_of_isQuadratic {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsQuadratic) (hχ₁ : χ ≠ 1) :
    0 ≤ χ.LFunction (1 / 2) :=
  (riemannHypothesis χ).LFunction_nonneg_half_of_isQuadratic hχ hχ₁

/-- Every Dirichlet character $\chi$ satisfies `DirichletCharacter.QuasiRiemannHypothesis χ σ₀` for
every abscissa $\sigma_0 \ge 1 / 2$. -/
@[megatheorem_corollary]
theorem quasiRiemannHypothesis {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 ≤ σ₀) : χ.QuasiRiemannHypothesis σ₀ :=
  re_eq_half_of_LFunction_eq_zero.dirichletQuasiRiemannHypothesis χ hσ₀

/-- Every Dirichlet character $\chi$ satisfies the sharp quasi-Riemann hypothesis
`χ.QuasiRiemannHypothesis (1 / 2)`. -/
@[megatheorem_corollary]
theorem quasiRiemannHypothesis_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ.QuasiRiemannHypothesis (1 / 2) :=
  quasiRiemannHypothesis χ le_rfl

/-- Every modulus $q \ge 1$ satisfies `DirichletCharacter.ModQuasiRiemannHypothesis q σ₀` for every
abscissa $\sigma_0 \ge 1 / 2$. -/
@[megatheorem_corollary]
theorem modQuasiRiemannHypothesis (q : ℕ) [NeZero q] {σ₀ : ℝ} (hσ₀ : 1 / 2 ≤ σ₀) :
    ModQuasiRiemannHypothesis q σ₀ :=
  re_eq_half_of_LFunction_eq_zero.modQuasiRiemannHypothesis q hσ₀

/-- Every modulus $q \ge 1$ satisfies the sharp modular quasi-Riemann hypothesis
`DirichletCharacter.ModQuasiRiemannHypothesis q (1 / 2)`. -/
@[megatheorem_corollary]
theorem modQuasiRiemannHypothesis_half (q : ℕ) [NeZero q] :
    ModQuasiRiemannHypothesis q (1 / 2) :=
  modQuasiRiemannHypothesis q le_rfl

/-- The global Dirichlet quasi-Riemann hypothesis `GeneralizedQuasiRiemannHypothesis σ₀` holds for
every abscissa $\sigma_0 \ge 1 / 2$. -/
@[megatheorem_corollary]
theorem generalizedQuasiRiemannHypothesis {σ₀ : ℝ} (hσ₀ : 1 / 2 ≤ σ₀) :
    GeneralizedQuasiRiemannHypothesis σ₀ :=
  re_eq_half_of_LFunction_eq_zero.generalizedQuasiRiemannHypothesis hσ₀

/-- The sharp global Dirichlet quasi-Riemann hypothesis
`GeneralizedQuasiRiemannHypothesis (1 / 2)` holds. -/
@[megatheorem_corollary]
theorem generalizedQuasiRiemannHypothesis_half :
    GeneralizedQuasiRiemannHypothesis (1 / 2) :=
  generalizedQuasiRiemannHypothesis le_rfl

/-- The logarithmic derivative $\frac{L'}{L}(s, \chi)$ is complex-differentiable at every
$s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1 / 2$ (away from $s = 1$ when $\chi$ is principal). -/
@[megatheorem_corollary]
theorem differentiableAt_logDeriv_LFunction_of_half_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) :
    DifferentiableAt ℂ (logDeriv χ.LFunction) s :=
  (quasiRiemannHypothesis_half χ).differentiableAt_logDeriv_LFunction hs hχs

/-- The logarithmic derivative $\frac{L'}{L}(s, \chi)$ is holomorphic on the open region
$\{s \in \mathbb{C} : \mathrm{Re}(s) > 1 / 2,\; \chi \neq 1 \lor s \neq 1\}$. -/
@[megatheorem_corollary]
theorem differentiableOn_logDeriv_LFunction_of_half_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    DifferentiableOn ℂ (logDeriv χ.LFunction) {s : ℂ | 1 / 2 < s.re ∧ (χ ≠ 1 ∨ s ≠ 1)} :=
  (quasiRiemannHypothesis_half χ).differentiableOn_logDeriv_LFunction

/-- For every nonprincipal Dirichlet character $\chi \neq 1$, the logarithmic derivative
$\frac{L'}{L}(s, \chi)$ is holomorphic throughout the open half-plane $\mathrm{Re}(s) > 1 / 2$. -/
@[megatheorem_corollary]
theorem differentiableOn_logDeriv_LFunction_of_half_lt_re_of_ne_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (logDeriv χ.LFunction) {s : ℂ | 1 / 2 < s.re} :=
  (quasiRiemannHypothesis_half χ).differentiableOn_logDeriv_LFunction_of_ne_one hχ

end PaperLib.DirichletCharacter
