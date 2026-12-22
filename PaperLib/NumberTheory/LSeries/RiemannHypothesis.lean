/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.RiemannHypothesis.Quasi

import PaperLib.Meta.Megatheorem
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The Riemann Hypothesis for the Classical Riemann Zeta Function

Registers the canonical Riemann Hypothesis pillar (`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`, of
Mathlib's exact type `RiemannHypothesis`), formally proved in Lean 4 without assumptions by Levent
Alpöge (November 2026; announcement `https://alpo.ge/remark.pdf`, external ~17M-LOC Lean 4 release
archive `https://alpo.ge/lean.tar.gz.part01` … `https://alpo.ge/lean.tar.gz.part14`, registered as
a canonical megatheorem pillar because the external proof archive is too large to import directly),
together with unconditional completed-zeta zero characterizations under standard Lean axioms and
`@[megatheorem_corollary]` consequences for the critical strip, the zero-free right half-plane
$\mathrm{Re}(s) > 1 / 2$, the completed zeta function $\Lambda(s)$ (`completedRiemannZeta` and
`completedRiemannZeta₀`), principal Dirichlet characters, and `QuasiRiemannHypothesis`.

This module is intentionally kept strictly independent of
`PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis` so that `#print axioms`
distinguishes theorems depending only on classical `RH` from theorems depending on Dirichlet
`GRH`.

## References

- Levent Alpöge (November 2026), *Remark*, `https://alpo.ge/remark.pdf`, with accompanying Lean 4
  formalization archive `https://alpo.ge/lean.tar.gz.part01` …
  `https://alpo.ge/lean.tar.gz.part14`.

## Main declarations

- **Unconditional characterizations (standard Lean axioms)**:
  - `PaperLib.RiemannZeta.completedRiemannZeta_one_ne_zero`,
    `PaperLib.RiemannZeta.completedRiemannZeta_zero_ne_zero`,
    `PaperLib.RiemannZeta.completedRiemannZeta_ne_zero_of_one_le_re`,
    `PaperLib.RiemannZeta.completedRiemannZeta_ne_zero_of_re_nonpos`,
    `PaperLib.RiemannZeta.re_mem_Ioo_of_completedRiemannZeta_eq_zero`: every zero of
    `completedRiemannZeta` on $\mathbb{C}$ lies in the open critical strip
    $0 < \mathrm{Re}(s) < 1$.
  - `PaperLib.RiemannZeta.riemannHypothesis_iff_completedRiemannZeta`,
    `PaperLib.RiemannZeta.riemannHypothesis_iff_completedRiemannZeta_ne_zero_of_half_lt_re`,
    `PaperLib.RiemannZeta.riemannHypothesis_iff_ne_zero_of_half_lt_re_all`: equivalences between
    Mathlib's `RiemannHypothesis`, critical-line localization of `completedRiemannZeta`, and
    unrestricted nonvanishing on $\mathrm{Re}(s) > 1 / 2$.
  - `PaperLib.RiemannZeta.riemannZeta_neg_two_eq_zero`: trivial-zero boundary witness
    $\zeta(-2) = 0$.
- **Canonical `megatheorem`**:
  - `PaperLib.RiemannZeta.re_eq_half_of_eq_zero : RiemannHypothesis`.
- **`@[megatheorem_corollary]` consequences**:
  - `PaperLib.RiemannZeta.riemannHypothesis : RiemannHypothesis`.
  - `PaperLib.RiemannZeta.re_eq_half_of_mem_criticalStrip`,
    `PaperLib.RiemannZeta.re_eq_half_of_re_pos`:
    critical-strip and right-half-plane zero localization for `riemannZeta`.
  - `PaperLib.RiemannZeta.ne_zero_of_half_lt_re`,
    `PaperLib.RiemannZeta.ne_zero_of_half_lt_re_of_ne_one`,
    `PaperLib.RiemannZeta.ne_zero_of_re_lt_half`: zero-free half-plane and left critical-strip
    bounds.
  - `PaperLib.RiemannZeta.re_eq_half_of_completedRiemannZeta_eq_zero`,
    `PaperLib.RiemannZeta.completedRiemannZeta_ne_zero_of_ne_half`,
    `PaperLib.RiemannZeta.completedRiemannZeta_ne_zero_of_half_lt_re`,
    `PaperLib.RiemannZeta.re_eq_half_of_completedRiemannZeta₀_sub_eq_zero`: completed-zeta forms.
  - `PaperLib.RiemannZeta.dirichletRiemannHypothesis_modOne`,
    `PaperLib.RiemannZeta.dirichletRiemannHypothesis_one`: principal Dirichlet characters modulo $1$
    and modulo $N \ge 1$.
  - `PaperLib.RiemannZeta.quasiRiemannHypothesis`,
    `PaperLib.RiemannZeta.quasiRiemannHypothesis_half`:
    unconditional `QuasiRiemannHypothesis β` for every $\beta \ge 1 / 2$.
-/

public section

open Complex

namespace PaperLib.RiemannZeta

/-! ### 1. Completed-zeta zero characterizations under standard Lean axioms -/

/-- At the simple pole $s = 1$, Mathlib's normalized value `completedRiemannZeta 1` is nonzero. -/
theorem completedRiemannZeta_one_ne_zero : completedRiemannZeta 1 ≠ 0 := by
  intro h0
  apply riemannZeta_one_ne_zero
  rw [riemannZeta_def_of_ne_zero one_ne_zero, h0, zero_div]

/-- At the simple pole $s = 0$, Mathlib's normalized value `completedRiemannZeta 0` is nonzero. -/
theorem completedRiemannZeta_zero_ne_zero : completedRiemannZeta 0 ≠ 0 := by
  rw [← completedRiemannZeta_one_sub 0, sub_zero]
  exact completedRiemannZeta_one_ne_zero

/-- The completed Riemann zeta function $\Lambda(s)$ does not vanish on the closed half-plane
$\mathrm{Re}(s) \ge 1$. -/
theorem completedRiemannZeta_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    completedRiemannZeta s ≠ 0 := by
  intro hΛ
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  apply riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_def_of_ne_zero hs0, hΛ, zero_div]

/-- The completed Riemann zeta function $\Lambda(s)$ does not vanish on the closed left half-plane
$\mathrm{Re}(s) \le 0$. -/
theorem completedRiemannZeta_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    completedRiemannZeta s ≠ 0 := by
  rw [← completedRiemannZeta_one_sub s]
  apply completedRiemannZeta_ne_zero_of_one_le_re
  simp only [sub_re, one_re]
  linarith

/-- Every complex zero of `completedRiemannZeta` lies strictly inside the open critical strip
$0 < \mathrm{Re}(s) < 1$. -/
theorem re_mem_Ioo_of_completedRiemannZeta_eq_zero {s : ℂ} (hΛ : completedRiemannZeta s = 0) :
    s.re ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact completedRiemannZeta_ne_zero_of_re_nonpos (not_lt.mp hle) hΛ
  · by_contra hge
    exact completedRiemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hΛ

/-- On the open right half-plane $\mathrm{Re}(s) > 0$, `completedRiemannZeta s = 0` holds if and
only if `riemannZeta s = 0`. -/
theorem completedRiemannZeta_eq_zero_iff_riemannZeta_eq_zero {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = 0 ↔ riemannZeta s = 0 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff]
  exact ⟨Or.inl, fun h ↦ h.resolve_right (Gammaℝ_ne_zero_of_re_pos hs)⟩

/-- Mathlib's `RiemannHypothesis` is equivalent to every complex zero of `completedRiemannZeta`
lying on the critical line $\mathrm{Re}(s) = 1 / 2$. -/
theorem riemannHypothesis_iff_completedRiemannZeta :
    _root_.RiemannHypothesis ↔ ∀ s : ℂ, completedRiemannZeta s = 0 → s.re = 1 / 2 := by
  rw [riemannHypothesis_iff_strip]
  refine ⟨fun h s hΛ ↦ ?_, fun h s hs₀ _ hζ ↦
    h s ((completedRiemannZeta_eq_zero_iff_riemannZeta_eq_zero hs₀).mpr hζ)⟩
  obtain ⟨hs₀, hs₁⟩ := re_mem_Ioo_of_completedRiemannZeta_eq_zero hΛ
  exact h s hs₀ hs₁ ((completedRiemannZeta_eq_zero_iff_riemannZeta_eq_zero hs₀).mp hΛ)

/-- Mathlib's `RiemannHypothesis` is equivalent to nonvanishing of `completedRiemannZeta` on the
open half-plane $\mathrm{Re}(s) > 1 / 2$. -/
theorem riemannHypothesis_iff_completedRiemannZeta_ne_zero_of_half_lt_re :
    _root_.RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → completedRiemannZeta s ≠ 0 := by
  rw [riemannHypothesis_iff_completedRiemannZeta]
  refine ⟨fun h s hs hΛ ↦ by linarith [h s hΛ], fun h s hΛ ↦ ?_⟩
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · refine False.elim (h (1 - s) (by simp; linarith) ?_)
    rw [completedRiemannZeta_one_sub]
    exact hΛ
  · exact heq
  · exact False.elim (h s hgt hΛ)

/-- Mathlib's `RiemannHypothesis` is equivalent to nonvanishing of `riemannZeta` throughout
$\mathrm{Re}(s) > 1 / 2$ (including at $s = 1$, where Mathlib's normalized value is nonzero). -/
theorem riemannHypothesis_iff_ne_zero_of_half_lt_re_all :
    _root_.RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  rw [riemannHypothesis_iff_ne_zero_of_half_lt_re]
  refine ⟨fun h s hs ↦ ?_, fun h s hs _ ↦ h s hs⟩
  rcases eq_or_ne s 1 with rfl | hs₁
  · exact riemannZeta_one_ne_zero
  · exact h s hs hs₁

/-- Boundary-sharpness witness for trivial-zero exclusion: $\zeta(-2) = 0$ with
$\mathrm{Re}(-2) = -2 \neq 1 / 2$. -/
theorem riemannZeta_neg_two_eq_zero : riemannZeta (-2 : ℂ) = 0 := by
  simpa using riemannZeta_neg_two_mul_nat_add_one 0

/-! ### 2. Canonical Riemann Hypothesis megatheorem -/

/-- **The Riemann Hypothesis** (Levent Alpöge, November 2026, formal Lean 4 proof without
assumptions; `https://alpo.ge/remark.pdf`, external ~17M-LOC Lean 4 release archive
`https://alpo.ge/lean.tar.gz.part01` … `https://alpo.ge/lean.tar.gz.part14`): every nontrivial
zero of the Riemann zeta function $\zeta(s)$ (that is, every $s \in \mathbb{C}$ with
$\zeta(s) = 0$, $s \notin \{-2, -4, -6, \dots\}$, and $s \neq 1$) lies on the critical line
$\mathrm{Re}(s) = 1 / 2$. -/
megatheorem re_eq_half_of_eq_zero : _root_.RiemannHypothesis

/-! ### 3. Unconditional corollaries of the Riemann Hypothesis -/

/-- Canonical term witnessing Mathlib's `RiemannHypothesis`. -/
@[megatheorem_corollary]
theorem riemannHypothesis : _root_.RiemannHypothesis :=
  re_eq_half_of_eq_zero

/-- Every zero of $\zeta(s)$ in the open critical strip $0 < \mathrm{Re}(s) < 1$ lies on the
critical line $\mathrm{Re}(s) = 1 / 2$. -/
@[megatheorem_corollary]
theorem re_eq_half_of_mem_criticalStrip {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    (hζ : riemannZeta s = 0) : s.re = 1 / 2 :=
  riemannHypothesis_iff_strip.mp re_eq_half_of_eq_zero s hs₀ hs₁ hζ

/-- Every zero of $\zeta(s)$ in the open right half-plane $\mathrm{Re}(s) > 0$ satisfies
$\mathrm{Re}(s) = 1 / 2$. -/
@[megatheorem_corollary]
theorem re_eq_half_of_re_pos {s : ℂ} (hs₀ : 0 < s.re) (hζ : riemannZeta s = 0) :
    s.re = 1 / 2 := by
  have hs₁ : s.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hζ
  exact re_eq_half_of_mem_criticalStrip hs₀ hs₁ hζ

/-- The Riemann zeta function does not vanish on the open half-plane $\mathrm{Re}(s) > 1 / 2$
(including at $s = 1$, where Mathlib's value `riemannZeta 1` is nonzero). -/
@[megatheorem_corollary]
theorem ne_zero_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  riemannHypothesis_iff_ne_zero_of_half_lt_re_all.mp re_eq_half_of_eq_zero s hs

/-- The Riemann zeta function does not vanish on $\{s \in \mathbb{C} : \mathrm{Re}(s) > 1 / 2,\;
s \neq 1\}$. -/
@[megatheorem_corollary]
theorem ne_zero_of_half_lt_re_of_ne_one {s : ℂ} (hs : 1 / 2 < s.re) (hs₁ : s ≠ 1) :
    riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_half_lt_re re_eq_half_of_eq_zero hs hs₁

/-- The Riemann zeta function does not vanish in the left half of the open critical strip
$0 < \mathrm{Re}(s) < 1 / 2$. -/
@[megatheorem_corollary]
theorem ne_zero_of_re_lt_half {s : ℂ} (hs₀ : 0 < s.re) (hs : s.re < 1 / 2) :
    riemannZeta s ≠ 0 :=
  fun hζ ↦ hs.ne (re_eq_half_of_re_pos hs₀ hζ)

/-- Every complex zero of the completed Riemann zeta function `completedRiemannZeta` lies on the
critical line $\mathrm{Re}(s) = 1 / 2$. -/
@[megatheorem_corollary]
theorem re_eq_half_of_completedRiemannZeta_eq_zero {s : ℂ}
    (hΛ : completedRiemannZeta s = 0) : s.re = 1 / 2 :=
  riemannHypothesis_iff_completedRiemannZeta.mp re_eq_half_of_eq_zero s hΛ

/-- The completed Riemann zeta function `completedRiemannZeta` is nonzero off the critical line
$\mathrm{Re}(s) = 1 / 2$. -/
@[megatheorem_corollary]
theorem completedRiemannZeta_ne_zero_of_ne_half {s : ℂ} (hs : s.re ≠ 1 / 2) :
    completedRiemannZeta s ≠ 0 :=
  fun hΛ ↦ hs (re_eq_half_of_completedRiemannZeta_eq_zero hΛ)

/-- The completed Riemann zeta function `completedRiemannZeta` does not vanish on
$\mathrm{Re}(s) > 1 / 2$. -/
@[megatheorem_corollary]
theorem completedRiemannZeta_ne_zero_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re) :
    completedRiemannZeta s ≠ 0 :=
  completedRiemannZeta_ne_zero_of_ne_half hs.ne'

/-- In terms of the entire pole-subtracted function `completedRiemannZeta₀`, every $s \in
\mathbb{C}$ satisfying $\Lambda_0(s) - 1 / s - 1 / (1 - s) = 0$ has $\mathrm{Re}(s) = 1 / 2$. -/
@[megatheorem_corollary]
theorem re_eq_half_of_completedRiemannZeta₀_sub_eq_zero {s : ℂ}
    (hΛ₀ : completedRiemannZeta₀ s - 1 / s - 1 / (1 - s) = 0) : s.re = 1 / 2 :=
  re_eq_half_of_completedRiemannZeta_eq_zero ((completedRiemannZeta_eq s).trans hΛ₀)

/-- Every Dirichlet character modulo $1$ satisfies `DirichletCharacter.RiemannHypothesis` (deduced
solely from classical `RH`, without `GRH`). -/
@[megatheorem_corollary]
theorem dirichletRiemannHypothesis_modOne (χ : DirichletCharacter ℂ 1) :
    χ.RiemannHypothesis :=
  (DirichletCharacter.riemannHypothesis_modOne_iff χ).mpr re_eq_half_of_eq_zero

/-- For every modulus $N \ge 1$, the principal Dirichlet character modulo $N$ satisfies
`DirichletCharacter.RiemannHypothesis` (deduced solely from classical `RH`, without `GRH`). -/
@[megatheorem_corollary]
theorem dirichletRiemannHypothesis_one (N : ℕ) [NeZero N] :
    (1 : DirichletCharacter ℂ N).RiemannHypothesis :=
  (DirichletCharacter.riemannHypothesis_one_iff N).mpr re_eq_half_of_eq_zero

/-- The quasi-Riemann hypothesis `QuasiRiemannHypothesis β` holds for every $\beta \ge 1 / 2$. -/
@[megatheorem_corollary]
theorem quasiRiemannHypothesis {β : ℝ} (hβ : 1 / 2 ≤ β) : QuasiRiemannHypothesis β :=
  re_eq_half_of_eq_zero.quasiRiemannHypothesis hβ

/-- The sharp quasi-Riemann hypothesis `QuasiRiemannHypothesis (1 / 2)` holds. -/
@[megatheorem_corollary]
theorem quasiRiemannHypothesis_half : QuasiRiemannHypothesis (1 / 2) :=
  quasiRiemannHypothesis le_rfl

end PaperLib.RiemannZeta
