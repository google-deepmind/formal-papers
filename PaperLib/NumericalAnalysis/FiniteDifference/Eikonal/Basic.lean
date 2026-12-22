/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multi-Dimensional Godunov Upwind Local Operator for the Eikonal Equation

This module develops the multi-dimensional Rouy–Tourin / Godunov upwind local operator for the
isotropic Eikonal equation $|\nabla u(x)| = 1 / f(x)$ on an orthogonal grid with axial spacings
$\Delta \in (0, \infty)^d$ and local propagation speed $f > 0$. Neighbor values lie in `WithTop ℝ`
($\mathbb{R} \cup \{+\infty\}$), modeling unreached or exterior grid nodes by `⊤`.

The development is organized into four parts:

1. **Extended one-sided upwind difference** (`withTopPosDiff`): maps `(a, t) : WithTop ℝ × ℝ` to
   `0` when `a = ⊤` and to `max (t - r) 0` when `a = (r : ℝ)`, with positivity, monotonicity,
   shift invariance, 1-Lipschitz continuity, and active-set truncation lemmas.
2. **Multi-dimensional Godunov upwind quadratic residual** (`godunovUpwindSum`):
   `∑ ν : Fin d, (withTopPosDiff (m ν) t / Δ ν) ^ 2`, with continuity, coordinate-permutation
   invariance, monotonicity in `t`, antitonicity in `m`, and strict monotonicity strictly above the
   minimum neighbor value.
3. **Causal local root well-posedness** (`IsGodunovLocalRoot`, `existsUnique_isGodunovLocalRoot`):
   existence and uniqueness of the causal upwind root $t > \min_\nu m_\nu$ solving
   $\mathrm{godunovUpwindSum}(\Delta, m, t) = (1 / f)^2$ whenever $\Delta_\nu > 0$, $f > 0$, and
   $\exists \nu,\, m_\nu \neq \top$.
4. **Total `WithTop ℝ` local Godunov solver** (`godunovLocal`): evaluates to the unique causal root
   when $\Delta_\nu > 0$, $f > 0$, and $\exists \nu,\, m_\nu \neq \top$, and to `⊤` otherwise;
   includes subsolution and supersolution characterizations, causality, single-axis step bounds,
   monotonicity, speed antitonicity, coordinate symmetry, additive shift equivariance, **Upwind
   Truncation Invariance**, the 1D closed form, and `Fin 2` sharpness checks.

## Main declarations

- `PaperLib.NumericalAnalysis.withTopPosDiff`, `PaperLib.NumericalAnalysis.withTopPosDiff_def`,
  `PaperLib.NumericalAnalysis.withTopPosDiff_top`, `PaperLib.NumericalAnalysis.withTopPosDiff_coe`,
  `PaperLib.NumericalAnalysis.withTopPosDiff_nonneg`,
  `PaperLib.NumericalAnalysis.withTopPosDiff_eq_zero_iff`,
  `PaperLib.NumericalAnalysis.withTopPosDiff_pos_iff`,
  `PaperLib.NumericalAnalysis.withTopPosDiff_antitone_left`,
  `PaperLib.NumericalAnalysis.withTopPosDiff_mono_right`,
  `PaperLib.NumericalAnalysis.continuous_withTopPosDiff`.
- `PaperLib.NumericalAnalysis.godunovUpwindSum`,
  `PaperLib.NumericalAnalysis.godunovUpwindSum_def`,
  `PaperLib.NumericalAnalysis.godunovUpwindSum_const_top`,
  `PaperLib.NumericalAnalysis.godunovUpwindSum_nonneg`,
  `PaperLib.NumericalAnalysis.godunovUpwindSum_eq_zero_iff`,
  `PaperLib.NumericalAnalysis.godunovUpwindSum_pos_iff`,
  `PaperLib.NumericalAnalysis.continuous_godunovUpwindSum`,
  `PaperLib.NumericalAnalysis.godunovUpwindSum_mono_right`,
  `PaperLib.NumericalAnalysis.godunovUpwindSum_antitone_m`,
  `PaperLib.NumericalAnalysis.godunovUpwindSum_comp_equiv`,
  `PaperLib.NumericalAnalysis.godunovUpwindSum_strictMono_of_lt`.
- `PaperLib.NumericalAnalysis.IsGodunovLocalRoot`,
  `PaperLib.NumericalAnalysis.isGodunovLocalRoot_def`,
  `PaperLib.NumericalAnalysis.isGodunovLocalRoot_iff`,
  `PaperLib.NumericalAnalysis.isGodunovLocalRoot_iff_sum_eq`,
  `PaperLib.NumericalAnalysis.IsGodunovLocalRoot.unique`,
  `PaperLib.NumericalAnalysis.existsUnique_isGodunovLocalRoot`.
- `PaperLib.NumericalAnalysis.godunovLocal`, `PaperLib.NumericalAnalysis.godunovLocal_def`,
  `PaperLib.NumericalAnalysis.godunovLocal_const_top`,
  `PaperLib.NumericalAnalysis.godunovLocal_eq_top_iff`,
  `PaperLib.NumericalAnalysis.godunovLocal_ne_top_iff`,
  `PaperLib.NumericalAnalysis.godunovLocal_eq_coe_iff`,
  `PaperLib.NumericalAnalysis.godunovLocal_eq_coe_iff_sum`,
  `PaperLib.NumericalAnalysis.godunovLocal_le_coe_iff`,
  `PaperLib.NumericalAnalysis.coe_le_godunovLocal_iff`,
  `PaperLib.NumericalAnalysis.exists_lt_godunovLocal`,
  `PaperLib.NumericalAnalysis.inf_lt_godunovLocal`,
  `PaperLib.NumericalAnalysis.godunovLocal_le_add_step`,
  `PaperLib.NumericalAnalysis.godunovLocal_mono`,
  `PaperLib.NumericalAnalysis.godunovLocal_antitone_speed`,
  `PaperLib.NumericalAnalysis.godunovLocal_comp_equiv`,
  `PaperLib.NumericalAnalysis.godunovLocal_add_const`,
  `PaperLib.NumericalAnalysis.godunovLocal_eq_of_eq_on_lt`,
  `PaperLib.NumericalAnalysis.godunovLocal_eq_of_ge_and_eq_on_lt`,
  `PaperLib.NumericalAnalysis.godunovLocal_fin1`.

## References

- E. Rouy and A. Tourin, *A viscosity solutions approach to shape-from-shading*,
  SIAM J. Numer. Anal. 29 (1992), no. 3, 867–884, DOI `10.1137/0729053`.
- J. A. Sethian, *A fast marching level set method for monotonically advancing fronts*,
  Proc. Natl. Acad. Sci. USA 93 (1996), no. 4, 1591–1595, DOI `10.1073/pnas.93.4.1591`.
- J. A. Sethian, *Level Set Methods and Fast Marching Methods*,
  Cambridge Monographs on Applied and Computational Mathematics, Cambridge Univ. Press, 1999.
* Yuhao Huang, *Improved Fast Iterative Algorithm for Eikonal Equation for GPU Computing*,
  arXiv:2106.15869 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace PaperLib.NumericalAnalysis

/-! ### 1. Extended One-Sided Upwind Difference on `WithTop ℝ` -/

section WithTopPosDiff

/-- Extended one-sided positive upwind difference `(t - a)₊` for `a : WithTop ℝ` and `t : ℝ`,
vanishing when `a = ⊤` and evaluating to `max (t - r) 0` when `a = (r : ℝ)`. -/
@[expose] def withTopPosDiff (a : WithTop ℝ) (t : ℝ) : ℝ :=
  match a with
  | ⊤ => 0
  | (r : ℝ) => max (t - r) 0

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.withTopPosDiff`. -/
theorem withTopPosDiff_def (a : WithTop ℝ) (t : ℝ) :
    withTopPosDiff a t =
      match a with
      | ⊤ => 0
      | (r : ℝ) => max (t - r) 0 := rfl

@[simp, grind =] theorem withTopPosDiff_top (t : ℝ) : withTopPosDiff ⊤ t = 0 := rfl

@[simp, grind =]
theorem withTopPosDiff_coe (r t : ℝ) : withTopPosDiff (r : WithTop ℝ) t = max (t - r) 0 := rfl

@[simp, grind =] theorem withTopPosDiff_zero (t : ℝ) : withTopPosDiff 0 t = max t 0 := by
  rw [← WithTop.coe_zero, withTopPosDiff_coe, sub_zero]

@[simp, grind =] theorem withTopPosDiff_one (t : ℝ) : withTopPosDiff 1 t = max (t - 1) 0 := by
  rw [← WithTop.coe_one, withTopPosDiff_coe]

@[simp] theorem withTopPosDiff_ofNat (n : ℕ) [n.AtLeastTwo] (t : ℝ) :
    withTopPosDiff (no_index (OfNat.ofNat n)) t = max (t - OfNat.ofNat n) 0 := by
  rw [← WithTop.coe_ofNat, withTopPosDiff_coe]

/-- The extended upwind difference is nonnegative for all `a : WithTop ℝ` and `t : ℝ`. -/
theorem withTopPosDiff_nonneg (a : WithTop ℝ) (t : ℝ) : 0 ≤ withTopPosDiff a t := by
  cases a with
  | top => simp
  | coe r => exact le_max_right _ _

/-- For a finite neighbor `r ≤ t`, `withTopPosDiff (r : WithTop ℝ) t` simplifies to `t - r`. -/
theorem withTopPosDiff_coe_of_le {r t : ℝ} (h : r ≤ t) :
    withTopPosDiff (r : WithTop ℝ) t = t - r := by
  rw [withTopPosDiff_coe, max_eq_left (sub_nonneg.mpr h)]

/-- The extended upwind difference vanishes if and only if `(t : WithTop ℝ) ≤ a`. -/
theorem withTopPosDiff_eq_zero_iff {a : WithTop ℝ} {t : ℝ} :
    withTopPosDiff a t = 0 ↔ (t : WithTop ℝ) ≤ a := by
  cases a with
  | top => simp
  | coe r => rw [withTopPosDiff_coe, WithTop.coe_le_coe, max_eq_right_iff, sub_nonpos]

/-- If `(t : WithTop ℝ) ≤ a`, the extended upwind difference vanishes. -/
theorem withTopPosDiff_eq_zero_of_le {a : WithTop ℝ} {t : ℝ} (h : (t : WithTop ℝ) ≤ a) :
    withTopPosDiff a t = 0 := withTopPosDiff_eq_zero_iff.mpr h

/-- The extended upwind difference is strictly positive if and only if `a < (t : WithTop ℝ)`. -/
theorem withTopPosDiff_pos_iff {a : WithTop ℝ} {t : ℝ} :
    0 < withTopPosDiff a t ↔ a < (t : WithTop ℝ) := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, withTopPosDiff_eq_zero_iff, not_le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨withTopPosDiff_nonneg a t, h⟩⟩

/-- Antitonicity of `withTopPosDiff` in the neighbor argument `a : WithTop ℝ`. -/
theorem withTopPosDiff_antitone_left {a b : WithTop ℝ} (h : a ≤ b) (t : ℝ) :
    withTopPosDiff b t ≤ withTopPosDiff a t := by
  cases b with
  | top => rw [withTopPosDiff_top]; exact withTopPosDiff_nonneg a t
  | coe s =>
    cases a with
    | top => exact absurd h (by simp)
    | coe r =>
      simp only [withTopPosDiff_coe]
      exact max_le_max_right 0 (sub_le_sub_left (WithTop.coe_le_coe.mp h) t)

/-- Monotonicity of `withTopPosDiff` in the candidate arrival time `t : ℝ`. -/
theorem withTopPosDiff_mono_right (a : WithTop ℝ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    withTopPosDiff a t₁ ≤ withTopPosDiff a t₂ := by
  cases a with
  | top => simp
  | coe r => simp only [withTopPosDiff_coe]; exact max_le_max_right 0 (sub_le_sub_right h r)

/-- Strict monotonicity of `withTopPosDiff` in `t` whenever `a < (t₂ : WithTop ℝ)`. -/
theorem withTopPosDiff_strictMono_right_of_lt {a : WithTop ℝ} {t₁ t₂ : ℝ}
    (ht : t₁ < t₂) (ha : a < (t₂ : WithTop ℝ)) :
    withTopPosDiff a t₁ < withTopPosDiff a t₂ := by
  cases a with
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    have hrt₂ : r < t₂ := WithTop.coe_lt_coe.mp ha
    rw [withTopPosDiff_coe, withTopPosDiff_coe_of_le hrt₂.le]
    exact max_lt (sub_lt_sub_right ht r) (sub_pos.mpr hrt₂)

/-- Upwind truncation invariance for one coordinate: if `b` agrees with `a` when `a < t` and stays
at least `t` when `t ≤ a`, then `withTopPosDiff b t = withTopPosDiff a t`. -/
theorem withTopPosDiff_eq_of_eq_on_lt {a b : WithTop ℝ} {t : ℝ}
    (hlt : a < (t : WithTop ℝ) → b = a) (hge : (t : WithTop ℝ) ≤ a → (t : WithTop ℝ) ≤ b) :
    withTopPosDiff b t = withTopPosDiff a t := by
  rcases lt_or_ge a (t : WithTop ℝ) with ha | ha
  · rw [hlt ha]
  · rw [withTopPosDiff_eq_zero_of_le ha, withTopPosDiff_eq_zero_of_le (hge ha)]

@[simp] theorem withTopPosDiff_add_const (a : WithTop ℝ) (t c : ℝ) :
    withTopPosDiff (a + (c : WithTop ℝ)) (t + c) = withTopPosDiff a t := by
  cases a with
  | top => simp
  | coe r =>
    rw [← WithTop.coe_add, withTopPosDiff_coe, withTopPosDiff_coe, add_sub_add_right_eq_sub]

/-- Non-expansiveness (1-Lipschitz bound) of `t ↦ withTopPosDiff a t`. -/
theorem abs_withTopPosDiff_sub_le (a : WithTop ℝ) (t₁ t₂ : ℝ) :
    |withTopPosDiff a t₁ - withTopPosDiff a t₂| ≤ |t₁ - t₂| := by
  cases a with
  | top => simp
  | coe r =>
    simp only [withTopPosDiff_coe]; rw [abs_le]; refine ⟨?_, ?_⟩
    · have hle : max (t₂ - r) 0 ≤ max (t₁ - r) 0 + |t₁ - t₂| :=
        max_le (by
          calc
            t₂ - r = (t₁ - r) + (t₂ - t₁) := by ring
            _ ≤ max (t₁ - r) 0 + |t₁ - t₂| :=
              add_le_add (le_max_left _ _) (by rw [abs_sub_comm]; exact le_abs_self _))
          (add_nonneg (le_max_right _ _) (abs_nonneg _))
      linarith
    · have hle : max (t₁ - r) 0 ≤ max (t₂ - r) 0 + |t₁ - t₂| :=
        max_le (by
          calc
            t₁ - r = (t₂ - r) + (t₁ - t₂) := by ring
            _ ≤ max (t₂ - r) 0 + |t₁ - t₂| := add_le_add (le_max_left _ _) (le_abs_self _))
          (add_nonneg (le_max_right _ _) (abs_nonneg _))
      linarith

/-- Continuity of `t ↦ withTopPosDiff a t` on `ℝ`. -/
theorem continuous_withTopPosDiff (a : WithTop ℝ) : Continuous (withTopPosDiff a) := by
  cases a with
  | top => exact continuous_const
  | coe r => exact (continuous_id.sub continuous_const).max continuous_const

end WithTopPosDiff

/-! ### 2. Multi-Dimensional Godunov Upwind Quadratic Residual -/

section GodunovUpwindSum

/-- Multi-dimensional Rouy–Tourin / Godunov upwind quadratic residual
`∑ ν : Fin d, (withTopPosDiff (m ν) t / Δ ν) ^ 2` for axial grid spacings `Δ : Fin d → ℝ` and
axial neighbor minima `m : Fin d → WithTop ℝ`. -/
def godunovUpwindSum {d : ℕ} (Δ : Fin d → ℝ) (m : Fin d → WithTop ℝ) (t : ℝ) : ℝ :=
  ∑ ν : Fin d, (withTopPosDiff (m ν) t / Δ ν) ^ 2

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.godunovUpwindSum`. -/
theorem godunovUpwindSum_def {d : ℕ} (Δ : Fin d → ℝ) (m : Fin d → WithTop ℝ) (t : ℝ) :
    godunovUpwindSum Δ m t = ∑ ν : Fin d, (withTopPosDiff (m ν) t / Δ ν) ^ 2 := by rfl

@[simp] theorem godunovUpwindSum_const_top {d : ℕ} (Δ : Fin d → ℝ) (t : ℝ) :
    godunovUpwindSum Δ (fun _ ↦ ⊤) t = 0 := by simp [godunovUpwindSum_def]

/-- In zero dimensions, `godunovUpwindSum` vanishes identically. -/
theorem godunovUpwindSum_fin0 (Δ : Fin 0 → ℝ) (m : Fin 0 → WithTop ℝ) (t : ℝ) :
    godunovUpwindSum Δ m t = 0 := by simp [godunovUpwindSum_def]

/-- In 1D, `godunovUpwindSum` reduces to the single squared upwind difference quotient. -/
theorem godunovUpwindSum_fin1 (Δ : Fin 1 → ℝ) (m : Fin 1 → WithTop ℝ) (t : ℝ) :
    godunovUpwindSum Δ m t = (withTopPosDiff (m 0) t / Δ 0) ^ 2 := by simp [godunovUpwindSum_def]

/-- Nonnegativity of `godunovUpwindSum` for arbitrary axial grid spacings `Δ`. -/
theorem godunovUpwindSum_nonneg {d : ℕ} (Δ : Fin d → ℝ) (m : Fin d → WithTop ℝ) (t : ℝ) :
    0 ≤ godunovUpwindSum Δ m t := by
  rw [godunovUpwindSum_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Every individual directional squared upwind quotient bounds `godunovUpwindSum` from below. -/
theorem single_le_godunovUpwindSum {d : ℕ} (Δ : Fin d → ℝ) (m : Fin d → WithTop ℝ) (t : ℝ)
    (ν : Fin d) : (withTopPosDiff (m ν) t / Δ ν) ^ 2 ≤ godunovUpwindSum Δ m t := by
  rw [godunovUpwindSum_def]
  exact Finset.single_le_sum (f := fun μ ↦ (withTopPosDiff (m μ) t / Δ μ) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ν)

/-- For positive grid spacings `Δ ν > 0`, `godunovUpwindSum Δ m t = 0` iff every neighbor satisfies
`(t : WithTop ℝ) ≤ m ν`. -/
theorem godunovUpwindSum_eq_zero_iff {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {t : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) : godunovUpwindSum Δ m t = 0 ↔ ∀ ν, (t : WithTop ℝ) ≤ m ν := by
  rw [godunovUpwindSum_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ν ↦ ?_, fun h ν _ ↦ ?_⟩
  · have hdiv : withTopPosDiff (m ν) t / Δ ν = 0 := sq_eq_zero_iff.mp (h ν (Finset.mem_univ ν))
    exact withTopPosDiff_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv).resolve_right (hΔ ν).ne')
  · rw [withTopPosDiff_eq_zero_of_le (h ν), zero_div, sq, mul_zero]

/-- For positive grid spacings `Δ ν > 0`, `0 < godunovUpwindSum Δ m t` iff at least one neighbor
satisfies `m ν < (t : WithTop ℝ)`. -/
theorem godunovUpwindSum_pos_iff {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {t : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) : 0 < godunovUpwindSum Δ m t ↔ ∃ ν, m ν < (t : WithTop ℝ) := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, godunovUpwindSum_eq_zero_iff hΔ]
  push Not
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨godunovUpwindSum_nonneg Δ m t, h⟩⟩

/-- Continuity of `t ↦ godunovUpwindSum Δ m t` on `ℝ`. -/
theorem continuous_godunovUpwindSum {d : ℕ} (Δ : Fin d → ℝ) (m : Fin d → WithTop ℝ) :
    Continuous (godunovUpwindSum Δ m) := by
  have hfun : godunovUpwindSum Δ m = fun t ↦ ∑ ν : Fin d, (withTopPosDiff (m ν) t / Δ ν) ^ 2 :=
    funext (godunovUpwindSum_def Δ m)
  rw [hfun]
  refine Finset.induction_on Finset.univ continuous_const fun ν s hν hs ↦ ?_
  have hstep :
      (fun t ↦ ∑ μ ∈ insert ν s, (withTopPosDiff (m μ) t / Δ μ) ^ 2) =
        fun t ↦ (withTopPosDiff (m ν) t / Δ ν) ^ 2 +
          ∑ μ ∈ s, (withTopPosDiff (m μ) t / Δ μ) ^ 2 :=
    funext fun t ↦ Finset.sum_insert hν
  rw [hstep]
  exact (((continuous_withTopPosDiff (m ν)).div_const (Δ ν)).pow 2).add hs

/-- Monotonicity of `godunovUpwindSum` in the candidate arrival time `t : ℝ`. -/
theorem godunovUpwindSum_mono_right {d : ℕ} (Δ : Fin d → ℝ) (m : Fin d → WithTop ℝ) {t₁ t₂ : ℝ}
    (h : t₁ ≤ t₂) : godunovUpwindSum Δ m t₁ ≤ godunovUpwindSum Δ m t₂ := by
  rw [godunovUpwindSum_def, godunovUpwindSum_def]
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  rw [div_pow, div_pow]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (withTopPosDiff_nonneg (m ν) t₁) (withTopPosDiff_mono_right (m ν) h) 2)
    (sq_nonneg (Δ ν))

/-- Antitonicity of `godunovUpwindSum` in the neighbor vector `m : Fin d → WithTop ℝ`. -/
theorem godunovUpwindSum_antitone_m {d : ℕ} {Δ : Fin d → ℝ} {m₁ m₂ : Fin d → WithTop ℝ} {t : ℝ}
    (h : ∀ ν, m₁ ν ≤ m₂ ν) : godunovUpwindSum Δ m₂ t ≤ godunovUpwindSum Δ m₁ t := by
  rw [godunovUpwindSum_def, godunovUpwindSum_def]
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  rw [div_pow, div_pow]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (withTopPosDiff_nonneg (m₂ ν) t) (withTopPosDiff_antitone_left (h ν) t) 2)
    (sq_nonneg (Δ ν))

/-- Invariance of `godunovUpwindSum` under simultaneous coordinate permutation `σ : Fin d ≃ Fin d`
of `Δ` and `m`. -/
theorem godunovUpwindSum_comp_equiv {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {t : ℝ}
    (σ : Fin d ≃ Fin d) : godunovUpwindSum (Δ ∘ σ) (m ∘ σ) t = godunovUpwindSum Δ m t := by
  rw [godunovUpwindSum_def, godunovUpwindSum_def]
  exact Equiv.sum_comp σ fun ν ↦ (withTopPosDiff (m ν) t / Δ ν) ^ 2

@[simp] theorem godunovUpwindSum_add_const {d : ℕ} (Δ : Fin d → ℝ) (m : Fin d → WithTop ℝ)
    (t c : ℝ) :
    godunovUpwindSum Δ (fun ν ↦ m ν + (c : WithTop ℝ)) (t + c) = godunovUpwindSum Δ m t := by
  simp [godunovUpwindSum_def]

/-- Upwind truncation invariance of `godunovUpwindSum` at `t`: modifying coordinates with `m₁ ν ≥ t`
while keeping them at least `t` and preserving coordinates with `m₁ ν < t` leaves the residual
unchanged. -/
theorem godunovUpwindSum_eq_of_eq_on_lt {d : ℕ} (Δ : Fin d → ℝ) {m₁ m₂ : Fin d → WithTop ℝ}
    {t : ℝ} (hlt : ∀ ν, m₁ ν < (t : WithTop ℝ) → m₂ ν = m₁ ν)
    (hge : ∀ ν, (t : WithTop ℝ) ≤ m₁ ν → (t : WithTop ℝ) ≤ m₂ ν) :
    godunovUpwindSum Δ m₂ t = godunovUpwindSum Δ m₁ t := by
  rw [godunovUpwindSum_def, godunovUpwindSum_def]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [withTopPosDiff_eq_of_eq_on_lt (hlt ν) (hge ν)]

/-- Strict monotonicity of `godunovUpwindSum` in `t` on the active causal region: for positive grid
spacings `Δ ν > 0`, if `t₁ < t₂` and `∃ ν, m ν < (t₂ : WithTop ℝ)`, then
`godunovUpwindSum Δ m t₁ < godunovUpwindSum Δ m t₂`. -/
theorem godunovUpwindSum_strictMono_of_lt {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ}
    {t₁ t₂ : ℝ} (hΔ : ∀ ν, 0 < Δ ν) (ht : t₁ < t₂) (hm : ∃ ν, m ν < (t₂ : WithTop ℝ)) :
    godunovUpwindSum Δ m t₁ < godunovUpwindSum Δ m t₂ := by
  rcases hm with ⟨ν₀, hν₀⟩
  rw [godunovUpwindSum_def, godunovUpwindSum_def]
  refine Finset.sum_lt_sum (fun ν _ ↦ ?_) ⟨ν₀, Finset.mem_univ ν₀, ?_⟩
  · rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (withTopPosDiff_nonneg (m ν) t₁) (withTopPosDiff_mono_right (m ν) ht.le) 2)
      (sq_nonneg (Δ ν))
  · have hlt_div : withTopPosDiff (m ν₀) t₁ / Δ ν₀ < withTopPosDiff (m ν₀) t₂ / Δ ν₀ :=
      div_lt_div_of_pos_right (withTopPosDiff_strictMono_right_of_lt ht hν₀) (hΔ ν₀)
    exact pow_lt_pow_left₀ hlt_div
      (div_nonneg (withTopPosDiff_nonneg (m ν₀) t₁) (hΔ ν₀).le) two_ne_zero

end GodunovUpwindSum

/-! ### 3. Causal Local Root Predicate and Well-Posedness -/

section LocalRoot

/-- `IsGodunovLocalRoot Δ m f t` states that `t : ℝ` is a causal local solution of the discrete
Godunov Eikonal equation: at least one neighbor satisfies `m ν < t` and
`godunovUpwindSum Δ m t = (1 / f) ^ 2`. -/
def IsGodunovLocalRoot {d : ℕ} (Δ : Fin d → ℝ) (m : Fin d → WithTop ℝ) (f : ℝ) (t : ℝ) : Prop :=
  (∃ ν : Fin d, m ν < (t : WithTop ℝ)) ∧ godunovUpwindSum Δ m t = (1 / f) ^ 2

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.IsGodunovLocalRoot`. -/
theorem isGodunovLocalRoot_def {d : ℕ} (Δ : Fin d → ℝ) (m : Fin d → WithTop ℝ) (f : ℝ) (t : ℝ) :
    IsGodunovLocalRoot Δ m f t =
      ((∃ ν : Fin d, m ν < (t : WithTop ℝ)) ∧ godunovUpwindSum Δ m t = (1 / f) ^ 2) := by rfl

/-- Equivalence unfolding of `PaperLib.NumericalAnalysis.IsGodunovLocalRoot`. -/
theorem isGodunovLocalRoot_iff {d : ℕ} (Δ : Fin d → ℝ) (m : Fin d → WithTop ℝ) (f : ℝ) (t : ℝ) :
    IsGodunovLocalRoot Δ m f t ↔
      (∃ ν : Fin d, m ν < (t : WithTop ℝ)) ∧ godunovUpwindSum Δ m t = (1 / f) ^ 2 := by rfl

/-- Every causal Godunov local root admits at least one strictly smaller neighbor. -/
theorem IsGodunovLocalRoot.exists_lt {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f t : ℝ}
    (h : IsGodunovLocalRoot Δ m f t) : ∃ ν : Fin d, m ν < (t : WithTop ℝ) :=
  (isGodunovLocalRoot_iff Δ m f t).mp h |>.1

/-- Every causal Godunov local root satisfies the quadratic residual identity. -/
theorem IsGodunovLocalRoot.sum_eq {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f t : ℝ}
    (h : IsGodunovLocalRoot Δ m f t) : godunovUpwindSum Δ m t = (1 / f) ^ 2 :=
  (isGodunovLocalRoot_iff Δ m f t).mp h |>.2

/-- Every causal Godunov local root implies that at least one neighbor value is finite (`≠ ⊤`). -/
theorem IsGodunovLocalRoot.exists_ne_top {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f t : ℝ}
    (h : IsGodunovLocalRoot Δ m f t) : ∃ ν : Fin d, m ν ≠ ⊤ := by
  rcases h.exists_lt with ⟨ν, hν⟩; exact ⟨ν, ne_top_of_lt hν⟩

/-- When `Δ ν > 0` and `f > 0`, strict causality `∃ ν, m ν < t` follows automatically from
`(1 / f) ^ 2 > 0`, so `IsGodunovLocalRoot` reduces to `godunovUpwindSum Δ m t = (1 / f) ^ 2`. -/
theorem isGodunovLocalRoot_iff_sum_eq {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f t : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) :
    IsGodunovLocalRoot Δ m f t ↔ godunovUpwindSum Δ m t = (1 / f) ^ 2 := by
  rw [isGodunovLocalRoot_iff]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨?_, hsum⟩⟩
  rw [← godunovUpwindSum_pos_iff hΔ, hsum]; positivity

/-- Coordinate-permutation invariance of `IsGodunovLocalRoot`. -/
theorem isGodunovLocalRoot_comp_equiv {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f t : ℝ}
    (σ : Fin d ≃ Fin d) :
    IsGodunovLocalRoot (Δ ∘ σ) (m ∘ σ) f t ↔ IsGodunovLocalRoot Δ m f t := by
  rw [isGodunovLocalRoot_iff, isGodunovLocalRoot_iff, godunovUpwindSum_comp_equiv]
  exact and_congr
    ⟨fun ⟨ν, hν⟩ ↦ ⟨σ ν, hν⟩, fun ⟨ν, hν⟩ ↦ ⟨σ.symm ν, by simpa using hν⟩⟩ Iff.rfl

/-- Uniqueness of the causal local Godunov root for positive grid spacings `Δ ν > 0`. -/
theorem IsGodunovLocalRoot.unique {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f t₁ t₂ : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (h₁ : IsGodunovLocalRoot Δ m f t₁) (h₂ : IsGodunovLocalRoot Δ m f t₂) :
    t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · linarith [godunovUpwindSum_strictMono_of_lt hΔ hlt h₂.exists_lt, h₁.sum_eq, h₂.sum_eq]
  · rfl
  · linarith [godunovUpwindSum_strictMono_of_lt hΔ hgt h₁.exists_lt, h₁.sum_eq, h₂.sum_eq]

/-- **Well-posedness of the local Godunov Eikonal equation**: for `Δ ν > 0`, `f > 0`, and
`∃ ν, m ν ≠ ⊤`, there exists a unique causal root `t : ℝ` with `IsGodunovLocalRoot Δ m f t`. -/
theorem existsUnique_isGodunovLocalRoot {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) (hm : ∃ ν, m ν ≠ ⊤) :
    ∃! t : ℝ, IsGodunovLocalRoot Δ m f t := by
  rcases hm with ⟨ν₀, hν₀⟩
  obtain ⟨ν_min, -, hmin_eq⟩ := Finset.exists_mem_eq_inf Finset.univ ⟨ν₀, Finset.mem_univ ν₀⟩ m
  have hinf_lt_top : Finset.univ.inf m < ⊤ :=
    lt_of_le_of_lt (Finset.inf_le (Finset.mem_univ ν₀)) (lt_top_iff_ne_top.mpr hν₀)
  obtain ⟨a, ha_coe⟩ : ∃ a : ℝ, (a : WithTop ℝ) = Finset.univ.inf m :=
    WithTop.ne_top_iff_exists.mp hinf_lt_top.ne
  have hm_min : m ν_min = (a : WithTop ℝ) := hmin_eq.symm.trans ha_coe.symm
  have ha_le : ∀ ν : Fin d, (a : WithTop ℝ) ≤ m ν := fun ν ↦ by
    rw [ha_coe]; exact Finset.inf_le (Finset.mem_univ ν)
  have hsum_a : godunovUpwindSum Δ m a = 0 := (godunovUpwindSum_eq_zero_iff hΔ).mpr ha_le
  let b : ℝ := a + Δ ν_min / f
  have hab : a ≤ b := le_add_of_nonneg_right (div_pos (hΔ ν_min) hf).le
  have hdiff_b : withTopPosDiff (m ν_min) b = Δ ν_min / f := by
    rw [hm_min, withTopPosDiff_coe_of_le hab]; dsimp [b]; ring
  have hsum_b : (1 / f) ^ 2 ≤ godunovUpwindSum Δ m b := by
    calc
      (1 / f) ^ 2 = (withTopPosDiff (m ν_min) b / Δ ν_min) ^ 2 := by
        rw [hdiff_b, div_right_comm, div_self (hΔ ν_min).ne']
      _ ≤ godunovUpwindSum Δ m b := single_le_godunovUpwindSum Δ m b ν_min
  have hmem : (1 / f) ^ 2 ∈ Set.Icc (godunovUpwindSum Δ m a) (godunovUpwindSum Δ m b) := by
    rw [hsum_a]; exact ⟨sq_nonneg _, hsum_b⟩
  obtain ⟨t, -, ht_sum⟩ :=
    intermediate_value_Icc hab (continuous_godunovUpwindSum Δ m).continuousOn hmem
  have ht_root : IsGodunovLocalRoot Δ m f t := (isGodunovLocalRoot_iff_sum_eq hΔ hf).mpr ht_sum
  exact ⟨t, ht_root, fun t' ht' ↦ IsGodunovLocalRoot.unique hΔ ht' ht_root⟩

end LocalRoot

/-! ### 4. Total `WithTop ℝ` Local Godunov Operator (`godunovLocal`) -/

section GodunovLocal

/-- Total `WithTop ℝ`-valued multi-dimensional Godunov local Eikonal solver: returns the unique
causal root `t : ℝ` (coerced to `WithTop ℝ`) when `∀ ν, 0 < Δ ν`, `0 < f`, and `∃ ν, m ν ≠ ⊤`,
and returns `⊤` otherwise. -/
def godunovLocal {d : ℕ} (Δ : Fin d → ℝ) (m : Fin d → WithTop ℝ) (f : ℝ) : WithTop ℝ :=
  if h : (∀ ν, 0 < Δ ν) ∧ 0 < f ∧ (∃ ν, m ν ≠ ⊤) then
    (((existsUnique_isGodunovLocalRoot h.1 h.2.1 h.2.2).exists.choose : ℝ) : WithTop ℝ)
  else ⊤

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.godunovLocal`. -/
theorem godunovLocal_def {d : ℕ} (Δ : Fin d → ℝ) (m : Fin d → WithTop ℝ) (f : ℝ) :
    godunovLocal Δ m f =
      if h : (∀ ν, 0 < Δ ν) ∧ 0 < f ∧ (∃ ν, m ν ≠ ⊤) then
        (((existsUnique_isGodunovLocalRoot h.1 h.2.1 h.2.2).exists.choose : ℝ) : WithTop ℝ)
      else ⊤ := by rfl

@[simp] theorem godunovLocal_const_top {d : ℕ} (Δ : Fin d → ℝ) (f : ℝ) :
    godunovLocal Δ (fun _ ↦ ⊤) f = ⊤ := by
  rw [godunovLocal_def]; split_ifs with h
  · rcases h.2.2 with ⟨_, hν⟩; exact absurd rfl hν
  · rfl

/-- In zero dimensions, `godunovLocal` evaluates to `⊤`. -/
theorem godunovLocal_fin0 (Δ : Fin 0 → ℝ) (m : Fin 0 → WithTop ℝ) (f : ℝ) :
    godunovLocal Δ m f = ⊤ := by
  rw [godunovLocal_def]; split_ifs with h
  · rcases h.2.2 with ⟨ν, -⟩; exact Fin.elim0 ν
  · rfl

/-- Outside the positive grid-spacing domain, `godunovLocal` returns `⊤`. -/
theorem godunovLocal_eq_top_of_not_pos_step {d : ℕ} {Δ : Fin d → ℝ} (hΔ : ¬ ∀ ν, 0 < Δ ν)
    (m : Fin d → WithTop ℝ) (f : ℝ) : godunovLocal Δ m f = ⊤ := by
  rw [godunovLocal_def]; split_ifs with h
  · exact absurd h.1 hΔ
  · rfl

/-- For nonpositive propagation speeds `f ≤ 0`, `godunovLocal` returns `⊤`. -/
theorem godunovLocal_eq_top_of_nonpos_speed {d : ℕ} (Δ : Fin d → ℝ) (m : Fin d → WithTop ℝ)
    {f : ℝ} (hf : f ≤ 0) : godunovLocal Δ m f = ⊤ := by
  rw [godunovLocal_def]; split_ifs with h
  · exact absurd h.2.1 (not_lt_of_ge hf)
  · rfl

/-- Under `Δ ν > 0` and `f > 0`, `godunovLocal Δ m f = ⊤` iff all neighbors are `⊤`. -/
theorem godunovLocal_eq_top_iff {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) : godunovLocal Δ m f = ⊤ ↔ ∀ ν, m ν = ⊤ := by
  rw [godunovLocal_def]; split_ifs with h
  · refine ⟨fun htop ↦ absurd htop WithTop.coe_ne_top, fun hall ↦ ?_⟩
    rcases h.2.2 with ⟨ν, hν⟩; exact absurd (hall ν) hν
  · refine ⟨fun _ ν ↦ ?_, fun _ ↦ rfl⟩
    by_contra hν; exact h ⟨hΔ, hf, ν, hν⟩

/-- Under `Δ ν > 0` and `f > 0`, `godunovLocal Δ m f ≠ ⊤` iff at least one neighbor is finite. -/
theorem godunovLocal_ne_top_iff {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) : godunovLocal Δ m f ≠ ⊤ ↔ ∃ ν, m ν ≠ ⊤ := by
  rw [Ne, godunovLocal_eq_top_iff hΔ hf]; push Not; rfl

/-- Under `Δ ν > 0`, `f > 0`, and `∃ ν, m ν ≠ ⊤`, `godunovLocal Δ m f` is a finite real value
satisfying `IsGodunovLocalRoot Δ m f`. -/
theorem exists_godunovLocal_eq_coe {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) (hm : ∃ ν, m ν ≠ ⊤) :
    ∃ t : ℝ, godunovLocal Δ m f = (t : WithTop ℝ) ∧ IsGodunovLocalRoot Δ m f t := by
  refine ⟨(existsUnique_isGodunovLocalRoot hΔ hf hm).exists.choose, ?_,
    (existsUnique_isGodunovLocalRoot hΔ hf hm).exists.choose_spec⟩
  rw [godunovLocal_def]; split_ifs with h
  · rfl
  · exact absurd ⟨hΔ, hf, hm⟩ h

/-- Under `Δ ν > 0` and `f > 0`, `godunovLocal Δ m f = (t : WithTop ℝ)` iff
`IsGodunovLocalRoot Δ m f t`. -/
theorem godunovLocal_eq_coe_iff {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f t : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) :
    godunovLocal Δ m f = (t : WithTop ℝ) ↔ IsGodunovLocalRoot Δ m f t := by
  constructor
  · intro heq
    have hne : godunovLocal Δ m f ≠ ⊤ := by rw [heq]; exact WithTop.coe_ne_top
    obtain ⟨t₀, ht₀_eq, ht₀_root⟩ :=
      exists_godunovLocal_eq_coe hΔ hf ((godunovLocal_ne_top_iff hΔ hf).mp hne)
    exact WithTop.coe_inj.mp (ht₀_eq.symm.trans heq) ▸ ht₀_root
  · intro hroot
    obtain ⟨t₀, ht₀_eq, ht₀_root⟩ := exists_godunovLocal_eq_coe hΔ hf hroot.exists_ne_top
    rw [ht₀_eq, WithTop.coe_inj]; exact IsGodunovLocalRoot.unique hΔ ht₀_root hroot

/-- Under `Δ ν > 0` and `f > 0`, `godunovLocal Δ m f = (t : WithTop ℝ)` iff
`godunovUpwindSum Δ m t = (1 / f) ^ 2`. -/
theorem godunovLocal_eq_coe_iff_sum {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f t : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) :
    godunovLocal Δ m f = (t : WithTop ℝ) ↔ godunovUpwindSum Δ m t = (1 / f) ^ 2 := by
  rw [godunovLocal_eq_coe_iff hΔ hf, isGodunovLocalRoot_iff_sum_eq hΔ hf]

/-- Discrete supersolution characterization: under `Δ ν > 0` and `f > 0`,
`godunovLocal Δ m f ≤ (t : WithTop ℝ)` iff `(1 / f) ^ 2 ≤ godunovUpwindSum Δ m t`. -/
theorem godunovLocal_le_coe_iff {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f t : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) :
    godunovLocal Δ m f ≤ (t : WithTop ℝ) ↔ (1 / f) ^ 2 ≤ godunovUpwindSum Δ m t := by
  constructor
  · intro hle
    have hne : godunovLocal Δ m f ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
    obtain ⟨t₀, ht₀_eq, ht₀_root⟩ :=
      exists_godunovLocal_eq_coe hΔ hf ((godunovLocal_ne_top_iff hΔ hf).mp hne)
    rw [← ht₀_root.sum_eq]
    exact godunovUpwindSum_mono_right Δ m (WithTop.coe_le_coe.mp (ht₀_eq ▸ hle))
  · intro hge
    have hpos : 0 < godunovUpwindSum Δ m t := lt_of_lt_of_le (by positivity) hge
    obtain ⟨ν, hν⟩ := (godunovUpwindSum_pos_iff hΔ).mp hpos
    obtain ⟨t₀, ht₀_eq, ht₀_root⟩ := exists_godunovLocal_eq_coe hΔ hf ⟨ν, ne_top_of_lt hν⟩
    rw [ht₀_eq, WithTop.coe_le_coe]; by_contra! hlt
    linarith [godunovUpwindSum_strictMono_of_lt hΔ hlt ht₀_root.exists_lt, ht₀_root.sum_eq]

/-- Strict lower-bound characterization: under `Δ ν > 0` and `f > 0`,
`(t : WithTop ℝ) < godunovLocal Δ m f` iff `godunovUpwindSum Δ m t < (1 / f) ^ 2`. -/
theorem coe_lt_godunovLocal_iff {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f t : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) :
    (t : WithTop ℝ) < godunovLocal Δ m f ↔ godunovUpwindSum Δ m t < (1 / f) ^ 2 := by
  rw [← not_le, godunovLocal_le_coe_iff hΔ hf, not_le]

/-- Discrete subsolution characterization: under `Δ ν > 0` and `f > 0`,
`(t : WithTop ℝ) ≤ godunovLocal Δ m f` iff `godunovUpwindSum Δ m t ≤ (1 / f) ^ 2`. -/
theorem coe_le_godunovLocal_iff {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f t : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) :
    (t : WithTop ℝ) ≤ godunovLocal Δ m f ↔ godunovUpwindSum Δ m t ≤ (1 / f) ^ 2 := by
  by_cases hm : ∃ ν, m ν ≠ ⊤
  · obtain ⟨t₀, ht₀_eq, ht₀_root⟩ := exists_godunovLocal_eq_coe hΔ hf hm
    rw [ht₀_eq, WithTop.coe_le_coe]
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · rw [← ht₀_root.sum_eq]; exact godunovUpwindSum_mono_right Δ m hle
    · by_contra! hlt
      rcases ht₀_root.exists_lt with ⟨ν, hν⟩
      have hνt : ∃ μ, m μ < (t : WithTop ℝ) := ⟨ν, lt_trans hν (WithTop.coe_lt_coe.mpr hlt)⟩
      linarith [godunovUpwindSum_strictMono_of_lt hΔ hlt hνt, ht₀_root.sum_eq]
  · push Not at hm
    rw [(godunovLocal_eq_top_iff hΔ hf).mpr hm, (funext hm : m = fun _ ↦ ⊤),
      godunovUpwindSum_const_top]
    exact ⟨fun _ ↦ sq_nonneg _, fun _ ↦ le_top⟩

/-- Strict upper-bound characterization: under `Δ ν > 0` and `f > 0`,
`godunovLocal Δ m f < (t : WithTop ℝ)` iff `(1 / f) ^ 2 < godunovUpwindSum Δ m t`. -/
theorem godunovLocal_lt_coe_iff {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f t : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) :
    godunovLocal Δ m f < (t : WithTop ℝ) ↔ (1 / f) ^ 2 < godunovUpwindSum Δ m t := by
  rw [← not_le, coe_le_godunovLocal_iff hΔ hf, not_le]

/-- **Strict upwind causality**: whenever at least one neighbor is finite, `godunovLocal Δ m f` is
strictly greater than at least one neighbor `m ν`. -/
theorem exists_lt_godunovLocal {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) (hm : ∃ ν, m ν ≠ ⊤) :
    ∃ ν, m ν < godunovLocal Δ m f := by
  obtain ⟨t, ht_eq, ht_root⟩ := exists_godunovLocal_eq_coe hΔ hf hm
  rw [ht_eq]; exact ht_root.exists_lt

/-- **Minimum-neighbor strict causality**: whenever at least one neighbor is finite,
`Finset.univ.inf m < godunovLocal Δ m f`. -/
theorem inf_lt_godunovLocal {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) (hm : ∃ ν, m ν ≠ ⊤) :
    Finset.univ.inf m < godunovLocal Δ m f := by
  obtain ⟨ν, hν⟩ := exists_lt_godunovLocal hΔ hf hm
  exact lt_of_le_of_lt (Finset.inf_le (Finset.mem_univ ν)) hν

/-- **Single-axis travel-time upper bound**: if `m ν = r`, then
`godunovLocal Δ m f ≤ r + Δ ν / f`. -/
theorem godunovLocal_le_add_step {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) (ν : Fin d) {r : ℝ} (hm : m ν = (r : WithTop ℝ)) :
    godunovLocal Δ m f ≤ ((r + Δ ν / f : ℝ) : WithTop ℝ) := by
  rw [godunovLocal_le_coe_iff hΔ hf]
  have hdiff : withTopPosDiff (m ν) (r + Δ ν / f) = Δ ν / f := by
    rw [hm, withTopPosDiff_coe_of_le (le_add_of_nonneg_right (div_nonneg (hΔ ν).le hf.le))]; ring
  calc
    (1 / f) ^ 2 = (withTopPosDiff (m ν) (r + Δ ν / f) / Δ ν) ^ 2 := by
      rw [hdiff, div_right_comm, div_self (hΔ ν).ne']
    _ ≤ godunovUpwindSum Δ m (r + Δ ν / f) := single_le_godunovUpwindSum Δ m (r + Δ ν / f) ν

/-- **Order monotonicity (discrete comparison principle)** of `godunovLocal` in `m`. -/
theorem godunovLocal_mono {d : ℕ} {Δ : Fin d → ℝ} {f : ℝ} {m₁ m₂ : Fin d → WithTop ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) (hle : ∀ ν, m₁ ν ≤ m₂ ν) :
    godunovLocal Δ m₁ f ≤ godunovLocal Δ m₂ f := by
  cases hm₂ : godunovLocal Δ m₂ f with
  | top => exact le_top
  | coe t =>
    rw [godunovLocal_le_coe_iff hΔ hf, ← (godunovLocal_eq_coe_iff_sum hΔ hf).mp hm₂]
    exact godunovUpwindSum_antitone_m hle

/-- **Speed antitonicity** of `godunovLocal`: for `0 < f₁ ≤ f₂`,
`godunovLocal Δ m f₂ ≤ godunovLocal Δ m f₁`. -/
theorem godunovLocal_antitone_speed {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f₁ f₂ : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf₁ : 0 < f₁) (hfle : f₁ ≤ f₂) :
    godunovLocal Δ m f₂ ≤ godunovLocal Δ m f₁ := by
  have hf₂ : 0 < f₂ := lt_of_lt_of_le hf₁ hfle
  cases hm₁ : godunovLocal Δ m f₁ with
  | top => exact le_top
  | coe t =>
    rw [godunovLocal_le_coe_iff hΔ hf₂, (godunovLocal_eq_coe_iff_sum hΔ hf₁).mp hm₁]
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hf₁ hfle) 2

/-- **Coordinate-permutation symmetry** of `godunovLocal` under any `σ : Fin d ≃ Fin d`. -/
theorem godunovLocal_comp_equiv {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f : ℝ}
    (σ : Fin d ≃ Fin d) : godunovLocal (Δ ∘ σ) (m ∘ σ) f = godunovLocal Δ m f := by
  have hΔ_iff : (∀ ν, 0 < (Δ ∘ σ) ν) ↔ ∀ ν, 0 < Δ ν :=
    ⟨fun h ν ↦ by simpa using h (σ.symm ν), fun h ν ↦ h (σ ν)⟩
  have hm_iff : (∃ ν, (m ∘ σ) ν ≠ ⊤) ↔ ∃ ν, m ν ≠ ⊤ :=
    ⟨fun ⟨ν, hν⟩ ↦ ⟨σ ν, hν⟩, fun ⟨ν, hν⟩ ↦ ⟨σ.symm ν, by simpa using hν⟩⟩
  by_cases hc : (∀ ν, 0 < Δ ν) ∧ 0 < f ∧ (∃ ν, m ν ≠ ⊤)
  · rcases hc with ⟨hΔ, hf, hm⟩
    obtain ⟨t, ht_eq, ht_root⟩ := exists_godunovLocal_eq_coe hΔ hf hm
    rw [ht_eq, godunovLocal_eq_coe_iff (hΔ_iff.mpr hΔ) hf]
    exact (isGodunovLocalRoot_comp_equiv σ).mpr ht_root
  · rw [godunovLocal_def, godunovLocal_def]; split_ifs with h₁
    · exact absurd ⟨hΔ_iff.mp h₁.1, h₁.2.1, hm_iff.mp h₁.2.2⟩ hc
    · rfl

/-- **Additive shift equivariance** of `godunovLocal`: shifting all neighbor arrival times by `c`
shifts the local solution by `c`. -/
theorem godunovLocal_add_const {d : ℕ} {Δ : Fin d → ℝ} {m : Fin d → WithTop ℝ} {f : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) (c : ℝ) :
    godunovLocal Δ (fun ν ↦ m ν + (c : WithTop ℝ)) f = godunovLocal Δ m f + (c : WithTop ℝ) := by
  cases hm : godunovLocal Δ m f with
  | top =>
    have hall : ∀ ν, m ν = ⊤ := (godunovLocal_eq_top_iff hΔ hf).mp hm
    rw [WithTop.top_add, godunovLocal_eq_top_iff hΔ hf]
    intro ν; rw [hall ν, WithTop.top_add]
  | coe t =>
    rw [← WithTop.coe_add, godunovLocal_eq_coe_iff_sum hΔ hf, godunovUpwindSum_add_const]
    exact (godunovLocal_eq_coe_iff_sum hΔ hf).mp hm

/-! ### 5. Upwind Truncation Invariance and 1D Closed Form -/

/-- **Upwind Truncation Invariance**: if `godunovLocal Δ m₁ f = (t : WithTop ℝ)`, `m₂` agrees with
`m₁` on all strictly upwind coordinates `m₁ ν < t`, and `m₂` stays at least `t` on `t ≤ m₁ ν`, then
`godunovLocal Δ m₂ f = (t : WithTop ℝ)`. -/
theorem godunovLocal_eq_of_eq_on_lt {d : ℕ} {Δ : Fin d → ℝ} {m₁ m₂ : Fin d → WithTop ℝ}
    {f t : ℝ} (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) (h₁ : godunovLocal Δ m₁ f = (t : WithTop ℝ))
    (hlt : ∀ ν, m₁ ν < (t : WithTop ℝ) → m₂ ν = m₁ ν)
    (hge : ∀ ν, (t : WithTop ℝ) ≤ m₁ ν → (t : WithTop ℝ) ≤ m₂ ν) :
    godunovLocal Δ m₂ f = (t : WithTop ℝ) := by
  rw [godunovLocal_eq_coe_iff_sum hΔ hf] at h₁ ⊢
  rw [godunovUpwindSum_eq_of_eq_on_lt Δ hlt hge, h₁]

/-- **Upward Truncation Invariance**: if `godunovLocal Δ m₁ f = (t : WithTop ℝ)`, `m₁ ≤ m₂`
pointwise, and `m₂` agrees with `m₁` on `m₁ ν < t`, then `godunovLocal Δ m₂ f = (t : WithTop ℝ)`. -/
theorem godunovLocal_eq_of_ge_and_eq_on_lt {d : ℕ} {Δ : Fin d → ℝ} {m₁ m₂ : Fin d → WithTop ℝ}
    {f t : ℝ} (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) (h₁ : godunovLocal Δ m₁ f = (t : WithTop ℝ))
    (hge : ∀ ν, m₁ ν ≤ m₂ ν) (hlt : ∀ ν, m₁ ν < (t : WithTop ℝ) → m₂ ν = m₁ ν) :
    godunovLocal Δ m₂ f = (t : WithTop ℝ) :=
  godunovLocal_eq_of_eq_on_lt hΔ hf h₁ hlt (fun ν h ↦ h.trans (hge ν))

/-- **One-dimensional closed form** of `godunovLocal`: for `Δ 0 > 0` and `f > 0`,
`godunovLocal Δ m f = m 0 + Δ 0 / f` in `WithTop ℝ` (including `m 0 = ⊤`). -/
theorem godunovLocal_fin1 {Δ : Fin 1 → ℝ} {m : Fin 1 → WithTop ℝ} {f : ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hf : 0 < f) :
    godunovLocal Δ m f = m 0 + ((Δ 0 / f : ℝ) : WithTop ℝ) := by
  cases hm0 : m 0 with
  | top =>
    rw [WithTop.top_add, godunovLocal_eq_top_iff hΔ hf]
    intro ν; rw [Fin.eq_zero ν, hm0]
  | coe r =>
    rw [← WithTop.coe_add, godunovLocal_eq_coe_iff_sum hΔ hf, godunovUpwindSum_fin1, hm0,
      withTopPosDiff_coe_of_le (le_add_of_nonneg_right (div_nonneg (hΔ 0).le hf.le))]
    have hsub : r + Δ 0 / f - r = Δ 0 / f := by ring
    rw [hsub, div_right_comm, div_self (hΔ 0).ne']

/-- One-dimensional closed form for a finite neighbor arrival time `r : ℝ`. -/
theorem godunovLocal_fin1_coe {Δ : Fin 1 → ℝ} {r f : ℝ} (hΔ0 : 0 < Δ 0) (hf : 0 < f) :
    godunovLocal Δ (fun _ ↦ (r : WithTop ℝ)) f = ((r + Δ 0 / f : ℝ) : WithTop ℝ) := by
  have hΔ : ∀ ν : Fin 1, 0 < Δ ν := fun ν ↦ by rw [Fin.eq_zero ν]; exact hΔ0
  rw [godunovLocal_fin1 hΔ hf, WithTop.coe_add]

end GodunovLocal

/-! ### 6. Concrete `Fin 2` Non-Vacuity Witnesses and Hypothesis-Sharpness Checks -/

section BenchmarksFin2

/- Concrete anisotropic `Fin 2` witness with both neighbors strictly active: for `Δ = ![3, 4]`,
`m = ![1, 1]`, and `f = 1`, `godunovLocal` evaluates to `17 / 5`. -/
example :
    godunovLocal ![3, 4] ![(1 : WithTop ℝ), (1 : WithTop ℝ)] 1 = ((17 / 5 : ℝ) : WithTop ℝ) := by
  have hΔ : ∀ ν : Fin 2, 0 < (![3, 4] : Fin 2 → ℝ) ν := fun ν ↦ by fin_cases ν <;> norm_num
  rw [godunovLocal_eq_coe_iff_sum hΔ zero_lt_one, godunovUpwindSum_def, Fin.sum_univ_two]; norm_num

/- Concrete `Fin 2` witness with distinct strictly active neighbors: for `Δ = ![1, 1]`,
`m = ![0, 1]`, and `f = 1 / 5`, both axes are active at `t = 4` (`4 ^ 2 + 3 ^ 2 = 25`). -/
example :
    godunovLocal ![1, 1] ![(0 : WithTop ℝ), (1 : WithTop ℝ)] (1 / 5) = ((4 : ℝ) : WithTop ℝ) := by
  have hΔ : ∀ ν : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) ν := fun ν ↦ by fin_cases ν <;> norm_num
  rw [godunovLocal_eq_coe_iff_sum hΔ (by norm_num), godunovUpwindSum_def, Fin.sum_univ_two]
  norm_num

/- Concrete `Fin 2` witness in the one-sided caustic truncation regime: for `Δ = ![1, 1]`,
`m = ![0, 2]`, and `f = 1`, the downwind neighbor `m 1 = 2 ≥ 1` is inactive and matches `⊤`. -/
example :
    godunovLocal ![1, 1] ![(0 : WithTop ℝ), (2 : WithTop ℝ)] 1 = ((1 : ℝ) : WithTop ℝ) ∧
      godunovLocal ![1, 1] ![(0 : WithTop ℝ), ⊤] 1 = ((1 : ℝ) : WithTop ℝ) := by
  have hΔ : ∀ ν : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) ν := fun ν ↦ by fin_cases ν <;> norm_num
  have hfirst :
      godunovLocal ![1, 1] ![(0 : WithTop ℝ), (2 : WithTop ℝ)] 1 = ((1 : ℝ) : WithTop ℝ) := by
    rw [godunovLocal_eq_coe_iff_sum hΔ zero_lt_one, godunovUpwindSum_def, Fin.sum_univ_two]
    norm_num
  refine ⟨hfirst, godunovLocal_eq_of_ge_and_eq_on_lt hΔ zero_lt_one hfirst
    (fun ν ↦ by fin_cases ν <;> simp) (fun ν hlt ↦ ?_)⟩
  fin_cases ν
  · rfl
  · simp at hlt

/-- Sharpness of `∃ ν, m ν < (t₂ : WithTop ℝ)` in `godunovUpwindSum_strictMono_of_lt`: below the
minimum neighbor value on `Fin 2`, `godunovUpwindSum` vanishes identically. -/
theorem godunovUpwindSum_sharpness_below_inf_fin2 :
    (0 : ℝ) < 1 ∧
      godunovUpwindSum ![1, 1] ![(2 : WithTop ℝ), (3 : WithTop ℝ)] 0 =
        godunovUpwindSum ![1, 1] ![(2 : WithTop ℝ), (3 : WithTop ℝ)] 1 := by
  refine ⟨zero_lt_one, ?_⟩
  rw [godunovUpwindSum_def, godunovUpwindSum_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num

/-- Sharpness of `∀ ν, 0 < Δ ν` in `godunovUpwindSum_eq_zero_iff` and
`godunovUpwindSum_strictMono_of_lt`: if `Δ 0 = 0`, division-by-zero totalization kills the active
first coordinate on `Fin 2`. -/
theorem godunovUpwindSum_sharpness_zero_step_fin2 :
    ((0 : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ)) ∧
      godunovUpwindSum ![0, 1] ![(0 : WithTop ℝ), (2 : WithTop ℝ)] 0 =
        godunovUpwindSum ![0, 1] ![(0 : WithTop ℝ), (2 : WithTop ℝ)] 1 ∧
      godunovUpwindSum ![0, 1] ![(0 : WithTop ℝ), (2 : WithTop ℝ)] 1 = 0 := by
  refine ⟨WithTop.coe_lt_coe.mpr zero_lt_one, ?_, ?_⟩
  · rw [godunovUpwindSum_def, godunovUpwindSum_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  · rw [godunovUpwindSum_def, Fin.sum_univ_two]; norm_num

/-- Sharpness of `0 < f` in `isGodunovLocalRoot_iff_sum_eq` and `godunovLocal_eq_coe_iff`: at
`f = 0`, `godunovUpwindSum Δ m 1 = (1 / 0) ^ 2` holds without `IsGodunovLocalRoot`, and at
`f = -1`, `IsGodunovLocalRoot` holds at `t = 1` while `godunovLocal` returns `⊤`. -/
theorem godunovLocal_sharpness_nonpos_speed_fin2 :
    (godunovUpwindSum ![1, 1] ![(2 : WithTop ℝ), ⊤] 1 = (1 / (0 : ℝ)) ^ 2 ∧
      ¬ IsGodunovLocalRoot ![1, 1] ![(2 : WithTop ℝ), ⊤] 0 1) ∧
    (IsGodunovLocalRoot ![1, 1] ![(0 : WithTop ℝ), ⊤] (-1) 1 ∧
      godunovLocal ![1, 1] ![(0 : WithTop ℝ), ⊤] (-1) = ⊤) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, godunovLocal_eq_top_of_nonpos_speed _ _ (by norm_num)⟩⟩
  · rw [godunovUpwindSum_def, Fin.sum_univ_two]; norm_num
  · rw [isGodunovLocalRoot_iff]; rintro ⟨⟨ν, hν⟩, -⟩
    fin_cases ν
    · simp at hν
    · exact not_lt_of_ge le_top hν
  · rw [isGodunovLocalRoot_iff]; refine ⟨⟨0, by simp⟩, ?_⟩
    rw [godunovUpwindSum_def, Fin.sum_univ_two]; norm_num

/-- Sharpness of `(∀ ν, (t : WithTop ℝ) ≤ m₁ ν → (t : WithTop ℝ) ≤ m₂ ν)` in
`godunovLocal_eq_of_eq_on_lt`: lowering an inactive neighbor below `t` changes `godunovLocal` even
when all originally active coordinates `m₁ ν < t` are kept fixed. -/
theorem godunovLocal_sharpness_truncation_drop_fin2 :
    let m₁ : Fin 2 → WithTop ℝ := ![(0 : WithTop ℝ), (2 : WithTop ℝ)]
    let m₂ : Fin 2 → WithTop ℝ := ![(0 : WithTop ℝ), (0 : WithTop ℝ)]
    godunovLocal ![1, 1] m₁ 1 = ((1 : ℝ) : WithTop ℝ) ∧
      (∀ ν, m₁ ν < ((1 : ℝ) : WithTop ℝ) → m₂ ν = m₁ ν) ∧
      godunovLocal ![1, 1] m₂ 1 ≠ ((1 : ℝ) : WithTop ℝ) := by
  dsimp only
  have hΔ : ∀ ν : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) ν := fun ν ↦ by fin_cases ν <;> norm_num
  refine ⟨?_, fun ν hlt ↦ ?_, ?_⟩
  · rw [godunovLocal_eq_coe_iff_sum hΔ zero_lt_one, godunovUpwindSum_def, Fin.sum_univ_two]
    norm_num
  · fin_cases ν
    · rfl
    · simp at hlt
  · rw [Ne, godunovLocal_eq_coe_iff_sum hΔ zero_lt_one, godunovUpwindSum_def, Fin.sum_univ_two]
    norm_num

end BenchmarksFin2

end PaperLib.NumericalAnalysis
