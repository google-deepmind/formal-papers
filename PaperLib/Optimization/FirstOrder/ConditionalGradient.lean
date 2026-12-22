/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Extrema

/-!
# Conditional Gradient (Frank–Wolfe) Duality Gap, Jaggi Curvature, and Sublinear Rates

Projection-free first-order optimization on convex subsets `C ⊆ E` of a real vector space or normed
space, following Frank–Wolfe (1956) and Jaggi (2013): canonical open-loop step sizes
`η_k = 2 / (k + 2)`, linear-minimization duality gap `g_FW(C, df, x) = sup_{s ∈ C} df(x)(x - s)`,
affine-invariant Jaggi curvature constant `C_curv`, inexact conditional-gradient trajectories,
normed quadratic smoothness bridges, `O(1 / k)` primal suboptimality decay, and `O(1 / K)` minimum
duality-gap certificates.

## Main declarations

* `TauCeti.frankWolfeStepSize`: canonical conditional-gradient step size `2 / (k + 2)` with exact
  initial value `1`, strict antitonicity (`TauCeti.frankWolfeStepSize_strictAnti`), positivity, and
  unit-interval bounds.
* `TauCeti.frankWolfeGap`: linear-minimization duality gap `sSup ((fun s ↦ df x (x - s)) '' C)`
  with `BddAbove` / `Nonempty` order API, zero-differential vanishing
  (`TauCeti.frankWolfeGap_zero`), boundedness under `Bornology.IsBounded C`
  (`TauCeti.bddAbove_frankWolfe_image_of_isBounded_clm`,
  `TauCeti.bddAbove_frankWolfe_image_of_isBounded`), and attainment on compact sets
  (`TauCeti.exists_mem_eq_frankWolfeGap_of_isCompact_clm`,
  `TauCeti.exists_mem_eq_frankWolfeGap_of_isCompact`).
* `TauCeti.HasJaggiCurvatureOn` and `TauCeti.IsFrankWolfeSeqOn`: affine-invariant Jaggi curvature
  bound and inexact Frank–Wolfe conditional-gradient trajectory predicate, with monotonicity and
  projection helpers (`TauCeti.HasJaggiCurvatureOn.nonneg`, `TauCeti.HasJaggiCurvatureOn.mono`,
  `TauCeti.IsFrankWolfeSeqOn.mem`, `TauCeti.IsFrankWolfeSeqOn.mono_accuracy`).
* `TauCeti.frankWolfeGap_nonneg`, `TauCeti.sub_le_frankWolfeGap`,
  `TauCeti.frankWolfeGap_eq_zero_iff`, `TauCeti.isMinOn_of_frankWolfeGap_eq_zero`,
  `TauCeti.frankWolfeGap_eq_zero_iff_isMinOn`: first-order duality-gap optimality certificates.
* `TauCeti.hasJaggiCurvatureOn_of_quad_upper_bound`,
  `TauCeti.hasJaggiCurvatureOn_of_isBounded_quad_upper_bound`: quadratic upper-bound smoothness on
  bounded convex sets implies Jaggi curvature `L * D ^ 2` (and `L * Metric.diam C ^ 2`).
* `TauCeti.sub_le_of_isFrankWolfeSeqOn`: Jaggi's `2 * Ccurv * (1 + δ) / (k + 2)` primal
  suboptimality rate for all `k ≥ 1`.
* `TauCeti.exists_frankWolfeGap_le_of_exact`: minimum duality-gap certificate bound
  `9 * Ccurv / (2 * (K + 1))` over `k ∈ Finset.Icc K (2 * K)`.
* `TauCeti.exists_isFrankWolfeSeqOn_of_isCompact`: existence of exact Frank–Wolfe trajectories on
  compact convex subsets of real seminormed spaces.
* `TauCeti.exists_hasJaggiCurvatureOn_and_not`, `TauCeti.exists_frankWolfeGap_pos_and_zero`,
  `TauCeti.exists_isFrankWolfeSeqOn_and_not`: `[Nontrivial E]` positive and negative witnesses.

## References

* Takumi Fukunaga, Hiroyuki Kasai, *Fast block-coordinate Frank-Wolfe algorithm for semi-relaxed
  optimal transport*, arXiv:2103.05857 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology BigOperators

namespace TauCeti

/-! ### Open-loop step sizes -/

section StepSize

/-- Canonical open-loop *Frank–Wolfe step size* `η_k = 2 / (k + 2)` for `k : ℕ`. -/
def frankWolfeStepSize (k : ℕ) : ℝ := 2 / ((k : ℝ) + 2)

/-- Defining formula of `frankWolfeStepSize`. -/
theorem frankWolfeStepSize_def (k : ℕ) : frankWolfeStepSize k = 2 / ((k : ℝ) + 2) := (rfl)

/-- Initial Frank–Wolfe step size `η_0 = 1`. -/
@[simp, grind =]
theorem frankWolfeStepSize_zero : frankWolfeStepSize 0 = 1 := by
  norm_num [frankWolfeStepSize]

/-- The Frank–Wolfe step sizes `2 / (k + 2)` are strictly decreasing in `k`. -/
theorem frankWolfeStepSize_strictAnti : StrictAnti frankWolfeStepSize := by
  intro m n hmn
  rw [frankWolfeStepSize_def, frankWolfeStepSize_def]
  refine div_lt_div_of_pos_left two_pos (by positivity) ?_
  have hmn' : (m : ℝ) < (n : ℝ) := Nat.cast_lt.2 hmn
  linarith

/-- Every Frank–Wolfe step size `2 / (k + 2)` is strictly positive. -/
theorem frankWolfeStepSize_pos (k : ℕ) : 0 < frankWolfeStepSize k := by
  rw [frankWolfeStepSize_def]; positivity

/-- Every Frank–Wolfe step size is nonnegative. -/
theorem frankWolfeStepSize_nonneg (k : ℕ) : 0 ≤ frankWolfeStepSize k :=
  (frankWolfeStepSize_pos k).le

/-- Every Frank–Wolfe step size is at most `1`. -/
theorem frankWolfeStepSize_le_one (k : ℕ) : frankWolfeStepSize k ≤ 1 := by
  rw [frankWolfeStepSize_def, div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- Every Frank–Wolfe step size lies in `(0, 1]`. -/
theorem frankWolfeStepSize_mem_Ioc (k : ℕ) : frankWolfeStepSize k ∈ Ioc (0 : ℝ) 1 :=
  ⟨frankWolfeStepSize_pos k, frankWolfeStepSize_le_one k⟩

/-- Every Frank–Wolfe step size lies in `[0, 1]`. -/
theorem frankWolfeStepSize_mem_Icc (k : ℕ) : frankWolfeStepSize k ∈ Icc (0 : ℝ) 1 :=
  ⟨frankWolfeStepSize_nonneg k, frankWolfeStepSize_le_one k⟩

end StepSize

/-! ### Linearization duality gap, Jaggi curvature, and conditional-gradient trajectories -/

section VectorSpaceTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *Frank–Wolfe linearization duality gap* `sup_{s ∈ C} df(x)(x - s)` of `(C, df)` at `x : E`,
formulated via `sSup ((fun s ↦ df x (x - s)) '' C)`. -/
def frankWolfeGap (C : Set E) (df : E → E →ₗ[ℝ] ℝ) (x : E) : ℝ :=
  sSup ((fun s ↦ df x (x - s)) '' C)

/-- Defining formula of `frankWolfeGap`. -/
theorem frankWolfeGap_def (C : Set E) (df : E → E →ₗ[ℝ] ℝ) (x : E) :
    frankWolfeGap C df x = sSup ((fun s ↦ df x (x - s)) '' C) := (rfl)

/-- On the singleton `{x}`, the Frank–Wolfe duality gap at `x` vanishes. -/
@[simp, grind =]
theorem frankWolfeGap_singleton (df : E → E →ₗ[ℝ] ℝ) (x : E) :
    frankWolfeGap {x} df x = 0 := by
  simp [frankWolfeGap]

/-- For the zero differential `0`, the Frank–Wolfe duality gap vanishes unconditionally. -/
@[simp, grind =]
theorem frankWolfeGap_zero (C : Set E) (x : E) :
    frankWolfeGap C 0 x = 0 := by
  by_cases hC : C.Nonempty
  · simp [frankWolfeGap_def, hC.image_const]
  · rw [Set.not_nonempty_iff_eq_empty.1 hC]
    simp [frankWolfeGap_def]

/-- Any point `s ∈ C` gives a lower bound `df x (x - s) ≤ frankWolfeGap C df x` once the image is
bounded above. -/
theorem le_frankWolfeGap {C : Set E} {df : E → E →ₗ[ℝ] ℝ} {x s : E}
    (hbdd : BddAbove ((fun z ↦ df x (x - z)) '' C)) (hs : s ∈ C) :
    df x (x - s) ≤ frankWolfeGap C df x :=
  le_csSup hbdd (mem_image_of_mem _ hs)

/-- Upper-bound characterization of `frankWolfeGap` on a nonempty set with bounded-above
linearization image. -/
theorem frankWolfeGap_le_iff {C : Set E} {df : E → E →ₗ[ℝ] ℝ} {x : E} {c : ℝ}
    (hC : C.Nonempty) (hbdd : BddAbove ((fun z ↦ df x (x - z)) '' C)) :
    frankWolfeGap C df x ≤ c ↔ ∀ s ∈ C, df x (x - s) ≤ c := by
  rw [frankWolfeGap_def, csSup_le_iff hbdd (hC.image _), forall_mem_image]

/-- At any feasible point `x ∈ C` with bounded-above linearization image, the Frank–Wolfe duality
gap is nonnegative. -/
theorem frankWolfeGap_nonneg {C : Set E} {df : E → E →ₗ[ℝ] ℝ} {x : E}
    (hx : x ∈ C) (hbdd : BddAbove ((fun z ↦ df x (x - z)) '' C)) :
    0 ≤ frankWolfeGap C df x := by
  simpa using le_frankWolfeGap hbdd hx

/-- **First-order duality-gap certificate.** Whenever `df` is a first-order underestimator of `f`
on `C` (`f y + df y (w - y) ≤ f w`), `frankWolfeGap C df x` upper-bounds primal suboptimality
`f x - f z` against every `z ∈ C`. -/
theorem sub_le_frankWolfeGap {C : Set E} {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ} {x z : E}
    (hsupp : ∀ y ∈ C, ∀ w ∈ C, f y + df y (w - y) ≤ f w)
    (hx : x ∈ C) (hbdd : BddAbove ((fun s ↦ df x (x - s)) '' C)) (hz : z ∈ C) :
    f x - f z ≤ frankWolfeGap C df x := by
  have h1 := hsupp x hx z hz
  have h2 := le_frankWolfeGap hbdd hz
  have hneg : df x (x - z) = -df x (z - x) := by rw [← map_neg, neg_sub]
  linarith

/-- **Zero-gap variational inequality equivalence.** For `x ∈ C` with bounded-above linearization
image, `frankWolfeGap C df x = 0` holds if and only if `0 ≤ df x (z - x)` for all `z ∈ C`. -/
theorem frankWolfeGap_eq_zero_iff {C : Set E} {df : E → E →ₗ[ℝ] ℝ} {x : E}
    (hx : x ∈ C) (hbdd : BddAbove ((fun s ↦ df x (x - s)) '' C)) :
    frankWolfeGap C df x = 0 ↔ ∀ z ∈ C, 0 ≤ df x (z - x) := by
  have hne : C.Nonempty := ⟨x, hx⟩
  constructor
  · intro h0 z hz
    have hle : df x (x - z) ≤ 0 := (frankWolfeGap_le_iff hne hbdd).1 h0.le z hz
    have hneg : df x (x - z) = -df x (z - x) := by rw [← map_neg, neg_sub]
    linarith
  · intro hall
    refine le_antisymm ((frankWolfeGap_le_iff hne hbdd).2 fun s hs ↦ ?_)
      (frankWolfeGap_nonneg hx hbdd)
    have hneg : df x (x - s) = -df x (s - x) := by rw [← map_neg, neg_sub]
    linarith [hall s hs]

/-- Vanishing Frank–Wolfe duality gap certifies global optimality of `x ∈ C` whenever `df`
supports `f` from below on `C`. -/
theorem isMinOn_of_frankWolfeGap_eq_zero {C : Set E} {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ} {x : E}
    (hsupp : ∀ y ∈ C, ∀ w ∈ C, f y + df y (w - y) ≤ f w)
    (hx : x ∈ C) (hbdd : BddAbove ((fun s ↦ df x (x - s)) '' C))
    (hgap : frankWolfeGap C df x = 0) :
    IsMinOn f C x := by
  refine isMinOn_iff.2 fun z hz ↦ ?_
  linarith [sub_le_frankWolfeGap hsupp hx hbdd hz]

/-- *Jaggi's affine-invariant curvature condition* on `C` with constant `Ccurv`: `0 ≤ Ccurv` and
`f (x + η • (s - x)) ≤ f x + η * df x (s - x) + Ccurv / 2 * η ^ 2` for all `x, s ∈ C` and
`η ∈ [0, 1]`. -/
def HasJaggiCurvatureOn (C : Set E) (Ccurv : ℝ) (f : E → ℝ) (df : E → E →ₗ[ℝ] ℝ) : Prop :=
  0 ≤ Ccurv ∧
    ∀ x ∈ C, ∀ s ∈ C, ∀ η ∈ Icc (0 : ℝ) 1,
      f (x + η • (s - x)) ≤ f x + η * df x (s - x) + Ccurv / 2 * η ^ 2

/-- Defining condition for `HasJaggiCurvatureOn`. -/
theorem hasJaggiCurvatureOn_def (C : Set E) (Ccurv : ℝ) (f : E → ℝ) (df : E → E →ₗ[ℝ] ℝ) :
    HasJaggiCurvatureOn C Ccurv f df ↔
      0 ≤ Ccurv ∧ ∀ x ∈ C, ∀ s ∈ C, ∀ η ∈ Icc (0 : ℝ) 1,
        f (x + η • (s - x)) ≤ f x + η * df x (s - x) + Ccurv / 2 * η ^ 2 := (Iff.rfl)

/-- Equivalence characterization of `HasJaggiCurvatureOn`. -/
@[simp, grind =]
theorem hasJaggiCurvatureOn_iff {C : Set E} {Ccurv : ℝ} {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ} :
    HasJaggiCurvatureOn C Ccurv f df ↔
      0 ≤ Ccurv ∧ ∀ x ∈ C, ∀ s ∈ C, ∀ η ∈ Icc (0 : ℝ) 1,
        f (x + η • (s - x)) ≤ f x + η * df x (s - x) + Ccurv / 2 * η ^ 2 := (Iff.rfl)

/-- Nonnegativity of the Jaggi curvature constant under `HasJaggiCurvatureOn`. -/
theorem HasJaggiCurvatureOn.nonneg {C : Set E} {Ccurv : ℝ} {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ}
    (h : HasJaggiCurvatureOn C Ccurv f df) : 0 ≤ Ccurv :=
  h.1

/-- Monotonicity of `HasJaggiCurvatureOn` in the curvature constant `Ccurv ≤ Ccurv'` and domain
inclusion `C' ⊆ C`. -/
theorem HasJaggiCurvatureOn.mono {C C' : Set E} {Ccurv Ccurv' : ℝ} {f : E → ℝ}
    {df : E → E →ₗ[ℝ] ℝ} (h : HasJaggiCurvatureOn C Ccurv f df) (hsub : C' ⊆ C)
    (hle : Ccurv ≤ Ccurv') : HasJaggiCurvatureOn C' Ccurv' f df :=
  ⟨h.1.trans hle, fun x hx s hs η hη ↦ (h.2 x (hsub hx) s (hsub hs) η hη).trans <| by
    have hsq : 0 ≤ η ^ 2 := sq_nonneg η
    nlinarith⟩

/-- *Inexact Frank–Wolfe (conditional gradient) trajectory* on `C` with curvature parameter `Ccurv`
and additive oracle accuracy `δ`: every iterate `x k` lies in `C`, and at each step `k` there is an
oracle point `s ∈ C` with `x (k + 1) = (1 - η_k) • x k + η_k • s` and
`df (x k) (s - x k) ≤ df (x k) (z - x k) + (1 / 2) * η_k * δ * Ccurv` for all `z ∈ C`. -/
def IsFrankWolfeSeqOn (C : Set E) (Ccurv δ : ℝ) (df : E → E →ₗ[ℝ] ℝ) (x : ℕ → E) : Prop :=
  (∀ k, x k ∈ C) ∧
    ∀ k : ℕ, ∃ s ∈ C,
      x (k + 1) = (1 - frankWolfeStepSize k) • x k + frankWolfeStepSize k • s ∧
        ∀ z ∈ C, df (x k) (s - x k) ≤
          df (x k) (z - x k) + (1 / 2) * frankWolfeStepSize k * δ * Ccurv

/-- Defining condition for `IsFrankWolfeSeqOn`. -/
theorem isFrankWolfeSeqOn_def (C : Set E) (Ccurv δ : ℝ) (df : E → E →ₗ[ℝ] ℝ) (x : ℕ → E) :
    IsFrankWolfeSeqOn C Ccurv δ df x ↔
      (∀ k, x k ∈ C) ∧
        ∀ k : ℕ, ∃ s ∈ C,
          x (k + 1) = (1 - frankWolfeStepSize k) • x k + frankWolfeStepSize k • s ∧
            ∀ z ∈ C, df (x k) (s - x k) ≤
              df (x k) (z - x k) + (1 / 2) * frankWolfeStepSize k * δ * Ccurv := (Iff.rfl)

/-- Equivalence characterization of `IsFrankWolfeSeqOn`. -/
@[simp, grind =]
theorem isFrankWolfeSeqOn_iff {C : Set E} {Ccurv δ : ℝ} {df : E → E →ₗ[ℝ] ℝ} {x : ℕ → E} :
    IsFrankWolfeSeqOn C Ccurv δ df x ↔
      (∀ k, x k ∈ C) ∧
        ∀ k : ℕ, ∃ s ∈ C,
          x (k + 1) = (1 - frankWolfeStepSize k) • x k + frankWolfeStepSize k • s ∧
            ∀ z ∈ C, df (x k) (s - x k) ≤
              df (x k) (z - x k) + (1 / 2) * frankWolfeStepSize k * δ * Ccurv := (Iff.rfl)

/-- Feasibility `x k ∈ C` of every iterate in an `IsFrankWolfeSeqOn` trajectory. -/
theorem IsFrankWolfeSeqOn.mem {C : Set E} {Ccurv δ : ℝ} {df : E → E →ₗ[ℝ] ℝ} {x : ℕ → E}
    (h : IsFrankWolfeSeqOn C Ccurv δ df x) (k : ℕ) : x k ∈ C :=
  h.1 k

/-- Monotonicity of `IsFrankWolfeSeqOn` in the additive oracle accuracy `δ ≤ δ'` whenever
`0 ≤ Ccurv`. -/
theorem IsFrankWolfeSeqOn.mono_accuracy {C : Set E} {Ccurv δ δ' : ℝ} {df : E → E →ₗ[ℝ] ℝ}
    {x : ℕ → E} (h : IsFrankWolfeSeqOn C Ccurv δ df x) (hCcurv : 0 ≤ Ccurv) (hδ : δ ≤ δ') :
    IsFrankWolfeSeqOn C Ccurv δ' df x := by
  refine ⟨h.1, fun k ↦ ?_⟩
  obtain ⟨s, hsC, hx_next, horacle⟩ := h.2 k
  refine ⟨s, hsC, hx_next, fun z hz ↦ (horacle z hz).trans ?_⟩
  have hhalf : 0 ≤ (1 / 2 : ℝ) * frankWolfeStepSize k :=
    mul_nonneg (by norm_num) (frankWolfeStepSize_nonneg k)
  have hmul : (1 / 2) * frankWolfeStepSize k * δ * Ccurv ≤
      (1 / 2) * frankWolfeStepSize k * δ' * Ccurv :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hhalf) hCcurv
  linarith

/-- **One-step Frank–Wolfe suboptimality recurrence.** Under Jaggi curvature `Ccurv` and first-order
convexity on `C`, every inexact Frank–Wolfe trajectory satisfies
`f(x_{k+1}) - f(z) ≤ (1 - η_k)(f(x_k) - f(z)) + Ccurv * (1 + δ) / 2 * η_k ^ 2` for all `z ∈ C`. -/
theorem frankWolfe_one_step_sub_le {C : Set E} {Ccurv δ : ℝ} {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ}
    {x : ℕ → E} (hcurv : HasJaggiCurvatureOn C Ccurv f df)
    (hsupp : ∀ y ∈ C, ∀ w ∈ C, f y + df y (w - y) ≤ f w)
    (hseq : IsFrankWolfeSeqOn C Ccurv δ df x) {z : E} (hz : z ∈ C) (k : ℕ) :
    f (x (k + 1)) - f z ≤
      (1 - frankWolfeStepSize k) * (f (x k) - f z) +
        Ccurv * (1 + δ) / 2 * frankWolfeStepSize k ^ 2 := by
  obtain ⟨hxC, hstep⟩ := hseq
  obtain ⟨s, hsC, hx_next, horacle⟩ := hstep k
  set η := frankWolfeStepSize k
  have hη_mem := frankWolfeStepSize_mem_Icc k
  have hpt : (1 - η) • x k + η • s = x k + η • (s - x k) := by module
  have hjaggi := hcurv.2 (x k) (hxC k) s hsC η hη_mem
  rw [← hpt, ← hx_next] at hjaggi
  have hor := horacle z hz
  have hconv := hsupp (x k) (hxC k) z hz
  have hmul : η * df (x k) (s - x k) ≤ η * (f z - f (x k)) + Ccurv * δ / 2 * η ^ 2 := by
    have h1 : df (x k) (s - x k) ≤ (f z - f (x k)) + (1 / 2) * η * δ * Ccurv := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hη_mem.1
    linarith [show η * ((f z - f (x k)) + 1 / 2 * η * δ * Ccurv) =
      η * (f z - f (x k)) + Ccurv * δ / 2 * η ^ 2 by ring]
  linarith

/-- **Jaggi's `O(1 / k)` primal suboptimality theorem.** Under `0 ≤ δ`, Jaggi curvature `Ccurv`,
and first-order convexity on `C`, every inexact Frank–Wolfe trajectory satisfies
`f (x k) - f z ≤ 2 * Ccurv * (1 + δ) / (k + 2)` for every `z ∈ C` and every `k ≥ 1`. -/
theorem sub_le_of_isFrankWolfeSeqOn {C : Set E} {Ccurv δ : ℝ} {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ}
    {x : ℕ → E} (hδ : 0 ≤ δ) (hcurv : HasJaggiCurvatureOn C Ccurv f df)
    (hsupp : ∀ y ∈ C, ∀ w ∈ C, f y + df y (w - y) ≤ f w)
    (hseq : IsFrankWolfeSeqOn C Ccurv δ df x) {z : E} (hz : z ∈ C) {k : ℕ} (hk : 1 ≤ k) :
    f (x k) - f z ≤ 2 * Ccurv * (1 + δ) / ((k : ℝ) + 2) := by
  have hC_nn : 0 ≤ Ccurv * (1 + δ) := mul_nonneg hcurv.1 (by linarith)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    have h0 := frankWolfe_one_step_sub_le hcurv hsupp hseq hz 0
    rw [frankWolfeStepSize_zero] at h0
    norm_num at h0 ⊢; linarith
  | succ m ihm =>
    have hprev := ihm (Nat.succ_le_succ (Nat.zero_le m))
    have hstep := frankWolfe_one_step_sub_le hcurv hsupp hseq hz (m + 1)
    set d : ℝ := (m + 1 : ℕ) + 2
    have hd_pos : 0 < d := by positivity
    have hη_eq : frankWolfeStepSize (m + 1) = 2 / d := rfl
    have h1mη : 0 ≤ 1 - frankWolfeStepSize (m + 1) :=
      sub_nonneg.2 (frankWolfeStepSize_le_one (m + 1))
    have hcomb : f (x (m + 1 + 1)) - f z ≤ 2 * Ccurv * (1 + δ) * (d - 1) / d ^ 2 := by
      have hm_step := mul_le_mul_of_nonneg_left hprev h1mη
      have halg : (1 - 2 / d) * (2 * Ccurv * (1 + δ) / d) + Ccurv * (1 + δ) / 2 * (2 / d) ^ 2 =
          2 * Ccurv * (1 + δ) * (d - 1) / d ^ 2 := by field_simp; ring
      rw [hη_eq] at hstep hm_step; linarith
    refine hcomb.trans ?_
    have hd_next : ((m + 1 + 1 : ℕ) : ℝ) + 2 = d + 1 := by simp only [d]; push_cast; ring
    rw [hd_next, div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
    have hsq : (d - 1) * (d + 1) ≤ d ^ 2 := by nlinarith
    nlinarith

/-- **Minimum Frank–Wolfe duality-gap certificate rate.** For an exact Frank–Wolfe trajectory
(`δ = 0`) with bounded-above linearization images and a minimizer `xStar ∈ C` of `f` on `C`, for
every integer `K ≥ 1` there exists `k ∈ Finset.Icc K (2 * K)` such that
`frankWolfeGap C df (x k) ≤ 9 * Ccurv / (2 * (K + 1))`. -/
theorem exists_frankWolfeGap_le_of_exact {C : Set E} {Ccurv : ℝ} {f : E → ℝ}
    {df : E → E →ₗ[ℝ] ℝ} {x : ℕ → E} {xStar : E}
    (hcurv : HasJaggiCurvatureOn C Ccurv f df)
    (hsupp : ∀ y ∈ C, ∀ w ∈ C, f y + df y (w - y) ≤ f w)
    (hseq : IsFrankWolfeSeqOn C Ccurv 0 df x)
    (hbdd : ∀ k, BddAbove ((fun s ↦ df (x k) (x k - s)) '' C))
    (hxStar : xStar ∈ C) (hmin : IsMinOn f C xStar) {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K),
      frankWolfeGap C df (x k) ≤ 9 * Ccurv / (2 * ((K : ℝ) + 1)) := by
  have hIcc_ne : (Finset.Icc K (2 * K)).Nonempty := Finset.nonempty_Icc.2 (by omega)
  obtain ⟨kMin, hkMin_mem, hkMin_le⟩ :=
    Finset.exists_min_image (Finset.Icc K (2 * K)) (fun k ↦ frankWolfeGap C df (x k)) hIcc_ne
  refine ⟨kMin, hkMin_mem, ?_⟩
  set m := frankWolfeGap C df (x kMin)
  have hm_nn : 0 ≤ m := frankWolfeGap_nonneg (hseq.1 kMin) (hbdd kMin)
  have hgap_step : ∀ k : ℕ, frankWolfeStepSize k * frankWolfeGap C df (x k) ≤
      (f (x k) - f xStar) - (f (x (k + 1)) - f xStar) +
        Ccurv / 2 * frankWolfeStepSize k ^ 2 := fun k ↦ by
    obtain ⟨s, hsC, hx_next, horacle⟩ := hseq.2 k
    set η := frankWolfeStepSize k
    have hη_mem := frankWolfeStepSize_mem_Icc k
    have hpt : (1 - η) • x k + η • s = x k + η • (s - x k) := by module
    have hjaggi := hcurv.2 (x k) (hseq.1 k) s hsC η hη_mem
    rw [← hpt, ← hx_next] at hjaggi
    have hgap_le : frankWolfeGap C df (x k) ≤ df (x k) (x k - s) := by
      refine (frankWolfeGap_le_iff ⟨xStar, hxStar⟩ (hbdd k)).2 fun z hz ↦ ?_
      have hor := horacle z hz
      simp only [mul_zero, zero_mul, add_zero] at hor
      have h1 : df (x k) (x k - z) = -df (x k) (z - x k) := by rw [← map_neg, neg_sub]
      have h2 : df (x k) (x k - s) = -df (x k) (s - x k) := by rw [← map_neg, neg_sub]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hgap_le hη_mem.1
    have hneg_s : df (x k) (x k - s) = -df (x k) (s - x k) := by rw [← map_neg, neg_sub]
    rw [hneg_s] at hmul; linarith
  have hsum_lhs : m ≤ ∑ k ∈ Finset.Icc K (2 * K),
      frankWolfeStepSize k * frankWolfeGap C df (x k) := by
    have h1 : ∑ _k ∈ Finset.Icc K (2 * K), (1 / ((K : ℝ) + 1)) * m ≤
        ∑ k ∈ Finset.Icc K (2 * K), frankWolfeStepSize k * frankWolfeGap C df (x k) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_hi : k ≤ 2 * K := (Finset.mem_Icc.1 hk).2
      have hstep_ge : 1 / ((K : ℝ) + 1) ≤ frankWolfeStepSize k := by
        rw [frankWolfeStepSize_def, div_le_div_iff₀ (by positivity) (by positivity)]
        have hk_cast : (k : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hk_hi
        linarith
      exact mul_le_mul hstep_ge (hkMin_le k hk) hm_nn (frankWolfeStepSize_pos k).le
    rw [Finset.sum_const, Nat.card_Icc, show 2 * K + 1 - K = K + 1 by omega, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at h1
    have hcard : ((K : ℝ) + 1) * (1 / ((K : ℝ) + 1) * m) = m := by field_simp
    rwa [hcard] at h1
  have hsum_rhs : ∑ k ∈ Finset.Icc K (2 * K),
      ((f (x k) - f xStar) - (f (x (k + 1)) - f xStar) + Ccurv / 2 * frankWolfeStepSize k ^ 2) ≤
      2 * Ccurv / ((K : ℝ) + 2) + 2 * Ccurv * ((K : ℝ) + 1) / ((K : ℝ) + 2) ^ 2 := by
    rw [Finset.sum_add_distrib]
    have htel : ∑ k ∈ Finset.Icc K (2 * K),
        ((f (x k) - f xStar) - (f (x (k + 1)) - f xStar)) =
        (f (x K) - f xStar) - (f (x (2 * K + 1)) - f xStar) := by
      have hneg := Finset.sum_Icc_sub (m := K) (n := 2 * K) (by omega)
        (fun k ↦ -(f (x k) - f xStar))
      simpa [sub_eq_add_neg, add_comm] using hneg
    rw [htel]
    have hrateK : f (x K) - f xStar ≤ 2 * Ccurv / ((K : ℝ) + 2) := by
      simpa using sub_le_of_isFrankWolfeSeqOn le_rfl hcurv hsupp hseq hxStar hK
    have hopt_end : 0 ≤ f (x (2 * K + 1)) - f xStar :=
      sub_nonneg.2 (isMinOn_iff.1 hmin _ (hseq.1 (2 * K + 1)))
    have hsq_sum : ∑ k ∈ Finset.Icc K (2 * K), Ccurv / 2 * frankWolfeStepSize k ^ 2 ≤
        2 * Ccurv * ((K : ℝ) + 1) / ((K : ℝ) + 2) ^ 2 := by
      have hle_each : ∑ k ∈ Finset.Icc K (2 * K), Ccurv / 2 * frankWolfeStepSize k ^ 2 ≤
          ∑ _k ∈ Finset.Icc K (2 * K), Ccurv / 2 * (2 / ((K : ℝ) + 2)) ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lo : K ≤ k := (Finset.mem_Icc.1 hk).1
        have hstep_le : frankWolfeStepSize k ≤ 2 / ((K : ℝ) + 2) := by
          rw [frankWolfeStepSize_def]
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have hk_cast : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
          linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frankWolfeStepSize_pos k).le hstep_le 2)
          (div_nonneg hcurv.1 (by norm_num))
      refine hle_each.trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, show 2 * K + 1 - K = K + 1 by omega,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    linarith
  have hmid : m ≤ 2 * Ccurv / ((K : ℝ) + 2) + 2 * Ccurv * ((K : ℝ) + 1) / ((K : ℝ) + 2) ^ 2 :=
    hsum_lhs.trans ((Finset.sum_le_sum fun k _ ↦ hgap_step k).trans hsum_rhs)
  refine hmid.trans ?_
  have hCcurv := hcurv.1
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hfrac_eq : 2 * Ccurv / ((K : ℝ) + 2) + 2 * Ccurv * ((K : ℝ) + 1) / ((K : ℝ) + 2) ^ 2 =
      2 * Ccurv * (2 * (K : ℝ) + 3) / ((K : ℝ) + 2) ^ 2 := by field_simp; ring
  rw [hfrac_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end VectorSpaceTheory

/-! ### Normed-space smoothness, compact attainment, and trajectory existence -/

section SeminormedSpaceTheory

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a metric-bounded set `C`, every continuous linear functional `ℓ : E →L[ℝ] ℝ` yields a
bounded-above Frank–Wolfe linearization image `(fun s ↦ ℓ (x - s)) '' C`. -/
theorem bddAbove_frankWolfe_image_of_isBounded_clm {C : Set E} (hC : Bornology.IsBounded C)
    (ℓ : E →L[ℝ] ℝ) (x : E) :
    BddAbove ((fun s ↦ ℓ (x - s)) '' C) := by
  obtain ⟨R, hR⟩ := hC.subset_closedBall x
  refine ⟨‖ℓ‖ * max R 0, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hdist : ‖x - s‖ ≤ max R 0 := by
    have hd : dist s x ≤ R := Metric.mem_closedBall.1 (hR hs)
    rw [dist_comm, dist_eq_norm] at hd
    exact hd.trans (le_max_left R 0)
  exact (le_abs_self _).trans ((ℓ.le_opNorm (x - s)).trans
    (mul_le_mul_of_nonneg_left hdist (norm_nonneg ℓ)))

/-- On a metric-bounded set `C`, the Fréchet derivative `fderiv ℝ f x` produces a bounded-above
Frank–Wolfe linearization image. -/
theorem bddAbove_frankWolfe_image_of_isBounded {C : Set E} (hC : Bornology.IsBounded C)
    (f : E → ℝ) (x : E) :
    BddAbove ((fun s ↦ (fderiv ℝ f x).toLinearMap (x - s)) '' C) :=
  bddAbove_frankWolfe_image_of_isBounded_clm hC (fderiv ℝ f x) x

/-- On a nonempty compact set `C`, the Frank–Wolfe duality gap for continuous differentials
`df : E → E →L[ℝ] ℝ` is attained at some oracle vertex `s ∈ C`. -/
theorem exists_mem_eq_frankWolfeGap_of_isCompact_clm {C : Set E}
    (hcomp : IsCompact C) (hne : C.Nonempty) (df : E → E →L[ℝ] ℝ) (x : E) :
    ∃ s ∈ C, df x (x - s) = frankWolfeGap C (fun z ↦ (df z).toLinearMap) x := by
  have hcont : ContinuousOn (fun s ↦ df x (x - s)) C :=
    ((df x).continuous.comp (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨s, hsC, hs_max⟩ := hcomp.exists_isMaxOn hne hcont
  have hbdd : BddAbove ((fun z ↦ (df x).toLinearMap (x - z)) '' C) :=
    bddAbove_frankWolfe_image_of_isBounded_clm hcomp.isBounded (df x) x
  have hge : df x (x - s) ≤ frankWolfeGap C (fun z ↦ (df z).toLinearMap) x :=
    le_frankWolfeGap (df := fun z ↦ (df z).toLinearMap) hbdd hsC
  have hle : frankWolfeGap C (fun z ↦ (df z).toLinearMap) x ≤ df x (x - s) :=
    (frankWolfeGap_le_iff (df := fun z ↦ (df z).toLinearMap) hne hbdd).2 fun z hz ↦ hs_max hz
  exact ⟨s, hsC, le_antisymm hge hle⟩

/-- On a nonempty compact set `C`, the Frank–Wolfe duality gap for `fderiv ℝ f` is attained at some
oracle vertex `s ∈ C`. -/
theorem exists_mem_eq_frankWolfeGap_of_isCompact {C : Set E}
    (hcomp : IsCompact C) (hne : C.Nonempty) (f : E → ℝ) (x : E) :
    ∃ s ∈ C, fderiv ℝ f x (x - s) = frankWolfeGap C (fun z ↦ (fderiv ℝ f z).toLinearMap) x :=
  exists_mem_eq_frankWolfeGap_of_isCompact_clm hcomp hne (fderiv ℝ f) x

/-- **Normed quadratic smoothness implies bounded Jaggi curvature.** On a convex set `C` of norm
diameter at most `D`, any `L`-smooth quadratic upper bound (`L ≥ 0`) implies Jaggi curvature at
most `L * D ^ 2` on `C`. -/
theorem hasJaggiCurvatureOn_of_quad_upper_bound {C : Set E} {D L : ℝ} {f : E → ℝ}
    {df : E → E →ₗ[ℝ] ℝ} (hC : Convex ℝ C) (hL : 0 ≤ L)
    (hdiam : ∀ x ∈ C, ∀ s ∈ C, ‖s - x‖ ≤ D)
    (hquad : ∀ x ∈ C, ∀ y ∈ C, f y ≤ f x + df x (y - x) + L / 2 * ‖y - x‖ ^ 2) :
    HasJaggiCurvatureOn C (L * D ^ 2) f df := by
  refine ⟨by positivity, fun x hx s hs η hη ↦ ?_⟩
  set y := x + η • (s - x)
  have hyC : y ∈ C := hC.add_smul_sub_mem hx hs hη
  have hq := hquad x hx y hyC
  have hy_sub : y - x = η • (s - x) := by simp [y]
  have hnorm : ‖y - x‖ ≤ η * D := by
    rw [hy_sub, norm_smul, Real.norm_of_nonneg hη.1]
    exact mul_le_mul_of_nonneg_left (hdiam x hx s hs) hη.1
  have hsq : ‖y - x‖ ^ 2 ≤ (η * D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hterm : L / 2 * ‖y - x‖ ^ 2 ≤ (L * D ^ 2) / 2 * η ^ 2 :=
    (mul_le_mul_of_nonneg_left hsq (div_nonneg hL (by norm_num))).trans_eq (by ring)
  have hlin : df x (y - x) = η * df x (s - x) := by rw [hy_sub, map_smul, smul_eq_mul]
  linarith

/-- Metric-diameter specialization: on a bounded convex set `C`, quadratic `L`-smoothness implies
Jaggi curvature at most `L * Metric.diam C ^ 2`. -/
theorem hasJaggiCurvatureOn_of_isBounded_quad_upper_bound {C : Set E} {L : ℝ} {f : E → ℝ}
    {df : E → E →ₗ[ℝ] ℝ} (hC : Convex ℝ C) (hbdd : Bornology.IsBounded C) (hL : 0 ≤ L)
    (hquad : ∀ x ∈ C, ∀ y ∈ C, f y ≤ f x + df x (y - x) + L / 2 * ‖y - x‖ ^ 2) :
    HasJaggiCurvatureOn C (L * Metric.diam C ^ 2) f df :=
  hasJaggiCurvatureOn_of_quad_upper_bound hC hL
    (fun x hx s hs ↦ by rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hbdd hs hx) hquad

/-- **Differentiable convex optimality equivalence via the Frank–Wolfe duality gap.** For convex
`f` on convex `C` with Fréchet derivatives `df y` within `C` at every `y ∈ C`, a point `x ∈ C` with
bounded-above linearization image satisfies `frankWolfeGap C (df ·) x = 0` iff `IsMinOn f C x`. -/
theorem frankWolfeGap_eq_zero_iff_isMinOn {C : Set E} {f : E → ℝ} {df : E → E →L[ℝ] ℝ} {x : E}
    (hC : Convex ℝ C) (hf : ConvexOn ℝ C f)
    (hdf : ∀ y ∈ C, HasFDerivWithinAt f (df y) C y) (hx : x ∈ C)
    (hbdd : BddAbove ((fun s ↦ (df x).toLinearMap (x - s)) '' C)) :
    frankWolfeGap C (fun y ↦ (df y).toLinearMap) x = 0 ↔ IsMinOn f C x := by
  have hsupp : ∀ y ∈ C, ∀ w ∈ C, f y + (df y).toLinearMap (w - y) ≤ f w := fun y hy w hw ↦ by
    have hloc : IsLocalMinOn (fun z ↦ f z - f z) C y :=
      IsMinOn.isLocalMinOn (isMinOn_iff.2 fun _ _ ↦ by simp)
    exact hf.add_le_of_isLocalMinOn_sub hy (hdf y hy) hloc w hw
  refine ⟨isMinOn_of_frankWolfeGap_eq_zero hsupp hx hbdd, fun hmin ↦ ?_⟩
  rw [frankWolfeGap_eq_zero_iff (df := fun y ↦ (df y).toLinearMap) hx hbdd]
  intro z hz
  have hd : Tendsto (fun t : ℝ ↦ t • (z - x)) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hseg : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (z - x) ∈ C := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact hC.add_smul_sub_mem hx hz ⟨ht.1.le, ht.2.le⟩
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • (z - x)) - f x)) (𝓝[>] 0)
      (𝓝 ((df x) (z - x))) := by
    refine (hdf x hx).lim hd hseg (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (inv_smul_smul₀ ht.ne' (z - x)).symm
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (f (x + t • (z - x)) - f x) := by
    filter_upwards [hseg, self_mem_nhdsWithin] with t htC (ht : 0 < t)
    exact smul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (isMinOn_iff.1 hmin _ htC))
  exact ge_of_tendsto hslope hev

/-- **Existence of exact Frank–Wolfe trajectories on compact convex sets.** Starting from any
`x₀ ∈ C` in a compact convex subset `C` of a real seminormed space `E`, there exists an exact
conditional-gradient trajectory (`δ = 0`) driven by `df : E → E →L[ℝ] ℝ`. -/
theorem exists_isFrankWolfeSeqOn_of_isCompact {C : Set E} (hC : Convex ℝ C)
    (hcomp : IsCompact C) (df : E → E →L[ℝ] ℝ) (Ccurv : ℝ) {x₀ : E} (hx₀ : x₀ ∈ C) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ IsFrankWolfeSeqOn C Ccurv 0 (fun y ↦ (df y).toLinearMap) x := by
  classical
  have hne : C.Nonempty := ⟨x₀, hx₀⟩
  have horacle : ∀ y : E, ∃ s ∈ C, ∀ z ∈ C, df y (s - y) ≤ df y (z - y) := fun y ↦ by
    have hcont : ContinuousOn (fun s ↦ df y (y - s)) C :=
      ((df y).continuous.comp (continuous_const.sub continuous_id)).continuousOn
    obtain ⟨s, hsC, hs_max⟩ := hcomp.exists_isMaxOn hne hcont
    refine ⟨s, hsC, fun z hz ↦ ?_⟩
    have hle : df y (y - z) ≤ df y (y - s) := hs_max hz
    have h1 : df y (y - z) = -df y (z - y) := by rw [← map_neg, neg_sub]
    have h2 : df y (y - s) = -df y (s - y) := by rw [← map_neg, neg_sub]
    linarith
  choose sFun hsC hs_min using horacle
  let x : ℕ → E := fun k ↦ Nat.recOn k x₀ fun n xn ↦
    (1 - frankWolfeStepSize n) • xn + frankWolfeStepSize n • sFun xn
  have hxC : ∀ k, x k ∈ C := fun k ↦ by
    induction k with
    | zero => exact hx₀
    | succ n ihn =>
      exact hC ihn (hsC (x n)) (sub_nonneg.2 (frankWolfeStepSize_le_one n))
        (frankWolfeStepSize_pos n).le (sub_add_cancel 1 _)
  refine ⟨x, rfl, hxC, fun k ↦ ⟨sFun (x k), hsC (x k), rfl, fun z hz ↦ ?_⟩⟩
  simpa using hs_min (x k) z hz

end SeminormedSpaceTheory

/-! ### `[Nontrivial]` positive and negative witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- `[Nontrivial E]` positive and negative witnesses for `HasJaggiCurvatureOn` on a nonempty convex
segment in `E`. -/
theorem exists_hasJaggiCurvatureOn_and_not :
    (∃ (C : Set E) (f : E → ℝ) (df : E → E →ₗ[ℝ] ℝ),
      Convex ℝ C ∧ C.Nonempty ∧ HasJaggiCurvatureOn C 4 f df) ∧
      ∃ (C : Set E) (f : E → ℝ) (df : E → E →ₗ[ℝ] ℝ),
        Convex ℝ C ∧ C.Nonempty ∧ ¬ HasJaggiCurvatureOn C 1 f df := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, _, hℓ_v⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
  have hℓ_pos : 0 < ℓ v := by rw [hℓ_v]; exact norm_pos_iff.2 hv
  set u := (ℓ v)⁻¹ • v
  have hℓ_u : ℓ u = 1 := by simp [u, inv_mul_cancel₀ hℓ_pos.ne']
  let C : Set E := segment ℝ 0 u
  have hC_conv : Convex ℝ C := convex_segment 0 u
  have h0C : (0 : E) ∈ C := left_mem_segment ℝ 0 u
  have huC : u ∈ C := right_mem_segment ℝ 0 u
  have hℓ_Icc : ∀ x ∈ C, 0 ≤ ℓ x ∧ ℓ x ≤ 1 := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    simp only [map_add, map_smul, map_zero, smul_eq_mul, mul_zero, zero_add, hℓ_u, mul_one]
    exact ⟨hb, by linarith⟩
  let f : E → ℝ := fun x ↦ (ℓ x) ^ 2
  let df : E → E →ₗ[ℝ] ℝ := fun x ↦ (2 * ℓ x) • ℓ.toLinearMap
  refine ⟨⟨C, f, df, hC_conv, ⟨0, h0C⟩, by norm_num, fun x hx s hs η hη ↦ ?_⟩,
    ⟨C, f, df, hC_conv, ⟨0, h0C⟩, fun hcurv ↦ ?_⟩⟩
  · have hx_b := hℓ_Icc x hx
    have hs_b := hℓ_Icc s hs
    have hsq : (ℓ s - ℓ x) ^ 2 ≤ 1 := by nlinarith
    have hmul_sq : (ℓ s - ℓ x) ^ 2 * η ^ 2 ≤ 4 / 2 * η ^ 2 := by nlinarith [sq_nonneg η]
    simp only [f, df, map_add, map_smul, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      smul_eq_mul, map_sub]
    linarith [show (ℓ x + η * (ℓ s - ℓ x)) ^ 2 =
      (ℓ x) ^ 2 + η * (2 * ℓ x * (ℓ s - ℓ x)) + (ℓ s - ℓ x) ^ 2 * η ^ 2 by ring]
  · have h1 := hcurv.2 0 h0C u huC 1 ⟨by norm_num, le_rfl⟩
    simp only [f, df, zero_add, sub_zero, one_smul, map_zero, mul_zero, zero_smul,
      LinearMap.zero_apply, hℓ_u] at h1
    norm_num at h1

/-- `[Nontrivial E]` witness exhibiting both zero and strictly positive values of `frankWolfeGap`
on a convex segment in `E`. -/
theorem exists_frankWolfeGap_pos_and_zero :
    ∃ (C : Set E) (df : E → E →ₗ[ℝ] ℝ) (x₀ x₁ : E),
      Convex ℝ C ∧ x₀ ∈ C ∧ x₁ ∈ C ∧
        BddAbove ((fun s ↦ df x₀ (x₀ - s)) '' C) ∧
        BddAbove ((fun s ↦ df x₁ (x₁ - s)) '' C) ∧
        frankWolfeGap C df x₀ = 0 ∧ 0 < frankWolfeGap C df x₁ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, _, hℓ_v⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
  have hℓ_pos : 0 < ℓ v := by rw [hℓ_v]; exact norm_pos_iff.2 hv
  let C : Set E := segment ℝ 0 v
  let df : E → E →ₗ[ℝ] ℝ := fun _ ↦ ℓ.toLinearMap
  have h0C : (0 : E) ∈ C := left_mem_segment ℝ 0 v
  have hvC : v ∈ C := right_mem_segment ℝ 0 v
  have hℓ_C : ∀ s ∈ C, 0 ≤ ℓ s ∧ ℓ s ≤ ℓ v := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    simp only [map_add, map_smul, map_zero, smul_eq_mul, mul_zero, zero_add]
    exact ⟨mul_nonneg hb hℓ_pos.le, by nlinarith⟩
  have hbdd0 : BddAbove ((fun s ↦ df 0 (0 - s)) '' C) := ⟨0, by
    rintro _ ⟨s, hs, rfl⟩
    simp only [df, zero_sub, map_neg, ContinuousLinearMap.coe_coe]; linarith [(hℓ_C s hs).1]⟩
  have hbdd1 : BddAbove ((fun s ↦ df v (v - s)) '' C) := ⟨ℓ v, by
    rintro _ ⟨s, hs, rfl⟩
    simp only [df, map_sub, ContinuousLinearMap.coe_coe]; linarith [(hℓ_C s hs).1]⟩
  refine ⟨C, df, 0, v, convex_segment 0 v, h0C, hvC, hbdd0, hbdd1, ?_, ?_⟩
  · refine le_antisymm ((frankWolfeGap_le_iff ⟨0, h0C⟩ hbdd0).2 fun s hs ↦ ?_)
      (frankWolfeGap_nonneg h0C hbdd0)
    simp only [df, zero_sub, map_neg, ContinuousLinearMap.coe_coe]; linarith [(hℓ_C s hs).1]
  · linarith [le_frankWolfeGap hbdd1 h0C (x := v) (df := df), show df v (v - 0) = ℓ v by simp [df]]

/-- `[Nontrivial E]` positive and negative witnesses for `IsFrankWolfeSeqOn`. -/
theorem exists_isFrankWolfeSeqOn_and_not :
    (∃ (C : Set E) (df : E → E →ₗ[ℝ] ℝ) (x : ℕ → E),
      Convex ℝ C ∧ x 0 ≠ x 1 ∧ IsFrankWolfeSeqOn C 1 0 df x) ∧
      ∃ (C : Set E) (df : E → E →ₗ[ℝ] ℝ) (x : ℕ → E),
        Convex ℝ C ∧ (∀ k, x k ∈ C) ∧ ¬ IsFrankWolfeSeqOn C 1 0 df x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, _, hℓ_v⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
  have hℓ_pos : 0 < ℓ v := by rw [hℓ_v]; exact norm_pos_iff.2 hv
  let C : Set E := segment ℝ 0 v
  let df : E → E →ₗ[ℝ] ℝ := fun _ ↦ ℓ.toLinearMap
  have h0C : (0 : E) ∈ C := left_mem_segment ℝ 0 v
  have hvC : v ∈ C := right_mem_segment ℝ 0 v
  have hℓ_nn : ∀ z ∈ C, 0 ≤ ℓ z := by
    rintro _ ⟨a, b, _, hb, _, rfl⟩
    simp only [map_add, map_smul, map_zero, smul_eq_mul, mul_zero, zero_add]
    exact mul_nonneg hb hℓ_pos.le
  let xPos : ℕ → E := fun k ↦ match k with | 0 => v | _ + 1 => 0
  refine ⟨⟨C, df, xPos, convex_segment 0 v, hv, ?_, ?_⟩,
    ⟨C, df, fun _ ↦ v, convex_segment 0 v, fun _ ↦ hvC, ?_⟩⟩
  · intro k; cases k with | zero => exact hvC | succ _ => exact h0C
  · intro k; refine ⟨0, h0C, ?_, fun z hz ↦ ?_⟩
    · cases k with
      | zero =>
        change (0 : E) = (1 - frankWolfeStepSize 0) • v + frankWolfeStepSize 0 • (0 : E)
        simp [frankWolfeStepSize_zero]
      | succ n =>
        change (0 : E) =
          (1 - frankWolfeStepSize (n + 1)) • (0 : E) + frankWolfeStepSize (n + 1) • (0 : E)
        simp
    · simp only [df, map_sub, map_zero, ContinuousLinearMap.coe_coe]; linarith [hℓ_nn z hz]
  · rintro ⟨-, hstep⟩
    obtain ⟨s, _, hx1, hor⟩ := hstep 0
    rw [frankWolfeStepSize_zero] at hx1
    simp only [sub_self, zero_smul, zero_add, one_smul] at hx1; subst hx1
    have h0 := hor 0 h0C
    simp only [df, sub_self, map_zero, zero_sub, map_neg, ContinuousLinearMap.coe_coe,
      mul_zero, zero_mul, add_zero] at h0
    linarith

end Witnesses

end TauCeti

end

end
