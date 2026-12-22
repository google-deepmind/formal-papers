/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.CubeJackson.Univariate
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.CompactOpen

/-!
# Intrinsic Multivariate Jackson Polynomial Approximation on Closed Boxes

Establishes intrinsic multivariate polynomial approximation rates in `MvPolynomial (Fin d) ℝ` on
any nondegenerate closed box `MvPolynomial.boxIcc a b = ∏ j, [a j, b j]` for `ContDiffOn ℝ r`
functions (`1 ≤ r`) without requiring smooth extensions outside the box.

By tensorizing the `ℝ`-linear univariate operator `Polynomial.unitJacksonOp r m` coordinatewise
across `j : Fin d` on `[-1, 1]^d` and rescaling affinely, we first prove the coordinatewise
Jackson theorem (`MvPolynomial.exists_coordDegree_le_cube_jackson`) controlling `degreeOf j ≤ n`
with error `O(n ^ (-r) * ∑ j, B j)` using only the pure coordinate derivatives
`MvPolynomial.iteratedCoordDerivWithin r j f (boxIcc a b)`. We deduce the total-degree theorem
for `n ≥ d * r` (`MvPolynomial.exists_totalDegree_le_cube_jackson_of_ge_mul`), combine it with
midpoint multivariate Taylor approximation (`n < d * r`) and interior-density extension to obtain
the full total-degree Jackson theorem (`MvPolynomial.exists_totalDegree_le_cube_jackson`) for all
`n ≥ r`, and show via `x₀ * x₁ * x₂` on `[-1, 1]^3` that pure coordinate derivatives alone do not
yield a total-degree bound for general `n ≥ r` without a dimension-dependent threshold
(`MvPolynomial.not_pure_partial_totalDegree_jackson_three_two`).

## Main declarations

* `MvPolynomial.boxIcc`, `MvPolynomial.mem_boxIcc`: closed coordinate box `∏ j, [a j, b j]`.
* `MvPolynomial.iteratedCoordDerivWithin`, `MvPolynomial.iteratedCoordDerivWithin_boxIcc`,
  `MvPolynomial.abs_iteratedCoordDerivWithin_le_norm_iteratedFDerivWithin`: intrinsic `r`-th
  coordinate partial derivative within a domain and comparison with `iteratedFDerivWithin`.
* `MvPolynomial.exists_coordDegree_le_cube_jackson`: coordinate-degree `≤ n` Jackson bound
  (`n ≥ r`) from pure coordinate partial derivatives.
* `MvPolynomial.exists_totalDegree_le_cube_jackson_of_ge_mul`: total-degree `≤ n` Jackson bound
  for `n ≥ d * r` from pure coordinate partial derivatives.
* `MvPolynomial.exists_totalDegree_le_cube_jackson`: full total-degree `≤ n` Jackson bound for all
  `n ≥ r` from `iteratedFDerivWithin`.
* `MvPolynomial.not_pure_partial_totalDegree_jackson_three_two`: counterexample showing total
  degree `≤ 2` cannot match any pure coordinate-derivative Jackson bound at `(d, r, n) = (3, 2, 2)`.

## References

* Gilles Bareilles, Johannes Aspman, Jiri Nemecek, Jakub Marecek, *Piecewise Polynomial
  Regression of Tame Functions via Integer Programming*, arXiv:2311.13544 (2023) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Finset Real Topology

namespace MvPolynomial

/-! ### 1. Closed Coordinate Boxes and Intrinsic Coordinate Partial Derivatives -/

/-- The closed coordinate box `∏ j, [a j, b j]` in `Fin d → ℝ`. -/
def boxIcc {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)

/-- Definitional formula for `MvPolynomial.boxIcc`. -/
theorem boxIcc_def {d : ℕ} (a b : Fin d → ℝ) :
    boxIcc a b = Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j) := by rfl

/-- Membership characterization for `MvPolynomial.boxIcc`. -/
theorem mem_boxIcc {d : ℕ} {a b x : Fin d → ℝ} :
    x ∈ boxIcc a b ↔ ∀ j, x j ∈ Set.Icc (a j) (b j) := by
  simp only [boxIcc_def, Set.mem_univ_pi]

/-- `boxIcc a b` is closed in `Fin d → ℝ`. -/
theorem isClosed_boxIcc {d : ℕ} (a b : Fin d → ℝ) : IsClosed (boxIcc a b) := by
  rw [boxIcc_def, show (Set.univ : Set (Fin d)).pi (fun j ↦ Set.Icc (a j) (b j)) =
      ⋂ j : Fin d, (fun x : Fin d → ℝ ↦ x j) ⁻¹' Set.Icc (a j) (b j) by
    ext x; simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_iInter,
      Set.mem_preimage]]
  exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (continuous_apply j)

/-- `boxIcc a b` is compact in `Fin d → ℝ`. -/
theorem isCompact_boxIcc {d : ℕ} (a b : Fin d → ℝ) : IsCompact (boxIcc a b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `boxIcc a b` is convex in `Fin d → ℝ`. -/
theorem convex_boxIcc {d : ℕ} (a b : Fin d → ℝ) : Convex ℝ (boxIcc a b) :=
  convex_pi fun _ _ ↦ convex_Icc _ _

/-- The interior of `boxIcc a b` is the open coordinate box `∏ j, (a j, b j)`. -/
theorem interior_boxIcc {d : ℕ} (a b : Fin d → ℝ) :
    interior (boxIcc a b) = Set.pi Set.univ fun j ↦ Set.Ioo (a j) (b j) := by
  rw [boxIcc_def, interior_pi_set Set.finite_univ]
  simp_rw [interior_Icc]

/-- Any nondegenerate `boxIcc a b` equals the closure of its interior. -/
theorem closure_interior_boxIcc {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    closure (interior (boxIcc a b)) = boxIcc a b := by
  rw [interior_boxIcc, closure_pi_set, boxIcc_def]
  simp_rw [closure_Ioo (hab _).ne]

/-- Any nondegenerate `boxIcc a b` has the unique-differentiability property. -/
theorem uniqueDiffOn_boxIcc {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    UniqueDiffOn ℝ (boxIcc a b) :=
  UniqueDiffOn.univ_pi fun j ↦ uniqueDiffOn_Icc (hab j)

/-- The midpoint `fun j ↦ (a j + b j) / 2` lies in `interior (boxIcc a b)` when `∀ j, a j < b j`.
-/
theorem boxIcc_midpoint_mem_interior {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    (fun j ↦ (a j + b j) / 2) ∈ interior (boxIcc a b) := by
  rw [interior_boxIcc, Set.mem_univ_pi]
  intro j
  exact ⟨by linarith [hab j], by linarith [hab j]⟩

/-- The `r`-th iterated coordinate partial derivative of `f` along coordinate `j` within `X` at
`x`. -/
def iteratedCoordDerivWithin {d : ℕ} (r : ℕ) (j : Fin d) (f : (Fin d → ℝ) → ℝ)
    (X : Set (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  iteratedDerivWithin r (fun t : ℝ ↦ f (Function.update x j t))
    {t : ℝ | Function.update x j t ∈ X} (x j)

/-- Definitional formula for `MvPolynomial.iteratedCoordDerivWithin`. -/
theorem iteratedCoordDerivWithin_def {d : ℕ} (r : ℕ) (j : Fin d) (f : (Fin d → ℝ) → ℝ)
    (X : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    iteratedCoordDerivWithin r j f X x =
      iteratedDerivWithin r (fun t : ℝ ↦ f (Function.update x j t))
        {t : ℝ | Function.update x j t ∈ X} (x j) := by rfl

/-- At order `0`, `iteratedCoordDerivWithin` evaluates to `f x`. -/
@[simp, grind =] theorem iteratedCoordDerivWithin_zero {d : ℕ} (j : Fin d)
    (f : (Fin d → ℝ) → ℝ) (X : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    iteratedCoordDerivWithin 0 j f X x = f x := by
  rw [iteratedCoordDerivWithin_def, iteratedDerivWithin_zero, Function.update_eq_self]

/-- On `boxIcc a b`, the slice domain of `iteratedCoordDerivWithin` at `x ∈ boxIcc a b` simplifies
to `Set.Icc (a j) (b j)`. -/
@[simp, grind =] theorem iteratedCoordDerivWithin_boxIcc {d : ℕ} (r : ℕ) (j : Fin d)
    (f : (Fin d → ℝ) → ℝ) {a b x : Fin d → ℝ} (hx : x ∈ boxIcc a b) :
    iteratedCoordDerivWithin r j f (boxIcc a b) x =
      iteratedDerivWithin r (fun t : ℝ ↦ f (Function.update x j t))
        (Set.Icc (a j) (b j)) (x j) := by
  rw [iteratedCoordDerivWithin_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, mem_boxIcc]
  refine ⟨fun h ↦ by simpa using h j, fun ht i ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simpa using ht
  · simp [hij, mem_boxIcc.mp hx i]

private lemma update_eq_update_zero_add_smul {d : ℕ} (x : Fin d → ℝ) (j : Fin d) (t : ℝ) :
    Function.update x j t = Function.update x j 0 + t • Pi.single j (1 : ℝ) := by
  ext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma contDiff_update_single {d : ℕ} (n : ℕ∞ω) (x : Fin d → ℝ) (j : Fin d) :
    ContDiff ℝ n (fun t : ℝ ↦ Function.update x j t) := by
  have heq : (fun t : ℝ ↦ Function.update x j t) =
      fun t : ℝ ↦ Function.update x j 0 + t • Pi.single j (1 : ℝ) :=
    funext (update_eq_update_zero_add_smul x j)
  rw [heq]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

/-- At an interior point `x ∈ interior X`, `iteratedCoordDerivWithin` agrees with the un-restricted
one-dimensional `iteratedDeriv` along coordinate `j`. -/
theorem iteratedCoordDerivWithin_eq_iteratedDeriv_of_mem_interior {d : ℕ} (r : ℕ) (j : Fin d)
    (f : (Fin d → ℝ) → ℝ) {X : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ interior X) :
    iteratedCoordDerivWithin r j f X x =
      iteratedDeriv r (fun t : ℝ ↦ f (Function.update x j t)) (x j) := by
  rw [iteratedCoordDerivWithin_def, ← iteratedDerivWithin_univ]
  have hmem : {t : ℝ | Function.update x j t ∈ X} ∈ 𝓝 (x j) := by
    have hcont : Continuous (fun t : ℝ ↦ Function.update x j t) :=
      (contDiff_update_single 0 x j).continuous
    have hX : X ∈ 𝓝 (Function.update x j (x j)) := by
      rw [Function.update_eq_self]; exact mem_interior_iff_mem_nhds.mp hx
    exact hcont.continuousAt.preimage_mem_nhds hX
  have hev : ({t : ℝ | Function.update x j t ∈ X} : Set ℝ) =ᶠ[𝓝 (x j)] Set.univ := by
    filter_upwards [hmem] with t ht
    simp [ht]
  simpa only [iteratedDerivWithin] using
    congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ ℝ) ℝ ↦ A fun _ ↦ 1)
      (iteratedFDerivWithin_congr_set hev r)

/-- Restriction of a `ContDiffOn ℝ r` function on `boxIcc a b` to any coordinate slice is
`ContDiffOn ℝ r` on `Set.Icc (a j) (b j)`. -/
theorem contDiffOn_update_boxIcc {d r : ℕ} {f : (Fin d → ℝ) → ℝ} {a b x : Fin d → ℝ}
    (hf : ContDiffOn ℝ r f (boxIcc a b)) (hx : x ∈ boxIcc a b) (j : Fin d) :
    ContDiffOn ℝ r (fun t : ℝ ↦ f (Function.update x j t)) (Set.Icc (a j) (b j)) := by
  refine hf.comp (contDiff_update_single r x j).contDiffOn fun t ht ↦ ?_
  rw [mem_boxIcc]
  intro i
  by_cases hij : i = j
  · subst hij; simpa using ht
  · simp [hij, mem_boxIcc.mp hx i]

/-- On a nondegenerate box `boxIcc a b`, `iteratedCoordDerivWithin r j f (boxIcc a b) x` equals
the `r`-th Fréchet derivative `iteratedFDerivWithin ℝ r f (boxIcc a b) x` evaluated on the `r`-tuple
of `j`-th standard basis vectors `Pi.single j 1`. -/
theorem iteratedCoordDerivWithin_boxIcc_eq_iteratedFDerivWithin {d r : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (boxIcc a b))
    {x : Fin d → ℝ} (hx : x ∈ boxIcc a b) (j : Fin d) :
    iteratedCoordDerivWithin r j f (boxIcc a b) x =
      iteratedFDerivWithin ℝ r f (boxIcc a b) x (fun _ ↦ Pi.single j (1 : ℝ)) := by
  rw [iteratedCoordDerivWithin_boxIcc r j f hx]
  have hclaim : ∀ k : ℕ, k ≤ r → ∀ t ∈ Set.Icc (a j) (b j),
      iteratedDerivWithin k (fun s : ℝ ↦ f (Function.update x j s)) (Set.Icc (a j) (b j)) t =
        iteratedFDerivWithin ℝ k f (boxIcc a b) (Function.update x j t)
          (fun _ ↦ Pi.single j (1 : ℝ)) := by
    intro k hk
    induction k with
    | zero =>
      intro t _
      simp [iteratedDerivWithin_zero, iteratedFDerivWithin_zero_apply]
    | succ k ih =>
      intro t ht
      have heq : Set.EqOn
          (iteratedDerivWithin k (fun s : ℝ ↦ f (Function.update x j s)) (Set.Icc (a j) (b j)))
          (fun s ↦ iteratedFDerivWithin ℝ k f (boxIcc a b) (Function.update x j s)
            (fun _ ↦ Pi.single j (1 : ℝ))) (Set.Icc (a j) (b j)) :=
        fun s hs ↦ ih (Nat.le_of_lt hk) s hs
      rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq ht)]
      have hupd_mem : Function.update x j t ∈ boxIcc a b := by
        rw [mem_boxIcc]; intro i
        by_cases hij : i = j
        · subst hij; simpa using ht
        · simp [hij, mem_boxIcc.mp hx i]
      have hmaps : Set.MapsTo (fun s : ℝ ↦ Function.update x j s)
          (Set.Icc (a j) (b j)) (boxIcc a b) := by
        intro s hs; rw [mem_boxIcc]; intro i
        by_cases hij : i = j
        · subst hij; simpa using hs
        · simp [hij, mem_boxIcc.mp hx i]
      have hF_diff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ k f (boxIcc a b))
          (boxIcc a b) (Function.update x j t) :=
        hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hk)
          (uniqueDiffOn_boxIcc hab) _ hupd_mem
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) ℝ →L[ℝ] ℝ :=
        LinearMap.mkContinuous
          { toFun := fun A ↦ A (fun _ ↦ Pi.single j (1 : ℝ))
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          (‖(Pi.single j 1 : Fin d → ℝ)‖ ^ k)
          fun A ↦ by
            simpa [Real.norm_eq_abs, mul_comm] using A.le_opNorm (fun _ ↦ Pi.single j (1 : ℝ))
      have hline : HasDerivWithinAt (fun s : ℝ ↦ Function.update x j s) (Pi.single j (1 : ℝ))
          (Set.Icc (a j) (b j)) t := by
        have hlin : (fun s : ℝ ↦ Function.update x j s) =
            fun s : ℝ ↦ Function.update x j 0 + s • Pi.single j (1 : ℝ) :=
          funext (update_eq_update_zero_add_smul x j)
        rw [hlin]
        simpa using ((hasDerivWithinAt_id t (Set.Icc (a j) (b j))).smul_const
          (Pi.single j (1 : ℝ))).const_add (Function.update x j 0)
      have hcomp := (ev.hasFDerivAt.comp_hasFDerivWithinAt _
        hF_diff.hasFDerivWithinAt).comp_hasDerivWithinAt t hline hmaps
      have hderiv_val : (ev.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ k f (boxIcc a b))
          (boxIcc a b) (Function.update x j t))) (Pi.single j (1 : ℝ)) =
          iteratedFDerivWithin ℝ (k + 1) f (boxIcc a b) (Function.update x j t)
            (fun _ ↦ Pi.single j (1 : ℝ)) := by
        rw [ContinuousLinearMap.comp_apply]
        change (fderivWithin ℝ (iteratedFDerivWithin ℝ k f (boxIcc a b))
          (boxIcc a b) (Function.update x j t) (Pi.single j (1 : ℝ)))
          (fun _ ↦ Pi.single j (1 : ℝ)) = _
        rw [iteratedFDerivWithin_succ_apply_left]
        rfl
      rw [hderiv_val] at hcomp
      exact hcomp.derivWithin (uniqueDiffOn_Icc (hab j) t ht)
  simpa only [Function.update_eq_self] using hclaim r le_rfl (x j) (mem_boxIcc.mp hx j)

/-- Pointwise bound
`|iteratedCoordDerivWithin r j f (boxIcc a b) x| ≤ ‖iteratedFDerivWithin ℝ r f (boxIcc a b) x‖`
on any nondegenerate box `boxIcc a b`. -/
theorem abs_iteratedCoordDerivWithin_le_norm_iteratedFDerivWithin {d r : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (boxIcc a b))
    {x : Fin d → ℝ} (hx : x ∈ boxIcc a b) (j : Fin d) :
    |iteratedCoordDerivWithin r j f (boxIcc a b) x| ≤
      ‖iteratedFDerivWithin ℝ r f (boxIcc a b) x‖ := by
  rw [iteratedCoordDerivWithin_boxIcc_eq_iteratedFDerivWithin hab hf hx j]
  have hsingle : ‖(Pi.single j 1 : Fin d → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  calc |(iteratedFDerivWithin ℝ r f (boxIcc a b) x) (fun _ ↦ Pi.single j (1 : ℝ))|
      ≤ ‖iteratedFDerivWithin ℝ r f (boxIcc a b) x‖ *
          ∏ _ : Fin r, ‖(Pi.single j 1 : Fin d → ℝ)‖ := by
        simpa only [Real.norm_eq_abs] using
          (iteratedFDerivWithin ℝ r f (boxIcc a b) x).le_opNorm (fun _ ↦ Pi.single j (1 : ℝ))
    _ ≤ ‖iteratedFDerivWithin ℝ r f (boxIcc a b) x‖ * ∏ _ : Fin r, (1 : ℝ) := by
        gcongr
    _ = ‖iteratedFDerivWithin ℝ r f (boxIcc a b) x‖ := by simp

/-! ### 2. Tensor-Product Jackson Approximation on `[-1, 1]^d` -/

private lemma continuous_update_unit {d : ℕ} (i : Fin d) :
    Continuous (fun p : (Fin d → Set.Icc (-1 : ℝ) 1) × Set.Icc (-1 : ℝ) 1 ↦
      Function.update p.1 i p.2) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hij : j = i
  · subst hij; simpa [Function.update_self] using continuous_snd
  · simp only [Function.update_of_ne hij]
    exact (continuous_apply j).comp continuous_fst

private def sliceUnit {d : ℕ} (i : Fin d) (H : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) :
    C(Fin d → Set.Icc (-1 : ℝ) 1, C(Set.Icc (-1 : ℝ) 1, ℝ)) :=
  ContinuousMap.curry
    ⟨fun p : (Fin d → Set.Icc (-1 : ℝ) 1) × Set.Icc (-1 : ℝ) 1 ↦ H (Function.update p.1 i p.2),
      H.continuous.comp (continuous_update_unit i)⟩

private lemma sliceUnit_apply {d : ℕ} (i : Fin d) (H : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ))
    (x : Fin d → Set.Icc (-1 : ℝ) 1) (t : Set.Icc (-1 : ℝ) 1) :
    sliceUnit i H x t = H (Function.update x i t) := rfl

private lemma norm_sliceUnit_le {d : ℕ} (i : Fin d) (H : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ))
    (x : Fin d → Set.Icc (-1 : ℝ) 1) :
    ‖sliceUnit i H x‖ ≤ ‖H‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg H)]
  intro t
  rw [sliceUnit_apply]
  exact H.norm_coe_le_norm _

private lemma continuous_unitJacksonCoeff {r m : ℕ} (hm : r - 1 ≤ m) (k : ℕ) :
    Continuous (fun g : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦
      (Polynomial.unitJacksonOp r m g).coeff k) := by
  obtain ⟨Λ, _, hΛ⟩ := Polynomial.exists_unitJacksonOp_op_bound r
  obtain ⟨C, _, hC⟩ := Polynomial.abs_coeff_le_of_natDegree_le_of_eval_Icc_le m
  let φ : C(Set.Icc (-1 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ :=
    (Polynomial.lcoeff ℝ k).comp (Polynomial.unitJacksonOp r m)
  have hbd : ∀ g : C(Set.Icc (-1 : ℝ) 1, ℝ), ‖φ g‖ ≤ (C * Λ) * ‖g‖ := by
    intro g
    rw [Real.norm_eq_abs]
    change |(Polynomial.unitJacksonOp r m g).coeff k| ≤ (C * Λ) * ‖g‖
    exact (hC _ (Polynomial.natDegree_unitJacksonOp_le hm g) (Λ * ‖g‖)
      (fun t ht ↦ hΛ m g t ht) k).trans_eq (by ring)
  exact (φ.mkContinuous (C * Λ) hbd).continuous

private def coordJacksonCoeff {d r m : ℕ} (hm : r - 1 ≤ m) (i : Fin d)
    (H : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) (k : ℕ) : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ (Polynomial.unitJacksonOp r m (sliceUnit i H x)).coeff k,
    (continuous_unitJacksonCoeff hm k).comp (sliceUnit i H).continuous⟩

private lemma coordJacksonCoeff_apply {d r m : ℕ} (hm : r - 1 ≤ m) (i : Fin d)
    (H : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) (k : ℕ) (x : Fin d → Set.Icc (-1 : ℝ) 1) :
    coordJacksonCoeff hm i H k x = (Polynomial.unitJacksonOp r m (sliceUnit i H x)).coeff k := rfl

private def coordJacksonOp {d r m : ℕ} (hm : r - 1 ≤ m) (i : Fin d)
    (H : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun x := (Polynomial.unitJacksonOp r m (sliceUnit i H x)).eval (x i).val
  continuous_toFun := by
    have heq : (fun x : Fin d → Set.Icc (-1 : ℝ) 1 ↦
        (Polynomial.unitJacksonOp r m (sliceUnit i H x)).eval (x i).val) =
        fun x ↦ ∑ k ∈ Finset.range (m + 1),
          coordJacksonCoeff hm i H k x * (x i).val ^ k := by
      ext x
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
        (Polynomial.natDegree_unitJacksonOp_le hm _))]
      rfl
    rw [heq]
    refine continuous_finsetSum _ fun k _ ↦ ?_
    exact (coordJacksonCoeff hm i H k).continuous.mul
      (((continuous_subtypeVal.comp (continuous_apply i)).pow k))

private lemma coordJacksonOp_apply {d r m : ℕ} (hm : r - 1 ≤ m) (i : Fin d)
    (H : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) (x : Fin d → Set.Icc (-1 : ℝ) 1) :
    coordJacksonOp hm i H x = (Polynomial.unitJacksonOp r m (sliceUnit i H x)).eval (x i).val := rfl

private lemma coordJacksonOp_sub {d r m : ℕ} (hm : r - 1 ≤ m) (i : Fin d)
    (H₁ H₂ : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) :
    coordJacksonOp hm i (H₁ - H₂) = coordJacksonOp hm i H₁ - coordJacksonOp hm i H₂ := by
  ext x
  have hslice : sliceUnit i (H₁ - H₂) x = sliceUnit i H₁ x - sliceUnit i H₂ x := by
    ext t; simp [sliceUnit_apply]
  simp only [coordJacksonOp_apply, sub_apply, hslice, map_sub, Polynomial.eval_sub]

private lemma norm_coordJacksonOp_le {d r m : ℕ} (hm : r - 1 ≤ m) (i : Fin d) {Λ : ℝ}
    (hΛ_nn : 0 ≤ Λ) (hΛ : ∀ (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) (t : ℝ),
      t ∈ Set.Icc (-1 : ℝ) 1 → |(Polynomial.unitJacksonOp r m g).eval t| ≤ Λ * ‖g‖)
    (H : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)) :
    ‖coordJacksonOp hm i H‖ ≤ Λ * ‖H‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg hΛ_nn (norm_nonneg H))]
  intro x
  rw [coordJacksonOp_apply, Real.norm_eq_abs]
  exact (hΛ (sliceUnit i H x) (x i).val (x i).property).trans
    (mul_le_mul_of_nonneg_left (norm_sliceUnit_le i H x) hΛ_nn)

private lemma eval_eq_of_eq_of_notMem_vars {d : ℕ} (P : MvPolynomial (Fin d) ℝ) {i₀ : Fin d}
    (hi₀ : i₀ ∉ P.vars) {u v : Fin d → ℝ} (huv : ∀ j, j ≠ i₀ → u j = v j) :
    MvPolynomial.eval u P = MvPolynomial.eval v P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_var : j ∈ P.vars := support_subset_vars_of_mem_support hμ hj
  have hne : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj_var)
  dsimp only
  rw [huv j hne]

private lemma exists_coordDegree_le_unitCube_jackson (d : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : (Fin d → ℝ) → ℝ),
      ContDiffOn ℝ r f (boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) → ∀ (B : Fin d → ℝ),
      (∀ j, ∀ x ∈ boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1),
        |iteratedCoordDerivWithin r j f (boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) x| ≤ B j) →
      ∀ m : ℕ, r ≤ m → ∃ p : MvPolynomial (Fin d) ℝ,
        (∀ j, p.degreeOf j ≤ m) ∧ p.totalDegree ≤ d * m ∧
          ∀ x ∈ boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1),
            |f x - MvPolynomial.eval x p| ≤ C / (m : ℝ) ^ r * ∑ j : Fin d, B j := by
  obtain ⟨Λ, hΛ_ge, hΛ⟩ := Polynomial.exists_unitJacksonOp_op_bound r
  obtain ⟨K, hK_pos, hK⟩ := Polynomial.exists_unitJacksonOp_error_bound hr
  have hΛ_nn : 0 ≤ Λ := by linarith
  refine ⟨K * Λ ^ d, by positivity, fun f hf B hB m hm ↦ ?_⟩
  have hmr : r - 1 ≤ m := le_trans (Nat.sub_le r 1) hm
  have hm1 : 1 ≤ m := le_trans hr hm
  let U := boxIcc (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ))
  have hF_cont : Continuous (fun x : Fin d → Set.Icc (-1 : ℝ) 1 ↦ f (fun j ↦ (x j).val)) :=
    hf.continuousOn.comp_continuous (continuous_pi fun j ↦ continuous_subtypeVal.comp
      (continuous_apply j)) fun x ↦ mem_boxIcc.mpr fun j ↦ (x j).property
  let F : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ) := ⟨_, hF_cont⟩
  have hstep_err : ∀ j : Fin d,
      ‖F - coordJacksonOp hmr j F‖ ≤ K * (m : ℝ) ^ (-(r : ℝ)) * B j := by
    intro j
    have hj_nn : 0 ≤ B j := (abs_nonneg _).trans
      (hB j (fun _ ↦ 0) (mem_boxIcc.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩))
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    rw [sub_apply, coordJacksonOp_apply, Real.norm_eq_abs]
    let xR : Fin d → ℝ := fun i ↦ (x i).val
    have hxR_mem : xR ∈ U := mem_boxIcc.mpr fun i ↦ (x i).property
    let g : ℝ → ℝ := fun t ↦ f (Function.update xR j t)
    have hg_cd : ContDiffOn ℝ r g (Set.Icc (-1 : ℝ) 1) :=
      contDiffOn_update_boxIcc hf hxR_mem j
    have hg_bd : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |iteratedDerivWithin r g (Set.Icc (-1 : ℝ) 1) t| ≤ B j := by
      intro t ht
      let y : Fin d → ℝ := Function.update xR j t
      have hy_mem : y ∈ U := by
        rw [mem_boxIcc]; intro i
        by_cases hij : i = j
        · subst hij; simpa [y] using ht
        · have hxi := (x i).property; simp only [y, Function.update_of_ne hij]; exact hxi
      have hupd_eq : (fun s : ℝ ↦ f (Function.update y j s)) = g := by
        ext s; dsimp only [g, y]; rw [Function.update_idem]
      have hyj : y j = t := Function.update_self j t xR
      have hderiv := hB j y hy_mem
      rw [iteratedCoordDerivWithin_boxIcc r j f hy_mem, hupd_eq, hyj] at hderiv
      exact hderiv
    have hslice_eq : sliceUnit j F x =
        ⟨fun s ↦ g s.val, hg_cd.continuousOn.comp_continuous continuous_subtypeVal
          fun s ↦ s.property⟩ := by
      ext s
      rw [sliceUnit_apply]
      change f (fun i ↦ (Function.update x j s i).val) = f (Function.update xR j s.val)
      congr 1; ext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, xR]
    rw [hslice_eq]
    simpa only [F, ContinuousMap.coe_mk, g, xR, Function.update_eq_self] using
      hK m hm1 g hg_cd (B j) hg_bd (x j).val (x j).property
  have htensor : ∀ k (hk : k ≤ d), ∃ H : C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ),
      ‖F - H‖ ≤ K * (m : ℝ) ^ (-(r : ℝ)) *
        (∑ l : Fin k, Λ ^ (k - 1 - l.val) * B ⟨l.val, lt_of_lt_of_le l.isLt hk⟩) ∧
      ∃ (ι : Type) (_ : Fintype ι) (Ps : ι → MvPolynomial (Fin d) ℝ)
        (Φs : ι → C(Fin d → Set.Icc (-1 : ℝ) 1, ℝ)),
        (∀ q j, (Ps q).degreeOf j ≤ m) ∧
        (∀ q, (Ps q).totalDegree ≤ k * m) ∧
        (∀ q, ∀ j ∈ (Ps q).vars, j.val < k) ∧
        (∀ q, ∀ j : Fin d, j.val < k → ∀ x t,
          Φs q (Function.update x j t) = Φs q x) ∧
        (∀ x, H x = ∑ q : ι, MvPolynomial.eval (fun j ↦ (x j).val) (Ps q) * Φs q x) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨F, by simp, PUnit, inferInstance, fun _ ↦ 1, fun _ ↦ F, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ j; simp
      · intro _; simp
      · intro _ j hj; simp at hj
      · intro _ j hj; omega
      · intro x; simp
    | succ k ih =>
      obtain ⟨H, hH_err, ι, _, Ps, Φs, hdeg, htot, hvars, hinv, hsum⟩ := ih (Nat.le_of_lt hk)
      let i₀ : Fin d := ⟨k, hk⟩
      refine ⟨coordJacksonOp hmr i₀ H, ?_, ι × Fin (m + 1), inferInstance,
        fun p ↦ Ps p.1 * MvPolynomial.X i₀ ^ p.2.val,
        fun p ↦ coordJacksonCoeff hmr i₀ (Φs p.1) p.2.val, ?_, ?_, ?_, ?_, ?_⟩
      · have hsplit : F - coordJacksonOp hmr i₀ H =
            (F - coordJacksonOp hmr i₀ F) + coordJacksonOp hmr i₀ (F - H) := by
          rw [coordJacksonOp_sub]; ext x; simp
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        have h1 := hstep_err i₀
        have h2 := (norm_coordJacksonOp_le hmr i₀ hΛ_nn (hΛ m) (F - H)).trans
          (mul_le_mul_of_nonneg_left hH_err hΛ_nn)
        have hsum_succ : (∑ l : Fin (k + 1), Λ ^ (k + 1 - 1 - l.val) *
            B ⟨l.val, lt_of_lt_of_le l.isLt hk⟩) =
            B i₀ + Λ * ∑ l : Fin k, Λ ^ (k - 1 - l.val) *
              B ⟨l.val, lt_of_lt_of_le l.isLt (Nat.le_of_lt hk)⟩ := by
          rw [Fin.sum_univ_castSucc, Finset.mul_sum]
          have hlast : Λ ^ (k + 1 - 1 - (Fin.last k).val) *
              B ⟨(Fin.last k).val, lt_of_lt_of_le (Fin.last k).isLt hk⟩ = B i₀ := by
            simp [i₀]
          rw [hlast, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hl : l.val < k := l.isLt
          have hexp : k + 1 - 1 - l.val = (k - 1 - l.val) + 1 := by omega
          change Λ ^ (k + 1 - 1 - l.val) * B ⟨l.val, _⟩ =
            Λ * (Λ ^ (k - 1 - l.val) * B ⟨l.val, _⟩)
          rw [hexp, pow_succ']; ring
        rw [hsum_succ]
        nlinarith [h1, h2]
      · intro ⟨q, l⟩ j
        refine (degreeOf_mul_le j _ _).trans ?_
        by_cases hij : j = i₀
        · subst hij
          have hnot : i₀ ∉ (Ps q).vars := fun hv ↦ (Nat.lt_irrefl k) (hvars q i₀ hv)
          have hd0 : (Ps q).degreeOf i₀ = 0 := by
            by_contra hne
            exact hnot (mem_vars_iff_degreeOf_ne_zero.mpr hne)
          rw [hd0, zero_add]
          exact (degreeOf_pow_le _ _ _).trans
            ((Nat.mul_le_mul_left l.val (by simp :
              (MvPolynomial.X i₀ : MvPolynomial (Fin d) ℝ).degreeOf i₀ ≤ 1)).trans
              (by simpa using Nat.lt_succ_iff.mp l.isLt))
        · rw [degreeOf_X_pow_of_ne l.val hij, add_zero]
          exact hdeg q j
      · intro ⟨q, l⟩
        refine (totalDegree_mul _ _).trans ?_
        have hX : (MvPolynomial.X i₀ ^ l.val : MvPolynomial (Fin d) ℝ).totalDegree ≤ m :=
          (totalDegree_X_pow i₀ l.val).trans_le (Nat.lt_succ_iff.mp l.isLt)
        exact (Nat.add_le_add (htot q) hX).trans_eq (by ring)
      · intro ⟨q, l⟩ j hj
        have hsub := vars_mul (Ps q) (MvPolynomial.X i₀ ^ l.val) hj
        rcases Finset.mem_union.mp hsub with hq | hX
        · exact Nat.lt_succ_of_lt (hvars q j hq)
        · have hX_sub : (MvPolynomial.X i₀ ^ l.val : MvPolynomial (Fin d) ℝ).vars ⊆ {i₀} :=
            (vars_pow _ _).trans (by simp)
          rw [Finset.mem_singleton.mp (hX_sub hX)]
          exact Nat.lt_succ_self k
      · intro ⟨q, l⟩ j hj x t
        simp only [coordJacksonCoeff_apply]
        have hslice_eq : sliceUnit i₀ (Φs q) (Function.update x j t) = sliceUnit i₀ (Φs q) x := by
          ext s
          rw [sliceUnit_apply, sliceUnit_apply]
          by_cases hij : j = i₀
          · subst hij; rw [Function.update_idem]
          · have hjk : j.val < k := by
              have hj_le : j.val ≤ k := Nat.lt_succ_iff.mp hj
              exact Nat.lt_of_le_of_ne hj_le (fun h ↦ hij (Fin.ext h))
            rw [Function.update_comm hij]
            exact hinv q j hjk (Function.update x i₀ s) t
        rw [hslice_eq]
      · intro x
        rw [coordJacksonOp_apply]
        have hslice_H : sliceUnit i₀ H x =
            ∑ q : ι, (MvPolynomial.eval (fun j ↦ (x j).val) (Ps q)) •
              sliceUnit i₀ (Φs q) x := by
          ext s
          simp only [sliceUnit_apply, FunLike.coe_sum, FunLike.coe_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hnot : i₀ ∉ (Ps q).vars := fun hv ↦ (Nat.lt_irrefl k) (hvars q i₀ hv)
          rw [eval_eq_of_eq_of_notMem_vars (Ps q) hnot (v := fun j ↦ (x j).val)
            fun j hj ↦ by simp [hj]]
        rw [hslice_H, map_sum, Polynomial.eval_finsetSum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [map_smul, Polynomial.eval_smul, smul_eq_mul]
        set Q : Polynomial ℝ := Polynomial.unitJacksonOp r m (sliceUnit i₀ (Φs q) x)
        have hQ_eval : Q.eval (x i₀).val =
            ∑ l : Fin (m + 1), (x i₀).val ^ l.val * coordJacksonCoeff hmr i₀ (Φs q) l.val x := by
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
            (Polynomial.natDegree_unitJacksonOp_le hmr _)), ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [coordJacksonCoeff_apply, mul_comm]
        rw [hQ_eval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [map_mul, map_pow, eval_X, mul_assoc]
  obtain ⟨H, hH_err, ι, _, Ps, Φs, hdeg, htot, _, hinv, hsum⟩ := htensor d le_rfl
  let x₀ : Fin d → Set.Icc (-1 : ℝ) 1 := fun _ ↦ ⟨0, by norm_num⟩
  have hΦ_const : ∀ q : ι, ∀ x : Fin d → Set.Icc (-1 : ℝ) 1, Φs q x = Φs q x₀ := by
    intro q x
    have hprefix : ∀ k : ℕ, k ≤ d →
        Φs q (fun j ↦ if j.val < k then x₀ j else x j) = Φs q x := by
      intro k hk
      induction k with
      | zero =>
        simp only [Nat.not_lt_zero, ↓reduceIte]
      | succ k ih =>
        let j₀ : Fin d := ⟨k, hk⟩
        have heq_upd : (fun j : Fin d ↦ if j.val < k + 1 then x₀ j else x j) =
            Function.update (fun j : Fin d ↦ if j.val < k then x₀ j else x j) j₀ (x₀ j₀) := by
          ext j
          by_cases hjk : j.val < k
          · have hne : j ≠ j₀ := fun h ↦ by subst h; exact Nat.lt_irrefl k hjk
            simp [hne, hjk, Nat.lt_succ_of_lt hjk]
          · by_cases hjeq : j = j₀
            · subst hjeq; simp [j₀]
            · have hj_ge : k + 1 ≤ j.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp hjk)
                (fun h ↦ hjeq (Fin.ext h.symm))
              simp [hjeq, not_lt.mpr hj_ge, hjk]
        rw [heq_upd, hinv q j₀ (by simpa [j₀] using hk)]
        exact ih (Nat.le_of_lt hk)
    exact (hprefix d le_rfl).symm.trans (by simp)
  let p : MvPolynomial (Fin d) ℝ := ∑ q : ι, C (Φs q x₀) * Ps q
  refine ⟨p, ?_, ?_, fun x hx ↦ ?_⟩
  · intro j
    refine (degreeOf_sum_le j Finset.univ _).trans (Finset.sup_le fun q _ ↦ ?_)
    exact (degreeOf_C_mul_le _ _ _).trans (hdeg q j)
  · refine totalDegree_finsetSum_le fun q _ ↦ ?_
    exact (totalDegree_mul _ _).trans (by simp [htot q])
  · let xI : Fin d → Set.Icc (-1 : ℝ) 1 := fun j ↦ ⟨x j, mem_boxIcc.mp hx j⟩
    have hp_eq : MvPolynomial.eval x p = H xI := by
      dsimp only [p]
      rw [map_sum, hsum xI]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_mul, eval_C, hΦ_const q xI, mul_comm]
    have hfx : f x - MvPolynomial.eval x p = (F - H) xI := by
      rw [hp_eq]; rfl
    rw [hfx]
    have hnorm := ((F - H).norm_coe_le_norm xI).trans hH_err
    have hpow_le : ∀ l : Fin d, Λ ^ (d - 1 - l.val) ≤ Λ ^ d := fun l ↦
      pow_le_pow_right₀ hΛ_ge (by omega)
    have hsum_le : (∑ l : Fin d, Λ ^ (d - 1 - l.val) * B ⟨l.val, l.isLt⟩) ≤
        Λ ^ d * ∑ j : Fin d, B j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hBl_nn : 0 ≤ B ⟨l.val, l.isLt⟩ := (abs_nonneg _).trans
        (hB ⟨l.val, l.isLt⟩ (fun _ ↦ 0) (mem_boxIcc.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩))
      exact mul_le_mul_of_nonneg_right (hpow_le l) hBl_nn
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hrpow : (m : ℝ) ^ (-(r : ℝ)) = 1 / (m : ℝ) ^ r := by
      rw [Real.rpow_neg hm_pos.le, Real.rpow_natCast, one_div]
    calc |(F - H) xI| ≤ K * (m : ℝ) ^ (-(r : ℝ)) *
          ∑ l : Fin d, Λ ^ (d - 1 - l.val) * B ⟨l.val, l.isLt⟩ := by
            simpa only [Real.norm_eq_abs] using hnorm
      _ ≤ K * (m : ℝ) ^ (-(r : ℝ)) * (Λ ^ d * ∑ j : Fin d, B j) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (K * Λ ^ d) / (m : ℝ) ^ r * ∑ j : Fin d, B j := by rw [hrpow]; ring

/-! ### 3. Coordinate-Degree and Total-Degree Cube Jackson Theorems -/

private lemma boxIcc_affine_deriv {d r : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (boxIcc a b)) :
    let unitToBox : (Fin d → ℝ) → (Fin d → ℝ) :=
      fun t j ↦ ((a j + b j) + (b j - a j) * t j) / 2
    ContDiffOn ℝ r (fun t ↦ f (unitToBox t)) (boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) ∧
    ∀ j : Fin d, ∀ t ∈ boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1),
      iteratedCoordDerivWithin r j (fun s ↦ f (unitToBox s))
          (boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) t =
        ((b j - a j) / 2) ^ r *
          iteratedCoordDerivWithin r j f (boxIcc a b) (unitToBox t) := by
  intro unitToBox
  have hmaps : Set.MapsTo unitToBox (boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) (boxIcc a b) := by
    intro t ht
    rw [mem_boxIcc] at ht ⊢
    intro j
    have hba : 0 < b j - a j := sub_pos.mpr (hab j)
    exact ⟨by dsimp only [unitToBox]; nlinarith [(ht j).1, (ht j).2],
      by dsimp only [unitToBox]; nlinarith [(ht j).1, (ht j).2]⟩
  have hunitToBox_cd : ContDiff ℝ r unitToBox :=
    contDiff_pi.mpr fun j ↦
      (contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) j))).div_const 2
  have hf_cd : ContDiffOn ℝ r (fun t ↦ f (unitToBox t))
      (boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) :=
    hf.comp hunitToBox_cd.contDiffOn hmaps
  refine ⟨hf_cd, fun j t ht ↦ ?_⟩
  rw [iteratedCoordDerivWithin_boxIcc r j _ ht, iteratedCoordDerivWithin_boxIcc r j f (hmaps ht)]
  let x : Fin d → ℝ := unitToBox t
  let α : ℝ := (b j - a j) / 2
  let β : ℝ := (a j + b j) / 2
  have hslice : (fun s : ℝ ↦ f (unitToBox (Function.update t j s))) =
      fun s : ℝ ↦ f (Function.update x j (β + α * s)) := by
    ext s; congr 1; ext i
    by_cases hij : i = j
    · subst hij; simp [unitToBox, α, β]; ring
    · simp [hij, unitToBox, x]
  rw [hslice]
  have huniq_I : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have huniq_ab : UniqueDiffOn ℝ (Set.Icc (a j) (b j)) := uniqueDiffOn_Icc (hab j)
  have hslice_ab : ContDiffOn ℝ r (fun s : ℝ ↦ f (Function.update x j s))
      (Set.Icc (a j) (b j)) := contDiffOn_update_boxIcc hf (hmaps ht) j
  have hmaps_j : Set.MapsTo (fun s : ℝ ↦ β + α * s) (Set.Icc (-1 : ℝ) 1) (Set.Icc (a j) (b j)) := by
    intro s hs
    have hba : 0 < b j - a j := sub_pos.mpr (hab j)
    exact ⟨by dsimp only [α, β]; nlinarith [hs.1, hs.2],
      by dsimp only [α, β]; nlinarith [hs.1, hs.2]⟩
  have hclaim : ∀ k : ℕ, k ≤ r → ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      iteratedDerivWithin k (fun u : ℝ ↦ f (Function.update x j (β + α * u)))
          (Set.Icc (-1 : ℝ) 1) s =
        α ^ k * iteratedDerivWithin k (fun u : ℝ ↦ f (Function.update x j u))
          (Set.Icc (a j) (b j)) (β + α * s) := by
    intro k hk
    induction k with
    | zero => intro s _; simp
    | succ k ih =>
      intro s hs
      have heq : Set.EqOn
          (iteratedDerivWithin k (fun u : ℝ ↦ f (Function.update x j (β + α * u)))
            (Set.Icc (-1 : ℝ) 1))
          (fun u ↦ α ^ k * iteratedDerivWithin k (fun w : ℝ ↦ f (Function.update x j w))
            (Set.Icc (a j) (b j)) (β + α * u)) (Set.Icc (-1 : ℝ) 1) :=
        fun u hu ↦ ih (Nat.le_of_lt hk) u hu
      rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq hs)]
      have hdiff_fk : DifferentiableWithinAt ℝ
          (iteratedDerivWithin k (fun w : ℝ ↦ f (Function.update x j w)) (Set.Icc (a j) (b j)))
          (Set.Icc (a j) (b j)) (β + α * s) :=
        hslice_ab.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) huniq_ab _
          (hmaps_j hs)
      have hline : HasDerivWithinAt (fun u : ℝ ↦ β + α * u) α (Set.Icc (-1 : ℝ) 1) s := by
        simpa using ((hasDerivWithinAt_id s (Set.Icc (-1 : ℝ) 1)).const_mul α).const_add β
      have hcomp := (hdiff_fk.hasFDerivWithinAt.comp_hasDerivWithinAt s hline hmaps_j).const_mul
        (α ^ k)
      have hdw : HasDerivWithinAt
          (fun u : ℝ ↦ α ^ k * iteratedDerivWithin k (fun w : ℝ ↦ f (Function.update x j w))
            (Set.Icc (a j) (b j)) (β + α * u))
          (α ^ (k + 1) * iteratedDerivWithin (k + 1) (fun w : ℝ ↦ f (Function.update x j w))
            (Set.Icc (a j) (b j)) (β + α * s)) (Set.Icc (-1 : ℝ) 1) s := by
        refine hcomp.congr_deriv ?_
        have hfderiv_eq : (fderivWithin ℝ (iteratedDerivWithin k
            (fun w : ℝ ↦ f (Function.update x j w)) (Set.Icc (a j) (b j)))
            (Set.Icc (a j) (b j)) (β + α * s)) α =
            α * derivWithin (iteratedDerivWithin k (fun w : ℝ ↦ f (Function.update x j w))
              (Set.Icc (a j) (b j))) (Set.Icc (a j) (b j)) (β + α * s) := by
          conv_lhs => arg 2; rw [show α = α • (1 : ℝ) from by simp]
          rw [ContinuousLinearMap.map_smul, smul_eq_mul]
          rfl
        rw [hfderiv_eq, ← iteratedDerivWithin_succ, pow_succ]; ring
      exact hdw.derivWithin (huniq_I s hs)
  have hval := hclaim r le_rfl (t j) (mem_boxIcc.mp ht j)
  have hx_eq : β + α * t j = x j := by dsimp only [x, unitToBox, α, β]; ring
  rwa [hx_eq] at hval

/-- **Coordinate-Degree Jackson Theorem on `boxIcc a b`**: for every `d : ℕ`, `1 ≤ r`, and
nondegenerate box `boxIcc a b` (`∀ j, a j < b j`), there exists `C > 0` (depending only on
`d, a, b, r`) such that every `ContDiffOn ℝ r` function `f` on `boxIcc a b` with
`‖iteratedCoordDerivWithin r j f (boxIcc a b)‖_∞ ≤ B j` and every `n ≥ r` admit
`p : MvPolynomial (Fin d) ℝ` with `∀ j, p.degreeOf j ≤ n`, `p.totalDegree ≤ d * n`, and
`|f x - MvPolynomial.eval x p| ≤ C / n ^ r * ∑ j, B j` for all `x ∈ boxIcc a b`. -/
theorem exists_coordDegree_le_cube_jackson {d r : ℕ} (hr : 1 ≤ r) {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : (Fin d → ℝ) → ℝ), ContDiffOn ℝ r f (boxIcc a b) →
      ∀ (B : Fin d → ℝ), (∀ j, ∀ x ∈ boxIcc a b,
        |iteratedCoordDerivWithin r j f (boxIcc a b) x| ≤ B j) →
      ∀ n : ℕ, r ≤ n → ∃ p : MvPolynomial (Fin d) ℝ,
        (∀ j, p.degreeOf j ≤ n) ∧ p.totalDegree ≤ d * n ∧
          ∀ x ∈ boxIcc a b, |f x - MvPolynomial.eval x p| ≤ C / (n : ℝ) ^ r * ∑ j : Fin d, B j := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_coordDegree_le_unitCube_jackson d hr
  let Mbox : ℝ := (∑ j : Fin d, ((b j - a j) / 2) ^ r) + 1
  have hMbox_pos : 0 < Mbox := by
    have hsum : 0 ≤ ∑ j : Fin d, ((b j - a j) / 2) ^ r :=
      Finset.sum_nonneg fun j _ ↦ pow_nonneg (by linarith [hab j]) r
    dsimp only [Mbox]; linarith
  refine ⟨C₀ * Mbox, by positivity, fun f hf B hB n hn ↦ ?_⟩
  let unitToBox : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun t j ↦ ((a j + b j) + (b j - a j) * t j) / 2
  have haff := boxIcc_affine_deriv hab hf
  let ftilde : (Fin d → ℝ) → ℝ := fun t ↦ f (unitToBox t)
  let Btilde : Fin d → ℝ := fun j ↦ ((b j - a j) / 2) ^ r * B j
  have hmaps : Set.MapsTo unitToBox (boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) (boxIcc a b) := by
    intro t ht; rw [mem_boxIcc] at ht ⊢; intro j
    have hba : 0 < b j - a j := sub_pos.mpr (hab j)
    exact ⟨by dsimp only [unitToBox]; nlinarith [(ht j).1, (ht j).2],
      by dsimp only [unitToBox]; nlinarith [(ht j).1, (ht j).2]⟩
  have hBtilde : ∀ j, ∀ t ∈ boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1),
      |iteratedCoordDerivWithin r j ftilde (boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) t| ≤
        Btilde j := by
    intro j t ht
    rw [haff.2 j t ht, abs_mul, abs_of_pos (pow_pos (by linarith [hab j]) r)]
    exact mul_le_mul_of_nonneg_left (hB j (unitToBox t) (hmaps ht))
      (pow_nonneg (by linarith [hab j]) r)
  obtain ⟨ptilde, hptilde_deg, hptilde_tot, hptilde_err⟩ :=
    hC₀ ftilde haff.1 Btilde hBtilde n hn
  let L : Fin d → MvPolynomial (Fin d) ℝ := fun j ↦
    C (2 / (b j - a j)) * X j + C (-((a j + b j) / (b j - a j)))
  let p : MvPolynomial (Fin d) ℝ := MvPolynomial.aeval L ptilde
  have hL_deg_self : ∀ j, (L j).degreeOf j ≤ 1 := fun j ↦ by
    refine (degreeOf_add_le j _ _).trans (max_le ?_ (by simp))
    exact (degreeOf_C_mul_le _ _ _).trans (by simp)
  have hL_deg_ne : ∀ i j, i ≠ j → (L i).degreeOf j = 0 := fun i j hij ↦ by
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_add_le j _ _).trans (max_le ?_ (by simp))
    exact (degreeOf_C_mul_le _ _ _).trans (by rw [degreeOf_X_of_ne hij.symm])
  have hL_tot : ∀ j, (L j).totalDegree ≤ 1 := fun j ↦ by
    refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
    exact (totalDegree_mul _ _).trans (by simp)
  refine ⟨p, ?_, ?_, fun x hx ↦ ?_⟩
  · intro j
    dsimp only [p]
    conv_lhs => rw [ptilde.as_sum]
    rw [map_sum]
    refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun μ hμ ↦ ?_)
    rw [monomial_eq, map_mul, map_finsuppProd, aeval_C, MvPolynomial.algebraMap_eq]
    simp only [map_pow, aeval_X]
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    refine (degreeOf_prod_le j _ _).trans ?_
    calc (∑ i ∈ μ.support, (L i ^ μ i).degreeOf j)
        ≤ ∑ i ∈ μ.support, μ i * (L i).degreeOf j :=
          Finset.sum_le_sum fun i _ ↦ degreeOf_pow_le j (L i) (μ i)
      _ ≤ μ j := by
          by_cases hj : j ∈ μ.support
          · rw [Finset.sum_eq_single j]
            · exact (Nat.mul_le_mul_left (μ j) (hL_deg_self j)).trans_eq (Nat.mul_one _)
            · intro i _ hij; rw [hL_deg_ne i j hij, mul_zero]
            · intro h; exact absurd hj h
          · rw [Finset.sum_eq_zero]
            · exact Nat.zero_le _
            · intro i hi; have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
              rw [hL_deg_ne i j hne, mul_zero]
      _ ≤ ptilde.degreeOf j := le_degreeOf_of_mem_support j hμ
      _ ≤ n := hptilde_deg j
  · dsimp only [p]
    conv_lhs => rw [ptilde.as_sum]
    rw [map_sum]
    refine totalDegree_finsetSum_le fun μ hμ ↦ ?_
    rw [monomial_eq, map_mul, map_finsuppProd, aeval_C, MvPolynomial.algebraMap_eq]
    simp only [map_pow, aeval_X]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc (∑ i ∈ μ.support, (L i ^ μ i).totalDegree)
        ≤ ∑ i ∈ μ.support, μ i * (L i).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ totalDegree_pow (L i) (μ i)
      _ ≤ ∑ i ∈ μ.support, μ i * 1 :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hL_tot i)
      _ = μ.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
      _ ≤ ptilde.totalDegree := le_totalDegree hμ
      _ ≤ d * n := hptilde_tot
  · let t : Fin d → ℝ := fun j ↦ (2 * x j - (a j + b j)) / (b j - a j)
    have ht_mem : t ∈ boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1) := by
      rw [mem_boxIcc] at hx ⊢
      intro j
      have hba : 0 < b j - a j := sub_pos.mpr (hab j)
      dsimp only [t]
      rw [Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
      constructor <;> nlinarith [(hx j).1, (hx j).2]
    have hut : unitToBox t = x := by
      ext j
      have hne : b j - a j ≠ 0 := (sub_pos.mpr (hab j)).ne'
      dsimp only [unitToBox, t]
      field_simp [hne]
      ring
    have hL_eval : ∀ j, MvPolynomial.eval x (L j) = t j := fun j ↦ by
      have hne : b j - a j ≠ 0 := (sub_pos.mpr (hab j)).ne'
      dsimp only [L, t]
      simp only [map_add, eval_mul, eval_C, eval_X]
      field_simp [hne]
      ring
    have hp_eval : MvPolynomial.eval x p = MvPolynomial.eval t ptilde := by
      dsimp only [p]
      conv_lhs => rw [ptilde.as_sum]
      conv_rhs => rw [ptilde.as_sum]
      simp only [map_sum, monomial_eq, map_mul, map_finsuppProd, aeval_C,
        MvPolynomial.algebraMap_eq, eval_C, map_pow, aeval_X, eval_X, hL_eval]
    have hsum_bd : ∑ j : Fin d, Btilde j ≤ Mbox * ∑ j : Fin d, B j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hx0 : (fun i ↦ (a i + b i) / 2) ∈ boxIcc a b :=
        interior_subset (boxIcc_midpoint_mem_interior hab)
      have hBj_nn : 0 ≤ B j := (abs_nonneg _).trans (hB j _ hx0)
      have hle : ((b j - a j) / 2) ^ r ≤ Mbox := by
        have hsingle := Finset.single_le_sum (f := fun i : Fin d ↦ ((b i - a i) / 2) ^ r)
          (fun i _ ↦ pow_nonneg (by linarith [hab i]) r) (Finset.mem_univ j)
        dsimp only [Mbox]; linarith
      dsimp only [Btilde]
      exact mul_le_mul_of_nonneg_right hle hBj_nn
    rw [hp_eval, show f x = ftilde t by dsimp only [ftilde]; rw [hut]]
    refine (hptilde_err t ht_mem).trans ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hr hn
    calc C₀ / (n : ℝ) ^ r * ∑ j : Fin d, Btilde j
        ≤ C₀ / (n : ℝ) ^ r * (Mbox * ∑ j : Fin d, B j) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = C₀ * Mbox / (n : ℝ) ^ r * ∑ j : Fin d, B j := by ring

/-- **Total-Degree Jackson Theorem for `n ≥ d * r`**: from pure coordinate partial derivatives
bounded by `B j` on a nondegenerate box `boxIcc a b`, every `n ≥ d * r` admits a polynomial
`p : MvPolynomial (Fin d) ℝ` of `totalDegree ≤ n` with error `≤ C / n ^ r * ∑ j, B j`. -/
theorem exists_totalDegree_le_cube_jackson_of_ge_mul {d r : ℕ} (hr : 1 ≤ r) {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : (Fin d → ℝ) → ℝ), ContDiffOn ℝ r f (boxIcc a b) →
      ∀ (B : Fin d → ℝ), (∀ j, ∀ x ∈ boxIcc a b,
        |iteratedCoordDerivWithin r j f (boxIcc a b) x| ≤ B j) →
      ∀ n : ℕ, d * r ≤ n → ∃ p : MvPolynomial (Fin d) ℝ,
        p.totalDegree ≤ n ∧
          ∀ x ∈ boxIcc a b, |f x - MvPolynomial.eval x p| ≤ C / (n : ℝ) ^ r * ∑ j : Fin d, B j := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_coordDegree_le_cube_jackson hr hab
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, fun f _ B _ n _ ↦ ?_⟩
    refine ⟨C (f 0), by simp, fun x _ ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    refine ⟨C₀ * (2 * (d : ℝ)) ^ r, by positivity, fun f hf B hB n hn ↦ ?_⟩
    let m : ℕ := n / d
    have hm_ge : r ≤ m := (Nat.le_div_iff_mul_le hd_pos).mpr (by rwa [mul_comm])
    have hm_pos : 0 < m := lt_of_lt_of_le hr hm_ge
    obtain ⟨p, _, hp_tot, hp_err⟩ := hC₀ f hf B hB m hm_ge
    refine ⟨p, hp_tot.trans (Nat.mul_div_le n d), fun x hx ↦ ?_⟩
    have hn_le : (n : ℝ) ≤ 2 * (d : ℝ) * (m : ℝ) := by
      have hdiv : n < d * (m + 1) := by simpa [m] using Nat.lt_mul_div_succ n hd_pos
      have h1 : m + 1 ≤ 2 * m := by omega
      have h2 : n ≤ 2 * d * m := by nlinarith [hdiv, h1]
      exact_mod_cast h2
    have hm_pos_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hn_pos_r : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (Nat.mul_pos hd_pos hr) hn
    have hinv_le : (1 : ℝ) / (m : ℝ) ^ r ≤ (2 * (d : ℝ)) ^ r / (n : ℝ) ^ r := by
      rw [div_le_div_iff₀ (pow_pos hm_pos_r r) (pow_pos hn_pos_r r), one_mul, ← mul_pow]
      exact pow_le_pow_left₀ hn_pos_r.le (by linarith) r
    have hsum_nn : 0 ≤ ∑ j : Fin d, B j := Finset.sum_nonneg fun j _ ↦
      (abs_nonneg _).trans (hB j _ (interior_subset (boxIcc_midpoint_mem_interior hab)))
    calc |f x - MvPolynomial.eval x p|
        ≤ C₀ / (m : ℝ) ^ r * ∑ j : Fin d, B j := hp_err x hx
      _ = C₀ * (1 / (m : ℝ) ^ r) * ∑ j : Fin d, B j := by ring
      _ ≤ C₀ * ((2 * (d : ℝ)) ^ r / (n : ℝ) ^ r) * ∑ j : Fin d, B j := by gcongr
      _ = (C₀ * (2 * (d : ℝ)) ^ r) / (n : ℝ) ^ r * ∑ j : Fin d, B j := by ring

private def taylorMvPoly {d : ℕ} (f : (Fin d → ℝ) → ℝ) (m : ℕ) (x₀ : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ k ∈ Finset.range (m + 1), (k.factorial : ℝ)⁻¹ •
    ∑ idx : Fin k → Fin d,
      C (iteratedFDeriv ℝ k f x₀ (fun l ↦ Pi.single (idx l) (1 : ℝ))) *
        ∏ l : Fin k, (X (idx l) + C (-x₀ (idx l)))

private lemma totalDegree_taylorMvPoly_le {d : ℕ} (f : (Fin d → ℝ) → ℝ) (m : ℕ)
    (x₀ : Fin d → ℝ) :
    (taylorMvPoly f m x₀).totalDegree ≤ m := by
  dsimp only [taylorMvPoly]
  refine totalDegree_finsetSum_le fun k hk ↦ ?_
  refine (totalDegree_smul_le _ _).trans (totalDegree_finsetSum_le fun idx _ ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hlin : ∀ l : Fin k, (X (idx l) + C (-x₀ (idx l)) : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 :=
    fun l ↦ (totalDegree_add _ _).trans (max_le (by simp) (by simp))
  exact (Finset.sum_le_sum fun l _ ↦ hlin l).trans
    (by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)])

private lemma eval_taylorMvPoly {d : ℕ} (f : (Fin d → ℝ) → ℝ) (m : ℕ) (x₀ y : Fin d → ℝ) :
    MvPolynomial.eval y (taylorMvPoly f m x₀) =
      ∑ k ∈ Finset.range (m + 1),
        (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x₀ (fun _ ↦ y - x₀) := by
  dsimp only [taylorMvPoly]
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hv : y - x₀ = ∑ j : Fin d, (y j - x₀ j) • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  have hmap := (iteratedFDeriv ℝ k f x₀).toMultilinearMap.map_sum
    (fun (_ : Fin k) (j : Fin d) ↦ (y j - x₀ j) • Pi.single j (1 : ℝ))
  change _ = (iteratedFDeriv ℝ k f x₀).toMultilinearMap
    (fun _ ↦ ∑ j : Fin d, (y j - x₀ j) • Pi.single j (1 : ℝ))
  rw [hmap]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hprod : (∏ l : Fin k, MvPolynomial.eval y (X (idx l) + C (-x₀ (idx l)))) =
      ∏ l : Fin k, (y (idx l) - x₀ (idx l)) :=
    Finset.prod_congr rfl fun l _ ↦ by simp [sub_eq_add_neg]
  rw [map_prod, hprod]
  have hsmul := (iteratedFDeriv ℝ k f x₀).toMultilinearMap.map_smul_univ
    (fun l ↦ y (idx l) - x₀ (idx l)) (fun l ↦ Pi.single (idx l) (1 : ℝ))
  rw [smul_eq_mul, mul_comm] at hsmul
  exact hsmul.symm

/-- **Full Total-Degree Jackson Theorem on `boxIcc a b`**: for every `d : ℕ`, `1 ≤ r`, and
nondegenerate box `boxIcc a b` (`∀ j, a j < b j`), there exists `C > 0` (depending only on
`d, a, b, r`) such that every `ContDiffOn ℝ r` function `f` on `boxIcc a b` with
`‖iteratedFDerivWithin ℝ r f (boxIcc a b) x‖ ≤ M` for all `x ∈ boxIcc a b` and every `n ≥ r`
admits `p : MvPolynomial (Fin d) ℝ` with `p.totalDegree ≤ n` and
`|f x - MvPolynomial.eval x p| ≤ C / n ^ r * M` for all `x ∈ boxIcc a b`. -/
theorem exists_totalDegree_le_cube_jackson {d r : ℕ} (hr : 1 ≤ r) {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : (Fin d → ℝ) → ℝ), ContDiffOn ℝ r f (boxIcc a b) →
      ∀ M : ℝ, (∀ x ∈ boxIcc a b, ‖iteratedFDerivWithin ℝ r f (boxIcc a b) x‖ ≤ M) →
      ∀ n : ℕ, r ≤ n → ∃ p : MvPolynomial (Fin d) ℝ,
        p.totalDegree ≤ n ∧
          ∀ x ∈ boxIcc a b, |f x - MvPolynomial.eval x p| ≤ C / (n : ℝ) ^ r * M := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_totalDegree_le_cube_jackson_of_ge_mul hr hab
  let Rbox : ℝ := ∑ j : Fin d, (b j - a j)
  have hRbox_nn : 0 ≤ Rbox := Finset.sum_nonneg fun j _ ↦ (sub_pos.mpr (hab j)).le
  let C₂ : ℝ := Rbox ^ r * ((d * r : ℕ) : ℝ) ^ r / (r.factorial : ℝ) + 1
  let C : ℝ := max (C₁ * (d : ℝ)) C₂
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun f hf M hM n hn ↦ ?_⟩
  let x₀ : Fin d → ℝ := fun j ↦ (a j + b j) / 2
  have hx₀_int : x₀ ∈ interior (boxIcc a b) := boxIcc_midpoint_mem_interior hab
  have hx₀_mem : x₀ ∈ boxIcc a b := interior_subset hx₀_int
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM x₀ hx₀_mem)
  by_cases hn_ge : d * r ≤ n
  · obtain ⟨p, hp_tot, hp_err⟩ := hC₁ f hf (fun _ ↦ M)
      (fun j x hx ↦ (abs_iteratedCoordDerivWithin_le_norm_iteratedFDerivWithin hab hf hx j).trans
        (hM x hx)) n hn_ge
    refine ⟨p, hp_tot, fun x hx ↦ ?_⟩
    have hsum_eq : ∑ _j : Fin d, M = (d : ℝ) * M := by simp
    have hmul_eq : C₁ / (n : ℝ) ^ r * ((d : ℝ) * M) = (C₁ * (d : ℝ)) / (n : ℝ) ^ r * M := by
      ring
    refine (hp_err x hx).trans ?_
    rw [hsum_eq, hmul_eq]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hr hn
    gcongr
    exact le_max_left _ _
  · have hn_lt : n < d * r := Nat.lt_of_not_le hn_ge
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    let p : MvPolynomial (Fin d) ℝ := taylorMvPoly f m x₀
    have hp_tot : p.totalDegree ≤ n :=
      (totalDegree_taylorMvPoly_le f m x₀).trans (by omega)
    have hf_int_cd : ContDiffOn ℝ (m + 1) f (interior (boxIcc a b)) := hf.mono interior_subset
    have h_int_err : ∀ y ∈ interior (boxIcc a b),
        |f y - MvPolynomial.eval y p| ≤ C₂ / (n : ℝ) ^ (m + 1) * M := by
      intro y hy
      have hconv : Convex ℝ (interior (boxIcc a b)) := (convex_boxIcc a b).interior
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₀ + t • (y - x₀) ∈ interior (boxIcc a b) := by
        intro t ht
        have hcombo : (1 - t) • x₀ + t • y ∈ interior (boxIcc a b) :=
          hconv hx₀_int hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
        convert hcombo using 1
        module
      have hcd_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ContDiffAt ℝ (m + 1) f (x₀ + t • (y - x₀)) := fun t ht ↦
        hf_int_cd.contDiffAt (isOpen_interior.mem_nhds (hseg t ht))
      have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv hcd_seg
      rw [add_sub_cancel, ← eval_taylorMvPoly f m x₀ y] at htaylor
      have hsub_eq : f y - MvPolynomial.eval y p =
          (m.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ m •
            iteratedFDeriv ℝ (m + 1) f (x₀ + t • (y - x₀)) (fun _ ↦ y - x₀) := by
        rw [htaylor, add_sub_cancel_left]
      have hy_box : y ∈ boxIcc a b := interior_subset hy
      have hnorm_y : ‖y - x₀‖ ≤ Rbox := by
        rw [pi_norm_le_iff_of_nonneg hRbox_nn]
        intro j
        have hyj := mem_boxIcc.mp hy_box j
        have hdiff : |y j - x₀ j| ≤ b j - a j := abs_le.mpr
          ⟨by dsimp only [x₀]; linarith [hyj.1, hab j],
            by dsimp only [x₀]; linarith [hyj.2, hab j]⟩
        have hsingle : b j - a j ≤ Rbox := Finset.single_le_sum (f := fun i : Fin d ↦ b i - a i)
          (fun i _ ↦ (sub_pos.mpr (hab i)).le) (Finset.mem_univ j)
        exact hdiff.trans hsingle
      have hint_bd : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          ‖(1 - t) ^ m • iteratedFDeriv ℝ (m + 1) f (x₀ + t • (y - x₀)) (fun _ ↦ y - x₀)‖ ≤
            (1 - t) ^ m * (M * Rbox ^ (m + 1)) := by
        intro t ht
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
        have hz_int : x₀ + t • (y - x₀) ∈ interior (boxIcc a b) := hseg t ht_icc
        have hz_eq : iteratedFDeriv ℝ (m + 1) f (x₀ + t • (y - x₀)) =
            iteratedFDerivWithin ℝ (m + 1) f (boxIcc a b) (x₀ + t • (y - x₀)) :=
          (iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_boxIcc hab)
            (hcd_seg t ht_icc) (interior_subset hz_int)).symm
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) m)]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr ht.2) m)
        rw [hz_eq]
        refine ((iteratedFDerivWithin ℝ (m + 1) f (boxIcc a b) _).le_opNorm _).trans ?_
        calc ‖iteratedFDerivWithin ℝ (m + 1) f (boxIcc a b) (x₀ + t • (y - x₀))‖ *
              ∏ _ : Fin (m + 1), ‖y - x₀‖
            ≤ M * ∏ _ : Fin (m + 1), Rbox := by
              gcongr
              exact hM _ (interior_subset hz_int)
          _ = M * Rbox ^ (m + 1) := by simp
      have hbound_int : IntervalIntegrable
          (fun t : ℝ ↦ (1 - t) ^ m * (M * Rbox ^ (m + 1))) volume 0 1 :=
        (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m * (M * Rbox ^ (m + 1))).intervalIntegrable
          0 1
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1)
        zero_le_one (ae_of_all _ hint_bd) hbound_int
      have hint_val : ∫ t in (0 : ℝ)..1, (1 - t) ^ m * (M * Rbox ^ (m + 1)) =
          (M * Rbox ^ (m + 1)) / ((m + 1 : ℕ) : ℝ) := by
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ m) (1 : ℝ), sub_self, sub_zero]
        have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun x : ℝ ↦ x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (u ^ m) u := fun u _ ↦ by
          refine ((hasDerivAt_pow (m + 1) u).div_const ((m + 1 : ℕ) : ℝ)).congr_deriv ?_
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          field_simp [show ((m : ℝ) + 1) ≠ 0 by positivity]
        have hpow_int : ∫ u in (0 : ℝ)..1, u ^ m = 1 / ((m + 1 : ℕ) : ℝ) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((continuous_pow m).intervalIntegrable 0 1)]
          simp [zero_pow (Nat.succ_ne_zero m)]
        rw [hpow_int]; ring
      have hrem_le :
          |f y - MvPolynomial.eval y p| ≤ M * Rbox ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        rw [hsub_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
        refine (mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_val) (by positivity)).trans_eq ?_
        have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [hfac, div_eq_mul_inv, div_eq_mul_inv]
        field_simp [show (m.factorial : ℝ) ≠ 0 by positivity,
          show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hr hn
      have hratio : (1 : ℝ) ≤ (((d * (m + 1) : ℕ) : ℝ) / (n : ℝ)) ^ (m + 1) := by
        refine one_le_pow₀ ?_
        rw [le_div_iff₀ hn_pos, one_mul]
        exact_mod_cast hn_lt.le
      refine hrem_le.trans ?_
      calc M * Rbox ^ (m + 1) / ((m + 1).factorial : ℝ)
          ≤ (M * Rbox ^ (m + 1) / ((m + 1).factorial : ℝ)) *
              (((d * (m + 1) : ℕ) : ℝ) / (n : ℝ)) ^ (m + 1) :=
            le_mul_of_one_le_right (by positivity) hratio
        _ = (Rbox ^ (m + 1) * ((d * (m + 1) : ℕ) : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) /
              (n : ℝ) ^ (m + 1) * M := by
            rw [div_pow]; ring
        _ ≤ C₂ / (n : ℝ) ^ (m + 1) * M := by
            gcongr; dsimp only [C₂]; simp only [Nat.succ_eq_add_one]; linarith
    have heval_cont : Continuous (fun y : Fin d → ℝ ↦ MvPolynomial.eval y p) := by
      have heq : (fun y : Fin d → ℝ ↦ MvPolynomial.eval y p) =
          fun y ↦ ∑ μ ∈ p.support, p.coeff μ * ∏ j ∈ μ.support, y j ^ μ j := by
        ext y
        conv_lhs => rw [p.as_sum]
        simp only [map_sum, eval_monomial, Finsupp.prod]
      rw [heq]
      refine continuous_finsetSum _ fun μ _ ↦ continuous_const.mul ?_
      exact continuous_finsetProd _ fun j _ ↦ (continuous_apply j).pow _
    have hcont_err : ContinuousOn (fun y : Fin d → ℝ ↦ |f y - MvPolynomial.eval y p|)
        (boxIcc a b) := (hf.continuousOn.sub heval_cont.continuousOn).abs
    have hclosed : IsClosed
        (boxIcc a b ∩ (fun y : Fin d → ℝ ↦ |f y - MvPolynomial.eval y p|) ⁻¹'
          Set.Iic (C₂ / (n : ℝ) ^ (m + 1) * M)) :=
      hcont_err.preimage_isClosed_of_isClosed (isClosed_boxIcc a b) isClosed_Iic
    have hsub_int : interior (boxIcc a b) ⊆
        boxIcc a b ∩ (fun y : Fin d → ℝ ↦ |f y - MvPolynomial.eval y p|) ⁻¹'
          Set.Iic (C₂ / (n : ℝ) ^ (m + 1) * M) :=
      fun y hy ↦ ⟨interior_subset hy, h_int_err y hy⟩
    have hsub_box : boxIcc a b ⊆
        boxIcc a b ∩ (fun y : Fin d → ℝ ↦ |f y - MvPolynomial.eval y p|) ⁻¹'
          Set.Iic (C₂ / (n : ℝ) ^ (m + 1) * M) := by
      conv_lhs => rw [← closure_interior_boxIcc hab]
      exact hclosed.closure_subset_iff.mpr hsub_int
    refine ⟨p, hp_tot, fun x hx ↦ ?_⟩
    have hx_err : |f x - MvPolynomial.eval x p| ≤ C₂ / (n : ℝ) ^ (m + 1) * M := (hsub_box hx).2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hr hn
    exact hx_err.trans (by gcongr; exact le_max_right _ _)

/-! ### 4. Sharpness Counterexample for `d = 3`, `r = 2`, `n = 2` -/

/-- The trivariate monomial function `f(x) = x 0 * x 1 * x 2` is `C^2` on `[-1, 1]^3` with
identically zero second coordinate partial derivatives along every axis. -/
theorem iteratedCoordDerivWithin_cube_xyz_eq_zero (j : Fin 3) {x : Fin 3 → ℝ}
    (hx : x ∈ boxIcc (fun _ : Fin 3 ↦ (-1 : ℝ)) (fun _ ↦ 1)) :
    iteratedCoordDerivWithin 2 j (fun y : Fin 3 → ℝ ↦ y 0 * y 1 * y 2)
      (boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) x = 0 := by
  rw [iteratedCoordDerivWithin_boxIcc 2 j _ hx]
  have huniq : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hlin : ∃ c : ℝ, (fun t : ℝ ↦
      Function.update x j t 0 * Function.update x j t 1 * Function.update x j t 2) =
      fun t : ℝ ↦ c * t := by
    fin_cases j
    · exact ⟨x 1 * x 2, by ext t; simp; ring⟩
    · exact ⟨x 0 * x 2, by ext t; simp; ring⟩
    · exact ⟨x 0 * x 1, by ext t; simp⟩
  obtain ⟨c, hc⟩ := hlin
  have hcd : ContDiffAt ℝ 2 (fun t : ℝ ↦ c * t) (x j) :=
    (contDiff_const.mul contDiff_id).contDiffAt
  rw [hc, iteratedDerivWithin_eq_iteratedDeriv huniq hcd (mem_boxIcc.mp hx j)]
  rw [iteratedDeriv_const_mul_field c (fun t : ℝ ↦ t)]
  have hid : iteratedDeriv 2 (fun t : ℝ ↦ t) (x j) = 0 := by
    simpa using (iteratedDeriv_fun_id (n := 2) (x := x j) :
      iteratedDeriv 2 (id : ℝ → ℝ) (x j) = _)
  rw [hid, mul_zero]

/-- On `[-1, 1]^3`, every polynomial `p : MvPolynomial (Fin 3) ℝ` of `totalDegree ≤ 2` has error
at least `1` against `x 0 * x 1 * x 2` at some vertex of `[-1, 1]^3`. -/
theorem exists_cube_xyz_eval_sub_ge_one_of_totalDegree_le_two (p : MvPolynomial (Fin 3) ℝ)
    (hp : p.totalDegree ≤ 2) :
    ∃ x ∈ boxIcc (fun _ : Fin 3 ↦ (-1 : ℝ)) (fun _ ↦ 1),
      1 ≤ |(x 0 * x 1 * x 2) - MvPolynomial.eval x p| := by
  let v : (Fin 3 → Bool) → (Fin 3 → ℝ) := fun e j ↦ if e j then 1 else -1
  let sgn : (Fin 3 → Bool) → ℝ := fun e ↦ ∏ j : Fin 3, v e j
  have hv_mem : ∀ e, v e ∈ boxIcc (fun _ : Fin 3 ↦ (-1 : ℝ)) (fun _ ↦ 1) := fun e ↦
    mem_boxIcc.mpr fun j ↦ by
      dsimp only [v]; split_ifs <;> norm_num
  have hf_eq : ∀ e, v e 0 * v e 1 * v e 2 = sgn e := fun e ↦ by
    dsimp only [sgn]; rw [Fin.prod_univ_three]
  have hsgn_sq : ∀ e, sgn e * sgn e = 1 := fun e ↦ by
    dsimp only [sgn]
    rw [Fin.prod_univ_three]
    have hvsq : ∀ j, v e j * v e j = 1 := fun j ↦ by
      dsimp only [v]; split_ifs <;> norm_num
    calc (v e 0 * v e 1 * v e 2) * (v e 0 * v e 1 * v e 2)
        = (v e 0 * v e 0) * (v e 1 * v e 1) * (v e 2 * v e 2) := by ring
      _ = 1 * 1 * 1 := by rw [hvsq 0, hvsq 1, hvsq 2]
      _ = 1 := by ring
  have hsgn_abs : ∀ e, |sgn e| = 1 := fun e ↦ by
    rw [← Real.sqrt_sq_eq_abs, sq, hsgn_sq, Real.sqrt_one]
  have hmono_zero : ∀ μ ∈ p.support,
      ∑ e : Fin 3 → Bool, sgn e * ∏ j : Fin 3, (v e j) ^ μ j = 0 := by
    intro μ hμ
    have hlt : p.totalDegree < 1 * Fintype.card (Fin 3) := by
      simpa using Nat.lt_succ_of_le hp
    obtain ⟨j₀, hj₀⟩ := exists_degree_lt p 1 hlt hμ
    have hμ0 : μ j₀ = 0 := Nat.lt_one_iff.mp hj₀
    let flip : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun e ↦ Function.update e j₀ (!e j₀)
        invFun := fun e ↦ Function.update e j₀ (!e j₀)
        left_inv := fun e ↦ by ext j; by_cases hj : j = j₀ <;> simp [hj]
        right_inv := fun e ↦ by ext j; by_cases hj : j = j₀ <;> simp [hj] }
    have hflip_val : ∀ e, flip e = Function.update e j₀ (!e j₀) := fun _ ↦ rfl
    have hflip_sgn : ∀ e, sgn (flip e) = -sgn e := fun e ↦ by
      dsimp only [sgn]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ v e j) (Finset.mem_univ j₀)]
      have hhead : v (flip e) j₀ = -v e j₀ := by
        rw [hflip_val]; dsimp only [v]; rw [Function.update_self]; cases e j₀ <;> norm_num
      have htail : ∏ j ∈ Finset.univ.erase j₀, v (flip e) j =
          ∏ j ∈ Finset.univ.erase j₀, v e j := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        rw [hflip_val]; dsimp only [v]; rw [Function.update_of_ne hne]
      rw [hhead, htail]; ring
    have hflip_prod : ∀ e, (∏ j : Fin 3, (v (flip e) j) ^ μ j) =
        ∏ j : Fin 3, (v e j) ^ μ j := fun e ↦ by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = j₀
      · subst hj; simp [hμ0]
      · rw [hflip_val]; dsimp only [v]; rw [Function.update_of_ne hj]
    let S : ℝ := ∑ e : Fin 3 → Bool, sgn e * ∏ j : Fin 3, (v e j) ^ μ j
    have hS_neg : S = -S := by
      calc S = ∑ e : Fin 3 → Bool, sgn (flip e) * ∏ j : Fin 3, (v (flip e) j) ^ μ j :=
            (Equiv.sum_comp flip _).symm
        _ = ∑ e : Fin 3 → Bool, -(sgn e * ∏ j : Fin 3, (v e j) ^ μ j) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [hflip_sgn, hflip_prod]; ring
        _ = -S := by dsimp only [S]; rw [Finset.sum_neg_distrib]
    linarith
  have hp_zero : ∑ e : Fin 3 → Bool, sgn e * MvPolynomial.eval (v e) p = 0 := by
    have heval : ∀ e, MvPolynomial.eval (v e) p =
        ∑ μ ∈ p.support, p.coeff μ * ∏ j : Fin 3, (v e j) ^ μ j := fun e ↦ by
      conv_lhs => rw [p.as_sum]
      simp only [map_sum, eval_monomial]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      congr 1
      exact Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _
    simp_rw [heval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hswap : (∑ e : Fin 3 → Bool, sgn e * (p.coeff μ * ∏ j : Fin 3, (v e j) ^ μ j)) =
        p.coeff μ * ∑ e : Fin 3 → Bool, sgn e * ∏ j : Fin 3, (v e j) ^ μ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hswap, hmono_zero μ hμ, mul_zero]
  have hdiff_sum : ∑ e : Fin 3 → Bool, sgn e * ((v e 0 * v e 1 * v e 2) -
      MvPolynomial.eval (v e) p) = 8 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hp_zero, sub_zero, hf_eq, hsgn_sq]
    norm_num
  by_contra hlt
  push Not at hlt
  have hbound : |∑ e : Fin 3 → Bool, sgn e * ((v e 0 * v e 1 * v e 2) -
      MvPolynomial.eval (v e) p)| < 8 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    have hlt_e : ∀ e ∈ (Finset.univ : Finset (Fin 3 → Bool)),
        |sgn e * ((v e 0 * v e 1 * v e 2) - MvPolynomial.eval (v e) p)| < 1 := fun e _ ↦ by
      rw [abs_mul, hsgn_abs, one_mul]
      exact hlt (v e) (hv_mem e)
    have hsum_lt := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3 → Bool)).Nonempty) hlt_e
    simpa using hsum_lt
  rw [hdiff_sum] at hbound
  norm_num at hbound

/-- **Sharpness of `n ≥ d * r` against pure coordinate derivatives**: for `(d, r, n) = (3, 2, 2)`,
no constant `C` can control the `totalDegree ≤ 2` approximation error on `[-1, 1]^3` purely in
terms of the second coordinate partial derivatives `iteratedCoordDerivWithin 2 j f [-1, 1]^3`. -/
theorem not_pure_partial_totalDegree_jackson_three_two :
    ¬ ∃ C : ℝ, ∀ (f : (Fin 3 → ℝ) → ℝ),
      ContDiffOn ℝ 2 f (boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) →
      ∀ (B : Fin 3 → ℝ), (∀ j, ∀ x ∈ boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1),
        |iteratedCoordDerivWithin 2 j f (boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) x| ≤ B j) →
      ∃ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ 2 ∧
        ∀ x ∈ boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1),
          |f x - MvPolynomial.eval x p| ≤ C * ∑ j : Fin 3, B j := by
  rintro ⟨C, hC⟩
  let f : (Fin 3 → ℝ) → ℝ := fun y ↦ y 0 * y 1 * y 2
  have hf_cd : ContDiffOn ℝ 2 f (boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) := by
    have h0 : ContDiff ℝ 2 (fun y : Fin 3 → ℝ ↦ y 0) := contDiff_apply ℝ (fun _ ↦ ℝ) 0
    have h1 : ContDiff ℝ 2 (fun y : Fin 3 → ℝ ↦ y 1) := contDiff_apply ℝ (fun _ ↦ ℝ) 1
    have h2 : ContDiff ℝ 2 (fun y : Fin 3 → ℝ ↦ y 2) := contDiff_apply ℝ (fun _ ↦ ℝ) 2
    exact ((h0.mul h1).mul h2).contDiffOn
  have hf_deriv : ∀ j : Fin 3, ∀ x ∈ boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1),
      |iteratedCoordDerivWithin 2 j f (boxIcc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) x| ≤ 0 := by
    intro j x hx
    rw [iteratedCoordDerivWithin_cube_xyz_eq_zero j hx, abs_zero]
  obtain ⟨p, hp_deg, hp_err⟩ := hC f hf_cd (fun _ ↦ 0) hf_deriv
  obtain ⟨x, hx_mem, hx_ge⟩ := exists_cube_xyz_eval_sub_ge_one_of_totalDegree_le_two p hp_deg
  have hle : |(x 0 * x 1 * x 2) - MvPolynomial.eval x p| ≤ 0 := by
    simpa using hp_err x hx_mem
  linarith

end MvPolynomial
