module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.TietzeExtension

/-!
# Best Uniform Polynomial Approximation, Nodal Projectors, and Lebesgue Constants

This module develops the Banach-space foundations of univariate polynomial approximation and nodal
Lagrange interpolation in the uniform norm on compact real intervals `Set.Icc a b`.

## Main declarations

* `Polynomial.bestUniformError`: degree-`n` best uniform polynomial approximation error
  `inf_{p ∈ P_n} ‖f - p|_{[a,b]}‖` on `C(Set.Icc a b, ℝ)`.
* `Polynomial.exists_bestUniformApproximant`: attainment of `Polynomial.bestUniformError` in
  `Polynomial.degreeLE ℝ n`.
* `Polynomial.bestUniformError_eq_zero_iff`: vanishing of `Polynomial.bestUniformError`
  characterizes polynomial restrictions of degree at most `n`.
* `Polynomial.bestUniformError_Icc_X_zero`: non-degenerate positive witness showing that
  `Polynomial.bestUniformError (-1) 1 0` of `x ↦ x` equals `1`.
* `Lagrange.nodalProjector`: the continuous linear Lagrange interpolation operator
  `C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ)` associated with `n + 1` nodes in `Set.Icc a b`.
* `Lagrange.lebesgueFunction` and `Lagrange.lebesgueConstant`: the Lebesgue function
  `t ↦ ∑ j, |ℓ_j(t)|` in `C(Set.Icc a b, ℝ)` and its uniform norm `Λ_n`.
* `Lagrange.lebesgueConstant_Icc_endpoints`: non-degenerate witness showing that endpoint linear
  interpolation on `Set.Icc (-1 : ℝ) 1` has Lebesgue constant `1`.
* `Lagrange.norm_nodalProjector_eq_lebesgueConstant`: exact operator-norm identity
  `‖Lagrange.nodalProjector a b x hx‖ = Lagrange.lebesgueConstant a b x` for pairwise distinct
  nodes in `Set.Icc a b`.
* `Lagrange.norm_sub_nodalProjector_le`: Lebesgue quasi-optimality estimate
  `‖f - L_n f‖ ≤ (1 + Λ_n) E_n(f)`.

## References

* Lloyd N. Trefethen, *Spectacularly large expansion coefficients in M\"untz's theorem*,
  arXiv:2208.04176 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Polynomial

/-- The degree-`n` best uniform polynomial approximation error of `f : C(Set.Icc a b, ℝ)`,
defined as the infimum of `‖f - p|_{[a,b]}‖` over `p ∈ Polynomial.degreeLE ℝ n`. -/
noncomputable def bestUniformError (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) : ℝ :=
  sInf (Set.range fun p : Polynomial.degreeLE ℝ n ↦ ‖f - p.val.toContinuousMapOn (Set.Icc a b)‖)

/-- Definitional unfolding of `Polynomial.bestUniformError` as an infimum over
`Polynomial.degreeLE ℝ n`. -/
theorem bestUniformError_def (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    bestUniformError a b n f =
      sInf (Set.range fun p : Polynomial.degreeLE ℝ n ↦
        ‖f - p.val.toContinuousMapOn (Set.Icc a b)‖) := by
  rfl

/-- The best uniform polynomial approximation error is nonnegative. -/
theorem bestUniformError_nonneg (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    0 ≤ bestUniformError a b n f :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact norm_nonneg _)

/-- Every polynomial `p` of degree at most `n` bounds `Polynomial.bestUniformError a b n f`
above by `‖f - p.toContinuousMapOn (Set.Icc a b)‖`. -/
theorem bestUniformError_le_of_mem_degreeLE {a b : ℝ} {n : ℕ} (f : C(Set.Icc a b, ℝ)) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) :
    bestUniformError a b n f ≤ ‖f - p.toContinuousMapOn (Set.Icc a b)‖ :=
  csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact norm_nonneg _⟩ ⟨⟨p, hp⟩, rfl⟩

/-- The best uniform polynomial approximation error of the zero function is zero. -/
@[simp, grind =]
theorem bestUniformError_zero (a b : ℝ) (n : ℕ) : bestUniformError a b n 0 = 0 := by
  refine le_antisymm ?_ (bestUniformError_nonneg a b n 0)
  have h0 := bestUniformError_le_of_mem_degreeLE (a := a) (b := b) (n := n) 0 (zero_mem _)
  have hzero : (0 : ℝ[X]).toContinuousMapOn (Set.Icc a b) = 0 :=
    (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).map_zero
  simpa [hzero] using h0

/-- Testing against the zero polynomial bounds `Polynomial.bestUniformError a b n f` by `‖f‖`. -/
theorem bestUniformError_le_norm (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    bestUniformError a b n f ≤ ‖f‖ := by
  have h0 := bestUniformError_le_of_mem_degreeLE (a := a) (b := b) (n := n) f (zero_mem _)
  have hzero : (0 : ℝ[X]).toContinuousMapOn (Set.Icc a b) = 0 :=
    (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).map_zero
  simpa [hzero] using h0

/-- **Existence of a best uniform polynomial approximant**: for every `a b : ℝ`, `n : ℕ`, and
`f : C(Set.Icc a b, ℝ)`, there exists `p ∈ Polynomial.degreeLE ℝ n` attaining
`Polynomial.bestUniformError a b n f`. -/
theorem exists_bestUniformApproximant (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    ∃ p ∈ Polynomial.degreeLE ℝ n,
      ‖f - p.toContinuousMapOn (Set.Icc a b)‖ = bestUniformError a b n f := by
  let φ : ℝ[X] →ₗ[ℝ] C(Set.Icc a b, ℝ) :=
    (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).toLinearMap
  let V : Submodule ℝ C(Set.Icc a b, ℝ) := (Polynomial.degreeLE ℝ n).map φ
  have hfg : (Polynomial.degreeLE ℝ n).FG := ⟨_, Polynomial.degreeLE_eq_span_X_pow.symm⟩
  have : Module.Finite ℝ (Polynomial.degreeLE ℝ n) := Module.Finite.iff_fg.mpr hfg
  have : Module.Finite ℝ V := Module.Finite.map (Polynomial.degreeLE ℝ n) φ
  let K : Set V := Metric.closedBall 0 (2 * ‖f‖)
  have hK_compact : IsCompact K := isCompact_closedBall 0 (2 * ‖f‖)
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hcont : ContinuousOn (fun v : V ↦ ‖f - v.val‖) K := by fun_prop
  obtain ⟨v₀, -, hv₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont
  have hv₀_le_norm : ‖f - v₀.val‖ ≤ ‖f‖ := by
    have h0K : (0 : V) ∈ K := Metric.mem_closedBall_self (by positivity)
    simpa using hv₀_min h0K
  have hv₀_all : ∀ v : V, ‖f - v₀.val‖ ≤ ‖f - v.val‖ := by
    intro v
    by_cases hv : v ∈ K
    · exact hv₀_min hv
    · have hv_gt : 2 * ‖f‖ < ‖v.val‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hv
      have htri : ‖v.val‖ - ‖f‖ ≤ ‖f - v.val‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le v.val f
      linarith
  obtain ⟨p, hp, hpv⟩ := Submodule.mem_map.mp v₀.property
  refine ⟨p, hp, le_antisymm ?_ (bestUniformError_le_of_mem_degreeLE f hp)⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  have hqV : φ q.val ∈ V := Submodule.mem_map_of_mem q.property
  have hle := hv₀_all ⟨φ q.val, hqV⟩
  simpa [φ, ← hpv] using hle

/-- Subadditivity of the best uniform polynomial approximation error. -/
theorem bestUniformError_add_le (a b : ℝ) (n : ℕ) (f g : C(Set.Icc a b, ℝ)) :
    bestUniformError a b n (f + g) ≤ bestUniformError a b n f + bestUniformError a b n g := by
  obtain ⟨p, hp, hpf⟩ := exists_bestUniformApproximant a b n f
  obtain ⟨q, hq, hqg⟩ := exists_bestUniformApproximant a b n g
  have hpq : (p + q).toContinuousMapOn (Set.Icc a b) =
      p.toContinuousMapOn (Set.Icc a b) + q.toContinuousMapOn (Set.Icc a b) :=
    (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).map_add p q
  calc bestUniformError a b n (f + g)
      ≤ ‖(f + g) - (p + q).toContinuousMapOn (Set.Icc a b)‖ :=
        bestUniformError_le_of_mem_degreeLE (f + g) (add_mem hp hq)
    _ = ‖(f - p.toContinuousMapOn (Set.Icc a b)) + (g - q.toContinuousMapOn (Set.Icc a b))‖ := by
        rw [hpq, add_sub_add_comm]
    _ ≤ ‖f - p.toContinuousMapOn (Set.Icc a b)‖ + ‖g - q.toContinuousMapOn (Set.Icc a b)‖ :=
        norm_add_le _ _
    _ = bestUniformError a b n f + bestUniformError a b n g := by rw [hpf, hqg]

/-- Increasing the polynomial degree bound `m ≤ n` does not increase the best uniform error. -/
theorem bestUniformError_anti (a b : ℝ) {m n : ℕ} (hmn : m ≤ n) (f : C(Set.Icc a b, ℝ)) :
    bestUniformError a b n f ≤ bestUniformError a b m f := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  exact bestUniformError_le_of_mem_degreeLE f
    (Polynomial.degreeLE_mono (Nat.cast_le.mpr hmn) p.property)

/-- The degree-`n` best uniform error of `f` vanishes if and only if `f` agrees on `Set.Icc a b`
with a polynomial of degree at most `n`. -/
theorem bestUniformError_eq_zero_iff {a b : ℝ} {n : ℕ} {f : C(Set.Icc a b, ℝ)} :
    bestUniformError a b n f = 0 ↔
      ∃ p ∈ Polynomial.degreeLE ℝ n, p.toContinuousMapOn (Set.Icc a b) = f := by
  constructor
  · intro h
    obtain ⟨p, hp, hp_err⟩ := exists_bestUniformApproximant a b n f
    exact ⟨p, hp, (sub_eq_zero.mp (norm_eq_zero.mp (hp_err.trans h))).symm⟩
  · rintro ⟨p, hp, hpf⟩
    refine le_antisymm ?_ (bestUniformError_nonneg a b n f)
    simpa [hpf] using bestUniformError_le_of_mem_degreeLE f hp

/-- Non-degenerate positive witness for `Polynomial.bestUniformError`: on `Set.Icc (-1 : ℝ) 1`,
the degree-`0` best uniform approximation error of `x ↦ x` equals `1`. -/
theorem bestUniformError_Icc_X_zero :
    bestUniformError (-1) 1 0 (Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = 1 := by
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) := Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
  refine le_antisymm ?_ ?_
  · refine (bestUniformError_le_norm (-1) 1 0 f).trans ?_
    refine (ContinuousMap.norm_le f zero_le_one).mpr fun t ↦ ?_
    have hft : f t = t.val := by simp [f]
    rw [hft, Real.norm_eq_abs]
    exact abs_le.mpr t.property
  · obtain ⟨p, hp, hp_err⟩ := exists_bestUniformApproximant (-1) 1 0 f
    let c : ℝ := p.coeff 0
    have hp_eq : p = Polynomial.C c :=
      Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hp)
    have h1 : |1 - c| ≤ bestUniformError (-1) 1 0 f := by
      rw [← hp_err, hp_eq]
      have hle := ContinuousMap.norm_coe_le_norm
        (f - (Polynomial.C c).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨1, by norm_num⟩
      simpa [f, Real.norm_eq_abs] using hle
    have hm1 : |-1 - c| ≤ bestUniformError (-1) 1 0 f := by
      rw [← hp_err, hp_eq]
      have hle := ContinuousMap.norm_coe_le_norm
        (f - (Polynomial.C c).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨-1, by norm_num⟩
      simpa [f, Real.norm_eq_abs] using hle
    have h2 : (2 : ℝ) ≤ |1 - c| + |-1 - c| := by
      calc (2 : ℝ) = |(1 - c) - (-1 - c)| := by norm_num
        _ ≤ |1 - c| + |-1 - c| := abs_sub _ _
    linarith

end Polynomial

namespace Lagrange

/-- The nodal Lagrange interpolation operator `C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ)`
associated with nodes `x : Fin (n + 1) → ℝ` in `Set.Icc a b`, sending `f` to the restriction of
`Lagrange.interpolate Finset.univ x (fun j ↦ f ⟨x j, hx j⟩)` to `Set.Icc a b`. -/
noncomputable def nodalProjector (a b : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc a b) : C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ) where
  toFun f :=
    (Lagrange.interpolate Finset.univ x (fun j ↦ f ⟨x j, hx j⟩)).toContinuousMapOn (Set.Icc a b)
  map_add' f g := by
    ext t
    simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    ext t
    simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, mul_assoc, Finset.mul_sum]
  cont := by
    have h : (fun f : C(Set.Icc a b, ℝ) ↦
        (Lagrange.interpolate Finset.univ x (fun j ↦ f ⟨x j, hx j⟩)).toContinuousMapOn
          (Set.Icc a b)) =
      ⇑(∑ j : Fin (n + 1),
        (ContinuousMap.evalCLM ℝ ⟨x j, hx j⟩).smulRight
          ((Lagrange.basis Finset.univ x j).toContinuousMapOn (Set.Icc a b))) := by
      ext f t
      simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    rw [h]
    exact ContinuousLinearMap.continuous _

/-- Definitional action of `Lagrange.nodalProjector` on `f : C(Set.Icc a b, ℝ)` as the continuous
restriction of `Lagrange.interpolate`. -/
theorem nodalProjector_def (a b : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc a b) (f : C(Set.Icc a b, ℝ)) :
    nodalProjector a b x hx f =
      (Lagrange.interpolate Finset.univ x (fun j ↦ f ⟨x j, hx j⟩)).toContinuousMapOn
        (Set.Icc a b) := by
  rfl

/-- Pointwise evaluation of `Lagrange.nodalProjector` as a linear combination of Lagrange basis
polynomials. -/
@[simp, grind =]
theorem nodalProjector_apply (a b : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc a b) (f : C(Set.Icc a b, ℝ)) (t : Set.Icc a b) :
    nodalProjector a b x hx f t =
      ∑ j : Fin (n + 1), f ⟨x j, hx j⟩ * (Lagrange.basis Finset.univ x j).eval t.val := by
  simp [nodalProjector_def, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]

/-- For pairwise distinct nodes `x`, `Lagrange.nodalProjector` interpolates `f` at every node
`⟨x j, hx j⟩`. -/
@[simp high]
theorem nodalProjector_apply_node {a b : ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc a b) (hinj : Function.Injective x) (f : C(Set.Icc a b, ℝ))
    (j : Fin (n + 1)) :
    nodalProjector a b x hx f ⟨x j, hx j⟩ = f ⟨x j, hx j⟩ := by
  rw [nodalProjector_def]
  simpa using
    Lagrange.eval_interpolate_at_node (fun i ↦ f ⟨x i, hx i⟩) hinj.injOn (Finset.mem_univ j)

/-- Polynomial reproduction: for pairwise distinct nodes `x` in `Set.Icc a b`,
`Lagrange.nodalProjector` fixes the restriction of every polynomial of degree at most `n`. -/
theorem nodalProjector_toContinuousMapOn {a b : ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc a b) (hinj : Function.Injective x) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) :
    nodalProjector a b x hx (p.toContinuousMapOn (Set.Icc a b)) =
      p.toContinuousMapOn (Set.Icc a b) := by
  rw [nodalProjector_def]
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.mem_degreeLT.mp ((Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ)).symm ▸ hp)
  have hinterp :
      Lagrange.interpolate Finset.univ x
          (fun j ↦ (p.toContinuousMapOn (Set.Icc a b)) ⟨x j, hx j⟩) = p :=
    (Lagrange.eq_interpolate hinj.injOn hdeg).symm
  rw [hinterp]

/-- Idempotence of `Lagrange.nodalProjector` for pairwise distinct nodes in `Set.Icc a b`. -/
@[simp]
theorem nodalProjector_comp_self {a b : ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc a b) (hinj : Function.Injective x) :
    (nodalProjector a b x hx).comp (nodalProjector a b x hx) = nodalProjector a b x hx := by
  ext f t
  simp [hinj]

/-- The Lebesgue function `t ↦ ∑ j, |ℓ_j(t)|` in `C(Set.Icc a b, ℝ)` associated with nodes
`x : Fin (n + 1) → ℝ`. -/
noncomputable def lebesgueFunction (a b : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    C(Set.Icc a b, ℝ) :=
  ⟨fun t ↦ ∑ j : Fin (n + 1), |(Lagrange.basis Finset.univ x j).eval t.val|, by fun_prop⟩

/-- Definitional unfolding of `Lagrange.lebesgueFunction`. -/
theorem lebesgueFunction_def (a b : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    lebesgueFunction a b x =
      ⟨fun t ↦ ∑ j : Fin (n + 1), |(Lagrange.basis Finset.univ x j).eval t.val|, by fun_prop⟩ := by
  rfl

/-- Pointwise evaluation of `Lagrange.lebesgueFunction`. -/
@[simp, grind =]
theorem lebesgueFunction_apply (a b : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : Set.Icc a b) :
    lebesgueFunction a b x t =
      ∑ j : Fin (n + 1), |(Lagrange.basis Finset.univ x j).eval t.val| := by
  rfl

/-- The Lebesgue constant `Λ_n = ‖Lagrange.lebesgueFunction a b x‖` of nodes `x` on
`Set.Icc a b`. -/
noncomputable def lebesgueConstant (a b : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  ‖lebesgueFunction a b x‖

/-- Definitional unfolding of `Lagrange.lebesgueConstant` as the uniform norm of
`Lagrange.lebesgueFunction`. -/
theorem lebesgueConstant_def (a b : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    lebesgueConstant a b x = ‖lebesgueFunction a b x‖ := by
  rfl

/-- The Lebesgue constant is nonnegative. -/
theorem lebesgueConstant_nonneg (a b : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    0 ≤ lebesgueConstant a b x :=
  norm_nonneg _

/-- For pairwise distinct nodes `x` in `Set.Icc a b`, the Lebesgue constant is at least `1`. -/
theorem one_le_lebesgueConstant {a b : ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc a b) (hinj : Function.Injective x) :
    1 ≤ lebesgueConstant a b x := by
  let t₀ : Set.Icc a b := ⟨x 0, hx 0⟩
  have hsum : ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ x j).eval t₀.val = 1 := by
    rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hinj.injOn Finset.univ_nonempty,
      Polynomial.eval_one]
  calc (1 : ℝ)
      = |∑ j : Fin (n + 1), (Lagrange.basis Finset.univ x j).eval t₀.val| := by simp [hsum]
    _ ≤ ∑ j : Fin (n + 1), |(Lagrange.basis Finset.univ x j).eval t₀.val| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = lebesgueFunction a b x t₀ := (lebesgueFunction_apply a b x t₀).symm
    _ ≤ |lebesgueFunction a b x t₀| := le_abs_self _
    _ ≤ lebesgueConstant a b x := by
        simpa [Real.norm_eq_abs, lebesgueConstant_def] using
          ContinuousMap.norm_coe_le_norm (lebesgueFunction a b x) t₀

/-- **Operator norm identity for Lagrange interpolation**: for pairwise distinct nodes `x` in
`Set.Icc a b`, the operator norm of `Lagrange.nodalProjector a b x hx` equals
`Lagrange.lebesgueConstant a b x`. -/
theorem norm_nodalProjector_eq_lebesgueConstant {a b : ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc a b) (hinj : Function.Injective x) :
    ‖nodalProjector a b x hx‖ = lebesgueConstant a b x := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (lebesgueConstant_nonneg a b x) fun f ↦ ?_
    refine (ContinuousMap.norm_le _
      (mul_nonneg (lebesgueConstant_nonneg a b x) (norm_nonneg f))).mpr fun t ↦ ?_
    calc ‖nodalProjector a b x hx f t‖
        = |∑ j : Fin (n + 1), f ⟨x j, hx j⟩ * (Lagrange.basis Finset.univ x j).eval t.val| := by
            rw [nodalProjector_apply, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin (n + 1), |f ⟨x j, hx j⟩ * (Lagrange.basis Finset.univ x j).eval t.val| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (n + 1), |f ⟨x j, hx j⟩| * |(Lagrange.basis Finset.univ x j).eval t.val| := by
          simp_rw [abs_mul]
      _ ≤ ∑ j : Fin (n + 1), ‖f‖ * |(Lagrange.basis Finset.univ x j).eval t.val| := by
          gcongr with j
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨x j, hx j⟩
      _ = ‖f‖ * lebesgueFunction a b x t := by
          rw [← Finset.mul_sum, lebesgueFunction_apply]
      _ ≤ ‖f‖ * lebesgueConstant a b x := by
          gcongr
          exact (le_abs_self _).trans (by
            simpa [Real.norm_eq_abs, lebesgueConstant_def] using
              ContinuousMap.norm_coe_le_norm (lebesgueFunction a b x) t)
      _ = lebesgueConstant a b x * ‖f‖ := mul_comm _ _
  · have hnonneg : ∀ t : Set.Icc a b, 0 ≤ lebesgueFunction a b x t := fun t ↦ by
      rw [lebesgueFunction_apply]
      exact Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hne : (Set.univ : Set (Set.Icc a b)).Nonempty := ⟨⟨x 0, hx 0⟩, trivial⟩
    obtain ⟨tStar, -, htStar_max⟩ :=
      isCompact_univ.exists_isMaxOn hne (lebesgueFunction a b x).continuous.continuousOn
    have htStar : lebesgueConstant a b x = lebesgueFunction a b x tStar := by
      refine le_antisymm ?_ ((le_abs_self _).trans ?_)
      · rw [lebesgueConstant_def]
        refine (ContinuousMap.norm_le _ (hnonneg tStar)).mpr fun t ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg t)]
        exact htStar_max trivial
      · simpa [Real.norm_eq_abs, lebesgueConstant_def] using
          ContinuousMap.norm_coe_le_norm (lebesgueFunction a b x) tStar
    let e : Fin (n + 1) → Set.Icc a b := fun j ↦ ⟨x j, hx j⟩
    have he_inj : Function.Injective e := fun i j hij ↦ hinj (congrArg Subtype.val hij)
    have he : Topology.IsClosedEmbedding e :=
      continuous_of_discreteTopology.isClosedEmbedding he_inj
    let f₀ : C(Fin (n + 1), ℝ) :=
      ⟨fun j ↦ if 0 ≤ (Lagrange.basis Finset.univ x j).eval tStar.val then 1 else -1,
        continuous_of_discreteTopology⟩
    have hf₀ : ∀ j, f₀ j ∈ Set.Icc (-1 : ℝ) 1 := by
      intro j
      change (if 0 ≤ _ then (1 : ℝ) else -1) ∈ Set.Icc (-1 : ℝ) 1
      split_ifs <;> constructor <;> norm_num
    obtain ⟨g, hg_mem, hg_ext⟩ :=
      f₀.exists_extension_forall_mem_of_isClosedEmbedding hf₀ ⟨0, by norm_num⟩ he
    have hg_norm : ‖g‖ ≤ 1 := by
      refine (ContinuousMap.norm_le g zero_le_one).mpr fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_le]
      exact hg_mem y
    calc lebesgueConstant a b x
        = lebesgueFunction a b x tStar := htStar
      _ = ∑ j : Fin (n + 1), |(Lagrange.basis Finset.univ x j).eval tStar.val| :=
          lebesgueFunction_apply a b x tStar
      _ = ∑ j : Fin (n + 1), g ⟨x j, hx j⟩ * (Lagrange.basis Finset.univ x j).eval tStar.val := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hgj : g ⟨x j, hx j⟩ = f₀ j := congr_fun hg_ext j
          rw [hgj]
          change _ = (if 0 ≤ _ then (1 : ℝ) else -1) * _
          split_ifs with h
          · rw [one_mul, abs_of_nonneg h]
          · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      _ = nodalProjector a b x hx g tStar := (nodalProjector_apply a b x hx g tStar).symm
      _ ≤ |nodalProjector a b x hx g tStar| := le_abs_self _
      _ ≤ ‖nodalProjector a b x hx g‖ := by
          simpa [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm (nodalProjector a b x hx g) tStar
      _ ≤ ‖nodalProjector a b x hx‖ * ‖g‖ := (nodalProjector a b x hx).le_opNorm g
      _ ≤ ‖nodalProjector a b x hx‖ * 1 := by gcongr
      _ = ‖nodalProjector a b x hx‖ := mul_one _

/-- **Lebesgue quasi-optimality bound**: for pairwise distinct nodes `x` in `Set.Icc a b` and
every `f : C(Set.Icc a b, ℝ)`, the uniform interpolation error `‖f - L_n f‖` is bounded by
`(1 + Λ_n) * Polynomial.bestUniformError a b n f`. -/
theorem norm_sub_nodalProjector_le {a b : ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc a b) (hinj : Function.Injective x) (f : C(Set.Icc a b, ℝ)) :
    ‖f - nodalProjector a b x hx f‖ ≤
      (1 + lebesgueConstant a b x) * Polynomial.bestUniformError a b n f := by
  obtain ⟨p, hp, hp_err⟩ := Polynomial.exists_bestUniformApproximant a b n f
  set q : C(Set.Icc a b, ℝ) := p.toContinuousMapOn (Set.Icc a b)
  set L := nodalProjector a b x hx
  calc ‖f - L f‖
      = ‖(f - q) - L (f - q)‖ := by
          rw [map_sub, nodalProjector_toContinuousMapOn hx hinj hp, sub_sub_sub_cancel_right]
    _ ≤ ‖f - q‖ + ‖L (f - q)‖ := norm_sub_le _ _
    _ ≤ ‖f - q‖ + ‖L‖ * ‖f - q‖ := by
          gcongr
          exact L.le_opNorm (f - q)
    _ = (1 + ‖L‖) * ‖f - q‖ := by ring
    _ = (1 + lebesgueConstant a b x) * Polynomial.bestUniformError a b n f := by
          rw [norm_nodalProjector_eq_lebesgueConstant hx hinj, hp_err]

/-- Non-degenerate witness for `Lagrange.lebesgueConstant`: linear interpolation at the endpoints
`-1, 1` of `Set.Icc (-1 : ℝ) 1` has Lebesgue constant `1`. -/
theorem lebesgueConstant_Icc_endpoints :
    lebesgueConstant (-1) 1 ![(-1 : ℝ), 1] = 1 := by
  let x : Fin 2 → ℝ := ![(-1 : ℝ), 1]
  have hx : ∀ j : Fin 2, x j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> simp [x]
  have hinj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ <;> norm_num at hij
  refine le_antisymm ?_ (one_le_lebesgueConstant hx hinj)
  rw [lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hnonneg : ∀ j : Fin 2, 0 ≤ (Lagrange.basis Finset.univ x j).eval t.val := fun j ↦ by
    fin_cases j
    · change 0 ≤ (Lagrange.basis Finset.univ x 0).eval t.val
      rw [huniv, Lagrange.basis_pair_left (by decide : (0 : Fin 2) ≠ 1), Lagrange.basisDivisor]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      have ht2 : t.val ≤ 1 := t.property.2
      nlinarith
    · change 0 ≤ (Lagrange.basis Finset.univ x 1).eval t.val
      rw [huniv, Lagrange.basis_pair_right (by decide : (0 : Fin 2) ≠ 1), Lagrange.basisDivisor]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      have ht1 : -1 ≤ t.val := t.property.1
      nlinarith
  have hsum : ∑ j : Fin 2, (Lagrange.basis Finset.univ x j).eval t.val = 1 := by
    rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hinj.injOn Finset.univ_nonempty,
      Polynomial.eval_one]
  rw [lebesgueFunction_apply, Real.norm_eq_abs]
  have habs_eq : ∑ j : Fin 2, |(Lagrange.basis Finset.univ x j).eval t.val| = 1 := by
    calc ∑ j : Fin 2, |(Lagrange.basis Finset.univ x j).eval t.val|
        = ∑ j : Fin 2, (Lagrange.basis Finset.univ x j).eval t.val :=
            Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hnonneg j)
      _ = 1 := hsum
  rw [habs_eq, abs_one]

end Lagrange

end
