module

public import PaperLib.NumericalAnalysis.Approximation.UnitaryRational.Blaschke

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Compactness and Existence of Unitary Best Approximants

This module establishes frequency scaling, transcendence of `exp (i ω x)` over rational functions on
`[-1, 1]` for `ω ≠ 0`, sequential compactness in `RatFunc.unitaryRatSet n`, and existence and
positivity of the unitary best approximation error `RatFunc.unitaryBestError n ω`.

## Main declarations

* `RatFunc.scaleReal`: frequency rescaling `z ↦ r (c * z)` on `RatFunc ℂ`.
* `RatFunc.not_ratFunc_eval_imag_eq_exp`: no rational function equals `exp (i ω x)` on `[-1, 1]`
  when `ω ≠ 0`.
* `RatFunc.unitaryBestError`: infimum `sInf (imagUniformError ω '' unitaryRatSet n)`, together with
  bounds (`unitaryBestError_nonneg`, `unitaryBestError_lt_two`, `unitaryBestError_pos`) and
  monotonicity in `ω` (`unitaryBestError_mono`).
* `RatFunc.exists_subseq_tendsto_of_unitaryRatSet`: sequential compactness in `unitaryRatSet n`,
  giving convergence outside a finite set and uniform `imagUniformDist` convergence when the limit
  is non-degenerate.
* `RatFunc.exists_unitaryBestApproximant`: attainment of `unitaryBestError n ω` in
  `unitaryRatSet n`.
* `RatFunc.tendsto_imagUniformDist_of_unique_nondeg_minimizer`: convergence of minimizing
  sequences under uniqueness and non-degeneracy of the minimizer.

## References

* Tobias Jawecki, *Computing the unitary best approximant to the exponential function*,
  arXiv:2504.10062 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Real

namespace RatFunc

/-! ### Frequency Rescaling and Non-Rationality of `exp (i ω x)` -/

/-- Frequency rescaling `r(c * X)` of a rational function `r : RatFunc ℂ` by a real factor `c`. -/
noncomputable def scaleReal (c : ℝ) (r : RatFunc ℂ) : RatFunc ℂ :=
  algebraMap ℂ[X] ℂ⟮X⟯ (r.num.comp (Polynomial.C (c : ℂ) * Polynomial.X)) /
    algebraMap ℂ[X] ℂ⟮X⟯ (r.denom.comp (Polynomial.C (c : ℂ) * Polynomial.X))

/-- Definitional unfolding of `RatFunc.scaleReal`. -/
theorem scaleReal_def (c : ℝ) (r : RatFunc ℂ) :
    scaleReal c r =
      algebraMap ℂ[X] ℂ⟮X⟯ (r.num.comp (Polynomial.C (c : ℂ) * Polynomial.X)) /
        algebraMap ℂ[X] ℂ⟮X⟯ (r.denom.comp (Polynomial.C (c : ℂ) * Polynomial.X)) := by
  rfl

private lemma poly_comp_C_mul_X_eval_imag (p : ℂ[X]) (c x : ℝ) :
    (p.comp (Polynomial.C (c : ℂ) * Polynomial.X)).eval (Complex.I * x) =
      p.eval (Complex.I * ((c * x : ℝ) : ℂ)) := by
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  congr 1
  push_cast
  ring

private lemma poly_comp_C_mul_X_natDegree_le (p : ℂ[X]) (c : ℂ) :
    (p.comp (Polynomial.C c * Polynomial.X)).natDegree ≤ p.natDegree := by
  by_cases hc : c = 0
  · simp [hc]
  · refine Polynomial.natDegree_comp_le.trans ?_
    rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X, mul_one]

/-- Imaginary-axis evaluation of `RatFunc.scaleReal c r`. -/
theorem scaleReal_eval_imag {c : ℝ} {r : RatFunc ℂ} (hr : r.IsImagUnitary) (x : ℝ) :
    (scaleReal c r).eval (RingHom.id ℂ) (Complex.I * x) =
      r.eval (RingHom.id ℂ) (Complex.I * ((c * x : ℝ) : ℂ)) := by
  have hd_orig : r.denom.eval (Complex.I * ((c * x : ℝ) : ℂ)) ≠ 0 :=
    hr.denom_eval_imag_ne_zero (c * x)
  have hd_comp :
      (r.denom.comp (Polynomial.C (c : ℂ) * Polynomial.X)).eval (Complex.I * x) ≠ 0 := by
    rwa [poly_comp_C_mul_X_eval_imag]
  have hq0 : r.denom.comp (Polynomial.C (c : ℂ) * Polynomial.X) ≠ 0 := fun h0 ↦
    hd_comp (by rw [h0, Polynomial.eval_zero])
  set s := scaleReal c r
  have hmul : s.num * (r.denom.comp (Polynomial.C (c : ℂ) * Polynomial.X)) =
      (r.num.comp (Polynomial.C (c : ℂ) * Polynomial.X)) * s.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr (scaleReal_def c r)
  have hsd0 : s.denom.eval (Complex.I * x) ≠ 0 := fun h0 ↦
    hd_comp (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      (RatFunc.denom_div_dvd _ _) h0)
  have hev := congrArg (fun f : ℂ[X] ↦ f.eval (Complex.I * x)) hmul
  rw [Polynomial.eval_mul, Polynomial.eval_mul, poly_comp_C_mul_X_eval_imag,
    poly_comp_C_mul_X_eval_imag] at hev
  rw [RatFunc.eval, Polynomial.eval₂_eq_eval_map, Polynomial.map_id,
    Polynomial.eval₂_eq_eval_map, Polynomial.map_id,
    RatFunc.eval, Polynomial.eval₂_eq_eval_map, Polynomial.map_id,
    Polynomial.eval₂_eq_eval_map, Polynomial.map_id]
  exact (div_eq_div_iff hsd0 hd_orig).mpr hev

/-- Rescaling preserves unitarity along the imaginary axis. -/
theorem scaleReal_isImagUnitary (c : ℝ) {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    (scaleReal c r).IsImagUnitary := by
  rw [isImagUnitary_def]
  intro x
  rw [scaleReal_eval_imag hr x]
  exact hr.norm_eval_imag (c * x)

/-- Rescaling preserves membership in `RatFunc.unitaryRatSet n`. -/
theorem scaleReal_mem_unitaryRatSet (c : ℝ) {n : ℕ} {r : RatFunc ℂ} (hr : r ∈ unitaryRatSet n) :
    scaleReal c r ∈ unitaryRatSet n := by
  rcases mem_unitaryRatSet_iff.mp hr with ⟨hn, hd, hu⟩
  rw [scaleReal_def]
  have hd_ne : r.denom.comp (Polynomial.C (c : ℂ) * Polynomial.X) ≠ 0 := fun h0 ↦
    hu.denom_eval_imag_ne_zero (c * 0) (by
      have := congrArg (fun p : ℂ[X] ↦ p.eval (Complex.I * (0 : ℝ))) h0
      rw [poly_comp_C_mul_X_eval_imag, mul_zero, Polynomial.eval_zero] at this
      simpa using this)
  exact mem_unitaryRatSet_of_poly_div
    ((poly_comp_C_mul_X_natDegree_le r.num c).trans hn)
    ((poly_comp_C_mul_X_natDegree_le r.denom c).trans hd)
    hd_ne
    (scaleReal_isImagUnitary c hu)

/-- For `0 ≤ c ≤ 1`, rescaling decreases the approximation error at frequency `c * ω`. -/
theorem imagUniformError_scaleReal_le {c ω : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {r : RatFunc ℂ}
    (hr : r.IsImagUnitary) :
    imagUniformError (c * ω) (scaleReal c r) ≤ imagUniformError ω r := by
  rw [(scaleReal_isImagUnitary c hr).imagUniformError_le_iff]
  intro x hx
  have hcx : c * x ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [hx.1, hx.2]
  rw [scaleReal_eval_imag hr x,
    show Complex.I * ((c * ω : ℝ) : ℂ) * (x : ℂ) =
      Complex.I * (ω : ℂ) * ((c * x : ℝ) : ℂ) by push_cast; ring]
  exact hr.norm_sub_exp_le_imagUniformError hcx

private lemma natDegree_derivative_add_C_mul {ω : ℝ} (hω : ω ≠ 0) {q : ℂ[X]} :
    (q.derivative + Polynomial.C (ω : ℂ) * q).natDegree = q.natDegree := by
  have hcm : (Polynomial.C (ω : ℂ) * q).natDegree = q.natDegree := by
    rw [Polynomial.natDegree_C_mul (Complex.ofReal_ne_zero.mpr hω)]
  by_cases hq0 : q.natDegree = 0
  · rw [Polynomial.derivative_of_natDegree_zero hq0, zero_add, hcm]
  · have hlt : q.derivative.natDegree < (Polynomial.C (ω : ℂ) * q).natDegree := by
      rw [hcm]
      exact Polynomial.natDegree_derivative_lt hq0
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hcm]

private lemma deriv_add_C_mul_ne_zero {ω : ℝ} (hω : ω ≠ 0) {q : ℂ[X]} (hq : q ≠ 0) :
    q.derivative + Polynomial.C (ω : ℂ) * q ≠ 0 := by
  by_cases hq0 : q.natDegree = 0
  · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hq0
    have hc0 : c ≠ 0 := fun h0 ↦ hq (by rw [← hc, h0, map_zero])
    rw [← hc, Polynomial.derivative_C, zero_add, ← map_mul]
    exact Polynomial.C_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) hc0)
  · intro h0
    have hdeg := natDegree_derivative_add_C_mul hω (q := q)
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact hq0 hdeg.symm

/-- No rational function agrees with `x ↦ exp (I * ω * x)` on `[-1, 1]` when `ω ≠ 0`. -/
theorem not_ratFunc_eval_imag_eq_exp {ω : ℝ} (hω : ω ≠ 0) (r : RatFunc ℂ) :
    ¬ ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      r.eval (RingHom.id ℂ) (Complex.I * x) = Complex.exp (Complex.I * ω * x) := by
  intro heq
  have hd_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, r.denom.eval (Complex.I * x) ≠ 0 := fun x hx h0 ↦ by
    have h := heq x hx
    rw [RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero (by simpa using h0)] at h
    exact (Complex.exp_ne_zero _).symm h
  have hpoly : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      r.denom.eval (Complex.I * x) * Complex.exp (Complex.I * ω * x) =
        r.num.eval (Complex.I * x) := fun x hx ↦ by
    have h := heq x hx
    simp only [RatFunc.eval, Polynomial.eval₂_eq_eval_map, Polynomial.map_id] at h
    rw [(div_eq_iff (hd_ne x hx)).mp h, mul_comm]
  let Dω : ℂ[X] → ℂ[X] := fun f ↦ f.derivative + Polynomial.C (ω : ℂ) * f
  have hstep : ∀ (p q : ℂ[X]),
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, q.eval (Complex.I * x) * Complex.exp (Complex.I * ω * x) =
        p.eval (Complex.I * x)) →
      ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        (Dω q).eval (Complex.I * x) * Complex.exp (Complex.I * ω * x) =
          p.derivative.eval (Complex.I * x) := by
    intro p q hpq x hx
    have h1 : HasDerivAt
        (fun t : ℝ ↦ q.eval (Complex.I * t) * Complex.exp (Complex.I * ω * t))
        ((q.derivative.eval (Complex.I * x) * Complex.I) * Complex.exp (Complex.I * ω * x) +
          q.eval (Complex.I * x) *
            (Complex.exp (Complex.I * ω * x) * (Complex.I * (ω : ℂ)))) x := by
      have hq_d : HasDerivAt (fun t : ℝ ↦ q.eval (Complex.I * t))
          (q.derivative.eval (Complex.I * x) * Complex.I) x := by
        have h1 : HasDerivAt (fun z : ℂ ↦ q.eval z) (q.derivative.eval (Complex.I * x))
            (Complex.I * x) := q.hasDerivAt (Complex.I * x)
        have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I x := by
          simpa using ((hasDerivAt_id x).ofReal_comp).const_mul Complex.I
        have h12 := h1.scomp x hlin
        rw [smul_eq_mul, mul_comm] at h12
        exact h12
      have he_d : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ω * t))
          (Complex.exp (Complex.I * ω * x) * (Complex.I * (ω : ℂ))) x := by
        have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (ω : ℂ) * (t : ℂ))
            (Complex.I * (ω : ℂ)) x := by
          simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (ω : ℂ))
        exact hlin.cexp
      exact hq_d.mul he_d
    have h2 : HasDerivAt (fun t : ℝ ↦ p.eval (Complex.I * t))
        (p.derivative.eval (Complex.I * x) * Complex.I) x := by
      have h1 : HasDerivAt (fun z : ℂ ↦ p.eval z) (p.derivative.eval (Complex.I * x))
          (Complex.I * x) := p.hasDerivAt (Complex.I * x)
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I x := by
        simpa using ((hasDerivAt_id x).ofReal_comp).const_mul Complex.I
      have h12 := h1.scomp x hlin
      rw [smul_eq_mul, mul_comm] at h12
      exact h12
    have hcon : (fun t : ℝ ↦ q.eval (Complex.I * t) * Complex.exp (Complex.I * ω * t)) =ᶠ[nhds x]
        (fun t : ℝ ↦ p.eval (Complex.I * t)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hpq
    have h2' := h2.congr_of_eventuallyEq hcon
    have hderiv_eq := h1.unique h2'
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc Complex.I * ((Dω q).eval (Complex.I * x) * Complex.exp (Complex.I * ω * x))
        = (q.derivative.eval (Complex.I * x) * Complex.I) * Complex.exp (Complex.I * ω * x) +
            q.eval (Complex.I * x) *
              (Complex.exp (Complex.I * ω * x) * (Complex.I * (ω : ℂ))) := by
            dsimp [Dω]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
            ring
      _ = p.derivative.eval (Complex.I * x) * Complex.I := hderiv_eq
      _ = Complex.I * p.derivative.eval (Complex.I * x) := mul_comm _ _
  have hiter : ∀ k : ℕ, ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      (Dω^[k] r.denom).eval (Complex.I * x) * Complex.exp (Complex.I * ω * x) =
        (Polynomial.derivative^[k] r.num).eval (Complex.I * x) := by
    intro k
    induction k with
    | zero => exact fun x hx ↦ hpoly x ⟨hx.1.le, hx.2.le⟩
    | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hstep _ _ ih x hx
  set k : ℕ := r.num.natDegree + 1
  have hk_zero : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (Dω^[k] r.denom).eval (Complex.I * x) = 0 := by
    intro x hx
    have h1 := hiter k x hx
    rw [Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _), Polynomial.eval_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Complex.exp_ne_zero _)
  have hD_zero : Dω^[k] r.denom = 0 := by
    by_contra hnz
    have hinf : (Set.image (fun x : ℝ ↦ Complex.I * (x : ℂ)) (Set.Ioo (-1 : ℝ) 1)).Infinite := by
      refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).image ?_
      intro x _ y _ hxy
      exact Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hxy)
    have hsub : (fun x : ℝ ↦ Complex.I * (x : ℂ)) '' Set.Ioo (-1 : ℝ) 1 ⊆
        ((Dω^[k] r.denom).roots.toFinset : Set ℂ) := by
      rintro z ⟨x, hx, rfl⟩
      simp [hnz, hk_zero x hx]
    exact hinf ((Dω^[k] r.denom).roots.toFinset.finite_toSet.subset hsub)
  have hD_ne : ∀ m : ℕ, Dω^[m] r.denom ≠ 0 := fun m ↦ by
    induction m with
    | zero => exact r.denom_ne_zero
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact deriv_add_C_mul_ne_zero hω ih
  exact hD_ne k hD_zero

/-! ### Unitary Best Approximation Error -/

/-- Infimal uniform error `inf_{r ∈ unitaryRatSet n} imagUniformError ω r` over unitary
`(n, n)`-rational functions. -/
noncomputable def unitaryBestError (n : ℕ) (ω : ℝ) : ℝ :=
  sInf (imagUniformError ω '' unitaryRatSet n)

/-- Definitional unfolding of `RatFunc.unitaryBestError`. -/
theorem unitaryBestError_def (n : ℕ) (ω : ℝ) :
    unitaryBestError n ω = sInf (imagUniformError ω '' unitaryRatSet n) := by rfl

private lemma imagUniformError_image_nonempty (n : ℕ) (ω : ℝ) :
    (imagUniformError ω '' unitaryRatSet n).Nonempty :=
  ⟨imagUniformError ω 1, 1, one_mem_unitaryRatSet n, rfl⟩

private lemma imagUniformError_image_bddBelow (n : ℕ) (ω : ℝ) :
    BddBelow (imagUniformError ω '' unitaryRatSet n) :=
  ⟨0, by rintro _ ⟨r, _, rfl⟩; exact imagUniformError_nonneg ω r⟩

/-- `RatFunc.unitaryBestError` is always nonnegative. -/
theorem unitaryBestError_nonneg (n : ℕ) (ω : ℝ) : 0 ≤ unitaryBestError n ω :=
  le_csInf (imagUniformError_image_nonempty n ω) (fun _ ⟨_, _, h⟩ ↦
    h ▸ imagUniformError_nonneg ω _)

/-- Every `r ∈ RatFunc.unitaryRatSet n` bounds `RatFunc.unitaryBestError n ω` from above. -/
theorem unitaryBestError_le_imagUniformError {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    (hr : r ∈ unitaryRatSet n) : unitaryBestError n ω ≤ imagUniformError ω r :=
  csInf_le (imagUniformError_image_bddBelow n ω) ⟨r, hr, rfl⟩

/-- At `ω = 0`, `RatFunc.unitaryBestError n 0 = 0`. -/
@[simp]
theorem unitaryBestError_zero (n : ℕ) : unitaryBestError n 0 = 0 := by
  refine le_antisymm ?_ (unitaryBestError_nonneg n 0)
  have h0 : imagUniformError 0 (1 : RatFunc ℂ) = 0 := by
    refine le_antisymm ?_ (imagUniformError_nonneg 0 1)
    rw [isImagUnitary_one.imagUniformError_le_iff]
    intro x _
    simp
  calc unitaryBestError n 0 ≤ imagUniformError 0 (1 : RatFunc ℂ) :=
        unitaryBestError_le_imagUniformError (one_mem_unitaryRatSet n)
    _ = 0 := h0

/-- For `ω ∈ [0, (n + 1) * π)`, `RatFunc.unitaryBestError n ω < 2`. -/
theorem unitaryBestError_lt_two {n : ℕ} {ω : ℝ} (hω0 : 0 ≤ ω) (hω_lt : ω < (n + 1 : ℝ) * Real.pi) :
    unitaryBestError n ω < 2 := by
  obtain ⟨r, hr, hlt⟩ := exists_unitaryRatSet_imagUniformError_lt_two hω0 hω_lt
  exact (unitaryBestError_le_imagUniformError hr).trans_lt hlt

/-- `RatFunc.unitaryBestError n ω` is monotonically nondecreasing in `ω ≥ 0`. -/
theorem unitaryBestError_mono {n : ℕ} {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (h12 : ω₁ ≤ ω₂) :
    unitaryBestError n ω₁ ≤ unitaryBestError n ω₂ := by
  rcases eq_or_lt_of_le hω₁ with rfl | hω₁_pos
  · rw [unitaryBestError_zero]; exact unitaryBestError_nonneg n ω₂
  · have hω₂_pos : 0 < ω₂ := hω₁_pos.trans_le h12
    set c : ℝ := ω₁ / ω₂
    have hc0 : 0 ≤ c := div_nonneg hω₁ hω₂_pos.le
    have hc1 : c ≤ 1 := (div_le_one hω₂_pos).mpr h12
    have hcw : c * ω₂ = ω₁ := div_mul_cancel₀ ω₁ hω₂_pos.ne'
    refine le_csInf (imagUniformError_image_nonempty n ω₂) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hscale := imagUniformError_scaleReal_le (ω := ω₂) hc0 hc1
      (mem_unitaryRatSet_iff.mp hr).2.2
    rw [hcw] at hscale
    exact (unitaryBestError_le_imagUniformError (scaleReal_mem_unitaryRatSet c hr)).trans hscale

/-! ### Sequential Compactness in `unitaryRatSet n` and Existence of Minimizers -/

private lemma exists_poly_eval_imag_bound_on_Icc (p : ℂ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (Complex.I * x)‖ ≤ C := by
  have hcont : Continuous (fun x : ℝ ↦ ‖p.eval (Complex.I * x)‖) :=
    (p.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).norm
  obtain ⟨x, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty) hcont.continuousOn
  exact ⟨‖p.eval (Complex.I * x)‖, norm_nonneg _, fun y hy ↦ hmax hy⟩

/-- Sequential compactness in `unitaryRatSet n`: every sequence `r : ℕ → RatFunc ℂ` in
`unitaryRatSet n` admits a subsequence converging to some `rHat ∈ unitaryRatSet n` away from a
finite set on `ℝ`, and uniformly in `imagUniformDist` on `[-1, 1]` whenever `rHat` is
non-degenerate in degree `n`. -/
theorem exists_subseq_tendsto_of_unitaryRatSet {n : ℕ} {r : ℕ → RatFunc ℂ}
    (hr : ∀ j, r j ∈ unitaryRatSet n) :
    ∃ (φ : ℕ → ℕ) (rHat : RatFunc ℂ) (S : Set ℝ),
      StrictMono φ ∧
      rHat ∈ unitaryRatSet n ∧
      S.Finite ∧
      (∀ x : ℝ, x ∉ S →
        Filter.Tendsto (fun k ↦ (r (φ k)).eval (RingHom.id ℂ) (Complex.I * x))
          Filter.atTop (nhds (rHat.eval (RingHom.id ℂ) (Complex.I * x)))) ∧
      (¬ IsDegenerateOfDeg n rHat →
        Filter.Tendsto (fun k ↦ imagUniformDist (r (φ k)) rHat) Filter.atTop (nhds 0)) := by
  classical
  have hu : ∀ j : ℕ, (r j).IsImagUnitary := fun j ↦ (mem_unitaryRatSet_iff.mp (hr j)).2.2
  have hq_cont : ∀ j : ℕ, Continuous (fun x : ℝ ↦ ‖(r j).denom.eval (Complex.I * x)‖) := fun j ↦
    ((r j).denom.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).norm
  have hIcc_ne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  let xMax : ℕ → ℝ := fun j ↦
    (isCompact_Icc.exists_isMaxOn hIcc_ne (hq_cont j).continuousOn).choose
  have hxMax_mem : ∀ j, xMax j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦
    (isCompact_Icc.exists_isMaxOn hIcc_ne (hq_cont j).continuousOn).choose_spec.1
  have hxMax_max : ∀ j, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖(r j).denom.eval (Complex.I * x)‖ ≤ ‖(r j).denom.eval (Complex.I * xMax j)‖ := fun j ↦
    (isCompact_Icc.exists_isMaxOn hIcc_ne (hq_cont j).continuousOn).choose_spec.2
  let M : ℕ → ℝ := fun j ↦ ‖(r j).denom.eval (Complex.I * xMax j)‖
  have hM_pos : ∀ j, 0 < M j := fun j ↦
    norm_pos_iff.mpr ((hu j).denom_eval_imag_ne_zero (xMax j))
  let pN : ℕ → ℂ[X] := fun j ↦ Polynomial.C ((M j)⁻¹ : ℂ) * (r j).num
  let qN : ℕ → ℂ[X] := fun j ↦ Polynomial.C ((M j)⁻¹ : ℂ) * (r j).denom
  have hpN_deg : ∀ j, (pN j).natDegree ≤ n := fun j ↦
    (Polynomial.natDegree_C_mul_le _ _).trans (mem_unitaryRatSet_iff.mp (hr j)).1
  have hqN_deg : ∀ j, (qN j).natDegree ≤ n := fun j ↦
    (Polynomial.natDegree_C_mul_le _ _).trans (mem_unitaryRatSet_iff.mp (hr j)).2.1
  have hqN_norm_eq : ∀ j (x : ℝ),
      ‖(qN j).eval (Complex.I * x)‖ = (M j)⁻¹ * ‖(r j).denom.eval (Complex.I * x)‖ := fun j x ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hM_pos j))]
  have hpN_norm_eq : ∀ j (x : ℝ),
      ‖(pN j).eval (Complex.I * x)‖ = ‖(qN j).eval (Complex.I * x)‖ := fun j x ↦ by
    have h1 := (hu j).norm_eval_imag x
    rw [(r j).eval_imag_eq x, norm_div,
      div_eq_one_iff_eq (norm_ne_zero_iff.mpr ((hu j).denom_eval_imag_ne_zero x))] at h1
    simp only [pN, qN, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, h1]
  have hqN_le_one : ∀ j, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖(qN j).eval (Complex.I * x)‖ ≤ 1 := fun j x hx ↦ by
    rw [hqN_norm_eq j x]
    calc (M j)⁻¹ * ‖(r j).denom.eval (Complex.I * x)‖
        ≤ (M j)⁻¹ * M j := mul_le_mul_of_nonneg_left (hxMax_max j x hx)
          (inv_pos.mpr (hM_pos j)).le
      _ = 1 := inv_mul_cancel₀ (hM_pos j).ne'
  have hpN_le_one : ∀ j, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖(pN j).eval (Complex.I * x)‖ ≤ 1 := fun j x hx ↦ by
    rw [hpN_norm_eq j x]; exact hqN_le_one j x hx
  have hqN_one : ∀ j, ‖(qN j).eval (Complex.I * xMax j)‖ = 1 := fun j ↦ by
    rw [hqN_norm_eq j (xMax j)]; exact inv_mul_cancel₀ (hM_pos j).ne'
  let t : Fin (n + 1) → ℝ := fun k ↦ (k : ℝ) / (n + 1 : ℝ)
  have ht_Icc : ∀ k, t k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    constructor
    · exact le_trans (by norm_num) (div_nonneg (Nat.cast_nonneg k) hn1.le)
    · rw [div_le_one hn1]
      exact_mod_cast k.isLt.le
  have ht_inj : Function.Injective t := fun i j hij ↦ by
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    dsimp [t] at hij
    have : (i : ℝ) = (j : ℝ) := (div_left_inj₀ hn1.ne').mp hij
    exact Fin.ext (by exact_mod_cast this)
  let v : Fin (n + 1) → ℂ := fun k ↦ Complex.I * (t k : ℂ)
  have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin (n + 1))) := fun i _ j _ hij ↦
    ht_inj (Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hij))
  let seq : ℕ → (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) × ℝ := fun j ↦
    (fun k ↦ (pN j).eval (v k), fun k ↦ (qN j).eval (v k), xMax j)
  have hseq_ball : ∀ j, seq j ∈ Metric.closedBall
      (0 : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) × ℝ) 1 := fun j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine max_le ?_ (max_le ?_ ?_)
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun k ↦ hpN_le_one j (t k) (ht_Icc k)
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun k ↦ hqN_le_one j (t k) (ht_Icc k)
    · simpa [Real.norm_eq_abs] using abs_le.mpr (hxMax_mem j)
  obtain ⟨⟨uInf, wInf, xInf⟩, -, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) × ℝ) 1).tendsto_subseq
      hseq_ball
  have hu_tend : Filter.Tendsto (fun m k ↦ (pN (φ m)).eval (v k)) Filter.atTop (nhds uInf) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have hw_tend : Filter.Tendsto (fun m k ↦ (qN (φ m)).eval (v k)) Filter.atTop
      (nhds wInf) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_tend
  have hx_tend : Filter.Tendsto (fun m ↦ xMax (φ m)) Filter.atTop (nhds xInf) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hφ_tend
  have hxInf_mem : xInf ∈ Set.Icc (-1 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hx_tend (Filter.Eventually.of_forall fun m ↦ hxMax_mem (φ m))
  let pInf : ℂ[X] := Lagrange.interpolate Finset.univ v uInf
  let qInf : ℂ[X] := Lagrange.interpolate Finset.univ v wInf
  have hpInf_deg : pInf.natDegree ≤ n := by
    have hle : pInf.degree ≤ (((Finset.univ : Finset (Fin (n + 1))).card - 1 : ℕ) : WithBot ℕ) :=
      Lagrange.degree_interpolate_le _ hv_inj
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hle
    exact Polynomial.natDegree_le_iff_degree_le.mpr hle
  have hqInf_deg : qInf.natDegree ≤ n := by
    have hle : qInf.degree ≤ (((Finset.univ : Finset (Fin (n + 1))).card - 1 : ℕ) : WithBot ℕ) :=
      Lagrange.degree_interpolate_le _ hv_inj
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hle
    exact Polynomial.natDegree_le_iff_degree_le.mpr hle
  have hpN_interp : ∀ j, pN j = Lagrange.interpolate Finset.univ v (fun k ↦ (pN j).eval (v k)) :=
    fun j ↦ Lagrange.eq_interpolate hv_inj (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_le_natDegree).trans_lt
        (by norm_cast; exact Nat.lt_succ_of_le (hpN_deg j)))
  have hqN_interp : ∀ j, qN j = Lagrange.interpolate Finset.univ v (fun k ↦ (qN j).eval (v k)) :=
    fun j ↦ Lagrange.eq_interpolate hv_inj (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_le_natDegree).trans_lt
        (by norm_cast; exact Nat.lt_succ_of_le (hqN_deg j)))
  let b : Fin (n + 1) → ℂ[X] := fun i ↦
    Polynomial.C ((∏ j ∈ Finset.univ.erase i, (v i - v j))⁻¹) *
      (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (v j)))
  have hinterp_eval : ∀ (u : Fin (n + 1) → ℂ) (z : ℂ),
      (Lagrange.interpolate Finset.univ v u).eval z =
        ∑ i : Fin (n + 1), u i * (b i).eval z := fun u z ↦ by
    rw [Lagrange.interpolate_eq_sum]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv, mul_assoc]
  have hp_pt : ∀ z : ℂ,
      Filter.Tendsto (fun m ↦ (pN (φ m)).eval z) Filter.atTop (nhds (pInf.eval z)) := fun z ↦ by
    have hfun : (fun m ↦ (pN (φ m)).eval z) =
        fun m ↦ ∑ i : Fin (n + 1), (pN (φ m)).eval (v i) * (b i).eval z := funext fun m ↦ by
      conv_lhs => rw [hpN_interp (φ m)]
      exact hinterp_eval _ z
    rw [hfun, show pInf.eval z = ∑ i : Fin (n + 1), uInf i * (b i).eval z from hinterp_eval uInf z]
    have hcont :
        Continuous (fun u : Fin (n + 1) → ℂ ↦ ∑ i : Fin (n + 1), u i * (b i).eval z) := by
      fun_prop
    exact hcont.continuousAt.tendsto.comp hu_tend
  have hq_pt : ∀ z : ℂ,
      Filter.Tendsto (fun m ↦ (qN (φ m)).eval z) Filter.atTop (nhds (qInf.eval z)) := fun z ↦ by
    have hfun : (fun m ↦ (qN (φ m)).eval z) =
        fun m ↦ ∑ i : Fin (n + 1), (qN (φ m)).eval (v i) * (b i).eval z := funext fun m ↦ by
      conv_lhs => rw [hqN_interp (φ m)]
      exact hinterp_eval _ z
    rw [hfun, show qInf.eval z = ∑ i : Fin (n + 1), wInf i * (b i).eval z from hinterp_eval wInf z]
    have hcont :
        Continuous (fun u : Fin (n + 1) → ℂ ↦ ∑ i : Fin (n + 1), u i * (b i).eval z) := by
      fun_prop
    exact hcont.continuousAt.tendsto.comp hw_tend
  let C_b : Fin (n + 1) → ℝ := fun i ↦
    (exists_poly_eval_imag_bound_on_Icc (b i)).choose
  have hC_b_nonneg : ∀ i, 0 ≤ C_b i := fun i ↦
    (exists_poly_eval_imag_bound_on_Icc (b i)).choose_spec.1
  have hC_b_le : ∀ i, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖(b i).eval (Complex.I * x)‖ ≤ C_b i := fun i ↦
    (exists_poly_eval_imag_bound_on_Icc (b i)).choose_spec.2
  let K : ℝ := ∑ i : Fin (n + 1), C_b i
  have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ hC_b_nonneg i
  have hp_unif : ∀ m, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖(pN (φ m)).eval (Complex.I * x) - pInf.eval (Complex.I * x)‖ ≤
        K * ‖(fun k ↦ (pN (φ m)).eval (v k)) - uInf‖ := fun m x hx ↦ by
    calc ‖(pN (φ m)).eval (Complex.I * x) - pInf.eval (Complex.I * x)‖
        = ‖∑ i : Fin (n + 1), ((pN (φ m)).eval (v i) - uInf i) * (b i).eval (Complex.I * x)‖ := by
          conv_lhs => arg 1; arg 1; rw [hpN_interp (φ m)]
          rw [hinterp_eval _ (Complex.I * x), hinterp_eval uInf (Complex.I * x),
            ← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ (sub_mul _ _ _).symm
      _ ≤ ∑ i : Fin (n + 1),
            ‖((pN (φ m)).eval (v i) - uInf i) * (b i).eval (Complex.I * x)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin (n + 1), ‖(fun k ↦ (pN (φ m)).eval (v k)) - uInf‖ * C_b i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm ((fun k ↦ (pN (φ m)).eval (v k)) - uInf) i)
            (hC_b_le i x hx) (norm_nonneg _) (norm_nonneg _)
      _ = K * ‖(fun k ↦ (pN (φ m)).eval (v k)) - uInf‖ := by
          rw [← Finset.mul_sum, mul_comm]
  have hq_unif : ∀ m, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖(qN (φ m)).eval (Complex.I * x) - qInf.eval (Complex.I * x)‖ ≤
        K * ‖(fun k ↦ (qN (φ m)).eval (v k)) - wInf‖ := fun m x hx ↦ by
    calc ‖(qN (φ m)).eval (Complex.I * x) - qInf.eval (Complex.I * x)‖
        = ‖∑ i : Fin (n + 1), ((qN (φ m)).eval (v i) - wInf i) * (b i).eval (Complex.I * x)‖ := by
          conv_lhs => arg 1; arg 1; rw [hqN_interp (φ m)]
          rw [hinterp_eval _ (Complex.I * x), hinterp_eval wInf (Complex.I * x),
            ← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ (sub_mul _ _ _).symm
      _ ≤ ∑ i : Fin (n + 1),
            ‖((qN (φ m)).eval (v i) - wInf i) * (b i).eval (Complex.I * x)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin (n + 1), ‖(fun k ↦ (qN (φ m)).eval (v k)) - wInf‖ * C_b i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm ((fun k ↦ (qN (φ m)).eval (v k)) - wInf) i)
            (hC_b_le i x hx) (norm_nonneg _) (norm_nonneg _)
      _ = K * ‖(fun k ↦ (qN (φ m)).eval (v k)) - wInf‖ := by
          rw [← Finset.mul_sum, mul_comm]
  have hqInf_xInf : ‖qInf.eval (Complex.I * xInf)‖ = 1 := by
    have hq_at_max :
        Filter.Tendsto (fun m ↦ qInf.eval (Complex.I * xMax (φ m))) Filter.atTop
          (nhds (qInf.eval (Complex.I * xInf))) := by
      have hcont_qI : Continuous (fun x : ℝ ↦ qInf.eval (Complex.I * x)) :=
        qInf.continuous.comp (continuous_const.mul Complex.continuous_ofReal)
      exact hcont_qI.continuousAt.tendsto.comp hx_tend
    have hdiff_tend :
        Filter.Tendsto (fun m ↦ ‖(qN (φ m)).eval (Complex.I * xMax (φ m)) -
          qInf.eval (Complex.I * xMax (φ m))‖) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ norm_nonneg _) (fun m ↦ hq_unif m (xMax (φ m)) (hxMax_mem (φ m)))
      rw [← mul_zero K]
      exact tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hw_tend)
    have hlim_le :
        Filter.Tendsto (fun m ↦ ‖qInf.eval (Complex.I * xMax (φ m))‖) Filter.atTop
          (nhds ‖qInf.eval (Complex.I * xInf)‖) :=
      hq_at_max.norm
    have h1_le : 1 ≤ ‖qInf.eval (Complex.I * xInf)‖ := by
      have hbd : ∀ m, 1 - ‖(qN (φ m)).eval (Complex.I * xMax (φ m)) -
          qInf.eval (Complex.I * xMax (φ m))‖ ≤ ‖qInf.eval (Complex.I * xMax (φ m))‖ := fun m ↦ by
        have htri := norm_sub_norm_le ((qN (φ m)).eval (Complex.I * xMax (φ m)))
          (qInf.eval (Complex.I * xMax (φ m)))
        rw [hqN_one (φ m)] at htri
        linarith [le_abs_self (1 - ‖qInf.eval (Complex.I * xMax (φ m))‖)]
      have hlhs : Filter.Tendsto (fun m ↦ 1 - ‖(qN (φ m)).eval (Complex.I * xMax (φ m)) -
          qInf.eval (Complex.I * xMax (φ m))‖) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hdiff_tend
      exact le_of_tendsto_of_tendsto hlhs hlim_le (Filter.Eventually.of_forall hbd)
    have h_le1 : ‖qInf.eval (Complex.I * xInf)‖ ≤ 1 := by
      have hq_xInf := (hq_pt (Complex.I * xInf)).norm
      exact le_of_tendsto hq_xInf
        (Filter.Eventually.of_forall fun m ↦ hqN_le_one (φ m) xInf hxInf_mem)
    exact le_antisymm h_le1 h1_le
  have hqInf_ne : qInf ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.eval_zero, norm_zero] at hqInf_xInf
    norm_num at hqInf_xInf
  have hparaInf : pInf * Polynomial.paraConj pInf = qInf * Polynomial.paraConj qInf := by
    refine sub_eq_zero.mp ?_
    by_contra hnz
    have hfin : (Set.range (fun x : ℝ ↦ Complex.I * (x : ℂ)) ∩
        ((pInf * Polynomial.paraConj pInf - qInf * Polynomial.paraConj qInf).roots.toFinset :
          Set ℂ)).Infinite → False := fun hinf ↦
      hinf (((pInf * Polynomial.paraConj pInf -
        qInf * Polynomial.paraConj qInf).roots.toFinset.finite_toSet).subset
          Set.inter_subset_right)
    have hnorm_eq : ∀ x : ℝ, ‖pInf.eval (Complex.I * x)‖ = ‖qInf.eval (Complex.I * x)‖ := fun x ↦
      tendsto_nhds_unique (hp_pt (Complex.I * x)).norm
        (by simpa [hpN_norm_eq] using (hq_pt (Complex.I * x)).norm)
    have hall : ∀ x : ℝ,
        (pInf * Polynomial.paraConj pInf - qInf * Polynomial.paraConj qInf).eval
          (Complex.I * x) = 0 := fun x ↦ by
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_paraConj_I_mul, Polynomial.eval_paraConj_I_mul,
        Complex.star_def, Complex.mul_conj', Complex.mul_conj', hnorm_eq x, sub_self]
    have hinj : Function.Injective (fun x : ℝ ↦ Complex.I * (x : ℂ)) := fun _ _ hxy ↦
      Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hxy)
    have hsub : Set.range (fun x : ℝ ↦ Complex.I * (x : ℂ)) ⊆
        ((pInf * Polynomial.paraConj pInf -
          qInf * Polynomial.paraConj qInf).roots.toFinset : Set ℂ) := by
      rintro z ⟨x, rfl⟩
      simp [hnz, hall x]
    exact hfin ((Set.infinite_range_of_injective hinj).mono
      (Set.subset_inter Set.Subset.rfl hsub))
  set rHat : RatFunc ℂ := algebraMap ℂ[X] ℂ⟮X⟯ pInf / algebraMap ℂ[X] ℂ⟮X⟯ qInf
  have hrHat_mul : rHat.num * qInf = pInf * rHat.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hqInf_ne).mpr rfl
  have hrHat_para : rHat.num * Polynomial.paraConj rHat.num =
      rHat.denom * Polynomial.paraConj rHat.denom := by
    have h1 : (rHat.num * Polynomial.paraConj rHat.num) * (qInf * Polynomial.paraConj qInf) =
        (rHat.denom * Polynomial.paraConj rHat.denom) * (pInf * Polynomial.paraConj pInf) := by
      have hpc := congrArg Polynomial.paraConj hrHat_mul
      rw [map_mul, map_mul] at hpc
      calc (rHat.num * Polynomial.paraConj rHat.num) * (qInf * Polynomial.paraConj qInf)
          = (rHat.num * qInf) * (Polynomial.paraConj rHat.num * Polynomial.paraConj qInf) := by ring
        _ = (pInf * rHat.denom) * (Polynomial.paraConj pInf * Polynomial.paraConj rHat.denom) := by
            rw [hrHat_mul, hpc]
        _ = (rHat.denom * Polynomial.paraConj rHat.denom) * (pInf * Polynomial.paraConj pInf) := by
            ring
    rw [hparaInf] at h1
    have hqq0 : qInf * Polynomial.paraConj qInf ≠ 0 :=
      mul_ne_zero hqInf_ne (Polynomial.paraConj_eq_zero_iff.not.mpr hqInf_ne)
    exact mul_right_cancel₀ hqq0 h1
  have hrHat_unit : rHat.IsImagUnitary := isImagUnitary_iff_paraConj.mpr hrHat_para
  have hrHat_mem : rHat ∈ unitaryRatSet n := by
    refine mem_unitaryRatSet_iff.mpr ⟨?_, ?_, hrHat_unit⟩
    · rw [hrHat_unit.natDegree_num_eq_denom]
      exact (Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd pInf qInf) hqInf_ne).trans
        hqInf_deg
    · exact (Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd pInf qInf) hqInf_ne).trans
        hqInf_deg
  let S : Set ℝ := {x : ℝ | qInf.eval (Complex.I * x) = 0}
  have hS_fin : S.Finite := by
    have hinj : Function.Injective (fun x : ℝ ↦ Complex.I * (x : ℂ)) := fun _ _ hxy ↦
      Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hxy)
    have hsub : S ⊆ (fun x : ℝ ↦ Complex.I * (x : ℂ)) ⁻¹' (qInf.roots.toFinset : Set ℂ) := by
      intro x hx
      rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hqInf_ne]
      exact hx
    exact ((qInf.roots.toFinset.finite_toSet).preimage (Set.injOn_of_injective hinj)).subset hsub
  refine ⟨φ, rHat, S, hφ_mono, hrHat_mem, hS_fin, ?_, ?_⟩
  · intro x hxS
    have hqx0 : qInf.eval (Complex.I * x) ≠ 0 := hxS
    have hr_eq : ∀ m, (r (φ m)).eval (RingHom.id ℂ) (Complex.I * x) =
        (pN (φ m)).eval (Complex.I * x) / (qN (φ m)).eval (Complex.I * x) := fun m ↦ by
      rw [(r (φ m)).eval_imag_eq x]
      have hM0 : ((M (φ m) : ℝ) : ℂ)⁻¹ ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (hM_pos (φ m)).ne')
      simp only [pN, qN, Polynomial.eval_mul, Polynomial.eval_C]
      exact (mul_div_mul_left _ _ hM0).symm
    have hrHat_eq : rHat.eval (RingHom.id ℂ) (Complex.I * x) =
        pInf.eval (Complex.I * x) / qInf.eval (Complex.I * x) := by
      have hsd := hrHat_unit.denom_eval_imag_ne_zero x
      have hev := congrArg (fun f : ℂ[X] ↦ f.eval (Complex.I * x)) hrHat_mul
      rw [Polynomial.eval_mul, Polynomial.eval_mul] at hev
      rw [RatFunc.eval, Polynomial.eval₂_eq_eval_map, Polynomial.map_id,
        Polynomial.eval₂_eq_eval_map, Polynomial.map_id]
      exact (div_eq_div_iff hsd hqx0).mpr hev
    rw [hrHat_eq]
    simp_rw [hr_eq]
    exact (hp_pt (Complex.I * x)).div (hq_pt (Complex.I * x)) hqx0
  · intro hnondeg
    rw [IsImagUnitary.not_isDegenerateOfDeg_iff hrHat_mem] at hnondeg
    rcases hnondeg with ⟨_, hden_n⟩
    have hdvd : rHat.denom ∣ qInf := by
      have hcop := rHat.isCoprime_num_denom
      exact hcop.symm.dvd_of_dvd_mul_left ⟨pInf, by rw [hrHat_mul, mul_comm]⟩
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : g ≠ 0 := fun h0 ↦ hqInf_ne (by rw [hg, h0, mul_zero])
    have hg_deg : g.natDegree = 0 := by
      have hadd := Polynomial.natDegree_mul rHat.denom_ne_zero hg0
      rw [← hg, hden_n] at hadd
      omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hg_deg
    have hc0 : c ≠ 0 := fun h0 ↦ hg0 (by rw [← hc, h0, map_zero])
    have hqInf_no_root : ∀ x : ℝ, qInf.eval (Complex.I * x) ≠ 0 := fun x ↦ by
      rw [hg, ← hc, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero (hrHat_unit.denom_eval_imag_ne_zero x) hc0
    have hcont_q : Continuous (fun x : ℝ ↦ ‖qInf.eval (Complex.I * x)‖) :=
      (qInf.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).norm
    obtain ⟨xMin, _, hxMin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hcont_q.continuousOn
    set δ : ℝ := ‖qInf.eval (Complex.I * xMin)‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (hqInf_no_root xMin)
    have hqInf_ge : ∀ x ∈ Set.Icc (-1 : ℝ) 1, δ ≤ ‖qInf.eval (Complex.I * x)‖ := fun x hx ↦
      hxMin hx
    have hu_norm : Filter.Tendsto (fun m ↦ ‖(fun k ↦ (pN (φ m)).eval (v k)) - uInf‖)
        Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu_tend
    have hw_norm : Filter.Tendsto (fun m ↦ ‖(fun k ↦ (qN (φ m)).eval (v k)) - wInf‖)
        Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hw_tend
    have hev_small : ∀ᶠ m in Filter.atTop,
        K * ‖(fun k ↦ (qN (φ m)).eval (v k)) - wInf‖ ≤ δ / 2 := by
      have hK_tend : Filter.Tendsto (fun m ↦ K * ‖(fun k ↦ (qN (φ m)).eval (v k)) - wInf‖)
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := K)).mul hw_norm
      exact hK_tend.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < δ / 2))
    have hbound : ∀ᶠ m in Filter.atTop,
        imagUniformDist (r (φ m)) rHat ≤
          (2 / δ) * (K * ‖(fun k ↦ (pN (φ m)).eval (v k)) - uInf‖ +
            K * ‖(fun k ↦ (qN (φ m)).eval (v k)) - wInf‖) := by
      refine hev_small.mono fun m hm ↦ ?_
      have hnn : 0 ≤ (2 / δ) * (K * ‖(fun k ↦ (pN (φ m)).eval (v k)) - uInf‖ +
          K * ‖(fun k ↦ (qN (φ m)).eval (v k)) - wInf‖) := by positivity
      rw [(hu (φ m)).imagUniformDist_le_iff hrHat_unit hnn]
      intro x hx
      have hqN_lo : δ / 2 ≤ ‖(qN (φ m)).eval (Complex.I * x)‖ := by
        have htri := norm_sub_norm_le (qInf.eval (Complex.I * x)) ((qN (φ m)).eval (Complex.I * x))
        rw [norm_sub_rev] at htri
        linarith [hqInf_ge x hx, hq_unif m x hx]
      have hr_eq : (r (φ m)).eval (RingHom.id ℂ) (Complex.I * x) =
          (pN (φ m)).eval (Complex.I * x) / (qN (φ m)).eval (Complex.I * x) := by
        rw [(r (φ m)).eval_imag_eq x]
        have hM0 : ((M (φ m) : ℝ) : ℂ)⁻¹ ≠ 0 :=
          inv_ne_zero (Complex.ofReal_ne_zero.mpr (hM_pos (φ m)).ne')
        simp only [pN, qN, Polynomial.eval_mul, Polynomial.eval_C]
        exact (mul_div_mul_left _ _ hM0).symm
      have hrHat_eq : rHat.eval (RingHom.id ℂ) (Complex.I * x) =
          pInf.eval (Complex.I * x) / qInf.eval (Complex.I * x) := by
        have hsd := hrHat_unit.denom_eval_imag_ne_zero x
        have hev := congrArg (fun f : ℂ[X] ↦ f.eval (Complex.I * x)) hrHat_mul
        rw [Polynomial.eval_mul, Polynomial.eval_mul] at hev
        rw [RatFunc.eval, Polynomial.eval₂_eq_eval_map, Polynomial.map_id,
          Polynomial.eval₂_eq_eval_map, Polynomial.map_id]
        exact (div_eq_div_iff hsd (hqInf_no_root x)).mpr hev
      have hqN_ne : (qN (φ m)).eval (Complex.I * x) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hqN_lo)
      have hdiff : (r (φ m)).eval (RingHom.id ℂ) (Complex.I * x) -
            rHat.eval (RingHom.id ℂ) (Complex.I * x) =
          ((pN (φ m)).eval (Complex.I * x) - pInf.eval (Complex.I * x) +
            rHat.eval (RingHom.id ℂ) (Complex.I * x) *
              (qInf.eval (Complex.I * x) - (qN (φ m)).eval (Complex.I * x))) /
            (qN (φ m)).eval (Complex.I * x) := by
        rw [hr_eq, hrHat_eq]
        field_simp [hqN_ne, hqInf_no_root x]
        ring
      rw [hdiff, norm_div]
      have hnum_le :
          ‖(pN (φ m)).eval (Complex.I * x) - pInf.eval (Complex.I * x) +
              rHat.eval (RingHom.id ℂ) (Complex.I * x) *
                (qInf.eval (Complex.I * x) - (qN (φ m)).eval (Complex.I * x))‖ ≤
            K * ‖(fun k ↦ (pN (φ m)).eval (v k)) - uInf‖ +
              K * ‖(fun k ↦ (qN (φ m)).eval (v k)) - wInf‖ := by
        calc ‖(pN (φ m)).eval (Complex.I * x) - pInf.eval (Complex.I * x) +
                rHat.eval (RingHom.id ℂ) (Complex.I * x) *
                  (qInf.eval (Complex.I * x) - (qN (φ m)).eval (Complex.I * x))‖
            ≤ ‖(pN (φ m)).eval (Complex.I * x) - pInf.eval (Complex.I * x)‖ +
                ‖rHat.eval (RingHom.id ℂ) (Complex.I * x)‖ *
                  ‖qInf.eval (Complex.I * x) - (qN (φ m)).eval (Complex.I * x)‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul])
          _ = ‖(pN (φ m)).eval (Complex.I * x) - pInf.eval (Complex.I * x)‖ +
                ‖(qN (φ m)).eval (Complex.I * x) - qInf.eval (Complex.I * x)‖ := by
              rw [hrHat_unit.norm_eval_imag x, one_mul,
                show ‖qInf.eval (Complex.I * x) - (qN (φ m)).eval (Complex.I * x)‖ =
                  ‖(qN (φ m)).eval (Complex.I * x) - qInf.eval (Complex.I * x)‖ from
                  norm_sub_rev _ _]
          _ ≤ K * ‖(fun k ↦ (pN (φ m)).eval (v k)) - uInf‖ +
                K * ‖(fun k ↦ (qN (φ m)).eval (v k)) - wInf‖ :=
              add_le_add (hp_unif m x hx) (hq_unif m x hx)
      calc ‖(pN (φ m)).eval (Complex.I * x) - pInf.eval (Complex.I * x) +
              rHat.eval (RingHom.id ℂ) (Complex.I * x) *
                (qInf.eval (Complex.I * x) - (qN (φ m)).eval (Complex.I * x))‖ /
            ‖(qN (φ m)).eval (Complex.I * x)‖
          ≤ (K * ‖(fun k ↦ (pN (φ m)).eval (v k)) - uInf‖ +
              K * ‖(fun k ↦ (qN (φ m)).eval (v k)) - wInf‖) / (δ / 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hqN_lo
        _ = (2 / δ) * (K * ‖(fun k ↦ (pN (φ m)).eval (v k)) - uInf‖ +
              K * ‖(fun k ↦ (qN (φ m)).eval (v k)) - wInf‖) := by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun m ↦ imagUniformDist_nonneg _ _) hbound
    have hlim : Filter.Tendsto
        (fun m ↦ (2 / δ) * (K * ‖(fun k ↦ (pN (φ m)).eval (v k)) - uInf‖ +
          K * ‖(fun k ↦ (qN (φ m)).eval (v k)) - wInf‖))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 2 / δ)).mul
        ((tendsto_const_nhds (x := K)).mul hu_norm |>.add
          ((tendsto_const_nhds (x := K)).mul hw_norm))
    exact hlim

private lemma imagUniformError_le_of_subseq {n : ℕ} {ω E : ℝ} {r : ℕ → RatFunc ℂ}
    {φ : ℕ → ℕ} {rHat : RatFunc ℂ} {S : Set ℝ}
    (hrHat : rHat ∈ unitaryRatSet n) (hS : S.Finite)
    (hpt : ∀ x : ℝ, x ∉ S →
      Filter.Tendsto (fun k ↦ (r (φ k)).eval (RingHom.id ℂ) (Complex.I * x))
        Filter.atTop (nhds (rHat.eval (RingHom.id ℂ) (Complex.I * x))))
    (htend : Filter.Tendsto (fun k ↦ imagUniformError ω (r (φ k))) Filter.atTop (nhds E))
    (hr_mem : ∀ j, r j ∈ unitaryRatSet n) :
    imagUniformError ω rHat ≤ E := by
  have huHat : rHat.IsImagUnitary := (mem_unitaryRatSet_iff.mp hrHat).2.2
  rw [huHat.imagUniformError_le_iff]
  intro x hx
  have hle_notS : ∀ y ∈ Set.Icc (-1 : ℝ) 1, y ∉ S →
      ‖rHat.eval (RingHom.id ℂ) (Complex.I * y) - Complex.exp (Complex.I * ω * y)‖ ≤ E := by
    intro y hy hyS
    have hnorm : Filter.Tendsto
        (fun k ↦ ‖(r (φ k)).eval (RingHom.id ℂ) (Complex.I * y) -
          Complex.exp (Complex.I * ω * y)‖)
        Filter.atTop
        (nhds ‖rHat.eval (RingHom.id ℂ) (Complex.I * y) - Complex.exp (Complex.I * ω * y)‖) :=
      ((hpt y hyS).sub tendsto_const_nhds).norm
    exact le_of_tendsto_of_tendsto hnorm htend
      (Filter.Eventually.of_forall fun k ↦
        (mem_unitaryRatSet_iff.mp (hr_mem (φ k))).2.2.norm_sub_exp_le_imagUniformError hy)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : ContinuousAt
      (fun y : ℝ ↦ ‖rHat.eval (RingHom.id ℂ) (Complex.I * y) - Complex.exp (Complex.I * ω * y)‖)
      x := by
    have hev : Continuous (fun y : ℝ ↦
        rHat.eval (RingHom.id ℂ) (Complex.I * y) - Complex.exp (Complex.I * ω * y)) :=
      huHat.continuous_eval_imag.sub
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    exact hev.norm.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  set a : ℝ := max (-1 : ℝ) (x - δ / 2)
  set b : ℝ := min (1 : ℝ) (x + δ / 2)
  have hab : a < b := by
    dsimp [a, b]
    simp only [lt_min_iff, max_lt_iff]
    refine ⟨⟨by norm_num, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨y, hy_mem, hyS⟩ := (hinf.sdiff hS).nonempty
  have hy_Icc : y ∈ Set.Icc (-1 : ℝ) 1 := by
    have ha1 : (-1 : ℝ) ≤ a := le_max_left _ _
    have hb1 : b ≤ 1 := min_le_left _ _
    exact ⟨ha1.trans hy_mem.1.le, hy_mem.2.le.trans hb1⟩
  have hy_dist : dist y x < δ := by
    rw [Real.dist_eq, abs_lt]
    have hax : x - δ / 2 ≤ a := le_max_right _ _
    have hxb : b ≤ x + δ / 2 := min_le_right _ _
    constructor <;> linarith [hy_mem.1, hy_mem.2]
  have hfy := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ hy_dist)).1
  linarith [hle_notS y hy_Icc hyS]

/-- Existence of a unitary best approximant in `RatFunc.unitaryRatSet n` for any `ω : ℝ`. -/
theorem exists_unitaryBestApproximant (n : ℕ) (ω : ℝ) :
    ∃ r ∈ unitaryRatSet n, imagUniformError ω r = unitaryBestError n ω := by
  have hmin : ∀ m : ℕ, ∃ r ∈ unitaryRatSet n,
      imagUniformError ω r < unitaryBestError n ω + (1 : ℝ) / (m + 1 : ℝ) := fun m ↦ by
    by_contra! h
    have hle : unitaryBestError n ω + (1 : ℝ) / (m + 1 : ℝ) ≤ unitaryBestError n ω := by
      refine le_csInf (imagUniformError_image_nonempty n ω) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact h r hr
    have hpos : (0 : ℝ) < (1 : ℝ) / (m + 1 : ℝ) := by positivity
    linarith
  choose r hr_mem hr_lt using hmin
  obtain ⟨φ, rHat, S, hφ_mono, hrHat_mem, hS_fin, hpt, _⟩ :=
    exists_subseq_tendsto_of_unitaryRatSet hr_mem
  have hsub_tend : Filter.Tendsto (fun k ↦ imagUniformError ω (r (φ k))) Filter.atTop
      (nhds (unitaryBestError n ω)) := by
    have hinv : Filter.Tendsto (fun k ↦ unitaryBestError n ω + (1 : ℝ) / ((φ k : ℝ) + 1))
        Filter.atTop (nhds (unitaryBestError n ω)) := by
      have hzero : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      simpa using tendsto_const_nhds.add hzero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun k ↦ unitaryBestError_le_imagUniformError (hr_mem (φ k)))
      (fun k ↦ (hr_lt (φ k)).le)
  have hle : imagUniformError ω rHat ≤ unitaryBestError n ω :=
    imagUniformError_le_of_subseq hrHat_mem hS_fin hpt hsub_tend hr_mem
  exact ⟨rHat, hrHat_mem, le_antisymm hle (unitaryBestError_le_imagUniformError hrHat_mem)⟩

/-- For any `n : ℕ` and `ω ≠ 0`, `0 < RatFunc.unitaryBestError n ω`. -/
theorem unitaryBestError_pos (n : ℕ) {ω : ℝ} (hω : ω ≠ 0) : 0 < unitaryBestError n ω := by
  obtain ⟨r, hr, hEq⟩ := exists_unitaryBestApproximant n ω
  have hu := (mem_unitaryRatSet_iff.mp hr).2.2
  rcases eq_or_lt_of_le (unitaryBestError_nonneg n ω) with h0 | hpos
  · exfalso
    rw [← h0] at hEq
    refine not_ratFunc_eval_imag_eq_exp hω r fun x hx ↦ ?_
    have hnorm := hu.norm_sub_exp_le_imagUniformError hx (ω := ω)
    rw [hEq] at hnorm
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  · exact hpos

/-- Any sequence in `unitaryRatSet n` whose `imagUniformError` converges to `unitaryBestError n ω`
converges uniformly to the minimizer `r̃` in `imagUniformDist`, provided `r̃` is non-degenerate and
the unique minimizer. -/
theorem tendsto_imagUniformDist_of_unique_nondeg_minimizer {n : ℕ} {ω : ℝ}
    {rBest : RatFunc ℂ} (hrBest : rBest ∈ unitaryRatSet n)
    (hnondeg : ¬ IsDegenerateOfDeg n rBest)
    (huniq : ∀ r ∈ unitaryRatSet n, imagUniformError ω r = unitaryBestError n ω → r = rBest)
    {r : ℕ → RatFunc ℂ} (hr_mem : ∀ j, r j ∈ unitaryRatSet n)
    (htend : Filter.Tendsto (fun j ↦ imagUniformError ω (r j)) Filter.atTop
      (nhds (unitaryBestError n ω))) :
    Filter.Tendsto (fun j ↦ imagUniformDist (r j) rBest) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hnot
  have hex : ∀ m : ℕ, ∃ j ≥ m, ε ≤ dist (imagUniformDist (r j) rBest) 0 := hnot
  let idx : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex (prev + 1)).choose
  have hidx_gt : ∀ m, idx m < idx (m + 1) := fun m ↦ (hex (idx m + 1)).choose_spec.1
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ hidx_gt
  have hidx_ge : ∀ m, ε ≤ imagUniformDist (r (idx m)) rBest := fun m ↦ by
    have hdist : ε ≤ dist (imagUniformDist (r (idx m)) rBest) 0 := by
      cases m with
      | zero => exact (hex 0).choose_spec.2
      | succ m => exact (hex (idx m + 1)).choose_spec.2
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (imagUniformDist_nonneg _ _)] at hdist
  obtain ⟨φ, rHat, S, hφ_mono, hrHat_mem, hS_fin, hpt, hunif⟩ :=
    exists_subseq_tendsto_of_unitaryRatSet (fun m ↦ hr_mem (idx m))
  have hsub_tend : Filter.Tendsto (fun k ↦ imagUniformError ω (r (idx (φ k)))) Filter.atTop
      (nhds (unitaryBestError n ω)) :=
    htend.comp (hidx_mono.tendsto_atTop.comp hφ_mono.tendsto_atTop)
  have hle : imagUniformError ω rHat ≤ unitaryBestError n ω :=
    imagUniformError_le_of_subseq (r := fun m ↦ r (idx m)) hrHat_mem hS_fin hpt hsub_tend
      (fun m ↦ hr_mem (idx m))
  have heq_err : imagUniformError ω rHat = unitaryBestError n ω :=
    le_antisymm hle (unitaryBestError_le_imagUniformError hrHat_mem)
  have hrHat_eq : rHat = rBest := huniq rHat hrHat_mem heq_err
  subst hrHat_eq
  have hzero := hunif hnondeg
  rw [Metric.tendsto_atTop] at hzero
  obtain ⟨N, hN⟩ := hzero ε hε
  have hN1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (imagUniformDist_nonneg _ _)] at hN1
  linarith [hidx_ge (φ N)]

end RatFunc
