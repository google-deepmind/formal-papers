module

public import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
public import PaperLib.Geometry.RealAlgebraic.OneDim
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Calculus.Sard.VanishingDerivative
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Critical Points and Finiteness of Critical Values of Multivariate Polynomials

This module defines the algebraic critical locus `MvPolynomial.criticalPoints` and critical-value
set `MvPolynomial.criticalValues` of a multivariate polynomial `p : MvPolynomial σ R`, identifies
them over `ℝ` (`[Finite σ]`) with the vanishing locus and critical-value image of the Fréchet
derivative `fderiv ℝ (fun x : σ → ℝ ↦ eval x p)`, and proves the multivariate real algebraic Sard
theorem `(p.criticalValues ℝ).Finite` by combining Tarski–Seidenberg quantifier elimination,
one-dimensional o-minimality, and the smooth Sard theorem.

## Main declarations

- `MvPolynomial.criticalPoints`, `MvPolynomial.criticalPoints_def`,
  `MvPolynomial.mem_criticalPoints_iff`: critical locus
  `{x : σ → S | ∀ i : σ, aeval x (pderiv i p) = 0}`.
- `MvPolynomial.criticalValues`, `MvPolynomial.criticalValues_def`,
  `MvPolynomial.mem_criticalValues_iff`: critical values
  `(fun x ↦ aeval x p) '' p.criticalPoints S`.
- `MvPolynomial.hasFDerivAt_eval_real`, `MvPolynomial.mem_criticalPoints_real_iff_fderiv_eq_zero`,
  `MvPolynomial.criticalValues_real_eq_image_fderiv_eq_zero`: Fréchet derivative formula for
  multivariate polynomial evaluation and exact identification of real critical points and critical
  values.
- `MvPolynomial.isAlgebraicSet_criticalPoints`, `MvPolynomial.isSemialgebraic_criticalPoints_real`,
  `MvPolynomial.isSemialgebraic_criticalValues_real`, `MvPolynomial.finite_criticalValues`:
  algebraicity, semialgebraicity, and finiteness of `p.criticalValues ℝ` for `[Finite σ]`.
- `MvPolynomial.criticalValues_C_real`, `MvPolynomial.criticalValues_X_real`,
  `MvPolynomial.criticalValues_sum_sq_real`, `MvPolynomial.infinite_criticalValues_add_sin`:
  constant, linear, quadratic sum-of-squares benchmarks and smooth non-polynomial sharpness.

## References

* Zhenyue Zhang, Bingjie Li, *Exterior Point Method for Completely Positive Factorization*,
  arXiv:2102.08048 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped ContDiff

namespace MvPolynomial

section AlgebraicDefs

variable {σ R : Type*} [CommSemiring R]

/-- The set of critical points of `p : MvPolynomial σ R` in `σ → S`: points where every formal
partial derivative `pderiv i p` evaluates to `0`. -/
def criticalPoints (S : Type*) [CommSemiring S] [Algebra R S] (p : MvPolynomial σ R) :
    Set (σ → S) :=
  {x : σ → S | ∀ i : σ, aeval x (pderiv i p) = 0}

theorem criticalPoints_def (S : Type*) [CommSemiring S] [Algebra R S] (p : MvPolynomial σ R) :
    p.criticalPoints S = {x : σ → S | ∀ i : σ, aeval x (pderiv i p) = 0} := by
  rfl

@[simp, grind =]
theorem mem_criticalPoints_iff {S : Type*} [CommSemiring S] [Algebra R S]
    {p : MvPolynomial σ R} {x : σ → S} :
    x ∈ p.criticalPoints S ↔ ∀ i : σ, aeval x (pderiv i p) = 0 := by
  rfl

/-- The set of critical values of `p : MvPolynomial σ R` in `S`: values `aeval x p` at critical
points `x ∈ p.criticalPoints S`. -/
def criticalValues (S : Type*) [CommSemiring S] [Algebra R S] (p : MvPolynomial σ R) : Set S :=
  (fun x : σ → S ↦ aeval x p) '' p.criticalPoints S

theorem criticalValues_def (S : Type*) [CommSemiring S] [Algebra R S] (p : MvPolynomial σ R) :
    p.criticalValues S = (fun x : σ → S ↦ aeval x p) '' p.criticalPoints S := by
  rfl

@[simp, grind =]
theorem mem_criticalValues_iff {S : Type*} [CommSemiring S] [Algebra R S]
    {p : MvPolynomial σ R} {y : S} :
    y ∈ p.criticalValues S ↔ ∃ x ∈ p.criticalPoints S, aeval x p = y := by
  rfl

theorem aeval_mem_criticalValues {S : Type*} [CommSemiring S] [Algebra R S]
    {p : MvPolynomial σ R} {x : σ → S} (hx : x ∈ p.criticalPoints S) :
    aeval x p ∈ p.criticalValues S :=
  Set.mem_image_of_mem _ hx

end AlgebraicDefs

section RealFDeriv

/-- Over `ℝ` on a `Fintype` variable set `σ`, polynomial evaluation `x ↦ eval x p` has explicit
Fréchet derivative `∑ i : σ, eval x (pderiv i p) • ContinuousLinearMap.proj i`. -/
theorem hasFDerivAt_eval_real {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    HasFDerivAt (fun y : σ → ℝ ↦ eval y p)
      (∑ i : σ, eval x (pderiv i p) • (ContinuousLinearMap.proj i : (σ → ℝ) →L[ℝ] ℝ)) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ i : σ, eval x (pderiv i (C a)) •
        (ContinuousLinearMap.proj i : (σ → ℝ) →L[ℝ] ℝ)) = 0 := by
      simp
    have hfun : (fun y : σ → ℝ ↦ eval y (C a)) = fun _ ↦ a := funext fun y ↦ eval_C a
    rw [h0, hfun]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    have hsum :
        (∑ i : σ, eval x (pderiv i (p + q)) • (ContinuousLinearMap.proj i : (σ → ℝ) →L[ℝ] ℝ)) =
          (∑ i : σ, eval x (pderiv i p) • ContinuousLinearMap.proj i) +
            (∑ i : σ, eval x (pderiv i q) • ContinuousLinearMap.proj i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [add_smul]
    have hfun : (fun y : σ → ℝ ↦ eval y (p + q)) =
        (fun y : σ → ℝ ↦ eval y p) + (fun y : σ → ℝ ↦ eval y q) :=
      funext fun y ↦ eval_add
    rw [hsum, hfun]
    exact hp.add hq
  | mul_X p j hp =>
    have hX : HasFDerivAt (fun y : σ → ℝ ↦ y j) (ContinuousLinearMap.proj j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j).hasFDerivAt
    have hmul := hp.mul hX
    have heq :
        (∑ i : σ, eval x (pderiv i (p * X j)) • (ContinuousLinearMap.proj i : (σ → ℝ) →L[ℝ] ℝ)) =
          eval x p • ContinuousLinearMap.proj j +
            x j • ∑ i : σ, eval x (pderiv i p) • ContinuousLinearMap.proj i := by
      ext v
      simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Finset.mul_sum]
      have hpd : ∀ i : σ, eval x (pderiv i (p * X j)) =
          eval x p * (if j = i then 1 else 0) + x j * eval x (pderiv i p) := by
        intro i
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          eval_X, pderiv_X, Pi.single_apply]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      simp_rw [hpd]
      calc
        ∑ i : σ, (eval x p * (if j = i then 1 else 0) + x j * eval x (pderiv i p)) * v i
          = (∑ i : σ, if j = i then eval x p * v i else 0) +
              ∑ i : σ, x j * (eval x (pderiv i p) * v i) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring
        _ = eval x p * v j + ∑ i : σ, x j * (eval x (pderiv i p) * v i) := by simp
    have hfun : (fun y : σ → ℝ ↦ eval y (p * X j)) =
        (fun y : σ → ℝ ↦ eval y p) * (fun y : σ → ℝ ↦ y j) :=
      funext fun y ↦ by simp
    rw [heq, hfun]
    exact hmul

/-- Over `ℝ` on a finite variable set `σ`, `x ∈ p.criticalPoints ℝ` holds iff the Fréchet
derivative of `y ↦ eval y p` at `x` vanishes. -/
theorem mem_criticalPoints_real_iff_fderiv_eq_zero {σ : Type*} [Finite σ]
    (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    x ∈ p.criticalPoints ℝ ↔ fderiv ℝ (fun y : σ → ℝ ↦ eval y p) x = 0 := by
  classical
  cases nonempty_fintype σ
  rw [(hasFDerivAt_eval_real p x).fderiv]
  constructor
  · intro hx
    ext v
    have heval : ∀ i : σ, eval x (pderiv i p) = 0 := fun i ↦ by simpa using hx i
    simp [heval]
  · intro hf i
    have happ := ContinuousLinearMap.ext_iff.mp hf (Pi.single i 1)
    have hval : eval x (pderiv i p) = 0 := by
      simpa [Pi.single_apply] using happ
    simpa using hval

/-- Over `ℝ` on a finite variable set `σ`, `p.criticalValues ℝ` coincides with the image of the
Fréchet-critical set `{x | fderiv ℝ (fun y ↦ eval y p) x = 0}` under `x ↦ eval x p`. -/
theorem criticalValues_real_eq_image_fderiv_eq_zero {σ : Type*} [Finite σ]
    (p : MvPolynomial σ ℝ) :
    p.criticalValues ℝ =
      (fun x : σ → ℝ ↦ eval x p) '' {x : σ → ℝ | fderiv ℝ (fun y : σ → ℝ ↦ eval y p) x = 0} := by
  ext y
  simp only [criticalValues, Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun x ↦ ?_
  rw [mem_criticalPoints_real_iff_fderiv_eq_zero, aeval_eq_eval]

end RealFDeriv

section AlgebraicSard

/-- For any field `K` and `p : MvPolynomial σ K`, `p.criticalPoints K` is an algebraic subset of
`σ → K`. -/
theorem isAlgebraicSet_criticalPoints {σ K : Type*} [Field K] (p : MvPolynomial σ K) :
    IsAlgebraicSet K (p.criticalPoints K) := by
  rw [isAlgebraicSet_iff_exists_set_eval]
  refine ⟨Set.range fun i : σ ↦ pderiv i p, ?_⟩
  ext x
  simp

/-- Over `ℝ` with `[Finite σ]`, `p.criticalPoints ℝ` is a semialgebraic subset of `σ → ℝ`. -/
theorem isSemialgebraic_criticalPoints_real {σ : Type*} [Finite σ] (p : MvPolynomial σ ℝ) :
    TauCeti.IsSemialgebraic (p.criticalPoints ℝ) := by
  have heq : p.criticalPoints ℝ = ⋂ i : σ, {x : σ → ℝ | eval x (pderiv i p) = 0} := by
    ext x
    simp
  rw [heq]
  exact TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_eq_zero (pderiv i p)

/-- Over `ℝ` with `[Finite σ]`, `{t : Fin 1 → ℝ | t 0 ∈ p.criticalValues ℝ}` is semialgebraic. -/
theorem isSemialgebraic_criticalValues_real {σ : Type*} [Finite σ] (p : MvPolynomial σ ℝ) :
    TauCeti.IsSemialgebraic {t : Fin 1 → ℝ | t 0 ∈ p.criticalValues ℝ} := by
  have himg :
      {t : Fin 1 → ℝ | t 0 ∈ p.criticalValues ℝ} =
        (fun (x : σ → ℝ) (_ : Fin 1) ↦ eval x p) '' p.criticalPoints ℝ := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_criticalValues_iff, aeval_eq_eval, Set.mem_image]
    constructor
    · rintro ⟨x, hx, hxt⟩
      refine ⟨x, hx, ?_⟩
      ext j
      rw [Fin.eq_zero j, hxt]
    · rintro ⟨x, hx, hxt⟩
      exact ⟨x, hx, congr_fun hxt 0⟩
  rw [himg]
  exact (isSemialgebraic_criticalPoints_real p).image_eval (fun _ : Fin 1 ↦ p)

private theorem contDiff_eval_real {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun x : σ → ℝ ↦ eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hfun : (fun x : σ → ℝ ↦ eval x (C a)) = fun _ ↦ a := funext fun _ ↦ eval_C a
    rw [hfun]
    exact contDiff_const
  | add p q hp hq =>
    have hfun : (fun x : σ → ℝ ↦ eval x (p + q)) =
        (fun x : σ → ℝ ↦ eval x p) + (fun x : σ → ℝ ↦ eval x q) := funext fun _ ↦ eval_add
    rw [hfun]
    exact hp.add hq
  | mul_X p j hp =>
    have hX : ContDiff ℝ (⊤ : ℕ∞ω) (fun x : σ → ℝ ↦ x j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j).contDiff
    have hfun : (fun x : σ → ℝ ↦ eval x (p * X j)) =
        (fun x : σ → ℝ ↦ eval x p) * (fun x : σ → ℝ ↦ x j) := funext fun _ ↦ by simp
    rw [hfun]
    exact hp.mul hX

/-- **Algebraic Sard theorem for multivariate real polynomials**: for any finite index set `σ` and
any polynomial `p : MvPolynomial σ ℝ`, the set `p.criticalValues ℝ` of critical values in `ℝ` is
finite. -/
theorem finite_criticalValues {σ : Type*} [Finite σ] (p : MvPolynomial σ ℝ) :
    (p.criticalValues ℝ).Finite := by
  cases nonempty_fintype σ
  by_contra hinf
  have hInf : (p.criticalValues ℝ).Infinite := hinf
  obtain ⟨a, b, hab, hIoo⟩ :=
    (TauCeti.infinite_iff_exists_Ioo_subset_of_isSemialgebraic
      (isSemialgebraic_criticalValues_real p)).mp hInf
  have hdim : Module.finrank ℝ (σ → ℝ) ≤ Module.finrank ℝ (σ → ℝ) * Module.finrank ℝ ℝ := by
    simp
  have hdense :
      Dense ((fun x : σ → ℝ ↦ eval x p) ''
        {x : σ → ℝ | fderiv ℝ (fun y : σ → ℝ ↦ eval y p) x = 0})ᶜ :=
    (contDiff_eval_real p).dense_compl_image_vanishingFDeriv
      (le_top : ((Module.finrank ℝ (σ → ℝ) : ℕ) : ℕ∞ω) ≤ ⊤) hdim
  rw [← criticalValues_real_eq_image_fderiv_eq_zero p] at hdense
  obtain ⟨z, hz_mem, hz_compl⟩ := hdense.inter_open_nonempty (Set.Ioo a b) isOpen_Ioo
    (Set.nonempty_Ioo.mpr hab)
  exact hz_compl (hIoo hz_mem)

end AlgebraicSard

section Witnesses

/-- Every constant polynomial `C c` over `ℝ` has singleton critical-value set `{c}`. -/
@[simp]
theorem criticalValues_C_real {σ : Type*} (c : ℝ) :
    (C c : MvPolynomial σ ℝ).criticalValues ℝ = {c} := by
  ext y
  simp [eq_comm]

/-- Every coordinate generator `X i` over `ℝ` has empty critical-value set. -/
@[simp]
theorem criticalValues_X_real {σ : Type*} (i : σ) :
    (X i : MvPolynomial σ ℝ).criticalValues ℝ = ∅ := by
  classical
  ext y
  simp only [mem_criticalValues_iff, mem_criticalPoints_iff, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]
  intro x hx
  have h := hx i
  simp at h

/-- On a finite variable set `σ`, the quadratic form `∑ i, X i ^ 2` has `0` as its unique critical
point in `σ → ℝ`. -/
theorem criticalPoints_sum_sq_real {σ : Type*} [Fintype σ] :
    (∑ i : σ, (X i : MvPolynomial σ ℝ) ^ 2).criticalPoints ℝ = {0} := by
  classical
  ext x
  simp only [mem_criticalPoints_iff, aeval_eq_eval, Set.mem_singleton_iff, funext_iff,
    Pi.zero_apply]
  constructor
  · intro hx j
    have hj := hx j
    rw [map_sum, map_sum] at hj
    have hterm :
        (∑ i : σ, eval x (pderiv j ((X i : MvPolynomial σ ℝ) ^ 2))) = 2 * x j := by
      have : ∀ i : σ,
          eval x (pderiv j ((X i : MvPolynomial σ ℝ) ^ 2)) = if j = i then 2 * x i else 0 := by
        intro i
        rw [sq, Derivation.leibniz, map_add, smul_eq_mul, map_mul, eval_X, pderiv_X,
          Pi.single_apply]
        by_cases hji : j = i
        · subst hji; simp; ring
        · have hij : ¬ i = j := fun h ↦ hji h.symm
          simp [hji, hij]
      simp_rw [this]
      simp
    linarith
  · intro hx j
    have h0 : x = 0 := funext hx
    subst h0
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [sq, Derivation.leibniz]
    simp

/-- On a finite variable set `σ`, `∑ i, X i ^ 2` has `{0}` as its critical-value set. -/
theorem criticalValues_sum_sq_real {σ : Type*} [Fintype σ] :
    (∑ i : σ, (X i : MvPolynomial σ ℝ) ^ 2).criticalValues ℝ = {0} := by
  rw [criticalValues, criticalPoints_sum_sq_real]
  simp

/-- Non-polynomial sharpness: the smooth function `t ↦ t + Real.sin t` has infinitely many
critical values `{g t | deriv g t = 0}` in `ℝ`. -/
theorem infinite_criticalValues_add_sin :
    ((fun t : ℝ ↦ t + Real.sin t) ''
      {t : ℝ | deriv (fun s : ℝ ↦ s + Real.sin s) t = 0}).Infinite := by
  let g : ℝ → ℝ := fun t ↦ t + Real.sin t
  let seq : ℤ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * Real.pi
  have hinj : Function.Injective seq := by
    intro a b hab
    have hmul : 2 * (a : ℝ) + 1 = 2 * (b : ℝ) + 1 :=
      mul_right_cancel₀ Real.pi_ne_zero hab
    have hcast : (a : ℝ) = (b : ℝ) := by linarith
    exact Int.cast_injective hcast
  refine Set.infinite_of_injective_forall_mem hinj fun k ↦ ?_
  have heq : seq k = Real.pi + (k : ℝ) * (2 * Real.pi) := by
    dsimp [seq]
    ring
  refine ⟨seq k, ?_, ?_⟩
  · have hd : HasDerivAt g (1 + Real.cos (seq k)) (seq k) :=
      (hasDerivAt_id (seq k)).add (Real.hasDerivAt_sin (seq k))
    change deriv g (seq k) = 0
    rw [hd.deriv, heq, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    ring
  · have hsin : Real.sin (seq k) = 0 := by
      rw [heq, Real.sin_add_int_mul_two_pi, Real.sin_pi]
    simp [hsin]

end Witnesses

end MvPolynomial
