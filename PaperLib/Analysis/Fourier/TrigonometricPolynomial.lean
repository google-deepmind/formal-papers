module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Real Trigonometric Polynomials, Circle Projections, and Chebyshev Transfers

Real trigonometric polynomials of degree at most $d$ on $\mathbb{R}$, their evaluation via
cosine and sine coefficients, explicit trigonometric expansions of
$|Q(e^{ix})|^2$, $\mathrm{Re}(P(e^{ix})\overline{Q(e^{ix})})$, and
$\mathrm{Im}(P(e^{ix})\overline{Q(e^{ix})})$ for $P, Q \in \mathbb{R}[X]$,
and the exact transfer under $x \mapsto \arccos x$ to algebraic Chebyshev expansions of the first
and second kinds on $[-1, 1]$ and $(-1, 1)$.

## Main declarations

* `Real.TrigPoly`, `Real.TrigPoly.eval`, `Real.TrigPoly.IsCosineOnly`,
  `Real.TrigPoly.IsSineOnly`: real trigonometric polynomials of degree at most $d$,
  $\sum_{l=0}^d (a_l \cos(lx) + b_l \sin(lx))$.
* `Real.eval_ofCosine_circleProdCosCoeff`, `Real.eval_ofSine_circleProdSinCoeff`,
  `Real.eval_mul_conj_self_exp`: explicit cosine-only / sine-only trigonometric polynomial
  representations of $|Q(e^{ix})|^2$, $\mathrm{Re}(P(e^{ix})\overline{Q(e^{ix})})$, and
  $\mathrm{Im}(P(e^{ix})\overline{Q(e^{ix})})$ for $P, Q \in \mathbb{R}[X]$ with
  $\deg Q \le m \le d$ and $\deg P \le d$.
* `Real.chebyshevFirstPoly`, `Real.chebyshevSecondPoly`: transfer of cosine-only and sine-only
  trigonometric polynomials to real algebraic polynomials in the Chebyshev bases
  $T_l(x) = \cos(l \arccos x)$ and
  $U_{l-1}(x) = \sin(l \arccos x)/\sqrt{1-x^2}$ (for $l \ge 1$).
* `Real.sin_nat_mul_arccos_eq_sqrt_mul_U`: exact identity
  $\sin(l \arccos x) = \sqrt{1 - x^2} \, U_{l-1}(x)$ for all $x \in [-1, 1]$ and $l \ge 1$,
  and `Real.cos_nat_mul_arccos`: $\cos(l \arccos x) = T_l(x)$ for all $x \in [-1, 1]$.

## References

* A. P. Starovoitov, I. V. Kruglikov, *Existence and explicit form of nonlinear
  Hermite-Chebyshev approximations*, arXiv:2502.03880 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial BigOperators ComplexConjugate

namespace Real

/-! ### Section 1: Real Trigonometric Polynomials -/

section TrigPolyDefs

/-- A real trigonometric polynomial of degree at most `d`:
`x ↦ ∑ l : Fin (d + 1), (cosCoeff l * Real.cos (l * x) + sinCoeff l * Real.sin (l * x))`.
For `l = 0`, `sin (0 * x) = 0`, so `sinCoeff 0` does not affect evaluation. -/
@[ext]
structure TrigPoly (d : ℕ) where
  /-- Cosine coefficients $a_0, \dots, a_d$. -/
  cosCoeff : Fin (d + 1) → ℝ
  /-- Sine coefficients $b_0, \dots, b_d$. -/
  sinCoeff : Fin (d + 1) → ℝ

namespace TrigPoly

/-- Evaluation of a trigonometric polynomial `T : TrigPoly d` at `x : ℝ`. -/
noncomputable def eval {d : ℕ} (T : TrigPoly d) (x : ℝ) : ℝ :=
  ∑ l : Fin (d + 1), (T.cosCoeff l * Real.cos ((l.val : ℝ) * x) +
    T.sinCoeff l * Real.sin ((l.val : ℝ) * x))

theorem eval_def {d : ℕ} (T : TrigPoly d) (x : ℝ) :
    T.eval x = ∑ l : Fin (d + 1), (T.cosCoeff l * Real.cos ((l.val : ℝ) * x) +
      T.sinCoeff l * Real.sin ((l.val : ℝ) * x)) := rfl

/-- Construct a pure cosine trigonometric polynomial `∑_{l=0}^d a_l cos(lx)`. -/
def ofCosine {d : ℕ} (a : Fin (d + 1) → ℝ) : TrigPoly d where
  cosCoeff := a
  sinCoeff := 0

/-- Construct a pure sine trigonometric polynomial `∑_{l=0}^d b_l sin(lx)`. -/
def ofSine {d : ℕ} (b : Fin (d + 1) → ℝ) : TrigPoly d where
  cosCoeff := 0
  sinCoeff := b

@[simp, grind =]
theorem eval_ofCosine {d : ℕ} (a : Fin (d + 1) → ℝ) (x : ℝ) :
    (ofCosine a).eval x = ∑ l : Fin (d + 1), a l * Real.cos ((l.val : ℝ) * x) := by
  simp [eval, ofCosine]

@[simp, grind =]
theorem eval_ofSine {d : ℕ} (b : Fin (d + 1) → ℝ) (x : ℝ) :
    (ofSine b).eval x = ∑ l : Fin (d + 1), b l * Real.sin ((l.val : ℝ) * x) := by
  simp [eval, ofSine]

/-- A trigonometric polynomial is pure cosine if all its sine coefficients vanish. -/
def IsCosineOnly {d : ℕ} (T : TrigPoly d) : Prop :=
  ∀ l : Fin (d + 1), T.sinCoeff l = 0

/-- A trigonometric polynomial is pure sine if all its cosine coefficients vanish. -/
def IsSineOnly {d : ℕ} (T : TrigPoly d) : Prop :=
  ∀ l : Fin (d + 1), T.cosCoeff l = 0

@[simp]
theorem isCosineOnly_ofCosine {d : ℕ} (a : Fin (d + 1) → ℝ) :
    (ofCosine a).IsCosineOnly := fun _ ↦ rfl

@[simp]
theorem isSineOnly_ofSine {d : ℕ} (b : Fin (d + 1) → ℝ) :
    (ofSine b).IsSineOnly := fun _ ↦ rfl

end TrigPoly

end TrigPolyDefs

/-! ### Section 2: Circle Products `P(e^{ix}) * conj(Q(e^{ix}))` -/

section CircleProducts

private lemma complex_exp_I_mul_nat (l : ℕ) (x : ℝ) :
    (Complex.exp ((x : ℂ) * Complex.I)) ^ l =
      Complex.exp (((l : ℝ) * x : ℝ) * Complex.I) := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private lemma complex_eval_map_exp (P : ℝ[X]) {d : ℕ} (hd : P.natDegree ≤ d) (x : ℝ) :
    (P.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I)) =
      ∑ l : Fin (d + 1), (P.coeff l.val : ℂ) * Complex.exp (((l.val : ℝ) * x : ℝ) * Complex.I) := by
  have hdeg : (P.map Complex.ofRealHom).natDegree < d + 1 :=
    Nat.lt_succ_of_le (P.natDegree_map_le.trans hd)
  rw [Polynomial.eval_eq_sum_range' hdeg,
    Fin.sum_univ_eq_sum_range
      (fun l ↦ (P.coeff l : ℂ) * Complex.exp (((l : ℝ) * x : ℝ) * Complex.I))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.coeff_map, Complex.ofRealHom_eq_coe, complex_exp_I_mul_nat]

private lemma complex_conj_eval_map_exp (Q : ℝ[X]) {d : ℕ} (hd : Q.natDegree ≤ d) (x : ℝ) :
    starRingEnd ℂ ((Q.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I))) =
      ∑ s : Fin (d + 1), (Q.coeff s.val : ℂ) *
        Complex.exp (-(((s.val : ℝ) * x : ℝ) * Complex.I)) := by
  rw [complex_eval_map_exp Q hd x, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

/-- Real part of `P(e^{ix}) * conj(Q(e^{ix}))` expanded as a double cosine sum
`∑_{l=0}^d ∑_{s=0}^m p_l q_s cos((l - s) x)`. -/
theorem re_eval_mul_conj_eval_exp (P Q : ℝ[X]) {d m : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ m) (x : ℝ) :
    ((P.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I)) *
      starRingEnd ℂ ((Q.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I)))).re =
      ∑ l : Fin (d + 1), ∑ s : Fin (m + 1),
        P.coeff l.val * Q.coeff s.val * Real.cos (((l.val : ℝ) - (s.val : ℝ)) * x) := by
  rw [complex_eval_map_exp P hP x, complex_conj_eval_map_exp Q hQ x,
    Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hexp : Complex.exp (((l.val : ℝ) * x : ℝ) * Complex.I) *
      Complex.exp (-(((s.val : ℝ) * x : ℝ) * Complex.I)) =
      Complex.exp (((((l.val : ℝ) - (s.val : ℝ)) * x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hterm : ((P.coeff l.val : ℂ) * Complex.exp (((l.val : ℝ) * x : ℝ) * Complex.I)) *
      ((Q.coeff s.val : ℂ) * Complex.exp (-(((s.val : ℝ) * x : ℝ) * Complex.I))) =
      ((P.coeff l.val * Q.coeff s.val : ℝ) : ℂ) *
        Complex.exp (((((l.val : ℝ) - (s.val : ℝ)) * x : ℝ) : ℂ) * Complex.I) := by
    rw [← hexp]; push_cast; ring
  rw [hterm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `P(e^{ix}) * conj(Q(e^{ix}))` expanded as a double sine sum
`∑_{l=0}^d ∑_{s=0}^m p_l q_s sin((l - s) x)`. -/
theorem im_eval_mul_conj_eval_exp (P Q : ℝ[X]) {d m : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ m) (x : ℝ) :
    ((P.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I)) *
      starRingEnd ℂ ((Q.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I)))).im =
      ∑ l : Fin (d + 1), ∑ s : Fin (m + 1),
        P.coeff l.val * Q.coeff s.val * Real.sin (((l.val : ℝ) - (s.val : ℝ)) * x) := by
  rw [complex_eval_map_exp P hP x, complex_conj_eval_map_exp Q hQ x,
    Finset.sum_mul, Complex.im_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hexp : Complex.exp (((l.val : ℝ) * x : ℝ) * Complex.I) *
      Complex.exp (-(((s.val : ℝ) * x : ℝ) * Complex.I)) =
      Complex.exp (((((l.val : ℝ) - (s.val : ℝ)) * x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hterm : ((P.coeff l.val : ℂ) * Complex.exp (((l.val : ℝ) * x : ℝ) * Complex.I)) *
      ((Q.coeff s.val : ℂ) * Complex.exp (-(((s.val : ℝ) * x : ℝ) * Complex.I))) =
      ((P.coeff l.val * Q.coeff s.val : ℝ) : ℂ) *
        Complex.exp (((((l.val : ℝ) - (s.val : ℝ)) * x : ℝ) : ℂ) * Complex.I) := by
    rw [← hexp]; push_cast; ring
  rw [hterm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]

/-- Cosine coefficients obtained by collecting `|l - s| = r` in
`∑_{l=0}^d ∑_{s=0}^m p_l q_s cos((l - s) x)` when `m ≤ d`. -/
def circleProdCosCoeff (P Q : ℝ[X]) (d m : ℕ) (r : Fin (d + 1)) : ℝ :=
  ∑ l : Fin (d + 1), ∑ s : Fin (m + 1),
    if Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) = r.val then P.coeff l.val * Q.coeff s.val else 0

/-- Sine coefficients obtained by collecting `|l - s| = r` with sign `sgn(l - s)` in
`∑_{l=0}^d ∑_{s=0}^m p_l q_s sin((l - s) x)` when `m ≤ d`. -/
def circleProdSinCoeff (P Q : ℝ[X]) (d m : ℕ) (r : Fin (d + 1)) : ℝ :=
  ∑ l : Fin (d + 1), ∑ s : Fin (m + 1),
    if Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) = r.val then
      if s.val ≤ l.val then P.coeff l.val * Q.coeff s.val else -(P.coeff l.val * Q.coeff s.val)
    else 0

/-- For `deg P ≤ d`, `deg Q ≤ m`, and `m ≤ d`, `Re(P(e^{ix}) * conj(Q(e^{ix})))` is represented by
the pure cosine trigonometric polynomial of degree `≤ d` with coefficients `circleProdCosCoeff`. -/
theorem eval_ofCosine_circleProdCosCoeff (P Q : ℝ[X]) {d m : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ m) (hmd : m ≤ d) (x : ℝ) :
    (TrigPoly.ofCosine (circleProdCosCoeff P Q d m)).eval x =
      ((P.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I)) *
        starRingEnd ℂ ((Q.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I)))).re := by
  rw [TrigPoly.eval_ofCosine, re_eval_mul_conj_eval_exp P Q hP hQ x]
  simp_rw [circleProdCosCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have habs_le : Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) ≤ d := by
    have hl : l.val ≤ d := Nat.lt_succ_iff.mp l.isLt
    have hs : s.val ≤ m := Nat.lt_succ_iff.mp s.isLt
    omega
  let r₀ : Fin (d + 1) := ⟨Int.natAbs ((l.val : ℤ) - (s.val : ℤ)), Nat.lt_succ_of_le habs_le⟩
  rw [Finset.sum_eq_single r₀]
  · simp only [r₀, ite_true]
    congr 1
    by_cases hsl : s.val ≤ l.val
    · have hr : (Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) : ℝ) = (l.val : ℝ) - (s.val : ℝ) := by
        have hZ : ((Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) : ℕ) : ℤ) =
          (l.val : ℤ) - (s.val : ℤ) := by
          omega
        exact_mod_cast hZ
      rw [hr]
    · have hr : (Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) : ℝ) = -((l.val : ℝ) - (s.val : ℝ)) := by
        have hZ : (Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) : ℤ) = (s.val : ℤ) - (l.val : ℤ) := by
          omega
        have hR := congrArg (Int.cast (R := ℝ)) hZ
        simpa [sub_eq_add_neg, add_comm] using hR
      rw [hr, neg_mul, Real.cos_neg]
  · intro r _ hne
    have hne' : Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) ≠ r.val := fun h ↦ hne (Fin.ext h.symm)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For `deg P ≤ d`, `deg Q ≤ m`, and `m ≤ d`, `Im(P(e^{ix}) * conj(Q(e^{ix})))` is represented by
the pure sine trigonometric polynomial of degree `≤ d` with coefficients `circleProdSinCoeff`. -/
theorem eval_ofSine_circleProdSinCoeff (P Q : ℝ[X]) {d m : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ m) (hmd : m ≤ d) (x : ℝ) :
    (TrigPoly.ofSine (circleProdSinCoeff P Q d m)).eval x =
      ((P.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I)) *
        starRingEnd ℂ ((Q.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I)))).im := by
  rw [TrigPoly.eval_ofSine, im_eval_mul_conj_eval_exp P Q hP hQ x]
  simp_rw [circleProdSinCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have habs_le : Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) ≤ d := by
    have hl : l.val ≤ d := Nat.lt_succ_iff.mp l.isLt
    have hs : s.val ≤ m := Nat.lt_succ_iff.mp s.isLt
    omega
  let r₀ : Fin (d + 1) := ⟨Int.natAbs ((l.val : ℤ) - (s.val : ℤ)), Nat.lt_succ_of_le habs_le⟩
  rw [Finset.sum_eq_single r₀]
  · simp only [r₀, ite_true]
    by_cases hsl : s.val ≤ l.val
    · simp only [hsl, ite_true]
      congr 1
      have hZ : (Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) : ℤ) = (l.val : ℤ) - (s.val : ℤ) := by omega
      have hR : (Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) : ℝ) = (l.val : ℝ) - (s.val : ℝ) := by
        simpa using congrArg (Int.cast (R := ℝ)) hZ
      rw [hR]
    · simp only [hsl, ite_false]
      have hZ : (Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) : ℤ) = (s.val : ℤ) - (l.val : ℤ) := by omega
      have hR := congrArg (Int.cast (R := ℝ)) hZ
      have hr : (Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) : ℝ) = -((l.val : ℝ) - (s.val : ℝ)) := by
        simpa [sub_eq_add_neg, add_comm] using hR
      have hneg : -(((l.val : ℝ) - (s.val : ℝ))) * x = -(((l.val : ℝ) - (s.val : ℝ)) * x) := by ring
      rw [hr, hneg, Real.sin_neg]
      ring
  · intro r _ hne
    have hne' : Int.natAbs ((l.val : ℤ) - (s.val : ℤ)) ≠ r.val := fun h ↦ hne (Fin.ext h.symm)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Special case `P = Q`: for `Q ∈ ℝ[X]` with `deg Q ≤ m`,
`Q(e^{ix}) * conj(Q(e^{ix}))` is a real pure cosine trigonometric polynomial of degree `≤ m`,
equal as a complex number to
`((TrigPoly.ofCosine (circleProdCosCoeff Q Q m m)).eval x : ℂ)`. -/
theorem eval_mul_conj_self_exp (Q : ℝ[X]) {m : ℕ} (hQ : Q.natDegree ≤ m) (x : ℝ) :
    (Q.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I)) *
      starRingEnd ℂ ((Q.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I))) =
      ((TrigPoly.ofCosine (circleProdCosCoeff Q Q m m)).eval x : ℂ) := by
  have him : ((Q.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I)) *
      starRingEnd ℂ ((Q.map Complex.ofRealHom).eval
        (Complex.exp ((x : ℂ) * Complex.I)))).im = 0 := by
    rw [Complex.mul_conj]
    simp
  apply Complex.ext
  · rw [Complex.ofReal_re, eval_ofCosine_circleProdCosCoeff Q Q hQ hQ le_rfl x]
  · rw [Complex.ofReal_im, him]

/-- Exact real part of `u / v` via multiplication by `conj v`:
`Re(u / v) = Re(u * conj v) / Re(v * conj v)`. -/
theorem re_div_eq_re_mul_conj_div (u v : ℂ) :
    (u / v).re = (u * starRingEnd ℂ v).re / (v * starRingEnd ℂ v).re := by
  rw [Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_conj]
  simp only [Complex.normSq_apply, Complex.ofReal_re]
  ring

/-- Exact imaginary part of `u / v` via multiplication by `conj v`:
`Im(u / v) = Im(u * conj v) / Re(v * conj v)`. -/
theorem im_div_eq_im_mul_conj_div (u v : ℂ) :
    (u / v).im = (u * starRingEnd ℂ v).im / (v * starRingEnd ℂ v).re := by
  rw [Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.mul_conj]
  simp only [Complex.normSq_apply, Complex.ofReal_re]
  ring

end CircleProducts

/-! ### Section 3: Chebyshev Transfer under `x ↦ arccos x` -/

section ChebyshevTransfer

/-- Exact trigonometric identity for Chebyshev polynomials of the first kind on `[-1, 1]`:
`cos (l * arccos x) = (T ℝ l).eval x` for all `x ∈ [-1, 1]` and `l : ℕ`. -/
theorem cos_nat_mul_arccos (l : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.cos ((l : ℝ) * Real.arccos x) = (Polynomial.Chebyshev.T ℝ (l : ℤ)).eval x := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  have h := Polynomial.Chebyshev.T_real_cos (Real.arccos x) (l : ℤ)
  rw [hcos] at h
  simpa using h.symm

/-- Exact trigonometric identity for Chebyshev polynomials of the second kind on `[-1, 1]`:
for `l ≥ 1` and `x ∈ [-1, 1]`,
`sin (l * arccos x) = √(1 - x^2) * (U ℝ (l - 1)).eval x`.
Under the shifted indexing $U_l^{\mathrm{shifted}}(x) = \sin(l \arccos x) / \sqrt{1 - x^2}$,
this identifies $U_l^{\mathrm{shifted}}$ with `Polynomial.Chebyshev.U ℝ ((l - 1 : ℕ) : ℤ)`. -/
theorem sin_nat_mul_arccos_eq_sqrt_mul_U {l : ℕ} (hl : 1 ≤ l) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sin ((l : ℝ) * Real.arccos x) =
      Real.sqrt (1 - x ^ 2) * (Polynomial.Chebyshev.U ℝ ((l - 1 : ℕ) : ℤ)).eval x := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  have hsin : Real.sin (Real.arccos x) = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  have h := Polynomial.Chebyshev.U_real_cos (Real.arccos x) ((l - 1 : ℕ) : ℤ)
  rw [hcos, hsin] at h
  have harg : ((((l - 1 : ℕ) : ℤ) : ℝ) + 1) = (l : ℝ) := by
    have : l - 1 + 1 = l := Nat.sub_add_cancel hl
    have : ((l - 1 : ℕ) : ℝ) + 1 = (l : ℝ) := by exact_mod_cast this
    simpa using this
  rw [harg] at h
  rw [← h, mul_comm]

/-- For `x ∈ (-1, 1)` and `l ≥ 1`,
`sin (l * arccos x) / √(1 - x^2) = (U ℝ (l - 1)).eval x`. -/
theorem sin_nat_mul_arccos_div_sqrt {l : ℕ} (hl : 1 ≤ l) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.sin ((l : ℝ) * Real.arccos x) / Real.sqrt (1 - x ^ 2) =
      (Polynomial.Chebyshev.U ℝ ((l - 1 : ℕ) : ℤ)).eval x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [sin_nat_mul_arccos_eq_sqrt_mul_U hl ⟨hx.1.le, hx.2.le⟩, mul_div_cancel_left₀ _ hsq]

/-- Uniform bound for Chebyshev polynomials of the first kind on `[-1, 1]`:
`|(T ℝ l).eval x| ≤ 1`. -/
theorem abs_eval_chebyshevT_le (l : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ (l : ℤ)).eval x| ≤ 1 := by
  rw [← cos_nat_mul_arccos l hx]
  exact Real.abs_cos_le_one _

private lemma abs_sin_nat_mul_le (k : ℕ) (θ : ℝ) :
    |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * |Real.sin θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have harg : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
    rw [harg, Real.sin_add]
    calc
      |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ|
          ≤ |Real.sin ((k : ℝ) * θ) * Real.cos θ| +
              |Real.cos ((k : ℝ) * θ) * Real.sin θ| := abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| +
            |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := by rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((k : ℝ) * θ)| * 1 + 1 * |Real.sin θ| :=
            add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ ≤ (k : ℝ) * |Real.sin θ| + |Real.sin θ| := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * |Real.sin θ| := by push_cast; ring

private lemma eval_U_one_nat (k : ℕ) :
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval 1 = (k : ℝ) + 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [Polynomial.Chebyshev.U_zero]
    | 1 => norm_num [Polynomial.Chebyshev.U_one]
    | k + 2 =>
      have hrec : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      rw [hrec, Polynomial.Chebyshev.U_add_two]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have h1' : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [h1'] at h1
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, h1, h0]
      push_cast
      ring

private lemma eval_U_neg_one_nat (k : ℕ) :
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (-1) = (-1 : ℝ) ^ k * ((k : ℝ) + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [Polynomial.Chebyshev.U_zero]
    | 1 => norm_num [Polynomial.Chebyshev.U_one]
    | k + 2 =>
      have hrec : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      rw [hrec, Polynomial.Chebyshev.U_add_two]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have h1' : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [h1'] at h1
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, h1, h0]
      push_cast
      ring

/-- Uniform bound for Chebyshev polynomials of the second kind on `[-1, 1]`:
`|(U ℝ k).eval x| ≤ k + 1` for all `k : ℕ` and `x ∈ [-1, 1]`. -/
theorem abs_eval_chebyshevU_le (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x| ≤ (k : ℝ) + 1 := by
  by_cases hx1 : x = 1
  · subst hx1
    rw [eval_U_one_nat]
    have hnn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    simp [abs_of_nonneg hnn]
  · by_cases hxm1 : x = -1
    · subst hxm1
      rw [eval_U_neg_one_nat]
      have hnn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      simp [abs_mul, abs_of_nonneg hnn]
    · have hioo : x ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hxm1), lt_of_le_of_ne hx.2 hx1⟩
      have hpos : 0 < 1 - x ^ 2 := by nlinarith [hioo.1, hioo.2]
      have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hpos
      have hdiv := sin_nat_mul_arccos_div_sqrt (l := k + 1) (Nat.succ_pos k) hioo
      simp only [Nat.add_sub_cancel] at hdiv
      rw [← hdiv, abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
      have hsin : |Real.sin (Real.arccos x)| = Real.sqrt (1 - x ^ 2) := by
        rw [Real.sin_arccos, abs_of_pos hsq_pos]
      simpa [hsin] using abs_sin_nat_mul_le (k + 1) (Real.arccos x)

/-- Algebraic polynomial in the first-kind Chebyshev basis associated with cosine coefficients
`a : Fin (d + 1) → ℝ`: `∑_{l=0}^d a_l T_l(X)`. -/
noncomputable def chebyshevFirstPoly {d : ℕ} (a : Fin (d + 1) → ℝ) : ℝ[X] :=
  ∑ l : Fin (d + 1), Polynomial.C (a l) * Polynomial.Chebyshev.T ℝ (l.val : ℤ)

/-- The degree of `chebyshevFirstPoly a` is at most `d`. -/
theorem natDegree_chebyshevFirstPoly_le {d : ℕ} (a : Fin (d + 1) → ℝ) :
    (chebyshevFirstPoly a).natDegree ≤ d := by
  unfold chebyshevFirstPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun l _ ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hdeg : (Polynomial.Chebyshev.T ℝ (l.val : ℤ)).natDegree ≤ l.val := by
    rw [Polynomial.Chebyshev.natDegree_T]
    simp
  exact hdeg.trans (Nat.lt_succ_iff.mp l.isLt)

private lemma eval_finset_sum_real {ι : Type*} (s : Finset ι) (g : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x :=
  map_sum (Polynomial.evalRingHom x) g s

/-- Evaluation of `chebyshevFirstPoly a` on `x ∈ [-1, 1]` equals
`(TrigPoly.ofCosine a).eval (arccos x)`. -/
theorem eval_chebyshevFirstPoly {d : ℕ} (a : Fin (d + 1) → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (chebyshevFirstPoly a).eval x = (TrigPoly.ofCosine a).eval (Real.arccos x) := by
  rw [chebyshevFirstPoly, eval_finset_sum_real, TrigPoly.eval_ofCosine]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, cos_nat_mul_arccos l.val hx]

/-- Algebraic polynomial in the second-kind Chebyshev basis associated with sine coefficients
`b : Fin (d + 1) → ℝ`: `∑_{l=1}^d b_l U_{l-1}(X)` (so `deg ≤ d - 1 ≤ d`). -/
noncomputable def chebyshevSecondPoly {d : ℕ} (b : Fin (d + 1) → ℝ) : ℝ[X] :=
  ∑ l : Fin (d + 1),
    if l.val = 0 then 0 else Polynomial.C (b l) * Polynomial.Chebyshev.U ℝ ((l.val - 1 : ℕ) : ℤ)

/-- The degree of `chebyshevSecondPoly b` is at most `d` (in fact at most `d - 1`). -/
theorem natDegree_chebyshevSecondPoly_le {d : ℕ} (b : Fin (d + 1) → ℝ) :
    (chebyshevSecondPoly b).natDegree ≤ d := by
  unfold chebyshevSecondPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun l _ ↦ ?_⟩
  dsimp only [Function.comp_apply]
  split_ifs with hl0
  · simp
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have hdeg : (Polynomial.Chebyshev.U ℝ ((l.val - 1 : ℕ) : ℤ)).natDegree ≤ l.val - 1 := by
      rw [Polynomial.Chebyshev.natDegree_U_natCast]
    have hl : l.val ≤ d := Nat.lt_succ_iff.mp l.isLt
    omega

/-- Stronger degree bound for `chebyshevSecondPoly b`: its degree is at most `d - 1`. -/
theorem natDegree_chebyshevSecondPoly_le_pred {d : ℕ} (b : Fin (d + 1) → ℝ) :
    (chebyshevSecondPoly b).natDegree ≤ d - 1 := by
  unfold chebyshevSecondPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun l _ ↦ ?_⟩
  dsimp only [Function.comp_apply]
  split_ifs with hl0
  · simp
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have hdeg : (Polynomial.Chebyshev.U ℝ ((l.val - 1 : ℕ) : ℤ)).natDegree ≤ l.val - 1 := by
      rw [Polynomial.Chebyshev.natDegree_U_natCast]
    have hl : l.val ≤ d := Nat.lt_succ_iff.mp l.isLt
    omega

/-- Exact identity on all of `[-1, 1]`:
`√(1 - x^2) * (chebyshevSecondPoly b).eval x = (TrigPoly.ofSine b).eval (arccos x)`. -/
theorem sqrt_mul_eval_chebyshevSecondPoly {d : ℕ} (b : Fin (d + 1) → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (1 - x ^ 2) * (chebyshevSecondPoly b).eval x =
      (TrigPoly.ofSine b).eval (Real.arccos x) := by
  rw [chebyshevSecondPoly, eval_finset_sum_real, Finset.mul_sum, TrigPoly.eval_ofSine]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl0 : l.val = 0
  · simp [hl0]
  · simp only [hl0, ite_false, Polynomial.eval_mul, Polynomial.eval_C]
    have h1 : 1 ≤ l.val := Nat.pos_of_ne_zero hl0
    rw [sin_nat_mul_arccos_eq_sqrt_mul_U h1 hx]
    ring

/-- On the open interval `(-1, 1)`,
`(chebyshevSecondPoly b).eval x = (TrigPoly.ofSine b).eval (arccos x) / √(1 - x^2)`. -/
theorem eval_chebyshevSecondPoly {d : ℕ} (b : Fin (d + 1) → ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (chebyshevSecondPoly b).eval x =
      (TrigPoly.ofSine b).eval (Real.arccos x) / Real.sqrt (1 - x ^ 2) := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [← sqrt_mul_eval_chebyshevSecondPoly b ⟨hx.1.le, hx.2.le⟩, mul_div_cancel_left₀ _ hsq]

end ChebyshevTransfer

end Real
