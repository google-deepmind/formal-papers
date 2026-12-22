module

public import PaperLib.NumericalAnalysis.Approximation.UnitaryRational.Equioscillation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Degree-Bounded Bézout Solver and Cayley Rational Perturbations

This module constructs small degree-preserving perturbations of imaginary-axis unitary rational
functions via Cayley real-polynomial pairs and a degree-bounded Bézout solver:

* `RatFunc.exists_bezout_natDegree_le`: degree-bounded Bézout equation `A * V - B * U = Q` for
  coprime real polynomials `A, B` of degrees at most `d ≤ n` and `deg Q ≤ n + d`.
* `RatFunc.isImagUnitary_poly_div_of_paraConj` and `RatFunc.eval_poly_div_of_isImagUnitary`:
  algebraic unitarity and pointwise evaluation on `iℝ` for polynomial quotients.
* `RatFunc.cayleyRealPoly`, `RatFunc.cayleyRealRat`: canonical Cayley rational construction from
  a phase `θ` and real polynomial pair `(A, B)`.
* `RatFunc.exists_cayleyRealRat_phase_perturb`: exact phase shift
  `g_ε(x) - g(x) = 2 * arctan (ε * Q(x) / D_ε(x))` on `[-1, 1]` for small `ε`.
* `RatFunc.exists_unitaryRatSet_imagUniformError_lt_of_separating`: existence of a strictly better
  unitary approximant in `unitaryRatSet n` whenever a polynomial `Q` of degree `≤ n + deg r.num`
  separates the extremal signs of `g(x) - ω x` on `[-1, 1]`.

## References

* Tobias Jawecki, *Computing the unitary best approximant to the exponential function*,
  arXiv:2504.10062 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Real

namespace RatFunc

/-! ### Degree-Bounded Bézout Solver -/

private lemma exists_bezout_natDegree_le_of_pos_right {n d : ℕ} (hd : 0 < d) {A B Q : ℝ[X]}
    (hAd : A.natDegree ≤ d) (hBd : B.natDegree = d) (hdn : d ≤ n)
    (hQ : Q.natDegree ≤ n + d) (hcop : IsCoprime A B) :
    ∃ U V : ℝ[X], U.natDegree ≤ n ∧ V.natDegree ≤ n ∧ A * V - B * U = Q := by
  have hBd_ne : B.natDegree ≠ 0 := by omega
  have hB_ne : B ≠ 0 := fun h0 ↦ hBd_ne (by rw [h0, Polynomial.natDegree_zero])
  obtain ⟨u₀, v₀, huv⟩ := hcop
  set V₀ : ℝ[X] := u₀ * Q
  set U₀ : ℝ[X] := -(v₀ * Q)
  have hbez0 : A * V₀ - B * U₀ = Q := by
    calc A * V₀ - B * U₀ = (u₀ * A + v₀ * B) * Q := by dsimp [V₀, U₀]; ring
      _ = 1 * Q := by rw [huv]
      _ = Q := one_mul Q
  set K : ℝ[X] := V₀ / B
  set V : ℝ[X] := V₀ % B
  set U : ℝ[X] := U₀ - A * K
  have hV₀_eq : B * K + V = V₀ := EuclideanDomain.div_add_mod V₀ B
  have hbez : A * V - B * U = Q := by
    have hV : V = V₀ - B * K := eq_sub_of_add_eq' hV₀_eq
    calc A * V - B * U = A * (V₀ - B * K) - B * (U₀ - A * K) := by rw [hV]
      _ = A * V₀ - B * U₀ := by ring
      _ = Q := hbez0
  have hV_deg : V.natDegree ≤ d :=
    (Polynomial.natDegree_mod_lt V₀ hBd_ne).le.trans_eq hBd
  have hBU_eq : B * U = A * V - Q := by linear_combination -hbez
  have hBU_deg : (B * U).natDegree ≤ n + d := by
    rw [hBU_eq]
    have hAV_deg : (A * V).natDegree ≤ n + d := (Polynomial.natDegree_mul_le).trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hAV_deg hQ)
  have hU_deg : U.natDegree ≤ n := by
    by_cases hU0 : U = 0
    · rw [hU0, Polynomial.natDegree_zero]; exact Nat.zero_le n
    · have hmul := Polynomial.natDegree_mul hB_ne hU0
      omega
  exact ⟨U, V, hU_deg, hV_deg.trans hdn, hbez⟩

/-- **Degree-bounded Bézout solver**: if `A, B : ℝ[X]` are coprime of degrees at most `d ≤ n`
with at least one achieving degree `d`, and `Q : ℝ[X]` has degree at most `n + d`, then there exist
`U, V : ℝ[X]` of degrees at most `n` such that `A * V - B * U = Q`. -/
theorem exists_bezout_natDegree_le {n d : ℕ} {A B Q : ℝ[X]}
    (hcop : IsCoprime A B) (hAd : A.natDegree ≤ d) (hBd : B.natDegree ≤ d)
    (hAB : A.natDegree = d ∨ B.natDegree = d) (hdn : d ≤ n) (hQ : Q.natDegree ≤ n + d) :
    ∃ U V : ℝ[X], U.natDegree ≤ n ∧ V.natDegree ≤ n ∧ A * V - B * U = Q := by
  by_cases hd0 : d = 0
  · rw [hd0] at hAd hBd hQ
    set a : ℝ := A.coeff 0
    set b : ℝ := B.coeff 0
    have hA0 : A = Polynomial.C a :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hAd)
    have hB0 : B = Polynomial.C b :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hBd)
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · exfalso
        have hAz : A = 0 := by rw [hA0, ha, map_zero]
        have hBz : B = 0 := by rw [hB0, hb, map_zero]
        obtain ⟨u, v, huv⟩ := hcop
        simp [hAz, hBz] at huv
      · refine ⟨-(Polynomial.C b⁻¹ * Q), 0, ?_, ?_, ?_⟩
        · rw [Polynomial.natDegree_neg]
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
        · simp
        · rw [mul_zero, zero_sub, mul_neg, neg_neg, hB0, ← mul_assoc, ← map_mul,
            mul_inv_cancel₀ hb, map_one, one_mul]
    · refine ⟨0, Polynomial.C a⁻¹ * Q, ?_, ?_, ?_⟩
      · simp
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
      · rw [mul_zero, sub_zero, hA0, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    rcases hAB with hAe | hBe
    · obtain ⟨U', V', hU', hV', hbez'⟩ := exists_bezout_natDegree_le_of_pos_right hd_pos
        hBd hAe hdn (by rwa [Polynomial.natDegree_neg]) hcop.symm
      refine ⟨V', U', hV', hU', ?_⟩
      linear_combination -hbez'
    · exact exists_bezout_natDegree_le_of_pos_right hd_pos hAd hBe hdn hQ hcop

/-! ### Algebraic Unitarity and Cayley Real-Pair Construction -/

/-- Algebraic paraconjugate criterion for polynomial quotients: if `q ≠ 0` and
`p * paraConj p = q * paraConj q`, then `algebraMap p / algebraMap q` is imaginary-axis unitary. -/
theorem isImagUnitary_poly_div_of_paraConj {p q : ℂ[X]} (hq0 : q ≠ 0)
    (heq : p * Polynomial.paraConj p = q * Polynomial.paraConj q) :
    (algebraMap ℂ[X] ℂ⟮X⟯ p / algebraMap ℂ[X] ℂ⟮X⟯ q).IsImagUnitary := by
  set r : RatFunc ℂ := algebraMap ℂ[X] ℂ⟮X⟯ p / algebraMap ℂ[X] ℂ⟮X⟯ q
  have hcross : r.num * q = p * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr rfl
  have hpara : Polynomial.paraConj r.num * Polynomial.paraConj q =
      Polynomial.paraConj p * Polynomial.paraConj r.denom := by
    rw [← map_mul, ← map_mul, hcross]
  have hmul : (r.num * Polynomial.paraConj r.num) * (q * Polynomial.paraConj q) =
      (r.denom * Polynomial.paraConj r.denom) * (q * Polynomial.paraConj q) := by
    calc (r.num * Polynomial.paraConj r.num) * (q * Polynomial.paraConj q)
        = (r.num * q) * (Polynomial.paraConj r.num * Polynomial.paraConj q) := by ring
      _ = (p * r.denom) * (Polynomial.paraConj p * Polynomial.paraConj r.denom) := by
          rw [hcross, hpara]
      _ = (r.denom * Polynomial.paraConj r.denom) * (p * Polynomial.paraConj p) := by ring
      _ = (r.denom * Polynomial.paraConj r.denom) * (q * Polynomial.paraConj q) := by rw [heq]
  have hqp0 : q * Polynomial.paraConj q ≠ 0 :=
    mul_ne_zero hq0 (mt Polynomial.paraConj_eq_zero_iff.mp hq0)
  exact isImagUnitary_iff_paraConj.mpr (mul_right_cancel₀ hqp0 hmul)

/-- Pointwise evaluation of an imaginary-axis unitary polynomial quotient
`algebraMap p / algebraMap q` at any point `i * x` where `q.eval (i * x) ≠ 0`. -/
theorem eval_poly_div_of_isImagUnitary {p q : ℂ[X]} (hq0 : q ≠ 0)
    (hu : (algebraMap ℂ[X] ℂ⟮X⟯ p / algebraMap ℂ[X] ℂ⟮X⟯ q).IsImagUnitary)
    {x : ℝ} (hqx : q.eval (Complex.I * x) ≠ 0) :
    (algebraMap ℂ[X] ℂ⟮X⟯ p / algebraMap ℂ[X] ℂ⟮X⟯ q).eval (RingHom.id ℂ) (Complex.I * x) =
      p.eval (Complex.I * x) / q.eval (Complex.I * x) := by
  set r : RatFunc ℂ := algebraMap ℂ[X] ℂ⟮X⟯ p / algebraMap ℂ[X] ℂ⟮X⟯ q
  have hcross : r.num * q = p * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr rfl
  have hev := congrArg (fun f : ℂ[X] ↦ f.eval (Complex.I * x)) hcross
  simp only [Polynomial.eval_mul] at hev
  rw [r.eval_imag_eq x]
  exact (div_eq_div_iff (hu.denom_eval_imag_ne_zero x) hqx).mpr hev

/-- Complex polynomial associated to a real polynomial pair `(A, B)`, satisfying
`P(i x) = A(x) + i B(x)` for all `x : ℝ`. -/
noncomputable def cayleyRealPoly (A B : ℝ[X]) : ℂ[X] :=
  (A.map Complex.ofRealHom + Polynomial.C Complex.I * B.map Complex.ofRealHom).comp
    (Polynomial.C (-Complex.I) * Polynomial.X)

/-- Definitional unfolding of `RatFunc.cayleyRealPoly`. -/
theorem cayleyRealPoly_def (A B : ℝ[X]) :
    cayleyRealPoly A B =
      (A.map Complex.ofRealHom + Polynomial.C Complex.I * B.map Complex.ofRealHom).comp
        (Polynomial.C (-Complex.I) * Polynomial.X) := by rfl

/-- Normalization `cayleyRealPoly 1 0 = 1`. -/
@[simp]
theorem cayleyRealPoly_one_zero : cayleyRealPoly 1 0 = 1 := by
  simp [cayleyRealPoly_def]

/-- Imaginary-axis evaluation of `RatFunc.cayleyRealPoly A B`. -/
@[simp]
theorem cayleyRealPoly_eval_imag (A B : ℝ[X]) (x : ℝ) :
    (cayleyRealPoly A B).eval (Complex.I * x) =
      ((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ) := by
  have harg : (Polynomial.C (-Complex.I) * Polynomial.X).eval (Complex.I * (x : ℂ)) = (x : ℂ) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    calc (-Complex.I) * (Complex.I * (x : ℂ)) = (-Complex.I * Complex.I) * (x : ℂ) := by ring
      _ = (x : ℂ) := by simp
  have hev_real : ∀ f : ℝ[X], (f.map Complex.ofRealHom).eval (x : ℂ) = ((f.eval x : ℝ) : ℂ) :=
    fun f ↦ by
      rw [Polynomial.eval_map]
      change f.eval₂ Complex.ofRealHom (Complex.ofRealHom x) = Complex.ofRealHom (f.eval x)
      exact (Polynomial.hom_eval₂ f (RingHom.id ℝ) Complex.ofRealHom x).symm
  rw [cayleyRealPoly_def, Polynomial.eval_comp, harg, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, hev_real A, hev_real B]

/-- Degree bound for `RatFunc.cayleyRealPoly A B`. -/
theorem natDegree_cayleyRealPoly_le (A B : ℝ[X]) :
    (cayleyRealPoly A B).natDegree ≤ max A.natDegree B.natDegree := by
  rw [cayleyRealPoly_def, Polynomial.natDegree_comp,
    Polynomial.natDegree_C_mul (neg_ne_zero.mpr Complex.I_ne_zero), Polynomial.natDegree_X, mul_one]
  refine (Polynomial.natDegree_add_le _ _).trans
    (max_le (Polynomial.natDegree_map_le.trans (le_max_left _ _)) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_map_le.trans (le_max_right _ _))

/-- Cayley unitary rational function associated to phase `θ` and real polynomial pair `(A, B)`:
`exp (i θ) * cayleyRealPoly A B / paraConj (cayleyRealPoly A B)`. -/
noncomputable def cayleyRealRat (θ : ℝ) (A B : ℝ[X]) : RatFunc ℂ :=
  algebraMap ℂ[X] ℂ⟮X⟯ (Polynomial.C (Complex.exp (Complex.I * θ)) * cayleyRealPoly A B) /
    algebraMap ℂ[X] ℂ⟮X⟯ (Polynomial.paraConj (cayleyRealPoly A B))

/-- Definitional unfolding of `RatFunc.cayleyRealRat`. -/
theorem cayleyRealRat_def (θ : ℝ) (A B : ℝ[X]) :
    cayleyRealRat θ A B =
      algebraMap ℂ[X] ℂ⟮X⟯ (Polynomial.C (Complex.exp (Complex.I * θ)) * cayleyRealPoly A B) /
        algebraMap ℂ[X] ℂ⟮X⟯ (Polynomial.paraConj (cayleyRealPoly A B)) := by rfl

/-- Normalization `cayleyRealRat 0 1 0 = 1`. -/
@[simp]
theorem cayleyRealRat_zero_one_zero : cayleyRealRat 0 1 0 = 1 := by
  simp [cayleyRealRat_def]

private lemma ofReal_add_I_mul_ne_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    ((a : ℂ) + Complex.I * (b : ℂ)) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re, Complex.add_im,
    Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre him
  exact h (by rw [hre, him]; norm_num)

private lemma ofReal_sub_I_mul_ne_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    ((a : ℂ) - Complex.I * (b : ℂ)) ≠ 0 := by
  have h1 : a ^ 2 + (-b) ^ 2 ≠ 0 := by simpa using h
  simpa [sub_eq_add_neg, neg_mul] using ofReal_add_I_mul_ne_zero h1

private lemma cayleyRealPoly_ne_zero_of_exists {A B : ℝ[X]}
    (h : ∃ x : ℝ, A.eval x ^ 2 + B.eval x ^ 2 ≠ 0) : cayleyRealPoly A B ≠ 0 := by
  obtain ⟨x, hx⟩ := h
  intro h0
  have hev := congrArg (fun f : ℂ[X] ↦ f.eval (Complex.I * x)) h0
  rw [cayleyRealPoly_eval_imag, Polynomial.eval_zero] at hev
  exact ofReal_add_I_mul_ne_zero hx hev

private lemma paraConj_exp_mul_cayleyRealPoly (θ : ℝ) (P : ℂ[X]) :
    (Polynomial.C (Complex.exp (Complex.I * θ)) * P) *
      Polynomial.paraConj (Polynomial.C (Complex.exp (Complex.I * θ)) * P) =
      Polynomial.paraConj P * Polynomial.paraConj (Polynomial.paraConj P) := by
  rw [map_mul, Polynomial.paraConj_C, Polynomial.paraConj_paraConj]
  have hunit : Complex.exp (Complex.I * θ) * star (Complex.exp (Complex.I * θ)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', Complex.norm_exp_I_mul_ofReal]
    norm_num
  calc (Polynomial.C (Complex.exp (Complex.I * θ)) * P) *
        (Polynomial.C (star (Complex.exp (Complex.I * θ))) * Polynomial.paraConj P)
      = Polynomial.C (Complex.exp (Complex.I * θ) * star (Complex.exp (Complex.I * θ))) *
          (P * Polynomial.paraConj P) := by rw [map_mul]; ring
    _ = Polynomial.paraConj P * P := by rw [hunit, map_one, one_mul, mul_comm]

/-- Membership `cayleyRealRat θ A B ∈ unitaryRatSet n` whenever `A, B` have degree at most `n`
and do not vanish identically together on `ℝ`. -/
theorem cayleyRealRat_mem_unitaryRatSet {n : ℕ} (θ : ℝ) {A B : ℝ[X]}
    (hAd : A.natDegree ≤ n) (hBd : B.natDegree ≤ n)
    (hne : ∃ x : ℝ, A.eval x ^ 2 + B.eval x ^ 2 ≠ 0) :
    cayleyRealRat θ A B ∈ unitaryRatSet n := by
  set P : ℂ[X] := cayleyRealPoly A B
  have hP0 : P ≠ 0 := cayleyRealPoly_ne_zero_of_exists hne
  have hQ0 : Polynomial.paraConj P ≠ 0 := mt Polynomial.paraConj_eq_zero_iff.mp hP0
  have hu := isImagUnitary_poly_div_of_paraConj hQ0 (paraConj_exp_mul_cayleyRealPoly θ P)
  have hP_deg : (Polynomial.C (Complex.exp (Complex.I * θ)) * P).natDegree ≤ n :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((natDegree_cayleyRealPoly_le A B).trans (max_le hAd hBd))
  have hQ_deg : (Polynomial.paraConj P).natDegree ≤ n := by
    rw [Polynomial.natDegree_paraConj]
    exact (natDegree_cayleyRealPoly_le A B).trans (max_le hAd hBd)
  rw [cayleyRealRat_def]
  exact mem_unitaryRatSet_of_poly_div hP_deg hQ_deg hQ0 hu

/-- Imaginary-axis evaluation of `RatFunc.cayleyRealRat θ A B` at any `x` with
`A(x)^2 + B(x)^2 ≠ 0`. -/
theorem cayleyRealRat_eval_imag (θ : ℝ) {A B : ℝ[X]} {x : ℝ}
    (hx : A.eval x ^ 2 + B.eval x ^ 2 ≠ 0) :
    (cayleyRealRat θ A B).eval (RingHom.id ℂ) (Complex.I * x) =
      Complex.exp (Complex.I * θ) *
        ((((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) /
          (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ))) := by
  set P : ℂ[X] := cayleyRealPoly A B
  have hP0 : P ≠ 0 := cayleyRealPoly_ne_zero_of_exists ⟨x, hx⟩
  have hQ0 : Polynomial.paraConj P ≠ 0 := mt Polynomial.paraConj_eq_zero_iff.mp hP0
  have hQx : (Polynomial.paraConj P).eval (Complex.I * x) ≠ 0 := by
    rw [Polynomial.eval_paraConj_I_mul]
    simp only [P, cayleyRealPoly_eval_imag, Complex.star_def, map_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    rw [neg_mul, ← sub_eq_add_neg]
    exact ofReal_sub_I_mul_ne_zero hx
  have hu : (cayleyRealRat θ A B).IsImagUnitary := by
    rw [cayleyRealRat_def]
    exact isImagUnitary_poly_div_of_paraConj hQ0 (paraConj_exp_mul_cayleyRealPoly θ P)
  rw [cayleyRealRat_def] at hu ⊢
  rw [eval_poly_div_of_isImagUnitary hQ0 hu hQx, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_paraConj_I_mul]
  simp only [P, cayleyRealPoly_eval_imag, Complex.star_def, map_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  ring

/-! ### Phase-Shift Formula and Directional Improvement -/

private lemma complex_exp_two_mul_arctan (t : ℝ) :
    Complex.exp (Complex.I * (2 * Real.arctan t)) =
      ((1 : ℂ) + Complex.I * t) / ((1 : ℂ) - Complex.I * t) := by
  set s : ℝ := Real.sqrt (1 + t ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hsqrt_c : ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) ≠ 0 := hs_c
  have hexp_pos : (s : ℂ) * Complex.exp (Complex.I * Real.arctan t) = (1 : ℂ) + Complex.I * t := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arctan, Real.sin_arctan]
    dsimp [s]
    push_cast
    field_simp [hsqrt_c]
  have hexp_neg : (s : ℂ) * Complex.exp (-(Complex.I * Real.arctan t)) =
      (1 : ℂ) - Complex.I * t := by
    rw [show -(Complex.I * (Real.arctan t : ℂ)) = ((-Real.arctan t : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
    dsimp [s]
    push_cast
    field_simp [hsqrt_c]
    ring
  rw [← hexp_pos, ← hexp_neg, mul_div_mul_left _ _ hs_c, ← Complex.exp_sub]
  congr 1
  ring

private lemma abs_arctan_le_abs (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → Real.arctan y ≤ y := fun y hy ↦ by
    have hmv := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Ici (0 : ℝ))
      Real.continuous_arctan.continuousOn
      (fun z _ ↦ (Real.differentiableAt_arctan z).differentiableWithinAt)
      (fun z _ ↦ by
        rw [Real.deriv_arctan]
        exact div_le_one_of_le₀ (by linarith [sq_nonneg z]) (by positivity))
      0 (Set.mem_Ici.mpr le_rfl) y (Set.mem_Ici.mpr hy) hy
    simpa using hmv
  rcases le_total 0 t with ht | ht
  · have harc_nn : 0 ≤ Real.arctan t := Real.arctan_zero ▸ Real.arctan_mono ht
    rw [abs_of_nonneg harc_nn, abs_of_nonneg ht]
    exact hnonneg t ht
  · have harc_np : Real.arctan t ≤ 0 := Real.arctan_zero ▸ Real.arctan_mono ht
    have ht' : 0 ≤ -t := neg_nonneg.mpr ht
    rw [abs_of_nonpos harc_np, abs_of_nonpos ht, ← Real.arctan_neg]
    exact hnonneg (-t) ht'

private lemma continuousOn_eq_zero_of_exp_I_mul_eq_one_Icc {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (hf0 : f 0 = 0)
    (hf_exp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * f x) = 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : f x = 0 := by
  by_contra hnz
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hf_exp x hx)
  rw [show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
    Complex.I * ((2 * Real.pi * k : ℝ) : ℂ) by push_cast; ring] at hk
  have hfk : f x = 2 * Real.pi * k := Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hk)
  have hk_ne : k ≠ 0 := fun h0 ↦ hnz (by rw [hfk, h0, Int.cast_zero, mul_zero])
  have hsub : Set.uIcc 0 x ⊆ Set.Icc (-1 : ℝ) 1 := Set.uIcc_subset_Icc (by norm_num) hx
  rcases Int.lt_trichotomy k 0 with hk_neg | h0 | hk_pos
  · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
    have hfx_le : f x ≤ -Real.pi := by nlinarith [Real.pi_pos]
    obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc (a := 0) (b := x) (hf_cont.mono hsub)
      (Set.mem_uIcc.mpr (Or.inr ⟨hfx_le, by linarith [Real.pi_pos]⟩))
    have hexp := hf_exp t (hsub ht)
    rw [hft, Complex.ofReal_neg, mul_neg, mul_comm Complex.I _, Complex.exp_neg,
      Complex.exp_pi_mul_I] at hexp
    norm_num at hexp
  · exact absurd h0 hk_ne
  · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    have hfx_ge : Real.pi ≤ f x := by nlinarith [Real.pi_pos]
    obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc (a := 0) (b := x) (hf_cont.mono hsub)
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], hfx_ge⟩))
    have hexp := hf_exp t (hsub ht)
    rw [hft, mul_comm Complex.I _, Complex.exp_pi_mul_I] at hexp
    norm_num at hexp

private lemma abs_sin_half_lt_one_of_abs_lt_pi {u : ℝ} (hu : |u| < Real.pi) :
    |Real.sin (u / 2)| < 1 := by
  have hcos : 0 < Real.cos (u / 2) :=
    Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [abs_lt.mp hu])
  have hsq : Real.sin (u / 2) ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Exact Cayley phase-shift lemma**: for a sub-maximal unitary approximant `r ∈ unitaryRatSet n`
represented by real polynomials `(θ, A, B)` with `A * V - B * U = Q` (`deg U, deg V ≤ n`), small
perturbations `A_ε = A + ε U`, `B_ε = B + ε V` yield `r_ε ∈ unitaryRatSet n` with
`imagUniformError ω r_ε < 2` and exact phase shift
`phaseFun r_ε x - phaseFun r x = 2 * arctan (ε * Q(x) / D_ε(x))` uniformly on `[-1, 1]`. -/
theorem exists_cayleyRealRat_phase_perturb {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    (hr : r ∈ unitaryRatSet n) (hlt : imagUniformError ω r < 2)
    {θ : ℝ} {A B U V Q : ℝ[X]}
    (hAd : A.natDegree ≤ n) (hBd : B.natDegree ≤ n)
    (hUd : U.natDegree ≤ n) (hVd : V.natDegree ≤ n)
    (hpos : ∀ x : ℝ, 0 < A.eval x ^ 2 + B.eval x ^ 2)
    (hrep : ∀ x : ℝ, r.eval (RingHom.id ℂ) (Complex.I * x) =
      Complex.exp (Complex.I * θ) *
        ((((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) /
         (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ))))
    (hBez : A * V - B * U = Q) :
    ∃ (ε₀ C₀ : ℝ), 0 < ε₀ ∧ 0 < C₀ ∧
      ∀ ε : ℝ, |ε| < ε₀ →
        let rε := cayleyRealRat θ (A + Polynomial.C ε * U) (B + Polynomial.C ε * V)
        rε ∈ unitaryRatSet n ∧
        imagUniformError ω rε < 2 ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          let D := A.eval x ^ 2 + B.eval x ^ 2 +
            ε * (A.eval x * U.eval x + B.eval x * V.eval x)
          0 < D ∧
          phaseFun rε x - phaseFun r x = 2 * Real.arctan (ε * Q.eval x / D) ∧
          |phaseFun rε x - phaseFun r x| ≤ C₀ * |ε| ∧
          (0 < ε → Q.eval x ≠ 0 →
            0 < |phaseFun rε x - phaseFun r x| ∧
            0 < (phaseFun rε x - phaseFun r x) * Q.eval x) := by
  have hu := (mem_unitaryRatSet_iff.mp hr).2.2
  set D₀ : ℝ → ℝ := fun x ↦ A.eval x ^ 2 + B.eval x ^ 2
  set C₁ : ℝ → ℝ := fun x ↦ A.eval x * U.eval x + B.eval x * V.eval x
  have hD₀_cont : Continuous D₀ := (A.continuous.pow 2).add (B.continuous.pow 2)
  have hC₁_cont : Continuous C₁ :=
    (A.continuous.mul U.continuous).add (B.continuous.mul V.continuous)
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨xm, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hD₀_cont.continuousOn
  set m : ℝ := D₀ xm
  have hm_pos : 0 < m := hpos xm
  obtain ⟨xc, _, hmaxC⟩ := isCompact_Icc.exists_isMaxOn hne hC₁_cont.abs.continuousOn
  obtain ⟨xq, _, hmaxQ⟩ := isCompact_Icc.exists_isMaxOn hne Q.continuous.abs.continuousOn
  set MC : ℝ := max (|C₁ xc|) 1
  set MQ : ℝ := max (|Q.eval xq|) 1
  have hMC_pos : 0 < MC := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMQ_pos : 0 < MQ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₁_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |C₁ x| ≤ MC := fun x hx ↦
    (hmaxC hx).trans (le_max_left _ _)
  have hQ_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ MQ := fun x hx ↦
    (hmaxQ hx).trans (le_max_left _ _)
  have hD₀_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, m ≤ D₀ x := fun x hx ↦ hmin hx
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hlt_pi_0 : |phaseFun r 0| < Real.pi := by
    have := hu.abs_phaseFun_sub_lt_pi hlt h0_mem
    rwa [mul_zero, sub_zero] at this
  have hM_lt_pi : maxPhaseError ω r < Real.pi := hu.maxPhaseError_lt_pi hlt
  set δ₀ : ℝ := min (Real.pi - |phaseFun r 0|) (Real.pi - maxPhaseError ω r)
  have hδ₀_pos : 0 < δ₀ := lt_min (sub_pos.mpr hlt_pi_0) (sub_pos.mpr hM_lt_pi)
  set C₀ : ℝ := 4 * MQ / m
  have hC₀_pos : 0 < C₀ := by positivity
  set ε₀ : ℝ := min (m / (4 * MC)) (δ₀ / (2 * C₀))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  refine ⟨ε₀, C₀, hε₀_pos, hC₀_pos, fun ε hε ↦ ?_⟩
  have hε_C : |ε| < m / (4 * MC) := hε.trans_le (min_le_left _ _)
  have hε_δ : |ε| < δ₀ / (2 * C₀) := hε.trans_le (min_le_right _ _)
  set Aε : ℝ[X] := A + Polynomial.C ε * U
  set Bε : ℝ[X] := B + Polynomial.C ε * V
  set rε : RatFunc ℂ := cayleyRealRat θ Aε Bε
  have hD_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, m / 2 ≤ D₀ x + ε * C₁ x ∧ 0 < D₀ x + ε * C₁ x :=
    fun x hx ↦ by
      have h1 : |ε * C₁ x| ≤ m / 4 := by
        rw [abs_mul]
        calc |ε| * |C₁ x| ≤ |ε| * MC := mul_le_mul_of_nonneg_left (hC₁_bd x hx) (abs_nonneg ε)
          _ ≤ (m / (4 * MC)) * MC := mul_le_mul_of_nonneg_right hε_C.le hMC_pos.le
          _ = m / 4 := by field_simp [hMC_pos.ne']
      have h2 := hD₀_bd x hx
      have h3 := (abs_le.mp h1).1
      exact ⟨by linarith, by linarith⟩
  have hcross_id : ∀ x : ℝ,
      (((Aε.eval x : ℝ) : ℂ) + Complex.I * ((Bε.eval x : ℝ) : ℂ)) *
        (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ)) =
      ((D₀ x + ε * C₁ x : ℝ) : ℂ) + Complex.I * ((ε * Q.eval x : ℝ) : ℂ) := fun x ↦ by
    have hBez_x := congrArg (fun f : ℝ[X] ↦ f.eval x) hBez
    simp only [Polynomial.eval_sub, Polynomial.eval_mul] at hBez_x
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add]
      simp only [Aε, Bε, D₀, C₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add]
      simp only [Aε, Bε, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      linear_combination ε * hBez_x
  have hsq_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < Aε.eval x ^ 2 + Bε.eval x ^ 2 := fun x hx ↦ by
    have hD := (hD_pos x hx).2
    have hnz_prod :
        (((Aε.eval x : ℝ) : ℂ) + Complex.I * ((Bε.eval x : ℝ) : ℂ)) *
          (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ)) ≠ 0 := by
      rw [hcross_id x]
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    have hnz := left_ne_zero_of_mul hnz_prod
    by_contra! hle
    exact hnz (by
      have h0 : Aε.eval x = 0 ∧ Bε.eval x = 0 :=
        ⟨by nlinarith [sq_nonneg (Aε.eval x), sq_nonneg (Bε.eval x)],
         by nlinarith [sq_nonneg (Aε.eval x), sq_nonneg (Bε.eval x)]⟩
      simp [h0.1, h0.2])
  have hrε_mem : rε ∈ unitaryRatSet n := by
    refine cayleyRealRat_mem_unitaryRatSet θ ?_ ?_ ⟨0, (hsq_pos 0 h0_mem).ne'⟩
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le hAd ((Polynomial.natDegree_C_mul_le _ _).trans hUd))
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le hBd ((Polynomial.natDegree_C_mul_le _ _).trans hVd))
  have hrε_u := (mem_unitaryRatSet_iff.mp hrε_mem).2.2
  let tε : ℝ → ℝ := fun x ↦ ε * Q.eval x / (D₀ x + ε * C₁ x)
  have htε_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |2 * Real.arctan (tε x)| ≤ C₀ * |ε| := fun x hx ↦ by
    have hm2 : m / 2 ≤ D₀ x + ε * C₁ x := (hD_pos x hx).1
    have hD_p : 0 < D₀ x + ε * C₁ x := (hD_pos x hx).2
    have ht_le : |tε x| ≤ (2 * MQ / m) * |ε| := by
      dsimp [tε]
      rw [abs_div, abs_of_pos hD_p, abs_mul]
      calc |ε| * |Q.eval x| / (D₀ x + ε * C₁ x)
          ≤ |ε| * MQ / (m / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hQ_bd x hx) (abs_nonneg ε))
              (by positivity) hm2
        _ = (2 * MQ / m) * |ε| := by rw [div_div_eq_mul_div]; ring
    calc |2 * Real.arctan (tε x)| = 2 * |Real.arctan (tε x)| := by
          rw [abs_mul, abs_of_pos (by norm_num)]
      _ ≤ 2 * |tε x| := mul_le_mul_of_nonneg_left (abs_arctan_le_abs _) (by norm_num)
      _ ≤ 2 * ((2 * MQ / m) * |ε|) := mul_le_mul_of_nonneg_left ht_le (by norm_num)
      _ = C₀ * |ε| := by dsimp [C₀]; ring
  have hshift_lt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |2 * Real.arctan (tε x)| < δ₀ := fun x hx ↦ by
    calc |2 * Real.arctan (tε x)| ≤ C₀ * |ε| := htε_bd x hx
      _ < C₀ * (δ₀ / (2 * C₀)) := mul_lt_mul_of_pos_left hε_δ hC₀_pos
      _ = δ₀ / 2 := by field_simp [hC₀_pos.ne']
      _ < δ₀ := half_lt_self hδ₀_pos
  have hexp_eq : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      rε.eval (RingHom.id ℂ) (Complex.I * x) =
        Complex.exp (Complex.I * (phaseFun r x + 2 * Real.arctan (tε x))) := fun x hx ↦ by
    have hsq_x := hsq_pos x hx
    have hD_p : 0 < D₀ x + ε * C₁ x := (hD_pos x hx).2
    have hAB_nz := ofReal_add_I_mul_ne_zero (hpos x).ne'
    have hAB_c_nz := ofReal_sub_I_mul_ne_zero (hpos x).ne'
    have hAε_c_nz := ofReal_sub_I_mul_ne_zero hsq_x.ne'
    have hconj_id :
        (((Aε.eval x : ℝ) : ℂ) - Complex.I * ((Bε.eval x : ℝ) : ℂ)) *
          (((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) =
        ((D₀ x + ε * C₁ x : ℝ) : ℂ) - Complex.I * ((ε * Q.eval x : ℝ) : ℂ) := by
      have hBez_x := congrArg (fun f : ℝ[X] ↦ f.eval x) hBez
      simp only [Polynomial.eval_sub, Polynomial.eval_mul] at hBez_x
      apply Complex.ext
      · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add]
        simp only [Aε, Bε, D₀, C₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        ring
      · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, one_mul, sub_zero, add_zero, zero_add]
        simp only [Aε, Bε, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        linear_combination -ε * hBez_x
    have hDc_nz' : ((D₀ x : ℝ) : ℂ) + (ε : ℂ) * ((C₁ x : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hD_p.ne'
    have h1sub_nz : ((1 : ℂ) - Complex.I * (tε x : ℂ)) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    have hrat_div :
        ((((Aε.eval x : ℝ) : ℂ) + Complex.I * ((Bε.eval x : ℝ) : ℂ)) /
          (((Aε.eval x : ℝ) : ℂ) - Complex.I * ((Bε.eval x : ℝ) : ℂ))) =
        ((((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) /
          (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ))) *
          (((1 : ℂ) + Complex.I * tε x) / ((1 : ℂ) - Complex.I * tε x)) := by
      have hDC_sub_nz :
          (((D₀ x + ε * C₁ x : ℝ) : ℂ) - Complex.I * ((ε * Q.eval x : ℝ) : ℂ)) ≠ 0 := by
        rw [← hconj_id]
        exact mul_ne_zero hAε_c_nz hAB_nz
      calc ((((Aε.eval x : ℝ) : ℂ) + Complex.I * ((Bε.eval x : ℝ) : ℂ)) /
            (((Aε.eval x : ℝ) : ℂ) - Complex.I * ((Bε.eval x : ℝ) : ℂ)))
          = ((((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) /
              (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ))) *
            (((((Aε.eval x : ℝ) : ℂ) + Complex.I * ((Bε.eval x : ℝ) : ℂ)) *
                (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ))) /
              ((((Aε.eval x : ℝ) : ℂ) - Complex.I * ((Bε.eval x : ℝ) : ℂ)) *
                (((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)))) := by
              field_simp [hAB_nz, hAB_c_nz, hAε_c_nz]
        _ = ((((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) /
              (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ))) *
            ((((D₀ x + ε * C₁ x : ℝ) : ℂ) + Complex.I * ((ε * Q.eval x : ℝ) : ℂ)) /
              (((D₀ x + ε * C₁ x : ℝ) : ℂ) - Complex.I * ((ε * Q.eval x : ℝ) : ℂ))) := by
              rw [hcross_id x, hconj_id]
        _ = ((((A.eval x : ℝ) : ℂ) + Complex.I * ((B.eval x : ℝ) : ℂ)) /
              (((A.eval x : ℝ) : ℂ) - Complex.I * ((B.eval x : ℝ) : ℂ))) *
            (((1 : ℂ) + Complex.I * tε x) / ((1 : ℂ) - Complex.I * tε x)) := by
              congr 1
              rw [div_eq_div_iff hDC_sub_nz h1sub_nz]
              dsimp [tε]
              push_cast
              field_simp [hDc_nz']
    rw [cayleyRealRat_eval_imag θ hsq_x.ne', hrat_div, ← mul_assoc, ← hrep x,
      ← complex_exp_two_mul_arctan (tε x), ← hu.exp_I_mul_phaseFun x, ← Complex.exp_add]
    congr 1
    ring
  have hphase_eq : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      phaseFun rε x - phaseFun r x = 2 * Real.arctan (tε x) := by
    let gε : ℝ → ℝ := fun x ↦ phaseFun r x + 2 * Real.arctan (tε x)
    have hg0_lt : |gε 0| < Real.pi := by
      have h1 := hshift_lt 0 h0_mem
      have h2 : δ₀ ≤ Real.pi - |phaseFun r 0| := min_le_left _ _
      have htri : |gε 0| ≤ |phaseFun r 0| + |2 * Real.arctan (tε 0)| := abs_add_le _ _
      linarith
    have hg0_eq : phaseFun rε 0 = gε 0 := by
      rw [phaseFun_zero, show (0 : ℂ) = Complex.I * ((0 : ℝ) : ℂ) by simp, hexp_eq 0 h0_mem]
      dsimp [gε]
      rw [show (Complex.I * ((phaseFun r 0 : ℂ) + 2 * (Real.arctan (tε 0) : ℂ))) =
          ((phaseFun r 0 + 2 * Real.arctan (tε 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      have hb := abs_lt.mp hg0_lt
      exact Complex.arg_cos_add_sin_mul_I ⟨hb.1, hb.2.le⟩
    have hg_cont : ContinuousOn gε (Set.Icc (-1 : ℝ) 1) := by
      refine hu.continuous_phaseFun.continuousOn.add ?_
      refine ContinuousOn.const_mul ?_ 2
      refine Real.continuous_arctan.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      refine ContinuousOn.div (continuousOn_const.mul Q.continuous.continuousOn) ?_ fun x hx ↦
        (hD_pos x hx).2.ne'
      exact hD₀_cont.continuousOn.add (continuousOn_const.mul hC₁_cont.continuousOn)
    have hdiff_cont : ContinuousOn (fun x ↦ phaseFun rε x - gε x) (Set.Icc (-1 : ℝ) 1) :=
      hrε_u.continuous_phaseFun.continuousOn.sub hg_cont
    have hdiff_exp : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        Complex.exp (Complex.I * ((phaseFun rε x - gε x : ℝ) : ℂ)) = 1 := fun x hx ↦ by
      rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, hrε_u.exp_I_mul_phaseFun x,
        hexp_eq x hx]
      have hne0 : Complex.exp (Complex.I * ((gε x : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      simp [gε, Complex.ofReal_add, mul_add]
    intro x hx
    have h0_eq := continuousOn_eq_zero_of_exp_I_mul_eq_one_Icc hdiff_cont
      (sub_eq_zero.mpr hg0_eq) hdiff_exp hx
    dsimp [gε] at h0_eq
    linarith
  have hltε : imagUniformError ω rε < 2 := by
    obtain ⟨x, hx, hx_eq⟩ := hrε_u.exists_norm_sub_exp_eq_imagUniformError ω
    rw [← hx_eq, ← hrε_u.exp_I_mul_phaseFun x,
      show Complex.I * (ω : ℂ) * (x : ℂ) = Complex.I * ((ω * x : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_sub_exp_I_mul]
    have hbd_x : |phaseFun rε x - ω * x| < Real.pi := by
      have h1 := hu.abs_phaseFun_sub_le_maxPhaseError (ω := ω) hx
      have h2 := hshift_lt x hx
      have h3 : δ₀ ≤ Real.pi - maxPhaseError ω r := min_le_right _ _
      calc |phaseFun rε x - ω * x|
          = |(phaseFun r x - ω * x) + (phaseFun rε x - phaseFun r x)| := by ring_nf
        _ ≤ |phaseFun r x - ω * x| + |phaseFun rε x - phaseFun r x| := abs_add_le _ _
        _ = |phaseFun r x - ω * x| + |2 * Real.arctan (tε x)| := by rw [hphase_eq x hx]
        _ < maxPhaseError ω r + δ₀ := by linarith
        _ ≤ Real.pi := by linarith
    have hsin := abs_sin_half_lt_one_of_abs_lt_pi hbd_x
    linarith
  refine ⟨hrε_mem, hltε, fun x hx ↦ ?_⟩
  have hDp := (hD_pos x hx).2
  refine ⟨hDp, hphase_eq x hx, ?_, fun hε_pos hQx_ne ↦ ?_⟩
  · rw [hphase_eq x hx]
    exact htε_bd x hx
  · rw [hphase_eq x hx]
    have ht_ne : tε x ≠ 0 := div_ne_zero (mul_ne_zero hε_pos.ne' hQx_ne) hDp.ne'
    have harctan_ne : Real.arctan (tε x) ≠ 0 := fun h0 ↦ ht_ne (by
      simpa using congrArg Real.tan h0)
    refine ⟨abs_pos.mpr (mul_ne_zero two_ne_zero harctan_ne), ?_⟩
    rcases lt_or_gt_of_ne hQx_ne with hQn | hQp
    · have ht_neg : tε x < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε_pos hQn) hDp
      have harc_neg : Real.arctan (tε x) < 0 := by
        simpa using Real.arctan_strictMono ht_neg
      exact mul_pos_of_neg_of_neg (by linarith) hQn
    · have ht_pos : 0 < tε x := div_pos (mul_pos hε_pos hQp) hDp
      have harc_pos : 0 < Real.arctan (tε x) := by
        simpa using Real.arctan_strictMono ht_pos
      exact mul_pos (by linarith) hQp

/-- **Directional improvement from a separating polynomial**: if `r ∈ unitaryRatSet n` has
`ω ≠ 0` and `imagUniformError ω r < 2`, and `Q : ℝ[X]` of degree at most `n + r.num.natDegree`
satisfies `Q(x) * (phaseFun r x - ω * x) < 0` at every extremal point `x ∈ [-1, 1]` of
`|phaseFun r x - ω * x|`, then `r` is not optimal in `unitaryRatSet n`: there exists
`r' ∈ unitaryRatSet n` with `imagUniformError ω r' < imagUniformError ω r`. -/
theorem exists_unitaryRatSet_imagUniformError_lt_of_separating {n : ℕ} {ω : ℝ} (hω : ω ≠ 0)
    {r : RatFunc ℂ} (hr : r ∈ unitaryRatSet n) (hlt : imagUniformError ω r < 2)
    {Q : ℝ[X]} (hQ_deg : Q.natDegree ≤ n + r.num.natDegree)
    (hsep : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |phaseFun r x - ω * x| = maxPhaseError ω r → Q.eval x * (phaseFun r x - ω * x) < 0) :
    ∃ r' ∈ unitaryRatSet n, imagUniformError ω r' < imagUniformError ω r := by
  have hu := (mem_unitaryRatSet_iff.mp hr).2.2
  have hr_num_le : r.num.natDegree ≤ n := (mem_unitaryRatSet_iff.mp hr).1
  obtain ⟨θ, A, B, hAd, hBd, hAB, hcop, hpos, hrep⟩ := hu.exists_realPoly_pair
  obtain ⟨U, V, hUd, hVd, hBez⟩ :=
    exists_bezout_natDegree_le hcop hAd hBd hAB hr_num_le hQ_deg
  obtain ⟨ε₀, C₀, hε₀_pos, hC₀_pos, hpert⟩ := exists_cayleyRealRat_phase_perturb hr hlt
    (hAd.trans hr_num_le) (hBd.trans hr_num_le) hUd hVd hpos hrep hBez
  set e : ℝ → ℝ := fun x ↦ phaseFun r x - ω * x
  set M : ℝ := maxPhaseError ω r
  have hM_pos : 0 < M := hu.maxPhaseError_pos hω
  have he_cont : Continuous e := hu.continuous_phaseFun.sub (continuous_const.mul continuous_id)
  have hQe_cont : Continuous (fun x ↦ Q.eval x * e x) := Q.continuous.mul he_cont
  let K_ext : Set ℝ := {x ∈ Set.Icc (-1 : ℝ) 1 | |e x| = M}
  have hK_ext_compact : IsCompact K_ext :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (isClosed_eq he_cont.abs continuous_const)) (fun _ hx ↦ hx.1)
  have hK_ext_ne : K_ext.Nonempty := hu.exists_abs_phaseFun_sub_eq_maxPhaseError ω
  obtain ⟨x_max, hx_max_mem, hx_max_isMax⟩ :=
    hK_ext_compact.exists_isMaxOn hK_ext_ne hQe_cont.continuousOn
  have h_neg_2eta : Q.eval x_max * e x_max < 0 := hsep x_max hx_max_mem.1 hx_max_mem.2
  set η : ℝ := -(Q.eval x_max * e x_max) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hK_ext_le : ∀ x ∈ K_ext, Q.eval x * e x ≤ -2 * η := fun x hx ↦ by
    have hle : Q.eval x * e x ≤ Q.eval x_max * e x_max := hx_max_isMax hx
    dsimp [η]
    linarith
  let F₁ : Set ℝ := {x ∈ Set.Icc (-1 : ℝ) 1 | -η ≤ Q.eval x * e x}
  have hF₁_compact : IsCompact F₁ :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (isClosed_le continuous_const hQe_cont)) (fun _ hx ↦ hx.1)
  obtain ⟨δ₁, hδ₁_pos, hF₁_bd⟩ : ∃ δ₁ > 0, ∀ x ∈ F₁, |e x| ≤ M - δ₁ := by
    by_cases hF₁_ne : F₁.Nonempty
    · obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := hF₁_compact.exists_isMaxOn hF₁_ne he_cont.abs.continuousOn
      have hx₁_lt : |e x₁| < M := by
        refine lt_of_le_of_ne (hu.abs_phaseFun_sub_le_maxPhaseError hx₁_mem.1) fun heq ↦ ?_
        have hx₁_ext : x₁ ∈ K_ext := ⟨hx₁_mem.1, heq⟩
        have h1 := hK_ext_le x₁ hx₁_ext
        have h2 := hx₁_mem.2
        linarith
      refine ⟨M - |e x₁|, sub_pos.mpr hx₁_lt, fun x hx ↦ ?_⟩
      have hle : |e x| ≤ |e x₁| := hx₁_max hx
      linarith
    · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hF₁_ne⟩
  have hIcc_ne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨xq, _, hxq_max⟩ :=
    isCompact_Icc.exists_isMaxOn hIcc_ne Q.continuous.abs.continuousOn
  set BQ : ℝ := max (|Q.eval xq|) 1
  have hBQ_pos : 0 < BQ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hQ_ub : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ BQ := fun x hx ↦
    (hxq_max hx).trans (le_max_left _ _)
  set ε : ℝ := min (ε₀ / 2) (min (δ₁ / (2 * C₀)) (η / (2 * BQ * C₀)))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_lt : |ε| < ε₀ := by
    rw [abs_of_pos hε_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε₀_pos)
  obtain ⟨hrε_mem, hltε, hpt⟩ := hpert ε hε_lt
  have hC₀ε_lt_δ₁ : C₀ * ε < δ₁ := by
    have h1 : ε ≤ δ₁ / (2 * C₀) := (min_le_right _ _).trans (min_le_left _ _)
    calc C₀ * ε ≤ C₀ * (δ₁ / (2 * C₀)) := mul_le_mul_of_nonneg_left h1 hC₀_pos.le
      _ = δ₁ / 2 := by field_simp [hC₀_pos.ne']
      _ < δ₁ := half_lt_self hδ₁_pos
  have hC₀ε_lt_eta : C₀ * ε < η / BQ := by
    have h1 : ε ≤ η / (2 * BQ * C₀) := (min_le_right _ _).trans (min_le_right _ _)
    calc C₀ * ε ≤ C₀ * (η / (2 * BQ * C₀)) := mul_le_mul_of_nonneg_left h1 hC₀_pos.le
      _ = (η / BQ) / 2 := by field_simp [hC₀_pos.ne', hBQ_pos.ne']
      _ < η / BQ := half_lt_self (div_pos hη_pos hBQ_pos)
  have hpt_lt : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |phaseFun (cayleyRealRat θ (A + Polynomial.C ε * U) (B + Polynomial.C ε * V)) x - ω * x| <
        M := fun x hx ↦ by
    obtain ⟨_, _, hshift_bd, hopp⟩ := hpt x hx
    set δ : ℝ :=
      phaseFun (cayleyRealRat θ (A + Polynomial.C ε * U) (B + Polynomial.C ε * V)) x - phaseFun r x
    have hδ_abs : |δ| ≤ C₀ * ε := by simpa [abs_of_pos hε_pos] using hshift_bd
    have hsum_eq :
        phaseFun (cayleyRealRat θ (A + Polynomial.C ε * U) (B + Polynomial.C ε * V)) x - ω * x =
          e x + δ := by dsimp [e, δ]; ring
    rw [hsum_eq]
    by_cases hF₁ : x ∈ F₁
    · calc |e x + δ| ≤ |e x| + |δ| := abs_add_le _ _
        _ ≤ (M - δ₁) + C₀ * ε := add_le_add (hF₁_bd x hF₁) hδ_abs
        _ < M := by linarith
    · have hQe_lt : Q.eval x * e x < -η := by
        by_contra! hge
        exact hF₁ ⟨hx, hge⟩
      have hQx_ne : Q.eval x ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hQe_lt
        linarith
      obtain ⟨hδ_pos, hδQ_pos⟩ := hopp hε_pos hQx_ne
      have he_lower : η / BQ ≤ |e x| := by
        have hmul : η < |Q.eval x| * |e x| := by
          rw [← abs_mul, abs_of_neg (by linarith)]
          linarith
        have h2 : η ≤ BQ * |e x| :=
          hmul.le.trans (mul_le_mul_of_nonneg_right (hQ_ub x hx) (abs_nonneg _))
        exact (div_le_iff₀ hBQ_pos).mpr (by linarith)
      have hδ_lt_e : |δ| < |e x| := hδ_abs.trans_lt (hC₀ε_lt_eta.trans_le he_lower)
      have hδe_neg : δ * e x < 0 := by
        have : (Q.eval x) ^ 2 * (δ * e x) = (δ * Q.eval x) * (Q.eval x * e x) := by ring
        have hprod_neg : (δ * Q.eval x) * (Q.eval x * e x) < 0 :=
          mul_neg_of_pos_of_neg hδQ_pos (by linarith)
        rw [← this] at hprod_neg
        exact ((mul_neg_iff.mp hprod_neg).resolve_right fun h ↦
          not_lt.mpr (sq_nonneg (Q.eval x)) h.1).2
      have h_abs_opp : |e x + δ| = |e x| - |δ| := by
        rcases lt_trichotomy (e x) 0 with he_n | he_0 | he_p
        · have hδ_p : 0 < δ :=
            ((mul_neg_iff.mp hδe_neg).resolve_right fun h ↦ by linarith).1
          rw [abs_of_neg he_n, abs_of_pos hδ_p,
            abs_of_nonpos (by linarith [abs_of_neg he_n, abs_of_pos hδ_p])]
          ring
        · rw [he_0, mul_zero] at hδe_neg; exact absurd hδe_neg (lt_irrefl 0)
        · have hδ_n : δ < 0 :=
            ((mul_neg_iff.mp hδe_neg).resolve_left fun h ↦ by linarith).1
          rw [abs_of_pos he_p, abs_of_neg hδ_n,
            abs_of_nonneg (by linarith [abs_of_pos he_p, abs_of_neg hδ_n])]
          ring
      have he_le_M : |e x| ≤ M := hu.abs_phaseFun_sub_le_maxPhaseError hx
      linarith
  set r' := cayleyRealRat θ (A + Polynomial.C ε * U) (B + Polynomial.C ε * V)
  have hr'_u := (mem_unitaryRatSet_iff.mp hrε_mem).2.2
  have hM'_lt : maxPhaseError ω r' < M := by
    obtain ⟨x', hx', hx'_eq⟩ := hr'_u.exists_abs_phaseFun_sub_eq_maxPhaseError ω
    rw [← hx'_eq]
    exact hpt_lt x' hx'
  have herr_lt : imagUniformError ω r' < imagUniformError ω r := by
    rw [hr'_u.imagUniformError_eq_two_mul_sin_maxPhaseError hltε,
      hu.imagUniformError_eq_two_mul_sin_maxPhaseError hlt]
    refine mul_lt_mul_of_pos_left (Real.strictMonoOn_sin ?_ ?_ (by linarith)) (by norm_num)
    · exact ⟨by linarith [maxPhaseError_nonneg ω r', Real.pi_pos],
        by linarith [hr'_u.maxPhaseError_lt_pi hltε]⟩
    · exact ⟨by linarith [maxPhaseError_nonneg ω r, Real.pi_pos],
        by linarith [hu.maxPhaseError_lt_pi hlt]⟩
  exact ⟨r', hrε_mem, herr_lt⟩

end RatFunc
