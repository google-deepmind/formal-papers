module

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import PaperLib.NumberTheory.FunctionField.PrimePolyAsymptotics
public import PaperLib.NumberTheory.FunctionField.QuadraticCharSum
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Quadratic Dirichlet $L$-Polynomials, Functional Equations, and Weil RH Logarithm Bounds

Over a finite field $F$ of odd cardinality $q = |F|$, this module defines the quadratic Dirichlet
$L$-polynomial $L(T, \chi_P) \in \mathbb{Z}[T]$ and complex/real $L$-functions
$L(s, \chi_P) = L(q^{-s}, \chi_P)$ for a monic irreducible $P \in F[X]$, and establishes:

1. **Character orthogonality & Dirichlet series**: vanishing of degree-$n$ character sums for
   $n \ge \deg P$, coefficient identification, finite Dirichlet sums, and infinite Dirichlet series.
2. **Hyperelliptic $L$-polynomial identification & Weil RH**: formal Euler product identification
   $L(T, \chi_P) = (1 - T)^{\varepsilon_P} L_P(T)$ with functional equation, reciprocal roots on
   $|\alpha| = \sqrt{q}$, and von Mangoldt trace formula.
3. **Approximate functional equation (odd $\deg P = 2g + 1$)**: coefficient symmetry
   $c_{2g - k} = q^{g - k} c_k$ ($k \le g$) and exact complex/real approximate functional equations.
4. **Positivity & Weil RH logarithm approximations**: for real $\sigma > 1/2$, positivity
   $L(\sigma, \chi_P) > 0$, convergent logarithm Dirichlet series, and explicit uniform truncation
   bounds for both the von Mangoldt sum and the prime sum over $\deg Q \le Y$.
5. **Concrete witnesses over $\mathbb{F}_3[X]$**: evaluations for $P = X$ and $P = X^2 + 1$.

## Main declarations

* `Polynomial.quadLPoly`, `Polynomial.quadLFunction`, `Polynomial.quadLFunctionReal`,
  `Polynomial.quadLFunctionReal_cast`, `Polynomial.coeff_quadLPoly`,
  `Polynomial.natDegree_quadLPoly_le`, `Polynomial.coeff_zero_quadLPoly`.
* `Polynomial.sum_monicPolysOfNatDegree_quadChar_eq_zero`, `Polynomial.coeff_quadLPoly_eq_sum`,
  `Polynomial.quadLFunction_eq_sum_monicPolysLe`,
  `Polynomial.quadLFunctionReal_eq_sum_monicPolysLe`,
  `Polynomial.hasSum_degreeSlice_quadLFunction`, `Polynomial.hasSum_monic_quadLFunction`.
* `Polynomial.sum_monicPolysOfNatDegree_polyVonMangoldt_mul_quadChar`,
  `Polynomial.exists_reciprocalRoots_quadLPoly`.
* `Polynomial.natDegree_quadLPoly_of_odd`, `Polynomial.coeff_quadLPoly_symm_of_odd`,
  `Polynomial.quadLFunction_approx_fe_of_odd`, `Polynomial.quadLFunctionReal_approx_fe_of_odd`.
* `Polynomial.quadLFunctionReal_pos`, `Polynomial.log_quadLFunctionReal_hasSum`,
  `Polynomial.abs_log_quadLFunctionReal_sub_vonMangoldtSum_le`,
  `Polynomial.abs_log_quadLFunctionReal_sub_primeSum_le`.
* `Polynomial.quadLPoly_X_zmod_three`, `Polynomial.quadLPoly_X_sq_add_one_zmod_three`,
  `Polynomial.quadLFunctionReal_X_sq_add_one_zmod_three`.

## References

* Ahammad Mostafa Hossain, *Extreme Values of Quadratic Dirichlet $L$-functions over Monic
  Irreducible Polynomials in $\mathbb{F}_q[t]$*, arXiv:2609.18452 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators PowerSeries

namespace Polynomial

/-! ### 1. Quadratic Dirichlet $L$-Polynomial, $L$-Function, and Character Orthogonality -/

section DefsAndOrthogonality

variable {F : Type*} [Field F] [Finite F]

/-- Quadratic Dirichlet $L$-polynomial $L(T, \chi_P) \in \mathbb{Z}[T]$ attached to $P \in F[X]$,
defined by $L(T, \chi_P) = \sum_{n < \deg P} (\sum_{\deg A = n} \chi_P(A)) T^n$. -/
noncomputable def quadLPoly (P : F[X]) : ℤ[X] :=
  ∑ n ∈ Finset.range P.natDegree,
    Polynomial.monomial n (∑ A ∈ monicPolysOfNatDegree F n, quadChar P A)

/-- Definitional unfolding of `Polynomial.quadLPoly`. -/
theorem quadLPoly_def (P : F[X]) :
    quadLPoly P =
      ∑ n ∈ Finset.range P.natDegree,
        Polynomial.monomial n (∑ A ∈ monicPolysOfNatDegree F n, quadChar P A) := rfl

/-- Complex quadratic Dirichlet $L$-function $L(s, \chi_P) = L(|F|^{-s}, \chi_P)$. -/
noncomputable def quadLFunction (P : F[X]) (s : ℂ) : ℂ :=
  Polynomial.aeval ((Nat.card F : ℂ) ^ (-s)) (quadLPoly P)

/-- Definitional unfolding of `Polynomial.quadLFunction`. -/
theorem quadLFunction_def (P : F[X]) (s : ℂ) :
    quadLFunction P s = Polynomial.aeval ((Nat.card F : ℂ) ^ (-s)) (quadLPoly P) := rfl

/-- Real quadratic Dirichlet $L$-function $L(s, \chi_P) = L(|F|^{-s}, \chi_P)$ ($s \in
\mathbb{R}$). -/
noncomputable def quadLFunctionReal (P : F[X]) (s : ℝ) : ℝ :=
  Polynomial.aeval ((Nat.card F : ℝ) ^ (-s)) (quadLPoly P)

/-- Definitional unfolding of `Polynomial.quadLFunctionReal`. -/
theorem quadLFunctionReal_def (P : F[X]) (s : ℝ) :
    quadLFunctionReal P s = Polynomial.aeval ((Nat.card F : ℝ) ^ (-s)) (quadLPoly P) := rfl

/-- Coercing `Polynomial.quadLFunctionReal P s` to $\mathbb{C}$ recovers
`Polynomial.quadLFunction P (s : ℂ)`. -/
theorem quadLFunctionReal_cast (P : F[X]) (s : ℝ) :
    (quadLFunctionReal P s : ℂ) = quadLFunction P (s : ℂ) := by
  rw [quadLFunctionReal_def, quadLFunction_def, quadLPoly_def, map_sum, map_sum,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [aeval_monomial, aeval_monomial]
  simp only [eq_intCast, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow,
    Complex.ofReal_cpow (Nat.cast_nonneg (Nat.card F)), Complex.ofReal_neg, Complex.ofReal_natCast]

/-- Coefficient formula for `Polynomial.quadLPoly`. -/
@[simp, grind =]
theorem coeff_quadLPoly (P : F[X]) (n : ℕ) :
    (quadLPoly P).coeff n =
      if n < P.natDegree then ∑ A ∈ monicPolysOfNatDegree F n, quadChar P A else 0 := by
  rw [quadLPoly_def, finsetSum_coeff]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]

/-- Natural degree upper bound: `(quadLPoly P).natDegree ≤ P.natDegree - 1`. -/
theorem natDegree_quadLPoly_le (P : F[X]) : (quadLPoly P).natDegree ≤ P.natDegree - 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [coeff_quadLPoly, ite_eq_right_iff.mpr (by omega)]

private lemma monicPolysOfNatDegree_zero : monicPolysOfNatDegree F 0 = {1} := by
  ext f; simp only [mem_monicPolysOfNatDegree, Finset.mem_singleton]
  exact ⟨fun ⟨hfm, hdeg⟩ ↦ eq_one_of_monic_natDegree_zero hfm hdeg,
    fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩

/-- Constant coefficient: for $(2 : F) \ne 0$ and monic nonconstant $P \in F[X]$,
`(quadLPoly P).coeff 0 = 1`. -/
theorem coeff_zero_quadLPoly (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hdeg : 0 < P.natDegree) : (quadLPoly P).coeff 0 = 1 := by
  rw [coeff_quadLPoly, ite_eq_left_iff.mpr fun h ↦ absurd hdeg h, monicPolysOfNatDegree_zero,
    Finset.sum_singleton, quadChar_one_right h2 hPm]

/-- **Character Orthogonality Vanishing**: for $(2 : F) \ne 0$, monic irreducible $P \in F[X]$, and
every $n \ge \deg P$, $\sum_{A \in \mathcal{M}_n(F)} \chi_P(A) = 0$. -/
theorem sum_monicPolysOfNatDegree_quadChar_eq_zero (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {n : ℕ} (hn : P.natDegree ≤ n) :
    ∑ A ∈ monicPolysOfNatDegree F n, quadChar P A = 0 := by
  classical
  have hmax : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hPi
  let E := F[X] ⧸ Ideal.span {P}
  let _ : Field E := Ideal.Quotient.field (Ideal.span {P})
  have hEfin : Finite E := (Nat.card_pos_iff.mp <| by
    rw [natCard_quotient_span_eq_polyNorm hPm.ne_zero]; exact polyNorm_pos_iff.mpr hPm.ne_zero).2
  let _ : Fintype E := Fintype.ofFinite E
  let mk : F[X] →+* E := Ideal.Quotient.mk (Ideal.span {P})
  let rem : E → F[X] := fun x ↦ (Quotient.out x) %ₘ P
  have hrem_deg : ∀ x : E, (rem x).degree < P.degree := fun x ↦
    Polynomial.degree_modByMonic_lt _ hPm
  have hrem_mk : ∀ x : E, mk (rem x) = x := fun x ↦ by
    have hdiv := Polynomial.modByMonic_add_div (Quotient.out x) P
    have hdvd : P ∣ rem x - Quotient.out x := ⟨-(Quotient.out x /ₘ P), by linear_combination hdiv⟩
    have hsub : mk (rem x) - mk (Quotient.out x) = 0 := by
      rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [sub_eq_zero.mp hsub]; exact Quotient.out_eq x
  let χ : E → ℤ := fun x ↦ quadChar P (Quotient.out x)
  have hχ_mk : ∀ f : F[X], χ (mk f) = quadChar P f := fun f ↦
    quadChar_congr_of_dvd_sub h2 hPm (Ideal.mem_span_singleton.mp <|
      Ideal.Quotient.eq_zero_iff_mem.mp <| by rw [map_sub, sub_eq_zero]; exact Quotient.out_eq _)
  have hχ_mul : ∀ x y : E, χ (x * y) = χ x * χ y := fun x y ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, hχ_mk, hχ_mk, hχ_mk, quadChar_mul_right h2 hPm]
  have h2E : (2 : E) ≠ 0 := fun h0 ↦ hPi.not_isUnit <|
    isUnit_of_dvd_unit (Ideal.mem_span_singleton.mp <| Ideal.Quotient.eq_zero_iff_mem.mp <| by
      change mk (C ((2 : ℕ) : F)) = 0; rw [map_natCast, map_natCast]; exact h0)
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr h2))
  have hsq_not_surj : ¬ Function.Surjective (fun x : Eˣ ↦ x ^ 2) :=
    mt Finite.injective_iff_surjective.mpr fun hinj ↦ by
      have hv : (-1 : E) = 1 := by
        simpa using congrArg Units.val (hinj (by simp : (-1 : Eˣ) ^ 2 = 1 ^ 2))
      exact h2E (by linear_combination -hv)
  rw [Function.Surjective] at hsq_not_surj; push Not at hsq_not_surj
  obtain ⟨u, hu⟩ := hsq_not_surj
  have hχu : χ (u : E) = -1 := by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (u : E)
    rw [← hf, hχ_mk]
    have hndvd : ¬ P ∣ f := fun hd ↦ u.ne_zero (hf.symm.trans <|
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd))
    have hne1 : quadChar P f ≠ 1 := fun h1 ↦ by
      obtain ⟨-, g, hg⟩ := (quadChar_prime_eq_one_iff h2 hPm hPi f).mp h1
      have hsq : mk g ^ 2 = (u : E) := by
        rw [← hf, ← sub_eq_zero, ← map_pow, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hg)
      have hg0 : mk g ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hsq, h0, zero_pow two_ne_zero])
      exact hu (Units.mk0 (mk g) hg0) (Units.ext hsq)
    exact (sq_eq_one_iff.mp <| quadChar_sq_eq_one_of_isCoprime h2 hPm
      (isCoprime_comm.mp (hPi.coprime_iff_not_dvd.mpr hndvd))).resolve_left hne1
  have hsumE : ∑ x : E, χ x = 0 := by
    have h1 : ∑ x : E, χ ((u : E) * x) = ∑ x : E, χ x :=
      Fintype.sum_equiv (Equiv.mulLeft₀ (u : E) u.ne_zero) _ _ fun _ ↦ rfl
    have h2' : ∑ x : E, χ ((u : E) * x) = -∑ x : E, χ x := by
      simp_rw [hχ_mul, hχu, neg_one_mul, Finset.sum_neg_distrib]
    omega
  have hbij :
      ∑ p ∈ monicPolysOfNatDegree F (n - P.natDegree) ×ˢ (Finset.univ : Finset E),
        quadChar P (p.1 * P + rem p.2) =
      ∑ A ∈ monicPolysOfNatDegree F n, quadChar P A := by
    refine Finset.sum_bij (fun p _ ↦ p.1 * P + rem p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨Q, x⟩ hp
      obtain ⟨hQm, hQdeg⟩ := (mem_monicPolysOfNatDegree _).mp (Finset.mem_product.mp hp).1
      have hQPm : (Q * P).Monic := hQm.mul hPm
      have hQPdeg : (Q * P).natDegree = n := by rw [hQm.natDegree_mul hPm, hQdeg]; omega
      have hlt : (rem x).degree < (Q * P).degree := (hrem_deg x).trans_le <| by
        rw [degree_eq_natDegree hPm.ne_zero, degree_eq_natDegree hQPm.ne_zero, hQPdeg]
        exact_mod_cast hn
      exact (mem_monicPolysOfNatDegree n).mpr ⟨hQPm.add_of_left hlt, by
        rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt), hQPdeg]⟩
    · rintro ⟨Q₁, x₁⟩ _ ⟨Q₂, x₂⟩ _ (heq : Q₁ * P + rem x₁ = Q₂ * P + rem x₂)
      have hmk0 : mk P = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
      have hx : x₁ = x₂ := by
        have hm := congrArg mk heq; simp only [map_add, map_mul, hmk0, mul_zero, zero_add,
          hrem_mk] at hm; exact hm
      subst hx
      exact Prod.ext (mul_right_cancel₀ hPm.ne_zero (add_right_cancel heq)) rfl
    · intro A hA
      obtain ⟨hAm, hAdeg⟩ := (mem_monicPolysOfNatDegree n).mp hA
      have hrem_eq : rem (mk A) = A %ₘ P := by
        by_contra hne
        have hdvd : P ∣ rem (mk A) - A %ₘ P := by
          rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hrem_mk,
            sub_eq_zero]
          have hdiv := Polynomial.modByMonic_add_div A P
          have hsub : mk (A %ₘ P) - mk A = 0 := by
            rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.mem_span_singleton.mpr ⟨-(A /ₘ P), by linear_combination hdiv⟩)
          exact (sub_eq_zero.mp hsub).symm
        exact not_lt_of_ge (degree_le_of_dvd hdvd (sub_ne_zero.mpr hne))
          ((degree_sub_le _ _).trans_lt (max_lt (hrem_deg _) (degree_modByMonic_lt A hPm)))
      have hdiv_eq : (A /ₘ P) * P + A %ₘ P = A := by
        rw [mul_comm, add_comm]; exact Polynomial.modByMonic_add_div A P
      have hmod_lt : (A %ₘ P).degree < A.degree := (degree_modByMonic_lt A hPm).trans_le <| by
        rw [degree_eq_natDegree hPm.ne_zero, degree_eq_natDegree hAm.ne_zero, hAdeg]
        exact_mod_cast hn
      have hQP_eq : (A /ₘ P) * P = A - A %ₘ P := eq_sub_of_add_eq hdiv_eq
      have hQPm : ((A /ₘ P) * P).Monic := hQP_eq ▸ hAm.sub_of_left hmod_lt
      have hQm : (A /ₘ P).Monic := hPm.of_mul_monic_right hQPm
      have hQdeg : (A /ₘ P).natDegree = n - P.natDegree := by
        have h1 : ((A /ₘ P) * P).natDegree = n := by
          rw [hQP_eq, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hmod_lt), hAdeg]
        rw [hQm.natDegree_mul hPm] at h1; omega
      exact ⟨(A /ₘ P, mk A), Finset.mem_product.mpr
        ⟨(mem_monicPolysOfNatDegree _).mpr ⟨hQm, hQdeg⟩, Finset.mem_univ _⟩,
        by rw [hrem_eq, hdiv_eq]⟩
  rw [← hbij, Finset.sum_product]
  have hinner : ∀ Q : F[X], ∑ x : E, quadChar P (Q * P + rem x) = ∑ x : E, χ x := fun Q ↦
    Finset.sum_congr rfl fun x _ ↦ by
      have hmkP : mk P = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
      rw [← hχ_mk (Q * P + rem x), map_add, map_mul, hmkP, mul_zero, zero_add, hrem_mk]
  simp_rw [hinner, hsumE, Finset.sum_const_zero]

/-- For $(2 : F) \ne 0$ and monic irreducible $P$, `[T^n] L(T, χ_P) = ∑_{deg A = n} χ_P(A)` for
every `n : ℕ`. -/
theorem coeff_quadLPoly_eq_sum (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (n : ℕ) : (quadLPoly P).coeff n = ∑ A ∈ monicPolysOfNatDegree F n, quadChar P A := by
  rw [coeff_quadLPoly]; split_ifs with h
  · rfl
  · exact (sum_monicPolysOfNatDegree_quadChar_eq_zero h2 hPm hPi (Nat.le_of_not_lt h)).symm

private lemma cpow_natCast_pow_inv {q : ℕ} (hq : 0 < q) (n : ℕ) (s : ℂ) :
    (((q ^ n : ℕ) : ℂ) ^ s)⁻¹ = ((q : ℂ) ^ (-s)) ^ n := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero n hq.ne')),
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hq.ne'), ← Complex.exp_neg,
    ← Complex.exp_natCast_mul]
  congr 1
  have hlog : Complex.log ((q ^ n : ℕ) : ℂ) = (n : ℂ) * Complex.log (q : ℂ) := by
    rw [show ((q ^ n : ℕ) : ℂ) = (((q : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (pow_nonneg hqR.le n), Real.log_pow, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_log hqR.le, Complex.ofReal_natCast]
  rw [hlog]; ring

private lemma sum_slice_quadChar_div_cpow (P : F[X]) (n : ℕ) (s : ℂ) :
    ∑ A ∈ monicPolysOfNatDegree F n, (quadChar P A : ℂ) / (polyNorm A : ℂ) ^ s =
      (∑ A ∈ monicPolysOfNatDegree F n, (quadChar P A : ℂ)) * ((Nat.card F : ℂ) ^ (-s)) ^ n := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  obtain ⟨hAm, hdeg⟩ := (mem_monicPolysOfNatDegree n).mp hA
  rw [hAm.polyNorm, hdeg, div_eq_mul_inv, cpow_natCast_pow_inv Nat.card_pos]

private lemma quadLFunction_eq_sum_range (P : F[X]) (s : ℂ) :
    quadLFunction P s =
      ∑ n ∈ Finset.range P.natDegree,
        (∑ A ∈ monicPolysOfNatDegree F n, (quadChar P A : ℂ)) * ((Nat.card F : ℂ) ^ (-s)) ^ n := by
  rw [quadLFunction_def, quadLPoly_def, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [aeval_monomial]; simp

/-- Finite Dirichlet polynomial evaluation of `Polynomial.quadLFunction` for $M + 1 \ge \deg P$. -/
theorem quadLFunction_eq_sum_monicPolysLe (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {M : ℕ} (hM : P.natDegree ≤ M + 1) (s : ℂ) :
    quadLFunction P s =
      ∑ A ∈ monicPolysLeNatDegree F M, (quadChar P A : ℂ) / (polyNorm A : ℂ) ^ s := by
  rw [sum_monicPolysLeNatDegree, quadLFunction_eq_sum_range]
  simp_rw [sum_slice_quadChar_div_cpow]
  refine Finset.sum_subset (Finset.range_mono hM) fun n _ hn_not ↦ ?_
  have h0 : ∑ A ∈ monicPolysOfNatDegree F n, (quadChar P A : ℂ) = 0 := by
    exact_mod_cast sum_monicPolysOfNatDegree_quadChar_eq_zero h2 hPm hPi
      (Nat.le_of_not_lt (Finset.mem_range.not.mp hn_not))
  rw [h0, zero_mul]

/-- Finite Dirichlet polynomial evaluation of `Polynomial.quadLFunctionReal` for $M + 1 \ge \deg P$.
-/
theorem quadLFunctionReal_eq_sum_monicPolysLe (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {M : ℕ} (hM : P.natDegree ≤ M + 1) (s : ℝ) :
    quadLFunctionReal P s =
      ∑ A ∈ monicPolysLeNatDegree F M, (quadChar P A : ℝ) / (polyNorm A : ℝ) ^ s := by
  apply Complex.ofReal_injective
  rw [quadLFunctionReal_cast, quadLFunction_eq_sum_monicPolysLe h2 hPm hPi hM (s : ℂ),
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun A _ ↦ by
    rw [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_natCast]

/-- Degree-slice Dirichlet series representation of `Polynomial.quadLFunction` (terminating at
$n < \deg P$, valid for every $s \in \mathbb{C}$). -/
theorem hasSum_degreeSlice_quadLFunction (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (s : ℂ) :
    HasSum
      (fun n : ℕ ↦ ∑ A ∈ monicPolysOfNatDegree F n, (quadChar P A : ℂ) / (polyNorm A : ℂ) ^ s)
      (quadLFunction P s) := by
  rw [quadLFunction_eq_sum_range, Finset.sum_congr rfl fun n _ ↦
    (sum_slice_quadChar_div_cpow P n s).symm]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  rw [sum_slice_quadChar_div_cpow]
  have h0 : ∑ A ∈ monicPolysOfNatDegree F n, (quadChar P A : ℂ) = 0 := by
    exact_mod_cast sum_monicPolysOfNatDegree_quadChar_eq_zero h2 hPm hPi
      (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))
  rw [h0, zero_mul]

/-- Unordered Dirichlet series representation of `Polynomial.quadLFunction P s` over all monic
polynomials in $F[X]$ for $\mathrm{Re}(s) > 1$. -/
theorem hasSum_monic_quadLFunction (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun A : {A : F[X] // A.Monic} ↦ (quadChar P A.val : ℂ) / (polyNorm A.val : ℂ) ^ s)
      (quadLFunction P s) := by
  let e : (Σ n : ℕ, {A : F[X] // A ∈ monicPolysOfNatDegree F n}) ≃ {A : F[X] // A.Monic} :=
    { toFun := fun p ↦ ⟨p.2.val, ((mem_monicPolysOfNatDegree p.1).mp p.2.property).1⟩
      invFun := fun A ↦
        ⟨A.val.natDegree, ⟨A.val, (mem_monicPolysOfNatDegree _).mpr ⟨A.property, rfl⟩⟩⟩
      left_inv := fun ⟨n, ⟨A, hA⟩⟩ ↦ by obtain ⟨_, rfl⟩ := (mem_monicPolysOfNatDegree n).mp hA; rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.hasSum_iff]
  let g : (Σ n : ℕ, {A : F[X] // A ∈ monicPolysOfNatDegree F n}) → ℂ :=
    fun p ↦ (quadChar P p.2.val : ℂ) / (polyNorm p.2.val : ℂ) ^ s
  have hbound : ∀ p, ‖g p‖ ≤ ((polyNorm p.2.val : ℝ) ^ s.re)⁻¹ := fun ⟨n, ⟨A, hA⟩⟩ ↦ by
    have hAm : A.Monic := ((mem_monicPolysOfNatDegree n).mp hA).1
    have hchi : ‖(quadChar P A : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast quadChar_abs_le_one P A
    dsimp only [g]
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (polyNorm_pos_iff.mpr hAm.ne_zero),
      div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hchi (by positivity)).trans (by rw [one_mul])
  have hsum_g : Summable g := (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound <|
    (summable_sigma_of_nonneg fun _ ↦ by positivity).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, by
        simp_rw [tsum_fintype, Finset.univ_eq_attach,
          Finset.sum_attach (monicPolysOfNatDegree F _) (fun A ↦ ((polyNorm A : ℝ) ^ s.re)⁻¹)]
        exact (hasSum_degreeSlice_inv_polyNorm_rpow (F := F) hs).summable⟩).of_norm
  refine (hasSum_degreeSlice_quadLFunction h2 hPm hPi s).sigma_of_hasSum (fun n ↦ ?_) hsum_g
  have h := hasSum_fintype (fun A : {A : F[X] // A ∈ monicPolysOfNatDegree F n} ↦ g ⟨n, A⟩)
  dsimp only [g] at h
  rw [Finset.univ_eq_attach, Finset.sum_attach (monicPolysOfNatDegree F n)
    (fun A ↦ (quadChar P A : ℂ) / (polyNorm A : ℂ) ^ s)] at h
  exact h

end DefsAndOrthogonality

/-! ### 2. Hyperelliptic $L$-Polynomial Identification and Weil RH Reciprocal Roots -/

section WeilReciprocalRoots

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
private lemma eq_of_monic_irreducible_pow_eq' {P₁ P₂ : F[X]} {k₁ k₂ : ℕ}
    (hP₁m : P₁.Monic) (hP₁i : Irreducible P₁) (hk₁ : 1 ≤ k₁)
    (hP₂m : P₂.Monic) (hP₂i : Irreducible P₂) (heq : P₁ ^ k₁ = P₂ ^ k₂) :
    P₁ = P₂ ∧ k₁ = k₂ := by
  obtain ⟨c, hc⟩ := hP₁i.prime.dvd_of_dvd_pow (heq ▸ dvd_pow_self P₁ (by omega))
  have hassoc : Associated P₁ P₂ :=
    (hP₂i.isUnit_or_isUnit hc).elim (fun h ↦ (hP₁i.not_isUnit h).elim) fun h ↦ ⟨h.unit, hc.symm⟩
  obtain rfl : P₁ = P₂ := eq_of_monic_of_associated hP₁m hP₂m hassoc
  have hdeg := congrArg natDegree heq
  rw [hP₁m.natDegree_pow, hP₁m.natDegree_pow] at hdeg
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hP₁i.natDegree_pos hdeg⟩

/-- Prime-power decomposition of the twisted von Mangoldt degree-slice sum for $n \ge 1$:
$\sum_{\deg A = n} \Lambda_q(A) \chi_P(A) = \sum_{d \mid n} d \sum_{Q \in \mathcal{P}_d}
\chi_P(Q)^{n/d}$. -/
theorem sum_monicPolysOfNatDegree_polyVonMangoldt_mul_quadChar (h2 : (2 : F) ≠ 0) {P : F[X]}
    (hPm : P.Monic) {n : ℕ} (hn : 0 < n) :
    ∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℤ) * quadChar P A =
      ∑ d ∈ n.divisors, (d : ℤ) * ∑ Q ∈ monicIrreduciblesFinset F d, quadChar P Q ^ (n / d) := by
  classical
  let T : Finset (Σ _ : ℕ, F[X]) := n.divisors.sigma (monicIrreduciblesFinset F)
  have hbij : ∑ x ∈ T, (x.1 : ℤ) * quadChar P x.2 ^ (n / x.1) =
      ∑ A ∈ (monicPolysOfNatDegree F n).filter (fun A ↦ polyVonMangoldt A ≠ 0),
        (polyVonMangoldt A : ℤ) * quadChar P A := by
    refine Finset.sum_bij (fun x _ ↦ x.2 ^ (n / x.1)) ?_ ?_ ?_ ?_
    · rintro ⟨d, Q⟩ hx
      simp only [T, Finset.mem_sigma, Nat.mem_divisors, mem_monicIrreduciblesFinset] at hx
      obtain ⟨⟨hdvd, _⟩, hQm, hQi, hdeg⟩ := hx
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      rw [Finset.mem_filter, mem_monicPolysOfNatDegree,
        polyVonMangoldt_prime_pow hQm hQi (Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos),
        hdeg, hQm.natDegree_pow, hdeg, Nat.div_mul_cancel hdvd]
      exact ⟨⟨hQm.pow _, rfl⟩, hdpos.ne'⟩
    · rintro ⟨d₁, Q₁⟩ hx₁ ⟨d₂, Q₂⟩ hx₂ (heq : Q₁ ^ (n / d₁) = Q₂ ^ (n / d₂))
      simp only [T, Finset.mem_sigma, Nat.mem_divisors, mem_monicIrreduciblesFinset] at hx₁ hx₂
      obtain ⟨rfl, _⟩ := eq_of_monic_irreducible_pow_eq' hx₁.2.1 hx₁.2.2.1
        (Nat.div_pos (Nat.le_of_dvd hn hx₁.1.1) (Nat.pos_of_dvd_of_pos hx₁.1.1 hn))
        hx₂.2.1 hx₂.2.2.1 heq
      obtain rfl : d₁ = d₂ := hx₁.2.2.2.symm.trans hx₂.2.2.2; rfl
    · intro A hA
      rw [Finset.mem_filter, mem_monicPolysOfNatDegree] at hA
      have hex : ∃ Q : F[X], ∃ k ≥ 1, Q.Monic ∧ Irreducible Q ∧ A = Q ^ k := by
        by_contra hno; exact hA.2 (polyVonMangoldt_eq_zero_of_not_prime_pow hno)
      obtain ⟨Q, k, _, hQm, hQi, rfl⟩ := hex
      have hdeg_eq : k * Q.natDegree = n := by rw [← hQm.natDegree_pow, hA.1.2]
      exact ⟨⟨Q.natDegree, Q⟩, Finset.mem_sigma.mpr
        ⟨Nat.mem_divisors.mpr ⟨⟨k, by rw [mul_comm, hdeg_eq]⟩, hn.ne'⟩,
          mem_monicIrreduciblesFinset.mpr ⟨hQm, hQi, rfl⟩⟩,
        by rw [← hdeg_eq, Nat.mul_div_cancel _ hQi.natDegree_pos]⟩
    · rintro ⟨d, Q⟩ hx
      simp only [T, Finset.mem_sigma, Nat.mem_divisors, mem_monicIrreduciblesFinset] at hx
      rw [polyVonMangoldt_prime_pow hx.2.1 hx.2.2.1
        (Nat.div_pos (Nat.le_of_dvd hn hx.1.1) (Nat.pos_of_dvd_of_pos hx.1.1 hn)), hx.2.2.2,
        quadChar_pow_right h2 hPm]
  have hfilt : ∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℤ) * quadChar P A =
      ∑ A ∈ (monicPolysOfNatDegree F n).filter (fun A ↦ polyVonMangoldt A ≠ 0),
        (polyVonMangoldt A : ℤ) * quadChar P A := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun A _ ↦ by
      split_ifs with h
      · rfl
      · simp [not_not.mp h]
  rw [hfilt, ← hbij, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Finset.mul_sum]

private noncomputable def localQuadEuler (d : ℕ) (c : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun k ↦ if d ∣ k then c ^ (k / d) else 0

private lemma localQuadEuler_mul_one_sub {d : ℕ} (hd : 0 < d) (c : ℂ) :
    localQuadEuler d c * (1 - PowerSeries.C c * PowerSeries.X ^ d) = 1 := by
  rw [mul_sub, mul_one, show localQuadEuler d c * (PowerSeries.C c * PowerSeries.X ^ d) =
      PowerSeries.C c * (PowerSeries.X ^ d * localQuadEuler d c) by ring]
  ext k
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one,
    localQuadEuler, PowerSeries.coeff_mk]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Nat.not_le.mpr hd]
  · simp only [hk0, ↓reduceIte]
    by_cases hdk : d ≤ k
    · have hdvd : d ∣ k ↔ d ∣ k - d := by
        conv_lhs => rw [(Nat.sub_add_cancel hdk).symm]
        exact Nat.dvd_add_self_right
      simp only [hdk, ↓reduceIte, PowerSeries.coeff_mk]
      by_cases h : d ∣ k - d
      · simp only [hdvd.mpr h, h, ↓reduceIte]
        obtain ⟨r, hr⟩ := h
        have hk : k = d * (r + 1) := by rw [mul_add, mul_one, ← hr]; omega
        rw [hr, hk, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd, pow_succ',
          sub_self]
      · simp [mt hdvd.mp h, h]
    · have hnd : ¬ d ∣ k := fun h ↦ hdk (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h)
      simp [hdk, hnd]

private lemma localQuadEuler_eq_seqZeta {d : ℕ} (hd : 0 < d) (c : ℂ) :
    localQuadEuler d c =
      PowerSeries.seqZeta (fun n ↦ if d ∣ n then (d : ℂ) * c ^ (n / d) else 0) := by
  have heul := localQuadEuler_mul_one_sub hd c
  have hcc : PowerSeries.constantCoeff (localQuadEuler d c) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, localQuadEuler, PowerSeries.coeff_mk]
    simp
  rw [← PowerSeries.logOf_inj hcc (PowerSeries.constantCoeff_seqZeta _),
    PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff hcc]
  have hu : IsUnit (1 - PowerSeries.C c * (PowerSeries.X : ℂ⟦X⟧) ^ d) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hd.ne'])
  apply hu.mul_right_cancel
  rw [mul_assoc, heul, mul_one]
  have hleib := congrArg PowerSeries.derivative heul
  rw [Derivation.leibniz, PowerSeries.derivative_one, map_sub, PowerSeries.derivative_one,
    zero_sub, smul_eq_mul, smul_eq_mul, mul_neg] at hleib
  have hderiv : PowerSeries.derivative (localQuadEuler d c) *
        (1 - PowerSeries.C c * (PowerSeries.X : ℂ⟦X⟧) ^ d) =
      localQuadEuler d c *
        PowerSeries.derivative (PowerSeries.C c * (PowerSeries.X : ℂ⟦X⟧) ^ d) := by
    linear_combination hleib
  have hder : PowerSeries.derivative (PowerSeries.C c * (PowerSeries.X : ℂ⟦X⟧) ^ d) =
      PowerSeries.C ((d : ℂ) * c) * PowerSeries.X ^ (d - 1) := by
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
      PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one,
      ← map_natCast (PowerSeries.C (R := ℂ)) d, map_mul]; ring
  rw [hderiv, hder,
    show localQuadEuler d c * (PowerSeries.C ((d : ℂ) * c) * PowerSeries.X ^ (d - 1)) =
      PowerSeries.C ((d : ℂ) * c) * (PowerSeries.X ^ (d - 1) * localQuadEuler d c) by ring]
  ext k
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  by_cases hkd1 : d - 1 ≤ k
  · have hdvd : d ∣ k + 1 ↔ d ∣ k - (d - 1) := by
      conv_lhs => rw [show k + 1 = (k - (d - 1)) + d by omega]
      exact Nat.dvd_add_self_right
    simp only [hkd1, ↓reduceIte, localQuadEuler, PowerSeries.coeff_mk]
    by_cases h : d ∣ k - (d - 1)
    · simp only [hdvd.mpr h, h, ↓reduceIte]
      obtain ⟨r, hr⟩ := h
      have hk1 : k + 1 = d * (r + 1) := by rw [mul_add, mul_one, ← hr]; omega
      rw [hr, hk1, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd, pow_succ']; ring
    · simp [mt hdvd.mp h, h]
  · have hnd : ¬ d ∣ k + 1 := fun h ↦ by have := Nat.le_of_dvd (Nat.succ_pos k) h; omega
    simp [hkd1, hnd]

private lemma coeff_prod_localQuadEuler [DecidableEq F] (h2 : (2 : F) ≠ 0) {P : F[X]}
    (hPm : P.Monic) (T : Finset F[X]) (hT : ∀ Q ∈ T, Q.Monic ∧ Irreducible Q) :
    ∀ m : ℕ,
      PowerSeries.coeff m (∏ Q ∈ T, localQuadEuler Q.natDegree (quadChar P Q : ℂ)) =
        ∑ A ∈ monicPolysOfNatDegree F m,
          if ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors A, Q ∈ T then
            (quadChar P A : ℂ)
          else 0 := by
  induction T using Finset.induction with
  | empty =>
    intro m; rw [Finset.prod_empty, PowerSeries.coeff_one]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [monicPolysOfNatDegree_zero, UniqueFactorizationMonoid.normalizedFactors_one,
        quadChar_one_right h2 hPm]
    · simp only [hm0, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      obtain ⟨hAm, hAdeg⟩ := (mem_monicPolysOfNatDegree m).mp hA
      obtain ⟨Q, hQi, hQdvd⟩ := WfDvdMonoid.exists_irreducible_factor
        (not_isUnit_of_natDegree_pos A (by omega)) hAm.ne_zero
      have hmem : normalize Q ∈ UniqueFactorizationMonoid.normalizedFactors A :=
        (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hAm.ne_zero).mpr
          ⟨(normalize_associated Q).symm.irreducible hQi, normalize_idem Q,
            (normalize_associated Q).dvd_iff_dvd_left.mpr hQdvd⟩
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h _ hmem) (Finset.notMem_empty _)
  | insert Q₀ T hQ₀ ih =>
    intro m
    have ⟨hQ₀m, hQ₀i⟩ := hT Q₀ (Finset.mem_insert_self Q₀ T)
    have hT' : ∀ Q ∈ T, Q.Monic ∧ Irreducible Q := fun Q hQ ↦ hT Q (Finset.mem_insert_of_mem hQ)
    have hd₀ : 0 < Q₀.natDegree := hQ₀i.natDegree_pos
    have hnormQ₀ : normalize Q₀ = Q₀ :=
      (Polynomial.normalize_eq_self_iff_monic hQ₀m.ne_zero).mpr hQ₀m
    rw [Finset.prod_insert hQ₀, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        PowerSeries.coeff a (localQuadEuler Q₀.natDegree (quadChar P Q₀ : ℂ)) *
          PowerSeries.coeff b (∏ Q ∈ T, localQuadEuler Q.natDegree (quadChar P Q : ℂ)))]
    simp_rw [ih hT', localQuadEuler, PowerSeries.coeff_mk, ← Finset.sum_filter]
    let S_T : ℕ → Finset F[X] := fun b ↦ (monicPolysOfNatDegree F b).filter
      (fun A ↦ ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors A, Q ∈ T)
    have hstep : ∑ i ∈ Finset.range (m + 1),
        (if Q₀.natDegree ∣ i then (quadChar P Q₀ : ℂ) ^ (i / Q₀.natDegree) else 0) *
          ∑ B ∈ S_T (m - i), (quadChar P B : ℂ) =
        ∑ i ∈ (Finset.range (m + 1)).filter (Q₀.natDegree ∣ ·),
          ∑ B ∈ S_T (m - i), (quadChar P (Q₀ ^ (i / Q₀.natDegree) * B) : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ by
        split_ifs with hdi
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ ↦ by
            rw [quadChar_mul_right h2 hPm, quadChar_pow_right h2 hPm, Int.cast_mul, Int.cast_pow]
        · rw [zero_mul]
    rw [hstep, ← Finset.sum_sigma ((Finset.range (m + 1)).filter (Q₀.natDegree ∣ ·))
      (fun i ↦ S_T (m - i)) (fun x ↦ (quadChar P (Q₀ ^ (x.1 / Q₀.natDegree) * x.2) : ℂ))]
    refine Finset.sum_bij (fun x _ ↦ Q₀ ^ (x.1 / Q₀.natDegree) * x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨i, B⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
        mem_monicPolysOfNatDegree, S_T] at hx ⊢
      obtain ⟨⟨him, hdi⟩, ⟨hBm, hBdeg⟩, hBfac⟩ := hx
      refine ⟨⟨(hQ₀m.pow _).mul hBm, by
        rw [(hQ₀m.pow _).natDegree_mul hBm, hQ₀m.natDegree_pow,
          Nat.div_mul_cancel hdi, hBdeg]; omega⟩, fun Q hQ ↦ ?_⟩
      rw [UniqueFactorizationMonoid.normalizedFactors_mul (hQ₀m.pow _).ne_zero hBm.ne_zero,
        Irreducible.normalizedFactors_pow hQ₀i, hnormQ₀, Multiset.mem_add] at hQ
      rcases hQ with hrep | hBmem
      · rw [Multiset.eq_of_mem_replicate hrep]; exact Finset.mem_insert_self Q₀ T
      · exact Finset.mem_insert_of_mem (hBfac Q hBmem)
    · rintro ⟨i₁, B₁⟩ hx₁ ⟨i₂, B₂⟩ hx₂ (heq : Q₀ ^ (i₁ / Q₀.natDegree) * B₁ =
        Q₀ ^ (i₂ / Q₀.natDegree) * B₂)
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
        mem_monicPolysOfNatDegree, S_T] at hx₁ hx₂
      have hcnt : ∀ (e : ℕ) {B : F[X]}, B.Monic →
          (∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors B, Q ∈ T) →
          (UniqueFactorizationMonoid.normalizedFactors (Q₀ ^ e * B)).count Q₀ = e :=
        fun e B hBm hBfac ↦ by
          rw [UniqueFactorizationMonoid.normalizedFactors_mul (hQ₀m.pow e).ne_zero hBm.ne_zero,
            Irreducible.normalizedFactors_pow hQ₀i, hnormQ₀, Multiset.count_add,
            Multiset.count_replicate_self,
            Multiset.count_eq_zero_of_notMem (fun hm ↦ hQ₀ (hBfac Q₀ hm)), add_zero]
      have he_eq : i₁ / Q₀.natDegree = i₂ / Q₀.natDegree := by
        rw [← hcnt (i₁ / Q₀.natDegree) hx₁.2.1.1 hx₁.2.2, heq,
          hcnt (i₂ / Q₀.natDegree) hx₂.2.1.1 hx₂.2.2]
      have hi_eq : i₁ = i₂ := by
        rw [← Nat.div_mul_cancel hx₁.1.2, he_eq, Nat.div_mul_cancel hx₂.1.2]
      subst hi_eq; exact Sigma.ext rfl (heq_of_eq (mul_left_cancel₀ (hQ₀m.pow _).ne_zero heq))
    · intro A hA
      simp only [Finset.mem_filter, mem_monicPolysOfNatDegree] at hA
      obtain ⟨⟨hAm, hAdeg⟩, hAfac⟩ := hA
      let e := (UniqueFactorizationMonoid.normalizedFactors A).count Q₀
      have hrep_le : Multiset.replicate e Q₀ ≤ UniqueFactorizationMonoid.normalizedFactors A :=
        Multiset.le_iff_count.mpr fun Q ↦ by
          by_cases hQ : Q = Q₀; · subst hQ; simp [e]
          · simp [Multiset.count_replicate, Ne.symm hQ]
      obtain ⟨B, hB⟩ : Q₀ ^ e ∣ A :=
        (UniqueFactorizationMonoid.prod_normalizedFactors hAm.ne_zero).dvd_iff_dvd_right.mp
          (by simpa [Multiset.prod_replicate] using Multiset.prod_dvd_prod_of_le hrep_le)
      have hBm : B.Monic := (hQ₀m.pow e).of_mul_monic_left (hB ▸ hAm)
      have hdeg_sum : e * Q₀.natDegree + B.natDegree = m := by
        rw [← hQ₀m.natDegree_pow, ← (hQ₀m.pow e).natDegree_mul hBm, ← hB, hAdeg]
      have hBfac : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors B, Q ∈ T := fun Q hQ ↦ by
        have hfeq : UniqueFactorizationMonoid.normalizedFactors A =
            Multiset.replicate e Q₀ + UniqueFactorizationMonoid.normalizedFactors B := by
          rw [hB, UniqueFactorizationMonoid.normalizedFactors_mul (hQ₀m.pow e).ne_zero hBm.ne_zero,
            Irreducible.normalizedFactors_pow hQ₀i, hnormQ₀]
        have hQne : Q ≠ Q₀ := by
          intro hQeq
          rw [hQeq] at hQ
          have hc := congrArg (Multiset.count Q₀) hfeq
          rw [Multiset.count_add, Multiset.count_replicate_self] at hc
          have := Multiset.count_pos.mpr hQ; omega
        have hQmem := hAfac Q (hfeq ▸ Multiset.mem_add.mpr (Or.inr hQ))
        exact (Finset.mem_insert.mp hQmem).resolve_left hQne
      refine ⟨⟨e * Q₀.natDegree, B⟩, ?_, by rw [Nat.mul_div_cancel e hd₀, ← hB]⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
        mem_monicPolysOfNatDegree, S_T]
      exact ⟨⟨by omega, dvd_mul_left Q₀.natDegree e⟩, ⟨hBm, by omega⟩, hBfac⟩

private lemma seqZeta_multiset_sum_pow_mul_prod (M : Multiset ℂ) :
    PowerSeries.seqZeta (fun n ↦ (M.map (· ^ n)).sum) *
      (M.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod = 1 := by
  induction M using Multiset.induction_on with
  | empty =>
    change PowerSeries.seqZeta 0 * 1 = 1; rw [PowerSeries.seqZeta_zero, mul_one]
  | cons α s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    rw [PowerSeries.seqZeta_add_apply]
    calc PowerSeries.seqZeta (fun n ↦ α ^ n) * PowerSeries.seqZeta (fun n ↦ (s.map (· ^ n)).sum) *
            ((1 - PowerSeries.C α * PowerSeries.X) *
              (s.map fun β ↦ 1 - PowerSeries.C β * PowerSeries.X).prod)
        = (PowerSeries.seqZeta (fun n ↦ α ^ n) * (1 - PowerSeries.C α * PowerSeries.X)) *
            (PowerSeries.seqZeta (fun n ↦ (s.map (· ^ n)).sum) *
              (s.map fun β ↦ 1 - PowerSeries.C β * PowerSeries.X).prod) := by ring
      _ = 1 := by rw [PowerSeries.seqZeta_geom_mul_one_sub α, ih, mul_one]

/-- **Hyperelliptic $L$-Polynomial Identification and Weil RH Reciprocal Roots**: for $(2 : F) \ne
0$ and monic irreducible $P \in F[X]$, `quadLPoly P` equals $L(T)$ (odd $\deg P$) or $(1 - T) L(T)$
(even $\deg P$) where $L \in \mathbb{Z}[T]$ is the hyperelliptic $L$-polynomial with reciprocal
roots on $|\alpha| = \sqrt{|F|}$, functional equation, and von Mangoldt trace formula. -/
theorem exists_reciprocalRoots_quadLPoly (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) :
    ∃ (L : ℤ[X]) (R : Multiset ℂ),
      quadLPoly P = (if Odd P.natDegree then 1 else 1 - Polynomial.X) * L ∧
      L.coeff 0 = 1 ∧
      L.natDegree = (if Odd P.natDegree then P.natDegree - 1 else P.natDegree - 2) ∧
      (∀ t : ℂ, t ≠ 0 → Polynomial.aeval t L =
        (Nat.card F : ℂ) ^ (L.natDegree / 2) * t ^ L.natDegree *
          Polynomial.aeval (1 / ((Nat.card F : ℂ) * t)) L) ∧
      R.card = L.natDegree ∧
      (∀ α ∈ R, ‖α‖ = Real.sqrt (Nat.card F)) ∧
      L.map (Int.castRingHom ℂ) = (R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod ∧
      ∀ n : ℕ, 0 < n →
        (∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℂ) * (quadChar P A : ℂ)) =
          -(if Odd P.natDegree then (0 : ℂ) else 1) - (R.map (· ^ n)).sum := by
  let _ : DecidableEq F := Classical.decEq F
  let u : F := (-1 : F) ^ P.natDegree
  have hu : u ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  let D : F[X] := C u * P
  have hassoc : Associated P D :=
    ⟨(isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu)).unit, mul_comm P (C u)⟩
  have hDsq : Squarefree D := hassoc.squarefree_iff.mp hPi.squarefree
  have hDdeg : D.natDegree = P.natDegree := natDegree_C_mul hu
  have hDinf : quadInftySign D = if Odd P.natDegree then 0 else 1 := by
    by_cases hodd : Odd P.natDegree
    · simp only [hodd, ↓reduceIte]; exact quadInftySign_of_odd (hDdeg.symm ▸ hodd)
    · have heven := Nat.not_odd_iff_even.mp hodd
      have hDP : D = P := by simp [D, u, heven.neg_one_pow]
      simp only [hodd, ↓reduceIte, hDP]
      exact quadInftySign_of_even_isSquare heven (by rw [hPm.leadingCoeff]; exact IsSquare.one)
  obtain ⟨L, R, hL0, hLdeg, hLfe, hRcard, hRnorm, hRprod, htrace⟩ :=
    exists_quadReciprocalRoots_of_squarefree h2 hDsq (hDdeg.symm ▸ hPi.natDegree_pos)
  rw [hDdeg] at hLdeg
  have htrace' : ∀ n : ℕ, 0 < n →
      (∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℂ) * (quadChar P A : ℂ)) =
        -(if Odd P.natDegree then (0 : ℂ) else 1) - (R.map (· ^ n)).sum := fun n hn ↦ by
    have hC := congrArg (Int.cast : ℤ → ℂ)
      (sum_monicPolysOfNatDegree_polyVonMangoldt_mul_quadChar h2 hPm hn)
    push_cast at hC
    have hvm : (∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℂ) * (quadChar P A : ℂ)) =
        ∑ d ∈ n.divisors, (d : ℂ) *
          ∑ Q ∈ monicIrreduciblesFinset F d, (quadChar Q D : ℂ) ^ (n / d) :=
      hC.trans <| Finset.sum_congr rfl fun d _ ↦ congrArg ((d : ℂ) * ·) <|
        Finset.sum_congr rfl fun Q hQ ↦ by
          rw [quadChar_twist_eq_symm h2 hPm (mem_monicIrreduciblesFinset.mp hQ).1]
    have hinf_pow : (quadInftySign D : ℂ) ^ n = if Odd P.natDegree then (0 : ℂ) else 1 := by
      rw [hDinf]; split_ifs <;> simp [hn.ne']
    have ht := htrace n hn; rw [hinf_pow] at ht; linear_combination hvm + ht
  let P_tgt : ℤ[X] := (if Odd P.natDegree then 1 else 1 - Polynomial.X) * L
  have hpoly_eq : quadLPoly P = P_tgt := by
    let c : ℕ → ℂ := fun n ↦
      ∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℂ) * (quadChar P A : ℂ)
    let S_roots : Multiset ℂ := if Odd P.natDegree then R else 1 ::ₘ R
    have hseq_eq : PowerSeries.seqZeta c =
        ((P_tgt.map (Int.castRingHom ℂ) : ℂ[X]) : ℂ⟦X⟧) := by
      have hmul_c : PowerSeries.seqZeta c *
          PowerSeries.seqZeta (fun n ↦ (S_roots.map (· ^ n)).sum) = 1 := by
        rw [← PowerSeries.seqZeta_add_apply]
        refine (PowerSeries.seqZeta_congr fun n hn0 ↦ ?_).trans PowerSeries.seqZeta_zero
        have hc := htrace' n (Nat.pos_of_ne_zero hn0)
        dsimp only [c, S_roots]; split_ifs at hc ⊢ <;> simp [hc]
      have hprod_ps : (S_roots.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod =
          ((P_tgt.map (Int.castRingHom ℂ) : ℂ[X]) : ℂ⟦X⟧) := by
        have hmap : P_tgt.map (Int.castRingHom ℂ) =
            (S_roots.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod := by
          dsimp only [P_tgt, S_roots]; split_ifs <;> simp [hRprod]
        rw [hmap, ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
        exact congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ by simp)
      rw [← hprod_ps]
      have hinv := seqZeta_multiset_sum_pow_mul_prod S_roots
      calc PowerSeries.seqZeta c
          = PowerSeries.seqZeta c * (PowerSeries.seqZeta (fun n ↦ (S_roots.map (· ^ n)).sum) *
              (S_roots.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod) := by
            rw [hinv, mul_one]
        _ = (PowerSeries.seqZeta c * PowerSeries.seqZeta (fun n ↦ (S_roots.map (· ^ n)).sum)) *
              (S_roots.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod := by ring
        _ = (S_roots.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod := by
            rw [hmul_c, one_mul]
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m; apply Int.cast_injective (α := ℂ)
    rw [show (P_tgt.coeff m : ℂ) = PowerSeries.coeff m (PowerSeries.seqZeta c) by
      rw [hseq_eq, Polynomial.coeff_coe, Polynomial.coeff_map, Int.coe_castRingHom]]
    let S := monicIrreduciblesLeFinset F m
    let c_S : ℕ → ℂ := fun n ↦ ∑ Q ∈ S,
      if Q.natDegree ∣ n then (Q.natDegree : ℂ) * (quadChar P Q : ℂ) ^ (n / Q.natDegree) else 0
    have hprod_S : (∏ Q ∈ S, localQuadEuler Q.natDegree (quadChar P Q : ℂ)) =
        PowerSeries.seqZeta c_S := by
      rw [PowerSeries.seqZeta_sum]
      exact Finset.prod_congr rfl fun Q hQ ↦
        localQuadEuler_eq_seqZeta ((mem_monicIrreduciblesLeFinset m).mp hQ).2.1.natDegree_pos _
    have hagree : ∀ n, 1 ≤ n → n ≤ m → c n = c_S n := fun n hn1 hnm ↦ by
      have hc_eq := congrArg (Int.cast : ℤ → ℂ)
        (sum_monicPolysOfNatDegree_polyVonMangoldt_mul_quadChar h2 hPm (by omega : 0 < n))
      push_cast at hc_eq
      change c n = c_S n; dsimp only [c, c_S, S]; rw [hc_eq, sum_monicIrreduciblesLeFinset]
      have hslice : ∀ d ∈ Finset.Icc 1 m,
          ∑ Q ∈ monicIrreduciblesFinset F d,
              (if Q.natDegree ∣ n then (Q.natDegree : ℂ) * (quadChar P Q : ℂ) ^ (n / Q.natDegree)
                else 0) =
            if d ∣ n then (d : ℂ) * ∑ Q ∈ monicIrreduciblesFinset F d, (quadChar P Q : ℂ) ^ (n / d)
            else 0 := fun d _ ↦ by
        split_ifs with hdn
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun Q hQ ↦ by
            rw [(mem_monicIrreduciblesFinset.mp hQ).2.2, ite_eq_left_iff.mpr fun h ↦ absurd hdn h]
        · exact Finset.sum_eq_zero fun Q hQ ↦ by
            rw [(mem_monicIrreduciblesFinset.mp hQ).2.2, ite_eq_right_iff.mpr fun h ↦ absurd h hdn]
      rw [Finset.sum_congr rfl hslice, ← Finset.sum_filter]
      have hset : n.divisors = (Finset.Icc 1 m).filter (· ∣ n) := by
        ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
          (Nat.le_of_dvd (by omega) hd).trans hnm⟩, hd⟩, fun ⟨_, hd⟩ ↦ ⟨hd, by omega⟩⟩
      rw [hset]
    rw [TauCeti.coeff_seqZeta_eq_of_eq_le hagree le_rfl, ← hprod_S,
      coeff_prod_localQuadEuler h2 hPm S (fun Q hQ ↦
        let h := (mem_monicIrreduciblesLeFinset m).mp hQ; ⟨h.1, h.2.1⟩) m,
      coeff_quadLPoly_eq_sum h2 hPm hPi m, Int.cast_sum]
    refine Finset.sum_congr rfl fun A hA ↦ (ite_eq_left_iff.mpr fun hnot ↦ False.elim <| hnot
      fun Q hQ ↦ ?_).symm
    obtain ⟨hAm, hAdeg⟩ := (mem_monicPolysOfNatDegree m).mp hA
    obtain ⟨hQi, hQm, hQdvd⟩ := (Polynomial.mem_normalizedFactors_iff hAm.ne_zero).mp hQ
    exact (mem_monicIrreduciblesLeFinset m).mpr
      ⟨hQm, hQi, hAdeg ▸ natDegree_le_of_dvd hQdvd hAm.ne_zero⟩
  exact ⟨L, R, hpoly_eq, hL0, hLdeg, hLfe, hRcard, hRnorm, hRprod, htrace'⟩

end WeilReciprocalRoots

/-! ### 3. Functional Equation and Approximate Functional Equation (Odd Degree) -/

section ApproximateFE

variable {F : Type*} [Field F] [Finite F]

/-- For $(2 : F) \ne 0$ and monic irreducible $P$ of odd degree $2g + 1$,
`(quadLPoly P).natDegree = 2 * g`. -/
theorem natDegree_quadLPoly_of_odd (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {g : ℕ} (hdeg : P.natDegree = 2 * g + 1) :
    (quadLPoly P).natDegree = 2 * g := by
  obtain ⟨L, -, hLP, -, hLdeg, -, -, -, -, -⟩ := exists_reciprocalRoots_quadLPoly h2 hPm hPi
  have hodd : Odd (2 * g + 1) := ⟨g, rfl⟩
  rw [hdeg] at hLP hLdeg; simp only [hodd, ↓reduceIte, one_mul, Nat.add_sub_cancel] at hLP hLdeg
  rw [hLP, hLdeg]

private lemma poly_eq_of_eval_ne_zero {p q : ℂ[X]}
    (h : ∀ t : ℂ, t ≠ 0 → p.eval t = q.eval t) : p = q := by
  by_contra hne
  have hinf : (Set.univ \ {(0 : ℂ)} : Set ℂ).Infinite :=
    Set.infinite_univ.sdiff (Set.finite_singleton 0)
  obtain ⟨t, ht, hnot⟩ := hinf.exists_notMem_finset (p - q).roots.toFinset
  exact hnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr
    (by simp [Polynomial.IsRoot, h t (by simpa using ht)])))

/-- **Coefficient Symmetry for Odd-Degree $L$-Polynomials**: for $\deg P = 2g + 1$ and $k \le g$,
$[T^{2g - k}] L(T, \chi_P) = |F|^{g - k} [T^k] L(T, \chi_P)$. -/
theorem coeff_quadLPoly_symm_of_odd (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {g : ℕ} (hdeg : P.natDegree = 2 * g + 1) {k : ℕ} (hk : k ≤ g) :
    (quadLPoly P).coeff (2 * g - k) = (Nat.card F : ℤ) ^ (g - k) * (quadLPoly P).coeff k := by
  obtain ⟨L, -, hLP, -, hLdeg, hLfe, -, -, -, -⟩ := exists_reciprocalRoots_quadLPoly h2 hPm hPi
  have hodd : Odd (2 * g + 1) := ⟨g, rfl⟩
  rw [hdeg] at hLP hLdeg; simp only [hodd, ↓reduceIte, one_mul, Nat.add_sub_cancel] at hLP hLdeg
  rw [hLP]
  set q : ℂ := (Nat.card F : ℂ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let Q : ℂ[X] := ∑ i ∈ Finset.range (2 * g + 1),
    Polynomial.monomial i ((L.coeff (2 * g - i) : ℂ) * q ^ ((i : ℤ) - (g : ℤ)))
  have hpoly : L.map (Int.castRingHom ℂ) = Q := poly_eq_of_eval_ne_zero fun t ht ↦ by
    have hfe := hLfe t ht; rw [hLdeg, Nat.mul_div_cancel_left g two_pos] at hfe
    rw [show (L.map (Int.castRingHom ℂ)).eval t = Polynomial.aeval t L by
      rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl,
      hfe, Polynomial.aeval_eq_sum_range' (n := 2 * g + 1) (by omega), Finset.mul_sum,
      Polynomial.eval_finsetSum]
    simp_rw [Polynomial.eval_monomial]
    refine Finset.sum_bij (fun j _ ↦ 2 * g - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
      (fun i hi ↦ ⟨2 * g - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by have := Finset.mem_range.mp hi; omega⟩)
      fun j hj ↦ ?_
    have hj' : j ≤ 2 * g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show 2 * g - (2 * g - j) = j by omega]
    simp only [Algebra.smul_def, eq_intCast, one_div, inv_pow, mul_pow, mul_inv]
    have hpt : t ^ (2 * g) * (t ^ j)⁻¹ = t ^ (2 * g - j) := by
      rw [← pow_sub_mul_pow t hj', mul_assoc, mul_inv_cancel₀ (pow_ne_zero j ht), mul_one]
    have hpq : q ^ g * (q ^ j)⁻¹ = q ^ (((2 * g - j : ℕ) : ℤ) - (g : ℤ)) := by
      rw [← zpow_natCast q g, ← zpow_natCast q j, ← div_eq_mul_inv, ← zpow_sub₀ hq0]
      congr 1; rw [Nat.cast_sub hj']; push_cast; ring
    calc q ^ g * t ^ (2 * g) * ((L.coeff j : ℂ) * ((q ^ j)⁻¹ * (t ^ j)⁻¹))
        = (L.coeff j : ℂ) * (q ^ g * (q ^ j)⁻¹) * (t ^ (2 * g) * (t ^ j)⁻¹) := by ring
      _ = (L.coeff j : ℂ) * q ^ (((2 * g - j : ℕ) : ℤ) - (g : ℤ)) * t ^ (2 * g - j) := by
          rw [hpq, hpt]
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (2 * g - k)) hpoly
  rw [Polynomial.coeff_map, Int.coe_castRingHom] at hcoeff
  have hQcoeff : Q.coeff (2 * g - k) = (L.coeff k : ℂ) * q ^ (g - k) := by
    dsimp only [Q]; rw [finsetSum_coeff]
    simp only [coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range,
      ite_eq_left_iff.mpr fun h ↦ absurd (show 2 * g - k < 2 * g + 1 by omega) h,
      show 2 * g - (2 * g - k) = k by omega]
    rw [show (((2 * g - k : ℕ) : ℤ) - (g : ℤ)) = ((g - k : ℕ) : ℤ) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hk]; push_cast; ring, zpow_natCast]
  apply Int.cast_injective (α := ℂ); rw [hcoeff, hQcoeff]; push_cast; ring

private lemma natCard_cpow_approx_fe_factor {q : ℕ} (hq : 0 < q) {g k : ℕ} (hkg : k ≤ g) (s : ℂ) :
    ((q : ℂ) ^ (g - k)) * ((q : ℂ) ^ (-s)) ^ (2 * g - k) =
      (q : ℂ) ^ ((g : ℂ) * (1 - 2 * s)) * ((q : ℂ) ^ (-(1 - s))) ^ k := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Complex.cpow_def_of_ne_zero hqC, Complex.cpow_def_of_ne_zero hqC,
    Complex.cpow_def_of_ne_zero hqC, show (q : ℂ) ^ (g - k) =
      Complex.exp (((g - k : ℕ) : ℂ) * Complex.log (q : ℂ)) by
        rw [Complex.exp_natCast_mul, Complex.exp_log hqC],
    ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; rw [Nat.cast_sub hkg, Nat.cast_sub (show k ≤ 2 * g by omega)]; push_cast; ring

/-- **Approximate Functional Equation (Complex Form)**: for $(2 : F) \ne 0$, monic irreducible
$P \in F[X]$ with $\deg P = 2g + 1$ ($g \ge 1$), and every $s \in \mathbb{C}$,
$$L(s, \chi_P) = \sum_{\deg A \le g} \frac{\chi_P(A)}{|A|^s}
  + |F|^{g(1 - 2s)} \sum_{\deg A \le g - 1} \frac{\chi_P(A)}{|A|^{1 - s}}.$$ -/
theorem quadLFunction_approx_fe_of_odd (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {g : ℕ} (hdeg : P.natDegree = 2 * g + 1) (hg : 1 ≤ g) (s : ℂ) :
    quadLFunction P s =
      (∑ A ∈ monicPolysLeNatDegree F g, (quadChar P A : ℂ) / (polyNorm A : ℂ) ^ s) +
        (Nat.card F : ℂ) ^ ((g : ℂ) * (1 - 2 * s)) *
          ∑ A ∈ monicPolysLeNatDegree F (g - 1),
            (quadChar P A : ℂ) / (polyNorm A : ℂ) ^ (1 - s) := by
  rw [quadLFunction_eq_sum_range, hdeg]
  have hsplit : Finset.range (2 * g + 1) = Finset.range (g + 1) ∪ Finset.Icc (g + 1) (2 * g) := by
    ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2' ↦ by
    rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2'; omega)]
  congr 1
  · rw [sum_monicPolysLeNatDegree]
    exact Finset.sum_congr rfl fun n _ ↦ (sum_slice_quadChar_div_cpow P n s).symm
  · rw [sum_monicPolysLeNatDegree, Finset.mul_sum]; simp_rw [sum_slice_quadChar_div_cpow]
    refine Finset.sum_bij (fun n _ ↦ 2 * g - n)
      (fun n hn ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hn; omega))
      (fun n₁ hn₁ n₂ hn₂ _ ↦ by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
      (fun k hk ↦ ⟨2 * g - k, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega),
        by have := Finset.mem_range.mp hk; omega⟩)
      fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn; set k := 2 * g - n
    have hkn : n = 2 * g - k := by omega
    have hkg : k ≤ g := by omega
    have hsym := coeff_quadLPoly_symm_of_odd h2 hPm hPi hdeg hkg
    rw [coeff_quadLPoly_eq_sum h2 hPm hPi, coeff_quadLPoly_eq_sum h2 hPm hPi] at hsym
    have hsymC : (∑ A ∈ monicPolysOfNatDegree F n, (quadChar P A : ℂ)) =
        (Nat.card F : ℂ) ^ (g - k) * ∑ A ∈ monicPolysOfNatDegree F k, (quadChar P A : ℂ) := by
      rw [hkn]; exact_mod_cast hsym
    rw [hsymC, mul_comm ((Nat.card F : ℂ) ^ (g - k)), mul_assoc, hkn,
      natCard_cpow_approx_fe_factor Nat.card_pos hkg s]
    ring

/-- **Approximate Functional Equation (Real Form)**: exact real-variable counterpart of
`Polynomial.quadLFunction_approx_fe_of_odd`. -/
theorem quadLFunctionReal_approx_fe_of_odd (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {g : ℕ} (hdeg : P.natDegree = 2 * g + 1) (hg : 1 ≤ g) (s : ℝ) :
    quadLFunctionReal P s =
      (∑ A ∈ monicPolysLeNatDegree F g, (quadChar P A : ℝ) / (polyNorm A : ℝ) ^ s) +
        (Nat.card F : ℝ) ^ ((g : ℝ) * (1 - 2 * s)) *
          ∑ A ∈ monicPolysLeNatDegree F (g - 1),
            (quadChar P A : ℝ) / (polyNorm A : ℝ) ^ (1 - s) := by
  apply Complex.ofReal_injective
  rw [quadLFunctionReal_cast, quadLFunction_approx_fe_of_odd h2 hPm hPi hdeg hg (s : ℂ)]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_intCast, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]

end ApproximateFE

/-! ### 4. Positivity and Weil RH Logarithm Approximation -/

section LogarithmApproximation

variable {F : Type*} [Field F] [Finite F]

private lemma exp_multiset_sum (M : Multiset ℂ) :
    Complex.exp M.sum = (M.map Complex.exp).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Complex.exp_add, ih, Multiset.map_cons, Multiset.prod_cons]

private lemma hasSum_multiset_neg_log (M : Multiset ℂ) (u : ℂ) (hu : ∀ β ∈ M, ‖β * u‖ < 1) :
    HasSum (fun n : ℕ ↦ -((M.map (· ^ n)).sum * u ^ n / (n : ℂ)))
      (M.map fun β ↦ Complex.log (1 - β * u)).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    simpa only [Multiset.map_zero, Multiset.sum_zero, zero_mul, zero_div, neg_zero] using
      hasSum_zero
  | cons α s ih =>
    have h1 : HasSum (fun n : ℕ ↦ -((α * u) ^ n / (n : ℂ))) (Complex.log (1 - α * u)) := by
      simpa using (Complex.hasSum_taylorSeries_neg_log (hu α (Multiset.mem_cons_self α s))).neg
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine (h1.add (ih fun β hβ ↦ hu β (Multiset.mem_cons_of_mem hβ))).congr_fun fun n ↦ ?_
    rw [mul_pow]; ring

private lemma quadLFunctionReal_eq_exp_and_hasSum (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ W : ℝ, quadLFunctionReal P σ = Real.exp W ∧
      HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℝ) * (quadChar P A : ℝ)) /
          ((n : ℝ) * (Nat.card F : ℝ) ^ ((n : ℝ) * σ))) W := by
  obtain ⟨L, R, hLP, -, -, -, -, hRnorm, hRprod, htrace⟩ :=
    exists_reciprocalRoots_quadLPoly h2 hPm hPi
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  set q : ℝ := (Nat.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by linarith
  set u : ℝ := q ^ (-σ)
  let S : Multiset ℂ := if Odd P.natDegree then R else 1 ::ₘ R
  have hSu : ∀ β ∈ S, ‖β * (u : ℂ)‖ < 1 := fun β hβ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hqpos (-σ))]
    have hβR : β ∈ R ∨ β = 1 := by
      dsimp only [S] at hβ; split_ifs at hβ
      · exact Or.inl hβ
      · exact (Multiset.mem_cons.mp hβ).symm
    rcases hβR with hβR | rfl
    · rw [hRnorm β hβR, Real.sqrt_eq_rpow, ← Real.rpow_add hqpos]
      exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
    · rw [norm_one, one_mul]; exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  let a : ℕ → ℝ := fun n ↦ if n = 0 then (0 : ℝ) else
    (∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℝ) * (quadChar P A : ℝ)) /
      ((n : ℝ) * q ^ ((n : ℝ) * σ))
  have ha_eq : ∀ n : ℕ, -((S.map (· ^ n)).sum * (u : ℂ) ^ n / (n : ℂ)) = (a n : ℂ) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [a]
    · have htr := htrace n (Nat.pos_of_ne_zero hn0)
      have hSsum : -(S.map (· ^ n)).sum = Complex.ofReal
          (∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℝ) * (quadChar P A : ℝ)) := by
        rw [Complex.ofReal_sum]; simp only [Complex.ofReal_mul, Complex.ofReal_natCast,
          Complex.ofReal_intCast]
        dsimp only [S]; split_ifs at htr ⊢
        · rw [htr]; ring
        · simp only [Multiset.map_cons, Multiset.sum_cons, one_pow]; rw [htr]; ring
      have hun : (u : ℂ) ^ n = (((q ^ ((n : ℝ) * σ))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow]; congr 1
        rw [show u = q ^ (-σ) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le,
          show -σ * (n : ℝ) = -((n : ℝ) * σ) by ring, Real.rpow_neg hqpos.le]
      simp only [a, hn0, ↓reduceIte]
      rw [show -((S.map (· ^ n)).sum * (u : ℂ) ^ n / (n : ℂ)) =
          (-(S.map (· ^ n)).sum) * (u : ℂ) ^ n / (n : ℂ) by ring,
        hSsum, hun, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_inv]
      change Complex.ofReal _ * _ / _ = Complex.ofReal _ / _
      ring
  set Z : ℂ := (S.map fun β ↦ Complex.log (1 - β * (u : ℂ))).sum
  have hhasC' : HasSum (fun n ↦ (a n : ℂ)) Z :=
    (hasSum_multiset_neg_log S (u : ℂ) hSu).congr_fun fun n ↦ (ha_eq n).symm
  have hre : HasSum a Z.re := by simpa using Complex.hasSum_re hhasC'
  have hZim : Z.im = 0 := (by simpa using Complex.hasSum_im hhasC' : HasSum (fun _ : ℕ ↦ (0 : ℝ))
    Z.im).unique hasSum_zero
  have hZeq : Z = (Z.re : ℂ) := Complex.ext rfl (by simp [hZim])
  have hexpZ : Complex.exp Z = (quadLFunctionReal P σ : ℂ) := by
    rw [exp_multiset_sum, Multiset.map_map]
    have hpeq : (S.map (Complex.exp ∘ fun β ↦ Complex.log (1 - β * (u : ℂ)))).prod =
        (S.map fun β ↦ 1 - β * (u : ℂ)).prod := congrArg Multiset.prod <|
      Multiset.map_congr rfl fun β hβ ↦ Complex.exp_log fun h0 ↦
        lt_irrefl 1 (by simpa [(sub_eq_zero.mp h0).symm] using hSu β hβ)
    rw [hpeq, quadLFunctionReal_cast, quadLFunction_def]
    have huC : (Nat.card F : ℂ) ^ (-(σ : ℂ)) = (u : ℂ) := by
      rw [show u = q ^ (-σ) from rfl, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg,
        Complex.ofReal_natCast]
    rw [huC, Polynomial.aeval_def, ← Polynomial.eval_map,
      show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl, hLP]
    have hmap : (((if Odd P.natDegree then 1 else 1 - Polynomial.X) * L).map (Int.castRingHom ℂ)) =
        (S.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod := by
      dsimp only [S]; split_ifs <;> simp [hRprod]
    rw [hmap, Polynomial.eval_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun β _ ↦ by simp)
  exact ⟨Z.re, Complex.ofReal_injective (by rw [Complex.ofReal_exp, ← hZeq, hexpZ]), hre⟩

/-- **Positivity of the Real Quadratic $L$-Function**: for $(2 : F) \ne 0$, monic irreducible
$P \in F[X]$, and real $\sigma > 1/2$, $L(\sigma, \chi_P) > 0$. -/
theorem quadLFunctionReal_pos (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {σ : ℝ} (hσ : 1 / 2 < σ) : 0 < quadLFunctionReal P σ := by
  obtain ⟨W, hW, -⟩ := quadLFunctionReal_eq_exp_and_hasSum h2 hPm hPi hσ
  rw [hW]; exact Real.exp_pos W

/-- **Logarithm Dirichlet Series for $L(\sigma, \chi_P)$** ($\sigma > 1/2$). -/
theorem log_quadLFunctionReal_hasSum (h2 : (2 : F) ≠ 0) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) {σ : ℝ} (hσ : 1 / 2 < σ) :
    HasSum
      (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
        (∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℝ) * (quadChar P A : ℝ)) /
          ((n : ℝ) * (Nat.card F : ℝ) ^ ((n : ℝ) * σ)))
      (Real.log (quadLFunctionReal P σ)) := by
  obtain ⟨W, hW, hhas⟩ := quadLFunctionReal_eq_exp_and_hasSum h2 hPm hPi hσ
  rwa [hW, Real.log_exp]

/-- **Weil RH Truncation Bound for the von Mangoldt Logarithm Sum**: for $(2 : F) \ne 0$, monic
irreducible $P \in F[X]$, real $\sigma > 1/2$, and every $Y \in \mathbb{N}$,
$$\left|\log L(\sigma, \chi_P) - \sum_{n=1}^{Y} \frac{1}{n |F|^{n\sigma}}
    \sum_{A \in \mathcal{M}_n(F)} \Lambda_q(A) \chi_P(A)\right|
  \le \frac{(\deg P) \, |F|^{-(Y + 1)(\sigma - 1/2)}}{1 - |F|^{-(\sigma - 1/2)}}.$$ -/
theorem abs_log_quadLFunctionReal_sub_vonMangoldtSum_le (h2 : (2 : F) ≠ 0) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) {σ : ℝ} (hσ : 1 / 2 < σ) (Y : ℕ) :
    |Real.log (quadLFunctionReal P σ) -
        ∑ n ∈ Finset.Icc 1 Y,
          (∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℝ) * (quadChar P A : ℝ)) /
            ((n : ℝ) * (Nat.card F : ℝ) ^ ((n : ℝ) * σ))| ≤
      (P.natDegree : ℝ) * (Nat.card F : ℝ) ^ (-((Y : ℝ) + 1) * (σ - 1 / 2)) /
        (1 - (Nat.card F : ℝ) ^ (-(σ - 1 / 2))) := by
  obtain ⟨L, R, -, -, hLdeg, -, hRcard, hRnorm, -, htrace⟩ :=
    exists_reciprocalRoots_quadLPoly h2 hPm hPi
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  set q : ℝ := (Nat.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by linarith
  set r : ℝ := q ^ (-(σ - 1 / 2))
  have hrpos : 0 < r := Real.rpow_pos_of_pos hqpos _
  have hrlt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  let a : ℕ → ℝ := fun n ↦ if n = 0 then (0 : ℝ) else
    (∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℝ) * (quadChar P A : ℝ)) /
      ((n : ℝ) * q ^ ((n : ℝ) * σ))
  have hrange_eq : ∑ n ∈ Finset.range (Y + 1), a n =
      ∑ n ∈ Finset.Icc 1 Y,
        (∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℝ) * (quadChar P A : ℝ)) /
          ((n : ℝ) * q ^ ((n : ℝ) * σ)) := by
    rw [show Finset.range (Y + 1) = insert 0 (Finset.Icc 1 Y) by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), show a 0 = 0 from by simp [a], zero_add]
    exact Finset.sum_congr rfl fun n hn ↦ by
      have : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [a, this]
  rw [← hrange_eq]
  have htail := (hasSum_nat_add_iff' (Y + 1)).mpr (log_quadLFunctionReal_hasSum h2 hPm hPi hσ)
  have habs_a : ∀ n : ℕ, 1 ≤ n → |a n| ≤ (P.natDegree : ℝ) * r ^ n := fun n hn ↦ by
    have hn0 : n ≠ 0 := by omega
    have hRbound : ‖(R.map (· ^ n)).sum‖ ≤ (R.card : ℝ) * q ^ ((n : ℝ) / 2) :=
      calc ‖(R.map (· ^ n)).sum‖
          ≤ ((R.map (· ^ n)).map norm).sum := norm_multiset_sum_le _
        _ = (R.map fun _ ↦ q ^ ((n : ℝ) / 2)).sum := by
            rw [Multiset.map_map]; congr 1
            refine Multiset.map_congr rfl fun α hα ↦ ?_
            simp only [Function.comp_apply, norm_pow, hRnorm α hα, Real.sqrt_eq_rpow,
              ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le, show (1 / 2 : ℝ) * n = n / 2 by ring]
        _ = (R.card : ℝ) * q ^ ((n : ℝ) / 2) := by
            rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    have hnum_le : |∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℝ) * (quadChar P A : ℝ)| ≤
        (P.natDegree : ℝ) * q ^ ((n : ℝ) / 2) := by
      have hnorm_eq :
          ‖∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℂ) * (quadChar P A : ℂ)‖ =
            |∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℝ) * (quadChar P A : ℝ)| := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]; simp
      rw [← hnorm_eq, htrace n (by omega)]
      have hq_ge1 : (1 : ℝ) ≤ q ^ ((n : ℝ) / 2) := Real.one_le_rpow hq1.le (by positivity)
      by_cases hodd : Odd P.natDegree
      · simp only [hodd, ↓reduceIte, neg_zero, zero_sub, norm_neg]
        have hRc : (R.card : ℝ) ≤ (P.natDegree : ℝ) := by
          rw [hRcard, hLdeg, ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
          exact_mod_cast Nat.sub_le P.natDegree 1
        exact hRbound.trans (mul_le_mul_of_nonneg_right hRc (by positivity))
      · simp only [hodd, ↓reduceIte]
        have hdeg2 : 2 ≤ P.natDegree := by
          obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hodd; have := hPi.natDegree_pos; omega
        have hRc : (R.card : ℝ) = (P.natDegree : ℝ) - 2 := by
          rw [hRcard, hLdeg, ite_eq_right_iff.mpr fun h ↦ absurd h hodd, Nat.cast_sub hdeg2]
          norm_num
        have htri : ‖-(1 : ℂ) - (R.map (· ^ n)).sum‖ ≤ 1 + ‖(R.map (· ^ n)).sum‖ :=
          (norm_sub_le _ _).trans_eq (by simp)
        rw [hRc] at hRbound; nlinarith
    simp only [a, hn0, ↓reduceIte]
    have hden_pos : 0 < (n : ℝ) * q ^ ((n : ℝ) * σ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Real.rpow_pos_of_pos hqpos _)
    rw [abs_div, abs_of_pos hden_pos]
    calc |∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℝ) * (quadChar P A : ℝ)| /
            ((n : ℝ) * q ^ ((n : ℝ) * σ))
        ≤ ((P.natDegree : ℝ) * q ^ ((n : ℝ) / 2)) / ((n : ℝ) * q ^ ((n : ℝ) * σ)) :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ ((P.natDegree : ℝ) * q ^ ((n : ℝ) / 2)) / (1 * q ^ ((n : ℝ) * σ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Real.rpow_nonneg hqpos.le _))
      _ = (P.natDegree : ℝ) * r ^ n := by
          rw [one_mul, mul_div_assoc, ← Real.rpow_sub hqpos, ← Real.rpow_natCast r n,
            show r = q ^ (-(σ - 1 / 2)) from rfl, ← Real.rpow_mul hqpos.le]; congr 2; ring
  have hrpow : r ^ (Y + 1) = q ^ (-((Y : ℝ) + 1) * (σ - 1 / 2)) := by
    rw [← Real.rpow_natCast r (Y + 1), show r = q ^ (-(σ - 1 / 2)) from rfl,
      ← Real.rpow_mul hqpos.le]; congr 1; push_cast; ring
  have hgeom : HasSum (fun k ↦ (P.natDegree : ℝ) * r ^ (k + (Y + 1)))
      ((P.natDegree : ℝ) * q ^ (-((Y : ℝ) + 1) * (σ - 1 / 2)) / (1 - r)) := by
    have h1 := (hasSum_geometric_of_lt_one hrpos.le hrlt).mul_left
      ((P.natDegree : ℝ) * r ^ (Y + 1))
    rw [hrpow, ← div_eq_mul_inv] at h1
    refine h1.congr_fun fun k ↦ ?_
    rw [← hrpow, pow_add, mul_comm (r ^ k), mul_assoc]
  have hsum_norm : Summable (fun k ↦ ‖a (k + (Y + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs]; exact habs_a (k + (Y + 1)) (by omega)) hgeom.summable
  calc |Real.log (quadLFunctionReal P σ) - ∑ n ∈ Finset.range (Y + 1), a n|
      = ‖∑' k, a (k + (Y + 1))‖ := by rw [htail.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' k, ‖a (k + (Y + 1))‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k, (P.natDegree : ℝ) * r ^ (k + (Y + 1)) :=
        hsum_norm.tsum_le_tsum (fun k ↦ by
          rw [Real.norm_eq_abs]; exact habs_a (k + (Y + 1)) (by omega)) hgeom.summable
    _ = (P.natDegree : ℝ) * q ^ (-((Y : ℝ) + 1) * (σ - 1 / 2)) / (1 - r) := hgeom.tsum_eq

private lemma sum_Icc_pow_le_two_mul_nat {q m : ℕ} (hq : 2 ≤ q) :
    ∑ k ∈ Finset.Icc 1 m, q ^ k ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have : 2 * q ^ m ≤ q ^ (m + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hq
    omega

private lemma abs_sum_properDivisors_quadChar_le (P : F[X]) {n : ℕ} (hn : 2 ≤ n) :
    |∑ d ∈ n.properDivisors, (d : ℝ) *
        ∑ Q ∈ monicIrreduciblesFinset F d, (quadChar P Q : ℝ) ^ (n / d)| ≤
      2 * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) := by
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq1 : (1 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.card F)
  have hsub : n.properDivisors ⊆ Finset.Icc 1 (n / 2) := fun d hd ↦ by
    rw [Nat.mem_properDivisors] at hd
    obtain ⟨k, hk⟩ := hd.1
    have hk2 : 2 ≤ k := by rcases k with _ | _ | k <;> omega
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 (by omega),
      (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)⟩
  have hnat : ∑ d ∈ n.properDivisors, d * monicIrreducibleCount F d ≤ 2 * Nat.card F ^ (n / 2) :=
    (Finset.sum_le_sum fun d hd ↦ mul_monicIrreducibleCount_le_natCard_pow F
      (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 (by omega))).trans
      ((Finset.sum_le_sum_of_subset hsub).trans (sum_Icc_pow_le_two_mul_nat hq2))
  have hreal : (∑ d ∈ n.properDivisors, ((d * monicIrreducibleCount F d : ℕ) : ℝ)) ≤
      2 * (Nat.card F : ℝ) ^ (n / 2) := by
    rw [← Nat.cast_sum]; exact_mod_cast hnat
  calc |∑ d ∈ n.properDivisors, (d : ℝ) *
          ∑ Q ∈ monicIrreduciblesFinset F d, (quadChar P Q : ℝ) ^ (n / d)|
      ≤ ∑ d ∈ n.properDivisors, |(d : ℝ) *
          ∑ Q ∈ monicIrreduciblesFinset F d, (quadChar P Q : ℝ) ^ (n / d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.properDivisors, ((d * monicIrreducibleCount F d : ℕ) : ℝ) :=
        Finset.sum_le_sum fun d _ ↦ by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d), Nat.cast_mul]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
          calc |∑ Q ∈ monicIrreduciblesFinset F d, (quadChar P Q : ℝ) ^ (n / d)|
              ≤ ∑ Q ∈ monicIrreduciblesFinset F d, |(quadChar P Q : ℝ) ^ (n / d)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _Q ∈ monicIrreduciblesFinset F d, (1 : ℝ) := Finset.sum_le_sum fun Q _ ↦ by
                rw [abs_pow]
                exact pow_le_one₀ (abs_nonneg _) (by exact_mod_cast quadChar_abs_le_one P Q)
            _ = (monicIrreducibleCount F d : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_monicIrreduciblesFinset]
    _ ≤ 2 * (Nat.card F : ℝ) ^ (n / 2) := hreal
    _ ≤ 2 * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) := mul_le_mul_of_nonneg_left (by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
        have h2d : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
        linarith) (by norm_num)

private lemma sum_Icc_two_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (Y : ℕ) :
    ∑ n ∈ Finset.Icc 2 Y, r ^ n ≤ r ^ 2 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  by_cases hY2 : 2 ≤ Y
  · have hshift : ∑ n ∈ Finset.Icc 2 Y, r ^ n = r ^ 2 * ∑ j ∈ Finset.range (Y - 1), r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ ↦ n - 2)
        (fun n hn ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hn; omega))
        (fun n₁ hn₁ n₂ hn₂ _ ↦ by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
        (fun j hj ↦ ⟨j + 2, Finset.mem_Icc.mpr
          (by have := Finset.mem_range.mp hj; omega), by omega⟩)
        fun n hn ↦ by
          rw [Finset.mem_Icc] at hn; rw [← pow_add, show 2 + (n - 2) = n by omega]
    rw [hshift, geom_sum_eq hr1.ne,
      show (r ^ (Y - 1) - 1) / (r - 1) = (1 - r ^ (Y - 1)) / (1 - r) by
        field_simp [h1r.ne', sub_ne_zero.mpr hr1.ne]; ring, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg r) (by linarith [pow_nonneg hr0 (Y - 1)])) h1r.le
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg (sq_nonneg r) h1r.le

/-- **Weil RH Prime-Sum Logarithm Approximation**: for $(2 : F) \ne 0$, monic irreducible
$P \in F[X]$, real $\sigma > 1/2$, and every $Y \in \mathbb{N}$,
$$\left|\log L(\sigma, \chi_P) - \sum_{Q \in \mathcal{P}_{\le Y}(F)}
    \frac{\chi_P(Q)}{|Q|^\sigma}\right|
  \le \frac{(\deg P) \, |F|^{-(Y + 1)(\sigma - 1/2)}}{1 - |F|^{-(\sigma - 1/2)}}
    + \frac{|F|^{-(2\sigma - 1)}}{1 - |F|^{-(\sigma - 1/2)}}.$$ -/
theorem abs_log_quadLFunctionReal_sub_primeSum_le (h2 : (2 : F) ≠ 0) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) {σ : ℝ} (hσ : 1 / 2 < σ) (Y : ℕ) :
    |Real.log (quadLFunctionReal P σ) -
        ∑ Q ∈ monicIrreduciblesLeFinset F Y, (quadChar P Q : ℝ) / (polyNorm Q : ℝ) ^ σ| ≤
      (P.natDegree : ℝ) * (Nat.card F : ℝ) ^ (-((Y : ℝ) + 1) * (σ - 1 / 2)) /
        (1 - (Nat.card F : ℝ) ^ (-(σ - 1 / 2))) +
      (Nat.card F : ℝ) ^ (-(2 * σ - 1)) / (1 - (Nat.card F : ℝ) ^ (-(σ - 1 / 2))) := by
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  set q : ℝ := (Nat.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by linarith
  set r : ℝ := q ^ (-(σ - 1 / 2))
  have hrpos : 0 < r := Real.rpow_pos_of_pos hqpos _
  have hrlt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  let vmSum : ℝ := ∑ n ∈ Finset.Icc 1 Y,
    (∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℝ) * (quadChar P A : ℝ)) /
      ((n : ℝ) * q ^ ((n : ℝ) * σ))
  let primeSum : ℝ := ∑ Q ∈ monicIrreduciblesLeFinset F Y,
    (quadChar P Q : ℝ) / (polyNorm Q : ℝ) ^ σ
  have hprime_eq : primeSum = ∑ n ∈ Finset.Icc 1 Y,
      (∑ Q ∈ monicIrreduciblesFinset F n, (quadChar P Q : ℝ)) / q ^ ((n : ℝ) * σ) := by
    dsimp only [primeSum]; rw [sum_monicIrreduciblesLeFinset]
    refine Finset.sum_congr rfl fun n _ ↦ by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      obtain ⟨hQm, _, hdeg⟩ := mem_monicIrreduciblesFinset.mp hQ
      rw [hQm.polyNorm, hdeg, Nat.cast_pow, ← Real.rpow_natCast q n, ← Real.rpow_mul hqpos.le]
  have hdiff_eq : vmSum - primeSum = ∑ n ∈ Finset.Icc 1 Y,
      (∑ d ∈ n.properDivisors, (d : ℝ) *
        ∑ Q ∈ monicIrreduciblesFinset F d, (quadChar P Q : ℝ) ^ (n / d)) /
        ((n : ℝ) * q ^ ((n : ℝ) * σ)) := by
    rw [hprime_eq]; dsimp only [vmSum]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hvm : (∑ A ∈ monicPolysOfNatDegree F n, (polyVonMangoldt A : ℝ) * (quadChar P A : ℝ)) =
        ∑ d ∈ n.divisors, (d : ℝ) *
          ∑ Q ∈ monicIrreduciblesFinset F d, (quadChar P Q : ℝ) ^ (n / d) := by
      exact_mod_cast sum_monicPolysOfNatDegree_polyVonMangoldt_mul_quadChar h2 hPm (by omega)
    rw [hvm, ← Nat.cons_self_properDivisors (by omega : n ≠ 0), Finset.sum_cons,
      Nat.div_self (by omega : 0 < n)]
    simp_rw [pow_one]
    rw [add_div, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega)), add_sub_cancel_left]
  have hhigher_le : |vmSum - primeSum| ≤ q ^ (-(2 * σ - 1)) / (1 - r) := by
    rw [hdiff_eq]
    have hterm_le : ∀ n ∈ Finset.Icc 1 Y,
        |(∑ d ∈ n.properDivisors, (d : ℝ) *
            ∑ Q ∈ monicIrreduciblesFinset F d, (quadChar P Q : ℝ) ^ (n / d)) /
          ((n : ℝ) * q ^ ((n : ℝ) * σ))| ≤ if 2 ≤ n then r ^ n else 0 := fun n hn ↦ by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      split_ifs with hn2
      · have hden_pos : 0 < (n : ℝ) * q ^ ((n : ℝ) * σ) :=
          mul_pos (Nat.cast_pos.mpr (by omega)) (Real.rpow_pos_of_pos hqpos _)
        rw [abs_div, abs_of_pos hden_pos]
        calc _ ≤ (2 * q ^ ((n : ℝ) / 2)) / ((n : ℝ) * q ^ ((n : ℝ) * σ)) :=
              div_le_div_of_nonneg_right (abs_sum_properDivisors_quadChar_le P hn2) hden_pos.le
          _ ≤ (2 * q ^ ((n : ℝ) / 2)) / (2 * q ^ ((n : ℝ) * σ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hn2) (Real.rpow_nonneg hqpos.le _))
          _ = r ^ n := by
              rw [mul_div_mul_left _ _ two_ne_zero, ← Real.rpow_sub hqpos, ← Real.rpow_natCast r n,
                show r = q ^ (-(σ - 1 / 2)) from rfl, ← Real.rpow_mul hqpos.le]; congr 1; ring
      · obtain rfl : n = 1 := by omega
        have hpd1 : Nat.properDivisors 1 = ∅ := by decide
        simp [hpd1]
    have hfilt : (Finset.Icc 1 Y).filter (2 ≤ ·) = Finset.Icc 2 Y := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hr2 : r ^ 2 = q ^ (-(2 * σ - 1)) := by
      rw [← Real.rpow_natCast r 2, show r = q ^ (-(σ - 1 / 2)) from rfl, ← Real.rpow_mul hqpos.le]
      congr 1; push_cast; ring
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum hterm_le).trans <| by
      rw [← Finset.sum_filter, hfilt, ← hr2]; exact sum_Icc_two_pow_le hrpos.le hrlt Y
  have hmain := abs_log_quadLFunctionReal_sub_vonMangoldtSum_le h2 hPm hPi hσ Y
  have htri : |Real.log (quadLFunctionReal P σ) - primeSum| ≤
      |Real.log (quadLFunctionReal P σ) - vmSum| + |vmSum - primeSum| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      (Real.log (quadLFunctionReal P σ) - vmSum) (vmSum - primeSum)
  linarith

end LogarithmApproximation

/-! ### 5. Concrete Finite-Field Witnesses over $\mathbb{F}_3[X]$ -/

section Witnesses

/-- Local primality witness `Fact (Nat.Prime 3)` for finite-field witnesses over $\mathbb{F}_3$. -/
local instance instQuadLFuncFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Over $\mathbb{F}_3[X]$, $L(T, \chi_X) = 1$. -/
theorem quadLPoly_X_zmod_three : quadLPoly (X : (ZMod 3)[X]) = 1 := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  rw [quadLPoly_def, natDegree_X, Finset.range_one, Finset.sum_singleton,
    monicPolysOfNatDegree_zero, Finset.sum_singleton, quadChar_one_right h2 monic_X]
  simp

private lemma irreducible_X_sq_add_one_zmod_three : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
  have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  have hne : (X ^ 2 + 1 : (ZMod 3)[X]) ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hne (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, ha]; rfl))
  by_cases hb : b.natDegree = 0
  · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, hb]; rfl))
  exfalso
  have ha1 : a.natDegree = 1 := by omega
  have hlc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha0
  have ha_eq : a = C a.leadingCoeff * X + C (a.coeff 0) := by
    simpa only [← ha1, coeff_natDegree] using eq_X_add_C_of_natDegree_le_one ha1.le
  set r : ZMod 3 := -a.coeff 0 / a.leadingCoeff
  have hroot : eval r (X ^ 2 + 1 : (ZMod 3)[X]) = 0 := by
    rw [hab, eval_mul, show eval r a = 0 by rw [ha_eq]; simp [r]; field_simp [hlc]; ring, zero_mul]
  exact (by decide : ∀ x : ZMod 3, x ^ 2 + 1 ≠ 0) r (by simpa using hroot)

/-- Over $\mathbb{F}_3[X]$, $L(T, \chi_{X^2 + 1}) = 1 - T$. -/
theorem quadLPoly_X_sq_add_one_zmod_three :
    quadLPoly (X ^ 2 + 1 : (ZMod 3)[X]) = 1 - Polynomial.X := by
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have hdeg : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  have hmon : (X ^ 2 + 1 : (ZMod 3)[X]).Monic := by
    rw [Monic.def, leadingCoeff, hdeg]; compute_degree!
  obtain ⟨L, -, hLP, hL0, hLdeg, -, -, -, -, -⟩ :=
    exists_reciprocalRoots_quadLPoly h2 hmon irreducible_X_sq_add_one_zmod_three
  have hnot_odd : ¬ Odd 2 := by decide
  rw [hdeg] at hLP hLdeg; simp only [hnot_odd, ↓reduceIte, Nat.sub_self] at hLP hLdeg
  rw [hLP, show L = 1 by rw [eq_C_of_natDegree_eq_zero hLdeg, hL0, map_one], mul_one]

/-- Over $\mathbb{F}_3[X]$, $L(1, \chi_{X^2 + 1}) = 2 / 3$. -/
theorem quadLFunctionReal_X_sq_add_one_zmod_three :
    quadLFunctionReal (X ^ 2 + 1 : (ZMod 3)[X]) 1 = 2 / 3 := by
  rw [quadLFunctionReal_def, quadLPoly_X_sq_add_one_zmod_three, Nat.card_zmod]
  simp only [map_sub, map_one, aeval_X, Real.rpow_neg_one]
  norm_num

end Witnesses

end Polynomial
