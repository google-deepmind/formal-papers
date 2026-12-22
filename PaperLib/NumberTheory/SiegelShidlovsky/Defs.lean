module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.NumberTheory.Transcendental.AlgebraicLogs
import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
import Mathlib.RingTheory.Localization.Integral

/-!
# Siegel $E$-Functions and Unconditional Arithmetic Closure

This module formalizes Siegel's classical definition of an $E$-function over a finite-degree complex
number field (`SiegelShidlovsky.IsSiegelEFunction`), establishes unconditional transcendence bridges
from `Complex.linearIndependent_exp` (Hermite–Lindemann transcendence of $\exp(\alpha)$ at nonzero
algebraic points and transcendence of $\pi$), and develops the algebraic closure calculus of Siegel
$E$-functions on `ℂ → ℂ`.

## Main declarations

- `Complex.transcendental_rat_exp_of_isAlgebraic`, `Complex.transcendental_rat_exp_one`,
  `Complex.transcendental_rat_pi`, `Real.transcendental_rat_exp_of_isAlgebraic`,
  `Real.transcendental_rat_exp_one`, `Real.transcendental_rat_pi`: Hermite–Lindemann
  transcendence of $\exp(\alpha)$ and $\exp(x)$ at nonzero algebraic points, transcendence of $e$,
  and transcendence of $\pi$ over $\mathbb{Q}$.
- `SiegelShidlovsky.IsSiegelEFunction`, `SiegelShidlovsky.isSiegelEFunction_def`,
  `SiegelShidlovsky.isSiegelEFunction_iff`: Siegel's classical $E$-function predicate on entire
  functions $f : \mathbb{C} \to \mathbb{C}$.
- `SiegelShidlovsky.isSiegelEFunction_of_ratSeq`, `SiegelShidlovsky.isSiegelEFunction_ratCast`,
  `SiegelShidlovsky.isSiegelEFunction_zero`, `SiegelShidlovsky.isSiegelEFunction_one`: rational
  Taylor sequence criterion and rational constant $E$-functions.
- `SiegelShidlovsky.IsSiegelEFunction.neg`, `SiegelShidlovsky.IsSiegelEFunction.add`,
  `SiegelShidlovsky.IsSiegelEFunction.sub`, `SiegelShidlovsky.IsSiegelEFunction.finset_sum`,
  `SiegelShidlovsky.IsSiegelEFunction.const_mul`,
  `SiegelShidlovsky.IsSiegelEFunction.comp_mul_left`: ring-theoretic and algebraic-scaling closure
  of Siegel $E$-functions.
- `SiegelShidlovsky.isSiegelEFunction_const_of_isAlgebraic`,
  `SiegelShidlovsky.isSiegelEFunction_pow`,
  `SiegelShidlovsky.isSiegelEFunction_eval_polynomial`,
  `SiegelShidlovsky.isSiegelEFunction_aeval_polynomial`,
  `SiegelShidlovsky.isSiegelEFunction_exp`,
  `SiegelShidlovsky.isSiegelEFunction_exp_const_mul`: algebraic constants, polynomials with
  algebraic or rational coefficients, and scaled exponentials $z \mapsto \exp(\alpha z)$.
- `SiegelShidlovsky.IsSiegelEFunction.isAlgebraic_apply_zero`,
  `SiegelShidlovsky.not_isSiegelEFunction_const_of_transcendental`,
  `SiegelShidlovsky.not_isSiegelEFunction_const_pi`,
  `SiegelShidlovsky.exists_isSiegelEFunction`,
  `SiegelShidlovsky.exists_not_isSiegelEFunction`: algebraicity of $f(0)$, transcendental constant
  obstructions, and non-vacuity / non-tautology witnesses.

## References

* Jayadev S. Athreya, David Aulicino, Harry Richman, *Counting Tripods on the Torus*,
  arXiv:2111.01891 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section TranscendenceBridges

namespace Complex

/-- **Hermite–Lindemann theorem**: for every nonzero complex number $\alpha \in \mathbb{C}$ that is
algebraic over $\mathbb{Q}$, $\exp(\alpha)$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_exp_of_isAlgebraic {α : ℂ} (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (Complex.exp α) := by
  intro hexp
  let u : Bool → ℂ := fun b ↦ if b then α else 0
  have hu : ∀ b : Bool, IsAlgebraic ℚ (u b) := fun b ↦ by
    cases b <;> simp [u, hα, isAlgebraic_zero]
  have hu_inj : Function.Injective u := by
    rintro (_ | _) (_ | _) hij
    · rfl
    · exact False.elim (hα0 hij.symm)
    · exact False.elim (hα0 hij)
    · rfl
  have hlin := Complex.linearIndependent_exp u hu hu_inj
  let c : Bool → integralClosure ℚ ℂ :=
    fun b ↦ if b then -1 else ⟨Complex.exp α, hexp.isIntegral⟩
  have hrel : ∑ b : Bool, c b • Complex.exp (u b) = 0 := by
    rw [Fintype.sum_bool]
    simp [u, c, Subalgebra.smul_def]
  have htrue : c true = 0 := Fintype.linearIndependent_iff.mp hlin c hrel true
  have hne : (c true : ℂ) ≠ 0 := by simp [c]
  exact hne (congr_arg Subtype.val htrue)

/-- Euler's number $\exp(1) \in \mathbb{C}$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_exp_one : Transcendental ℚ (Complex.exp 1) :=
  transcendental_rat_exp_of_isAlgebraic one_ne_zero isAlgebraic_one

/-- The complex cast $(\pi : \mathbb{C})$ of Archimedes' constant is transcendental over
$\mathbb{Q}$. -/
theorem transcendental_rat_pi : Transcendental ℚ (Real.pi : ℂ) := by
  intro hpi
  have hpiI_ne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hpiI_alg : IsAlgebraic ℚ ((Real.pi : ℂ) * Complex.I) :=
    hpi.mul (Complex.isIntegral_I ℚ).isAlgebraic
  exact transcendental_rat_exp_of_isAlgebraic hpiI_ne hpiI_alg
    (TauCeti.mem_algebraicLogs.mp TauCeti.pi_mul_I_mem_algebraicLogs)

end Complex

namespace Real

/-- **Real Hermite–Lindemann theorem**: for every nonzero real number $x \in \mathbb{R}$ that is
algebraic over $\mathbb{Q}$, $\exp(x)$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_exp_of_isAlgebraic {x : ℝ} (hx0 : x ≠ 0) (hx : IsAlgebraic ℚ x) :
    Transcendental ℚ (Real.exp x) := by
  intro hexp
  have hexpC : IsAlgebraic ℚ (Complex.exp (x : ℂ)) := by
    rw [← Complex.ofReal_exp]
    exact hexp.algebraMap (A := ℂ)
  exact Complex.transcendental_rat_exp_of_isAlgebraic
    (Complex.ofReal_ne_zero.mpr hx0) (hx.algebraMap (A := ℂ)) hexpC

/-- Euler's number $e = \exp(1) \in \mathbb{R}$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_exp_one : Transcendental ℚ (Real.exp 1) :=
  transcendental_rat_exp_of_isAlgebraic one_ne_zero isAlgebraic_one

/-- Archimedes' constant $\pi \in \mathbb{R}$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_rat_pi : Transcendental ℚ Real.pi :=
  fun hpi ↦ Complex.transcendental_rat_pi (hpi.algebraMap (A := ℂ))

end Real

end TranscendenceBridges

section SiegelEFunctions

open Polynomial nonZeroDivisors

namespace SiegelShidlovsky

/-- A complex function $f : \mathbb{C} \to \mathbb{C}$ is a Siegel $E$-function if there exist a
complex Taylor sequence $a : \mathbb{N} \to \mathbb{C}$, a finite-degree intermediate field
$K \subset \mathbb{C}$ over $\mathbb{Q}$, and a lift $a_K : \mathbb{N} \to K$ of $a$ such that:
1. for all $z \in \mathbb{C}$, $\sum_{n=0}^\infty \frac{a_n}{n!} z^n$ sums to $f(z)$;
2. for every $\varepsilon > 0$, there exists $C > 0$ such that
   $\lVert \sigma(a_K(n)) \rVert \le C (n + 1)^{\varepsilon n}$ for all $n \in \mathbb{N}$ and all
   field embeddings $\sigma : K \to+* \mathbb{C}$;
3. there exists a positive denominator sequence $q : \mathbb{N} \to \mathbb{N}$ ($1 \le q(n)$) such
   that $(q(n) : K) \cdot a_K(k)$ is integral over $\mathbb{Z}$ for all $k \le n$, and for every
   $\varepsilon > 0$ there exists $C > 0$ with $q(n) \le C (n + 1)^{\varepsilon n}$ for all $n$. -/
def IsSiegelEFunction (f : ℂ → ℂ) : Prop :=
  ∃ (a : ℕ → ℂ) (K : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ K) (a_K : ℕ → K),
    (∀ z : ℂ, HasSum (fun n : ℕ ↦ a n / (n.factorial : ℂ) * z ^ n) (f z)) ∧
    (∀ n : ℕ, (a_K n : ℂ) = a n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (σ : K →+* ℂ), ‖σ (a_K n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) ∧
    (∃ q : ℕ → ℕ, (∀ n : ℕ, 1 ≤ q n) ∧
      (∀ (n k : ℕ), k ≤ n → IsIntegral ℤ ((q n : K) * a_K k)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, (q n : ℝ) ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))))

/-- Definitional unfolding lemma for `SiegelShidlovsky.IsSiegelEFunction`. -/
lemma isSiegelEFunction_def (f : ℂ → ℂ) :
    IsSiegelEFunction f =
      ∃ (a : ℕ → ℂ) (K : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ K) (a_K : ℕ → K),
        (∀ z : ℂ, HasSum (fun n : ℕ ↦ a n / (n.factorial : ℂ) * z ^ n) (f z)) ∧
        (∀ n : ℕ, (a_K n : ℂ) = a n) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ (n : ℕ) (σ : K →+* ℂ), ‖σ (a_K n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) ∧
        (∃ q : ℕ → ℕ, (∀ n : ℕ, 1 ≤ q n) ∧
          (∀ (n k : ℕ), k ≤ n → IsIntegral ℤ ((q n : K) * a_K k)) ∧
          (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
            ∀ n : ℕ, (q n : ℝ) ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))) :=
  rfl

/-- Equivalence unfolding `SiegelShidlovsky.IsSiegelEFunction`. -/
@[simp, grind =]
lemma isSiegelEFunction_iff (f : ℂ → ℂ) :
    IsSiegelEFunction f ↔
      ∃ (a : ℕ → ℂ) (K : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ K) (a_K : ℕ → K),
        (∀ z : ℂ, HasSum (fun n : ℕ ↦ a n / (n.factorial : ℂ) * z ^ n) (f z)) ∧
        (∀ n : ℕ, (a_K n : ℂ) = a n) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
          ∀ (n : ℕ) (σ : K →+* ℂ), ‖σ (a_K n)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) ∧
        (∃ q : ℕ → ℕ, (∀ n : ℕ, 1 ≤ q n) ∧
          (∀ (n k : ℕ), k ≤ n → IsIntegral ℤ ((q n : K) * a_K k)) ∧
          (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
            ∀ n : ℕ, (q n : ℝ) ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))) :=
  Iff.rfl

private lemma succ_rpow_half_mul_self (ε : ℝ) (n : ℕ) :
    ((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ))) * ((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ))) =
      (n + 1 : ℝ) ^ (ε * (n : ℝ)) := by
  have hpos : 0 < (n + 1 : ℝ) := by positivity
  rw [← Real.rpow_add hpos]
  congr 1
  ring

private lemma exists_const_pow_le_succ_rpow_mul {B : ℝ} (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, B ^ n ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (B ^ ε⁻¹)
  have hB0 : 0 < B := by linarith
  refine ⟨B ^ N, pow_pos hB0 N, fun n ↦ ?_⟩
  by_cases hn : n < N
  · calc B ^ n
      _ ≤ B ^ N * 1 := by linarith [pow_le_pow_right₀ hB hn.le]
      _ ≤ B ^ N * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
          (pow_nonneg hB0.le N)
  · push Not at hn
    have hBN : B ≤ (n + 1 : ℝ) ^ ε := by
      have h1 : B ^ ε⁻¹ < (n + 1 : ℝ) := by
        calc B ^ ε⁻¹
          _ < (N : ℝ) := hN
          _ ≤ (n : ℝ) := Nat.cast_le.mpr hn
          _ < (n + 1 : ℝ) := by linarith
      have h2 : (B ^ ε⁻¹) ^ ε ≤ (n + 1 : ℝ) ^ ε :=
        Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) h1.le hε.le
      rwa [← Real.rpow_mul hB0.le, inv_mul_cancel₀ hε.ne', Real.rpow_one] at h2
    have hpow_n : B ^ n ≤ ((n + 1 : ℝ) ^ ε) ^ n := pow_le_pow_left₀ hB0.le hBN n
    rw [← Real.rpow_natCast ((n + 1 : ℝ) ^ ε) n,
      ← Real.rpow_mul (by linarith [Nat.cast_nonneg (α := ℝ) n])] at hpow_n
    calc B ^ n
      _ ≤ 1 * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by linarith
      _ ≤ B ^ N * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ hB) (by positivity)

private lemma exists_norm_ringHom_le {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] (x : K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B := by
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  let P : Polynomial ℚ := minpoly ℚ x
  have hP_ne : P ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  let PC : Polynomial ℂ := P.map (algebraMap ℚ ℂ)
  have hPC_ne : PC ≠ 0 := Polynomial.map_ne_zero hP_ne
  refine ⟨1 + (PC.roots.map norm).sum, ?_, fun σ ↦ ?_⟩
  · have hnn : 0 ≤ (PC.roots.map norm).sum :=
      Multiset.sum_nonneg fun _ hy ↦ by
        obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hy
        exact norm_nonneg w
    linarith
  · have hroot : σ x ∈ PC.roots := by
      rw [Polynomial.mem_roots hPC_ne, Polynomial.IsRoot.def, Polynomial.eval_map]
      have haeval : Polynomial.aeval x P = 0 := minpoly.aeval ℚ x
      have hmap : σ (Polynomial.aeval x P) = Polynomial.eval₂ (algebraMap ℚ ℂ) (σ x) P := by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
        ext q
        exact map_ratCast σ q
      rw [← hmap, haeval, map_zero]
    have hle : ‖σ x‖ ≤ (PC.roots.map norm).sum :=
      Multiset.single_le_sum (s := PC.roots.map norm) (fun _ hy ↦ by
        obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hy
        exact norm_nonneg w) ‖σ x‖ (Multiset.mem_map_of_mem norm hroot)
    linarith

private lemma exists_pos_nat_mul_isIntegral_int {K : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] (x : K) :
    ∃ d : ℕ, 1 ≤ d ∧ IsIntegral ℤ ((d : K) * x) := by
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ ℤ⁰
  have halgZ : IsAlgebraic ℤ x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).restrictScalars ℤ
  obtain ⟨y, hy0, hy_int⟩ := halgZ.exists_integral_multiple
  obtain ⟨d, rfl | rfl⟩ := y.eq_nat_or_neg
  · refine ⟨d, Nat.one_le_iff_ne_zero.mpr (by simpa using hy0), ?_⟩
    simpa [zsmul_eq_mul] using hy_int
  · refine ⟨d, Nat.one_le_iff_ne_zero.mpr (by simpa using hy0), ?_⟩
    simpa [zsmul_eq_mul] using hy_int.neg

private lemma isIntegral_int_inclusion {K L : IntermediateField ℚ ℂ} (hKL : K ≤ L) {x : K}
    (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (IntermediateField.inclusion hKL x) :=
  RingHom.IsIntegralElem.map hx (IntermediateField.inclusion hKL).toRingHom

/-- Criterion constructing a `SiegelShidlovsky.IsSiegelEFunction` witness over the base field
$\mathbb{Q} = \bot \subset \mathbb{C}$ from a rational Taylor sequence
$a_{\mathbb{Q}} : \mathbb{N} \to \mathbb{Q}$ with uniformly bounded absolute values and
subfactorial common denominators. -/
lemma isSiegelEFunction_of_ratSeq {f : ℂ → ℂ} (a_Q : ℕ → ℚ)
    (hsum : ∀ z : ℂ, HasSum (fun n : ℕ ↦ (a_Q n : ℂ) / (n.factorial : ℂ) * z ^ n) (f z))
    {M : ℝ} (hM : 0 < M) (hbound : ∀ n : ℕ, |(a_Q n : ℝ)| ≤ M)
    (q : ℕ → ℕ) (hq_pos : ∀ n : ℕ, 1 ≤ q n)
    (hq_int : ∀ (n k : ℕ), k ≤ n → ∃ m : ℤ, (q n : ℚ) * a_Q k = m)
    (hq_growth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, (q n : ℝ) ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) :
    IsSiegelEFunction f := by
  let K : IntermediateField ℚ ℂ := ⊥
  refine ⟨fun n ↦ (a_Q n : ℂ), K, inferInstance, fun n ↦ (a_Q n : K), hsum, ?_, ?_, ?_⟩
  · intro n
    exact map_ratCast (algebraMap K ℂ) (a_Q n)
  · intro ε hε
    refine ⟨M, hM, fun n σ ↦ ?_⟩
    rw [map_ratCast σ, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    calc |(a_Q n : ℝ)|
      _ ≤ M * 1 := by linarith [hbound n]
      _ ≤ M * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)) hM.le
  · refine ⟨q, hq_pos, ?_, hq_growth⟩
    intro n k hkn
    obtain ⟨m, hm⟩ := hq_int n k hkn
    have hcast : ((q n : K) * (a_Q k : K)) = (m : K) := by
      rw [← Rat.cast_natCast (α := K) (q n), ← Rat.cast_mul, hm, Rat.cast_intCast]
    rw [hcast]
    exact isIntegral_intCast m

/-- Every rational constant function $z \mapsto (c : \mathbb{C})$ ($c \in \mathbb{Q}$) is a Siegel
$E$-function. -/
theorem isSiegelEFunction_ratCast (c : ℚ) : IsSiegelEFunction (fun _ : ℂ ↦ (c : ℂ)) := by
  let a_Q : ℕ → ℚ := fun n ↦ if n = 0 then c else 0
  refine isSiegelEFunction_of_ratSeq a_Q ?_ (M := |(c : ℝ)| + 1) (by positivity) ?_
    (fun _ ↦ c.den) (fun _ ↦ Nat.one_le_iff_ne_zero.mpr c.den_nz) ?_ ?_
  · intro z
    have h0 : HasSum (fun n : ℕ ↦ (a_Q n : ℂ) / (n.factorial : ℂ) * z ^ n)
        ((a_Q 0 : ℂ) / ((0 : ℕ).factorial : ℂ) * z ^ 0) :=
      hasSum_single 0 fun n hn ↦ by simp [a_Q, hn]
    simpa [a_Q] using h0
  · intro n
    by_cases hn : n = 0
    · simp [a_Q, hn]
    · simp only [a_Q, hn, ↓reduceIte, Rat.cast_zero, abs_zero]
      positivity
  · intro _ k _
    by_cases hk : k = 0
    · refine ⟨c.num, ?_⟩
      simp only [a_Q, hk, ↓reduceIte]
      rw [mul_comm]
      exact Rat.mul_den_eq_num c
    · exact ⟨0, by simp [a_Q, hk]⟩
  · intro ε hε
    refine ⟨(c.den : ℝ), Nat.cast_pos.mpr (Nat.pos_of_ne_zero c.den_nz), fun n ↦ ?_⟩
    calc (c.den : ℝ)
      _ = (c.den : ℝ) * 1 := (mul_one _).symm
      _ ≤ (c.den : ℝ) * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
          (Nat.cast_nonneg _)

/-- The identically zero function $0 : \mathbb{C} \to \mathbb{C}$ is a Siegel $E$-function. -/
theorem isSiegelEFunction_zero : IsSiegelEFunction 0 := by
  simpa using isSiegelEFunction_ratCast 0

/-- The constant function $z \mapsto 1$ on $\mathbb{C}$ is a Siegel $E$-function. -/
theorem isSiegelEFunction_one : IsSiegelEFunction (fun _ : ℂ ↦ 1) := by
  simpa using isSiegelEFunction_ratCast 1

/-- Siegel $E$-functions are closed under pointwise negation. -/
theorem IsSiegelEFunction.neg {f : ℂ → ℂ} (hf : IsSiegelEFunction f) :
    IsSiegelEFunction (-f) := by
  obtain ⟨a, K, hfin, aK, hsum, haK, hconj, q, hq_pos, hq_int, hq_gr⟩ := hf
  refine ⟨-a, K, hfin, -aK, ?_, fun n ↦ by simp [haK n], ?_, q, hq_pos, ?_, hq_gr⟩
  · intro z
    refine (hsum z).neg.congr_fun fun n ↦ ?_
    simp only [Pi.neg_apply]
    ring
  · intro ε hε
    obtain ⟨C, hC0, hC⟩ := hconj ε hε
    refine ⟨C, hC0, fun n σ ↦ ?_⟩
    rw [Pi.neg_apply, map_neg, norm_neg]
    exact hC n σ
  · intro n k hkn
    rw [Pi.neg_apply, mul_neg]
    exact (hq_int n k hkn).neg

/-- Siegel $E$-functions are closed under pointwise addition. -/
theorem IsSiegelEFunction.add {f g : ℂ → ℂ}
    (hf : IsSiegelEFunction f) (hg : IsSiegelEFunction g) :
    IsSiegelEFunction (f + g) := by
  obtain ⟨a₁, K₁, hfin₁, aK₁, hsum₁, haK₁, hconj₁, q₁, hq₁_pos, hq₁_int, hq₁_gr⟩ := hf
  obtain ⟨a₂, K₂, hfin₂, aK₂, hsum₂, haK₂, hconj₂, q₂, hq₂_pos, hq₂_int, hq₂_gr⟩ := hg
  let L : IntermediateField ℚ ℂ := K₁ ⊔ K₂
  have hfinL : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K₁ K₂
  let ι₁ : K₁ →ₐ[ℚ] L := IntermediateField.inclusion le_sup_left
  let ι₂ : K₂ →ₐ[ℚ] L := IntermediateField.inclusion le_sup_right
  let aL : ℕ → L := fun n ↦ ι₁ (aK₁ n) + ι₂ (aK₂ n)
  refine ⟨fun n ↦ a₁ n + a₂ n, L, hfinL, aL, ?_, fun n ↦ by simp [aL, ι₁, ι₂, haK₁ n, haK₂ n],
    ?_, ?_⟩
  · intro z
    refine ((hsum₁ z).add (hsum₂ z)).congr_fun fun n ↦ ?_
    ring
  · intro ε hε
    obtain ⟨C₁, hC₁, hb₁⟩ := hconj₁ ε hε
    obtain ⟨C₂, hC₂, hb₂⟩ := hconj₂ ε hε
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun n σ ↦ ?_⟩
    calc ‖σ (aL n)‖
      _ = ‖(σ.comp ι₁.toRingHom) (aK₁ n) + (σ.comp ι₂.toRingHom) (aK₂ n)‖ := by simp [aL]
      _ ≤ ‖(σ.comp ι₁.toRingHom) (aK₁ n)‖ + ‖(σ.comp ι₂.toRingHom) (aK₂ n)‖ := norm_add_le _ _
      _ ≤ C₁ * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) + C₂ * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
        add_le_add (hb₁ n _) (hb₂ n _)
      _ = (C₁ + C₂) * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := (add_mul _ _ _).symm
  · refine ⟨fun n ↦ q₁ n * q₂ n, fun n ↦ Nat.one_le_iff_ne_zero.mpr
        (mul_ne_zero (Nat.one_le_iff_ne_zero.mp (hq₁_pos n))
          (Nat.one_le_iff_ne_zero.mp (hq₂_pos n))), ?_, ?_⟩
    · intro n k hkn
      have heq : ((q₁ n * q₂ n : ℕ) : L) * aL k =
          (q₂ n : L) * ι₁ ((q₁ n : K₁) * aK₁ k) + (q₁ n : L) * ι₂ ((q₂ n : K₂) * aK₂ k) := by
        simp only [aL, map_mul, map_natCast, Nat.cast_mul]
        ring
      rw [heq]
      exact ((isIntegral_natCast (q₂ n)).mul
          (isIntegral_int_inclusion le_sup_left (hq₁_int n k hkn))).add
        ((isIntegral_natCast (q₁ n)).mul
          (isIntegral_int_inclusion le_sup_right (hq₂_int n k hkn)))
    · intro ε hε
      obtain ⟨C₁, hC₁, hg₁⟩ := hq₁_gr (ε / 2) (half_pos hε)
      obtain ⟨C₂, hC₂, hg₂⟩ := hq₂_gr (ε / 2) (half_pos hε)
      refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun n ↦ ?_⟩
      calc ((q₁ n * q₂ n : ℕ) : ℝ)
        _ = (q₁ n : ℝ) * (q₂ n : ℝ) := Nat.cast_mul _ _
        _ ≤ (C₁ * ((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ)))) *
              (C₂ * ((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ)))) :=
          mul_le_mul (hg₁ n) (hg₂ n) (Nat.cast_nonneg _) (by positivity)
        _ = C₁ * C₂ * (((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ))) *
              ((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ)))) := by ring
        _ = C₁ * C₂ * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by rw [succ_rpow_half_mul_self]

/-- Siegel $E$-functions are closed under pointwise subtraction. -/
theorem IsSiegelEFunction.sub {f g : ℂ → ℂ}
    (hf : IsSiegelEFunction f) (hg : IsSiegelEFunction g) :
    IsSiegelEFunction (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Finite sums of Siegel $E$-functions are Siegel $E$-functions. -/
theorem IsSiegelEFunction.finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, IsSiegelEFunction (f i)) :
    IsSiegelEFunction (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isSiegelEFunction_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Multiplying a Siegel $E$-function by an algebraic constant $c \in \overline{\mathbb{Q}}$
yields a Siegel $E$-function. -/
theorem IsSiegelEFunction.const_mul {c : ℂ} {f : ℂ → ℂ}
    (hc : IsAlgebraic ℚ c) (hf : IsSiegelEFunction f) :
    IsSiegelEFunction (fun z : ℂ ↦ c * f z) := by
  obtain ⟨a, K, hfin, aK, hsum, haK, hconj, q, hq_pos, hq_int, hq_gr⟩ := hf
  have hfin_c : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {c}) :=
    IntermediateField.adjoin.finiteDimensional hc.isIntegral
  let L : IntermediateField ℚ ℂ := K ⊔ IntermediateField.adjoin ℚ {c}
  have hfinL : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K _
  let ι : K →ₐ[ℚ] L := IntermediateField.inclusion le_sup_left
  let cL : L := (IntermediateField.inclusion (le_sup_right : IntermediateField.adjoin ℚ {c} ≤ L))
    ⟨c, IntermediateField.mem_adjoin_simple_self ℚ c⟩
  let aL : ℕ → L := fun n ↦ cL * ι (aK n)
  obtain ⟨B, hB1, hB⟩ := exists_norm_ringHom_le cL
  obtain ⟨d, hd1, hd_int⟩ := exists_pos_nat_mul_isIntegral_int cL
  refine ⟨fun n ↦ c * a n, L, hfinL, aL, ?_, fun n ↦ by simp [aL, cL, ι, haK n], ?_, ?_⟩
  · intro z
    refine ((hsum z).mul_left c).congr_fun fun n ↦ ?_
    ring
  · intro ε hε
    obtain ⟨C, hC0, hC⟩ := hconj ε hε
    have hB0 : 0 < B := by linarith
    refine ⟨B * C, mul_pos hB0 hC0, fun n σ ↦ ?_⟩
    calc ‖σ (aL n)‖
      _ = ‖σ cL‖ * ‖(σ.comp ι.toRingHom) (aK n)‖ := by simp [aL]
      _ ≤ B * (C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) :=
        mul_le_mul (hB σ) (hC n _) (norm_nonneg _) hB0.le
      _ = B * C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := (mul_assoc _ _ _).symm
  · refine ⟨fun n ↦ d * q n, fun n ↦ Nat.one_le_iff_ne_zero.mpr
        (mul_ne_zero (Nat.one_le_iff_ne_zero.mp hd1) (Nat.one_le_iff_ne_zero.mp (hq_pos n))),
      ?_, ?_⟩
    · intro n k hkn
      have heq : ((d * q n : ℕ) : L) * aL k = ((d : L) * cL) * ι ((q n : K) * aK k) := by
        simp only [aL, map_mul, map_natCast, Nat.cast_mul]
        ring
      rw [heq]
      exact hd_int.mul (isIntegral_int_inclusion le_sup_left (hq_int n k hkn))
    · intro ε hε
      obtain ⟨C, hC0, hC⟩ := hq_gr ε hε
      have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hd1)
      refine ⟨(d : ℝ) * C, mul_pos hd0 hC0, fun n ↦ ?_⟩
      calc ((d * q n : ℕ) : ℝ)
        _ = (d : ℝ) * (q n : ℝ) := Nat.cast_mul _ _
        _ ≤ (d : ℝ) * (C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hC n) hd0.le
        _ = (d : ℝ) * C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := (mul_assoc _ _ _).symm

/-- Precomposing a Siegel $E$-function $f$ with $z \mapsto \alpha z$ for an algebraic constant
$\alpha \in \overline{\mathbb{Q}}$ yields a Siegel $E$-function. -/
theorem IsSiegelEFunction.comp_mul_left {f : ℂ → ℂ} (hf : IsSiegelEFunction f)
    {α : ℂ} (hα : IsAlgebraic ℚ α) :
    IsSiegelEFunction (fun z : ℂ ↦ f (α * z)) := by
  obtain ⟨a, K, hfin, aK, hsum, haK, hconj, q, hq_pos, hq_int, hq_gr⟩ := hf
  have hfin_α : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {α}) :=
    IntermediateField.adjoin.finiteDimensional hα.isIntegral
  let L : IntermediateField ℚ ℂ := K ⊔ IntermediateField.adjoin ℚ {α}
  have hfinL : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K _
  let ι : K →ₐ[ℚ] L := IntermediateField.inclusion le_sup_left
  let αL : L := (IntermediateField.inclusion (le_sup_right : IntermediateField.adjoin ℚ {α} ≤ L))
    ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  let aL : ℕ → L := fun n ↦ αL ^ n * ι (aK n)
  obtain ⟨B, hB1, hB⟩ := exists_norm_ringHom_le αL
  obtain ⟨d, hd1, hd_int⟩ := exists_pos_nat_mul_isIntegral_int αL
  refine ⟨fun n ↦ α ^ n * a n, L, hfinL, aL, ?_, fun n ↦ by simp [aL, αL, ι, haK n], ?_, ?_⟩
  · intro z
    refine (hsum (α * z)).congr_fun fun n ↦ ?_
    rw [mul_pow]
    ring
  · intro ε hε
    obtain ⟨C₁, hC₁, hb₁⟩ := exists_const_pow_le_succ_rpow_mul hB1 (half_pos hε)
    obtain ⟨C₂, hC₂, hb₂⟩ := hconj (ε / 2) (half_pos hε)
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun n σ ↦ ?_⟩
    have hpow : ‖σ αL‖ ^ n ≤ C₁ * ((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ))) :=
      (pow_le_pow_left₀ (norm_nonneg _) (hB σ) n).trans (hb₁ n)
    calc ‖σ (aL n)‖
      _ = ‖σ αL‖ ^ n * ‖(σ.comp ι.toRingHom) (aK n)‖ := by simp [aL]
      _ ≤ (C₁ * ((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ)))) *
            (C₂ * ((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ)))) :=
        mul_le_mul hpow (hb₂ n _) (norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * (((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ))) *
            ((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ)))) := by ring
      _ = C₁ * C₂ * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by rw [succ_rpow_half_mul_self]
  · refine ⟨fun n ↦ d ^ n * q n, fun n ↦ Nat.one_le_iff_ne_zero.mpr
        (mul_ne_zero (Nat.one_le_iff_ne_zero.mp (one_le_pow₀ hd1))
          (Nat.one_le_iff_ne_zero.mp (hq_pos n))), ?_, ?_⟩
    · intro n k hkn
      have hsplit : ((d ^ n * q n : ℕ) : L) * aL k =
          ((d ^ (n - k) : ℕ) : L) * (((d : L) * αL) ^ k) * ι ((q n : K) * aK k) := by
        have hd_pow_eq : d ^ n = d ^ (n - k) * d ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkn]
        rw [hd_pow_eq]
        simp only [aL, map_mul, map_natCast, Nat.cast_mul, Nat.cast_pow]
        ring
      rw [hsplit]
      exact ((isIntegral_natCast (d ^ (n - k))).mul (hd_int.pow k)).mul
        (isIntegral_int_inclusion le_sup_left (hq_int n k hkn))
    · intro ε hε
      obtain ⟨C₁, hC₁, hg₁⟩ :=
        exists_const_pow_le_succ_rpow_mul (B := (d : ℝ)) (by exact_mod_cast hd1) (half_pos hε)
      obtain ⟨C₂, hC₂, hg₂⟩ := hq_gr (ε / 2) (half_pos hε)
      refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun n ↦ ?_⟩
      have hd_pow : ((d ^ n : ℕ) : ℝ) ≤ C₁ * ((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ))) := by
        simpa using hg₁ n
      calc ((d ^ n * q n : ℕ) : ℝ)
        _ = ((d ^ n : ℕ) : ℝ) * (q n : ℝ) := Nat.cast_mul _ _
        _ ≤ (C₁ * ((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ)))) *
              (C₂ * ((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ)))) :=
          mul_le_mul hd_pow (hg₂ n) (Nat.cast_nonneg _) (by positivity)
        _ = C₁ * C₂ * (((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ))) *
              ((n + 1 : ℝ) ^ (ε / 2 * (n : ℝ)))) := by ring
        _ = C₁ * C₂ * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by rw [succ_rpow_half_mul_self]

/-- Every constant function $z \mapsto c$ with $c \in \mathbb{C}$ algebraic over $\mathbb{Q}$ is a
Siegel $E$-function. -/
theorem isSiegelEFunction_const_of_isAlgebraic {c : ℂ} (hc : IsAlgebraic ℚ c) :
    IsSiegelEFunction (fun _ : ℂ ↦ c) := by
  simpa using isSiegelEFunction_one.const_mul hc

/-- Every monomial power function $z \mapsto z^d$ ($d \in \mathbb{N}$) is a Siegel $E$-function. -/
theorem isSiegelEFunction_pow (d : ℕ) : IsSiegelEFunction (fun z : ℂ ↦ z ^ d) := by
  let a_Q : ℕ → ℚ := fun n ↦ if n = d then (d.factorial : ℚ) else 0
  refine isSiegelEFunction_of_ratSeq a_Q ?_ (M := (d.factorial : ℝ) + 1) (by positivity) ?_
    (fun _ ↦ 1) (fun _ ↦ le_rfl) ?_ ?_
  · intro z
    have hd_ne : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have h0 : HasSum (fun n : ℕ ↦ (a_Q n : ℂ) / (n.factorial : ℂ) * z ^ n)
        ((a_Q d : ℂ) / (d.factorial : ℂ) * z ^ d) :=
      hasSum_single d fun n hn ↦ by simp [a_Q, hn]
    simpa [a_Q, div_self hd_ne] using h0
  · intro n
    by_cases hn : n = d
    · simp only [a_Q, hn, ↓reduceIte, Rat.cast_natCast, Nat.abs_cast]
      linarith
    · simp only [a_Q, hn, ↓reduceIte, Rat.cast_zero, abs_zero]
      positivity
  · intro _ k _
    by_cases hk : k = d
    · exact ⟨d.factorial, by simp [a_Q, hk]⟩
    · exact ⟨0, by simp [a_Q, hk]⟩
  · intro ε hε
    refine ⟨1, one_pos, fun n ↦ ?_⟩
    simpa only [Nat.cast_one, one_mul] using
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

/-- Every complex polynomial $p \in \mathbb{C}[X]$ whose coefficients are algebraic over
$\mathbb{Q}$ defines a Siegel $E$-function $z \mapsto p.\mathrm{eval}(z)$. -/
theorem isSiegelEFunction_eval_polynomial {p : Polynomial ℂ}
    (hp : ∀ n : ℕ, IsAlgebraic ℚ (p.coeff n)) :
    IsSiegelEFunction (fun z : ℂ ↦ p.eval z) := by
  have hfn : (fun z : ℂ ↦ p.eval z) = ∑ i ∈ p.support, fun z : ℂ ↦ p.coeff i * z ^ i := by
    ext z
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_apply]
  rw [hfn]
  exact IsSiegelEFunction.finset_sum p.support fun i _ ↦
    (isSiegelEFunction_pow i).const_mul (hp i)

/-- Every rational polynomial $p \in \mathbb{Q}[X]$ defines a Siegel $E$-function
$z \mapsto \mathrm{aeval}(z, p)$ on $\mathbb{C}$. -/
theorem isSiegelEFunction_aeval_polynomial (p : Polynomial ℚ) :
    IsSiegelEFunction (fun z : ℂ ↦ Polynomial.aeval z p) := by
  have hfn : (fun z : ℂ ↦ Polynomial.aeval z p) =
      fun z : ℂ ↦ (p.map (algebraMap ℚ ℂ)).eval z := by
    ext z
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [hfn]
  refine isSiegelEFunction_eval_polynomial fun n ↦ ?_
  rw [Polynomial.coeff_map]
  exact isAlgebraic_algebraMap (p.coeff n)

/-- The complex exponential function `Complex.exp` is a Siegel $E$-function. -/
theorem isSiegelEFunction_exp : IsSiegelEFunction Complex.exp := by
  refine isSiegelEFunction_of_ratSeq (fun _ ↦ 1) ?_ (M := 1) one_pos (fun _ ↦ by norm_num)
    (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ _ _ ↦ ⟨1, by norm_num⟩)
    (fun ε hε ↦ ⟨1, one_pos, fun n ↦ by
      rw [Nat.cast_one, one_mul]
      exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩)
  intro z
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.expSeries_div_hasSum_exp z).congr_fun fun n ↦ ?_
  simp [div_eq_mul_inv, mul_comm]

/-- For every complex number $\alpha \in \mathbb{C}$ that is algebraic over $\mathbb{Q}$, the
scaled exponential function $z \mapsto \exp(\alpha z)$ is a Siegel $E$-function. -/
theorem isSiegelEFunction_exp_const_mul {α : ℂ} (hα : IsAlgebraic ℚ α) :
    IsSiegelEFunction (fun z : ℂ ↦ Complex.exp (α * z)) :=
  isSiegelEFunction_exp.comp_mul_left hα

/-- For every Siegel $E$-function $f$, its value $f(0)$ at the origin is algebraic over
$\mathbb{Q}$. -/
theorem IsSiegelEFunction.isAlgebraic_apply_zero {f : ℂ → ℂ} (hf : IsSiegelEFunction f) :
    IsAlgebraic ℚ (f 0) := by
  obtain ⟨a, K, _, aK, hsum, haK, -, -⟩ := hf
  have h0 : HasSum (fun n : ℕ ↦ a n / (n.factorial : ℂ) * (0 : ℂ) ^ n) (a 0) := by
    have hs : HasSum (fun n : ℕ ↦ a n / (n.factorial : ℂ) * (0 : ℂ) ^ n)
        (a 0 / ((0 : ℕ).factorial : ℂ) * (0 : ℂ) ^ 0) :=
      hasSum_single 0 fun n hn ↦ by rw [zero_pow hn, mul_zero]
    simpa using hs
  have hf0 : f 0 = (aK 0 : ℂ) := by
    rw [(hsum 0).unique h0, ← haK 0]
  rw [hf0, ← IntermediateField.isAlgebraic_iff]
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  exact Algebra.IsAlgebraic.isAlgebraic (aK 0)

/-- No constant function $z \mapsto c$ taking a transcendental value $c \in \mathbb{C}$ over
$\mathbb{Q}$ can be a Siegel $E$-function. -/
theorem not_isSiegelEFunction_const_of_transcendental {c : ℂ} (hc : Transcendental ℚ c) :
    ¬ IsSiegelEFunction (fun _ : ℂ ↦ c) :=
  fun hf ↦ hc hf.isAlgebraic_apply_zero

/-- The constant function $z \mapsto (\pi : \mathbb{C})$ on $\mathbb{C}$ is not a Siegel
$E$-function. -/
theorem not_isSiegelEFunction_const_pi : ¬ IsSiegelEFunction (fun _ : ℂ ↦ (Real.pi : ℂ)) :=
  not_isSiegelEFunction_const_of_transcendental Complex.transcendental_rat_pi

private lemma exp_zero_ne_exp_one : Complex.exp 0 ≠ Complex.exp 1 := by
  rw [Complex.exp_zero]
  intro h
  exact Complex.transcendental_rat_exp_of_isAlgebraic one_ne_zero isAlgebraic_one
    (h ▸ isAlgebraic_one)

/-- Non-vacuity witness: there exists a non-constant Siegel $E$-function on $\mathbb{C}$. -/
theorem exists_isSiegelEFunction :
    ∃ f : ℂ → ℂ, IsSiegelEFunction f ∧ f 0 ≠ f 1 :=
  ⟨Complex.exp, isSiegelEFunction_exp, exp_zero_ne_exp_one⟩

/-- Non-tautology witness: there exists an entire function on $\mathbb{C}$ that is not a Siegel
$E$-function. -/
theorem exists_not_isSiegelEFunction :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ¬ IsSiegelEFunction f :=
  ⟨fun _ ↦ (Real.pi : ℂ), differentiable_const (Real.pi : ℂ), not_isSiegelEFunction_const_pi⟩

end SiegelShidlovsky

end SiegelEFunctions
