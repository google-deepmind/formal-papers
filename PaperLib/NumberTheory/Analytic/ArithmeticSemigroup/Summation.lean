module

public import PaperLib.NumberTheory.Analytic.ArithmeticSemigroup.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
# Abel Summation for Real-Valued Norms and Chebyshev's Identity on Arithmetic Semigroups

This module develops finite-cutoff Abel summation for real-valued norms and the von Mangoldt and
Chebyshev functions on arithmetic semigroups following J. Knopfmacher,
*Abstract Analytic Number Theory* (Chapters 4 and 6):

1. **Real-norm Abel summation (`NumberTheory.abel_sum_rpow_norm_Ioc`)**: partial summation between
   real cutoffs `a ≤ b` for any finite set `S : Finset ι`, arbitrary real norm `n : ι → ℝ`,
   weight `w : ι → ℝ`, and differentiable function `g : ℝ → ℝ` on `[a, b]` with integrable
   derivative.
2. **Von Mangoldt and Chebyshev functions (`vonMangoldt`, `chebyshevPsi`, `chebyshevTheta`)**:
   proves the logarithmic divisor sum $\sum_{d \mid g} \Lambda_G(d) = \log |g|$, Chebyshev's
   identity $\sum_{|g| \le x} \log |g| = \sum_{|a| \le x} \Lambda_G(a) N_G(x / |a|)$, and the
   prime-power remainder bound
   $\psi_G(x) - \vartheta_G(x) \le \frac{\log x}{\log q_0} \log x \cdot \pi_G(\sqrt{x})$.

## Main declarations

- `NumberTheory.abel_sum_rpow_norm_Ioc`: Abel summation between real cutoffs for real-valued norms
- `NumberTheory.ArithmeticSemigroup.vonMangoldt`: von Mangoldt function $\Lambda_G$
- `NumberTheory.ArithmeticSemigroup.sum_vonMangoldt_dvd_eq_log_norm`: logarithmic divisor sum
- `NumberTheory.ArithmeticSemigroup.chebyshevPsi`,
  `NumberTheory.ArithmeticSemigroup.chebyshevTheta`: Chebyshev functions $\psi_G(x)$ and
  $\vartheta_G(x)$
- `NumberTheory.ArithmeticSemigroup.sum_log_norm_eq_sum_vonMangoldt_mul_elemCount`: Chebyshev's
  identity
- `NumberTheory.ArithmeticSemigroup.chebyshevPsi_sub_chebyshevTheta_le`: prime-power remainder bound
- `NumberTheory.semigroupZeta`,
  `NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.summable_norm_cpow_neg`,
  `NumberTheory.ArithmeticSemigroup.SatisfiesAxiomA.exists_differentiableOn_semigroupZeta_sub`:
  semigroup zeta series, absolute convergence, and meromorphic continuation

## References

* Giovanna De Lauri, Dan Fretwell, Jack Ye, *On smooth elements in arithmetic semigroups*,
  arXiv:2609.29748 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumberTheory

open Asymptotics Complex Filter MeasureTheory Set intervalIntegral
open scoped ENNReal Topology
/-! ### Abel Summation for Real-Valued Norms -/

section RealAbelSummation

private lemma intervalIntegrable_deriv_mul_ite {g : ℝ → ℝ} {a b y c : ℝ}
    (hg_int : IntervalIntegrable (deriv g) volume a b) :
    IntervalIntegrable (fun t ↦ deriv g t * (if y ≤ t then c else 0)) volume a b := by
  have hind : IntervalIntegrable (Set.indicator (Set.Ici y) (fun t ↦ deriv g t * c)) volume a b :=
    ⟨(hg_int.1.mul_const c).indicator measurableSet_Ici,
      (hg_int.2.mul_const c).indicator measurableSet_Ici⟩
  refine ⟨hind.1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc,
    hind.2.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc⟩
  · simp only [Set.indicator, Set.mem_Ici]; split_ifs <;> ring
  · simp only [Set.indicator, Set.mem_Ici]; split_ifs <;> ring

private lemma abel_point_identity {y a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ g t)
    (hg_int : IntervalIntegrable (deriv g) volume a b) :
    (if a < y ∧ y ≤ b then g y else 0) =
      g b * (if y ≤ b then 1 else 0) - g a * (if y ≤ a then 1 else 0) -
        ∫ t in a..b, deriv g t * (if y ≤ t then 1 else 0) := by
  by_cases hya : y ≤ a
  · have hyb : y ≤ b := hya.trans hab
    have hcongr : (∫ t in a..b, deriv g t * (if y ≤ t then (1 : ℝ) else 0)) =
        ∫ t in a..b, deriv g t := by
      refine integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab] at ht
      simp [hya.trans ht.1]
    have hftc := integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (hg_diff t (Set.uIcc_of_le hab ▸ ht)).hasDerivAt) hg_int
    rw [hcongr, hftc]
    simp [hya, hyb, not_lt_of_ge hya]
  · push Not at hya
    by_cases hyb : y ≤ b
    · have hy_mem : y ∈ Set.uIcc a b := Set.uIcc_of_le hab ▸ ⟨hya.le, hyb⟩
      have hsplit := integral_add_adjacent_intervals
        (intervalIntegrable_deriv_mul_ite (y := y) (c := 1)
          (hg_int.mono_set (Set.uIcc_subset_uIcc_left hy_mem)))
        (intervalIntegrable_deriv_mul_ite (y := y) (c := 1)
          (hg_int.mono_set (Set.uIcc_subset_uIcc_right hy_mem)))
      have hint1 : (∫ t in a..y, deriv g t * (if y ≤ t then (1 : ℝ) else 0)) = 0 := by
        rw [integral_of_le hya.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        simp [not_le.mpr ht.2]
      have hint2 : (∫ t in y..b, deriv g t * (if y ≤ t then (1 : ℝ) else 0)) =
          ∫ t in y..b, deriv g t := by
        refine integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hyb] at ht
        simp [ht.1]
      have hftc := integral_eq_sub_of_hasDerivAt
        (fun t ht ↦
          (hg_diff t (Set.uIcc_of_le hab ▸ Set.uIcc_subset_uIcc_right hy_mem ht)).hasDerivAt)
        (hg_int.mono_set (Set.uIcc_subset_uIcc_right hy_mem))
      rw [← hsplit, hint1, zero_add, hint2, hftc]
      simp [hya, hyb, not_le.mpr hya]
    · push Not at hyb
      have hint : (∫ t in a..b, deriv g t * (if y ≤ t then (1 : ℝ) else 0)) = 0 := by
        rw [integral_of_le hab]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        simp [not_le.mpr (ht.2.trans_lt hyb)]
      rw [hint]
      simp [not_le.mpr hyb, not_le.mpr hya]

private lemma sum_filter_insert {ι : Type*} [DecidableEq ι] (x : ι) (S : Finset ι)
    (hx : x ∉ S) (P : ι → Prop) [DecidablePred P] (f : ι → ℝ) :
    (∑ i ∈ insert x S with P i, f i) = (if P x then f x else 0) + ∑ i ∈ S with P i, f i := by
  rw [Finset.sum_filter, Finset.sum_insert hx, ← Finset.sum_filter]

private lemma intervalIntegrable_deriv_mul_sum_filter {ι : Type*} (S : Finset ι) (n w : ι → ℝ)
    {a b : ℝ} {g : ℝ → ℝ} (hg_int : IntervalIntegrable (deriv g) volume a b) :
    IntervalIntegrable (fun t ↦ deriv g t * ∑ i ∈ S with n i ≤ t, w i) volume a b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.filter_empty, Finset.sum_empty, mul_zero]
    exact intervalIntegrable_const
  | insert y S' hy ihS =>
    have hstep : (fun t ↦ deriv g t * ∑ i ∈ insert y S' with n i ≤ t, w i) =
        fun t ↦ deriv g t * (if n y ≤ t then w y else 0) +
          deriv g t * ∑ i ∈ S' with n i ≤ t, w i := by
      ext t
      rw [sum_filter_insert y S' hy (fun i ↦ n i ≤ t), mul_add]
    rw [hstep]
    exact (intervalIntegrable_deriv_mul_ite hg_int).add ihS

/-- **Abel summation between real cutoffs for real-valued norms.** Given any finite set
`S : Finset ι`, real norm `n : ι → ℝ`, weight `w : ι → ℝ`, and `g : ℝ → ℝ` differentiable on
`[a, b]` (`a ≤ b`) with integrable derivative,
`∑ i ∈ S with a < n i ∧ n i ≤ b, w i * g (n i) =`
`g b * A(b) - g a * A(a) - ∫ t in a..b, deriv g t * A(t)`,
where `A(t) = ∑ i ∈ S with n i ≤ t, w i`. -/
theorem abel_sum_rpow_norm_Ioc {ι : Type*} (S : Finset ι) (n w : ι → ℝ) {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ g t)
    (hg_int : IntervalIntegrable (deriv g) volume a b) :
    (∑ i ∈ S with a < n i ∧ n i ≤ b, w i * g (n i)) =
      g b * (∑ i ∈ S with n i ≤ b, w i) - g a * (∑ i ∈ S with n i ≤ a, w i) -
        ∫ t in a..b, deriv g t * (∑ i ∈ S with n i ≤ t, w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [sum_filter_insert x S hx (fun i ↦ a < n i ∧ n i ≤ b),
      sum_filter_insert x S hx (fun i ↦ n i ≤ b),
      sum_filter_insert x S hx (fun i ↦ n i ≤ a)]
    have hint_rewrite :
        (∫ t in a..b, deriv g t * (∑ i ∈ insert x S with n i ≤ t, w i)) =
        ∫ t in a..b,
          deriv g t * ((if n x ≤ t then w x else 0) + ∑ i ∈ S with n i ≤ t, w i) := by
      congr 1
      ext t
      rw [sum_filter_insert x S hx (fun i ↦ n i ≤ t)]
    rw [hint_rewrite]
    have hint_S := intervalIntegrable_deriv_mul_sum_filter S n w hg_int
    have hint_split :
        (∫ t in a..b, deriv g t * ((if n x ≤ t then w x else 0) +
          ∑ i ∈ S with n i ≤ t, w i)) =
        (∫ t in a..b, deriv g t * (if n x ≤ t then w x else 0)) +
          ∫ t in a..b, deriv g t * ∑ i ∈ S with n i ≤ t, w i := by
      simp_rw [mul_add]
      exact integral_add (intervalIntegrable_deriv_mul_ite hg_int) hint_S
    rw [hint_split, ih, mul_add, mul_add]
    have hpt := congrArg (w x * ·) (abel_point_identity (y := n x) hab hg_diff hg_int)
    have hpt_int : (∫ t in a..b, deriv g t * (if n x ≤ t then w x else 0)) =
        w x * ∫ t in a..b, deriv g t * (if n x ≤ t then 1 else 0) := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun t _ ↦ ?_
      split_ifs <;> ring
    have hpt_lhs : (if a < n x ∧ n x ≤ b then w x * g (n x) else 0) =
        w x * (if a < n x ∧ n x ≤ b then g (n x) else 0) := by split_ifs <;> ring
    have hpt_b : g b * (if n x ≤ b then w x else 0) =
        w x * (g b * (if n x ≤ b then 1 else 0)) := by split_ifs <;> ring
    have hpt_a : g a * (if n x ≤ a then w x else 0) =
        w x * (g a * (if n x ≤ a then 1 else 0)) := by split_ifs <;> ring
    rw [hpt_lhs, hpt_b, hpt_a, hpt_int]
    linarith

end RealAbelSummation

/-! ### Von Mangoldt Function, Chebyshev Functions, and Chebyshev's Identity -/

namespace ArithmeticSemigroup

variable {G : Type*} [CommMonoid G] (A : ArithmeticSemigroup G)

/-- The von Mangoldt function `Λ_G : G → ℝ` on an arithmetic semigroup `G`, equal to `log |p|`
when `g = p ^ k` for some `p ∈ A.primes` and `k ≥ 1`, and `0` otherwise. -/
noncomputable def vonMangoldt (g : G) : ℝ := by
  classical
  exact if h : ∃ p ∈ A.primes, ∃ k : ℕ, 1 ≤ k ∧ p ^ k = g
    then Real.log (A.norm (Classical.choose h)) else 0

/-- At a prime power `p ^ k` (`p ∈ A.primes`, `1 ≤ k`), `Λ_G(p ^ k) = log |p|`. -/
theorem vonMangoldt_prime_pow {p : G} (hp : p ∈ A.primes) {k : ℕ} (hk : 1 ≤ k) :
    A.vonMangoldt (p ^ k) = Real.log (A.norm p) := by
  classical
  have hex : ∃ q ∈ A.primes, ∃ m : ℕ, 1 ≤ m ∧ q ^ m = p ^ k := ⟨p, hp, k, hk, rfl⟩
  simp only [vonMangoldt, hex, ↓reduceDIte]
  obtain ⟨hq_prime, m, _, hq_eq⟩ := Classical.choose_spec hex
  set q := Classical.choose hex
  have hq_exp : q = p := by
    by_contra hne
    have h1 := congrArg (fun x ↦ A.primeExponent x ⟨q, hq_prime⟩) hq_eq
    rw [A.primeExponent_pow, A.primeExponent_pow, A.primeExponent_single hq_prime,
      A.primeExponent_single hp] at h1
    have hsub_ne : (⟨p, hp⟩ : A.primes) ≠ ⟨q, hq_prime⟩ := fun hs ↦
      hne (congrArg Subtype.val hs).symm
    simp only [↓reduceIte, mul_one, hsub_ne, mul_zero] at h1
    omega
  rw [hq_exp]

/-- If `g` is not of the form `p ^ k` with `p ∈ A.primes` and `1 ≤ k`, then `Λ_G(g) = 0`. -/
theorem vonMangoldt_eq_zero_of_not_prime_pow {g : G}
    (h : ¬ ∃ p ∈ A.primes, ∃ k : ℕ, 1 ≤ k ∧ p ^ k = g) :
    A.vonMangoldt g = 0 := by
  simp only [vonMangoldt, h, ↓reduceDIte]

/-- `0 ≤ Λ_G(g)` for every `g : G`. -/
theorem vonMangoldt_nonneg (g : G) : 0 ≤ A.vonMangoldt g := by
  simp only [vonMangoldt]
  split_ifs with h
  · exact Real.log_nonneg (A.one_lt_norm_prime (Classical.choose_spec h).1).le
  · exact le_rfl

/-- `Λ_G(1) = 0`. -/
@[simp]
theorem vonMangoldt_one : A.vonMangoldt 1 = 0 := by
  refine A.vonMangoldt_eq_zero_of_not_prime_pow ?_
  rintro ⟨p, hp, k, hk, hpk⟩
  have hnorm := congrArg A.norm hpk
  rw [A.norm_pow, A.norm_one] at hnorm
  linarith [one_lt_pow₀ (A.one_lt_norm_prime hp) (by omega : k ≠ 0)]

private def primePowSigmaElem (g : G)
    (x : (p : (A.factorization g).support) × Fin (A.primeExponent g p.val)) : G :=
  (x.1.val : G) ^ (x.2.val + 1)

/-- **Logarithmic divisor sum identity**: for every `g : G`, summing `Λ_G(d)` over all `d ∣ g`
(taken inside `A.elemFinset (A.norm g)`) equals `log |g|`. -/
theorem sum_vonMangoldt_dvd_eq_log_norm (g : G) [DecidablePred (· ∣ g)] :
    (∑ d ∈ A.elemFinset (A.norm g) with d ∣ g, A.vonMangoldt d) = Real.log (A.norm g) := by
  classical
  let s := (A.factorization g).support
  have he_inj : Function.Injective (primePowSigmaElem A g) := by
    rintro ⟨⟨p₁, hp₁⟩, ⟨k₁, hk₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨k₂, hk₂⟩⟩ heq
    dsimp only [primePowSigmaElem] at heq
    have hp_eq : p₁ = p₂ := by
      by_contra hne
      have h1 := congrArg (fun z ↦ A.primeExponent z p₁) heq
      rw [A.primeExponent_pow, A.primeExponent_pow, A.primeExponent_single p₁.property,
        A.primeExponent_single p₂.property] at h1
      simp only [↓reduceIte, mul_one, Ne.symm hne, mul_zero] at h1
      omega
    subst hp_eq
    have h1 := congrArg (fun z ↦ A.primeExponent z p₁) heq
    rw [A.primeExponent_pow, A.primeExponent_pow, A.primeExponent_single p₁.property] at h1
    simp only [↓reduceIte, mul_one] at h1
    have hk_eq : k₁ = k₂ := by
      change k₁ + 1 = k₂ + 1 at h1
      omega
    subst hk_eq
    rfl
  let img := (Finset.univ : Finset ((p : s) × Fin (A.primeExponent g p.val))).image
    (primePowSigmaElem A g)
  have hsub : img ⊆ (A.elemFinset (A.norm g)).filter (· ∣ g) := by
    intro d hd
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
    have hdvd : primePowSigmaElem A g x ∣ g := by
      rw [A.dvd_iff_forall_primeExponent_le]
      intro q
      dsimp only [primePowSigmaElem]
      rw [A.primeExponent_pow, A.primeExponent_single x.1.val.property]
      split_ifs with heq
      · subst heq
        simp only [mul_one]
        have hlt : x.2.val < A.primeExponent g x.1.val := x.2.isLt
        change x.2.val + 1 ≤ A.primeExponent g x.1.val
        omega
      · simp
    rcases hdvd with ⟨c, hgc⟩
    rw [Finset.mem_filter, mem_elemFinset]
    refine ⟨?_, ⟨c, hgc⟩⟩
    conv_rhs => rw [hgc]
    rw [A.norm_mul]
    exact le_mul_of_one_le_right (A.norm_pos _).le (A.one_le_norm c)
  have hzero : ∀ d ∈ (A.elemFinset (A.norm g)).filter (· ∣ g), d ∉ img → A.vonMangoldt d = 0 := by
    intro d hd hnot
    rw [Finset.mem_filter] at hd
    refine A.vonMangoldt_eq_zero_of_not_prime_pow ?_
    rintro ⟨p, hp, k, hk1, rfl⟩
    apply hnot
    have hle := (A.dvd_iff_forall_primeExponent_le _ g).mp hd.2 ⟨p, hp⟩
    rw [A.primeExponent_pow, A.primeExponent_single hp] at hle
    simp only [↓reduceIte, mul_one] at hle
    have hpos : A.primeExponent g ⟨p, hp⟩ ≠ 0 := by omega
    have hps : (⟨p, hp⟩ : A.primes) ∈ s := Finsupp.mem_support_iff.mpr hpos
    have hk_lt : k - 1 < A.primeExponent g ⟨p, hp⟩ := by omega
    refine Finset.mem_image.mpr ⟨⟨⟨⟨p, hp⟩, hps⟩, ⟨k - 1, hk_lt⟩⟩, Finset.mem_univ _, ?_⟩
    dsimp only [primePowSigmaElem]
    rw [Nat.sub_add_cancel hk1]
  have hfilt : (∑ d ∈ A.elemFinset (A.norm g) with d ∣ g, A.vonMangoldt d) =
      ∑ d ∈ (A.elemFinset (A.norm g)).filter (· ∣ g), A.vonMangoldt d := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d; simp
  rw [hfilt, ← Finset.sum_subset hsub hzero, Finset.sum_image (fun _ _ _ _ h ↦ he_inj h),
    Fintype.sum_sigma]
  have hinner : ∀ p : s,
      (∑ k : Fin (A.primeExponent g p.val), A.vonMangoldt (primePowSigmaElem A g ⟨p, k⟩)) =
        (A.primeExponent g p.val : ℝ) * Real.log (A.norm (p.val : G)) := by
    intro p
    have hterm : ∀ k : Fin (A.primeExponent g p.val),
        A.vonMangoldt (primePowSigmaElem A g ⟨p, k⟩) = Real.log (A.norm (p.val : G)) := fun k ↦
      A.vonMangoldt_prime_pow p.val.property (Nat.succ_pos k.val)
    simp [hterm]
  simp_rw [hinner]
  rw [Finset.sum_coe_sort s
      (fun p ↦ (A.primeExponent g p : ℝ) * Real.log (A.norm (p : G))),
    A.norm_eq_prod_prime_pow,
    Real.log_prod (s := (A.factorization g).support)
      (fun p _ ↦ (pow_pos (A.norm_pos (p : G)) _).ne')]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.log_pow]

/-- Chebyshev's `ψ_G(x) = ∑_{|a| ≤ x} Λ_G(a)` function on an arithmetic semigroup `G`. -/
noncomputable def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ a ∈ A.elemFinset x, A.vonMangoldt a

/-- Unfolding definition of `chebyshevPsi`. -/
theorem chebyshevPsi_def (x : ℝ) :
    A.chebyshevPsi x = ∑ a ∈ A.elemFinset x, A.vonMangoldt a :=
  rfl

/-- Chebyshev's `ϑ_G(x) = ∑_{p ∈ A.primes, |p| ≤ x} log |p|` function on `G`. -/
noncomputable def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ p ∈ A.primeFinset x, Real.log (A.norm p)

/-- Unfolding definition of `chebyshevTheta`. -/
theorem chebyshevTheta_def (x : ℝ) :
    A.chebyshevTheta x = ∑ p ∈ A.primeFinset x, Real.log (A.norm p) :=
  rfl

/-- Nonnegativity of `ψ_G(x)`. -/
theorem chebyshevPsi_nonneg (x : ℝ) : 0 ≤ A.chebyshevPsi x :=
  Finset.sum_nonneg fun a _ ↦ A.vonMangoldt_nonneg a

/-- Nonnegativity of `ϑ_G(x)`. -/
theorem chebyshevTheta_nonneg (x : ℝ) : 0 ≤ A.chebyshevTheta x :=
  Finset.sum_nonneg fun _ hp ↦
    Real.log_nonneg (A.one_lt_norm_prime (A.mem_primeFinset.mp hp).1).le

/-- Monotonicity of `ψ_G(x)`. -/
theorem chebyshevPsi_mono {x y : ℝ} (hxy : x ≤ y) : A.chebyshevPsi x ≤ A.chebyshevPsi y :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ ha ↦ A.mem_elemFinset.mpr ((A.mem_elemFinset.mp ha).trans hxy))
    (fun _ _ _ ↦ A.vonMangoldt_nonneg _)

/-- Every prime weight `log |p|` agrees with `Λ_G(p)`, so `ϑ_G(x) ≤ ψ_G(x)`. -/
theorem chebyshevTheta_le_chebyshevPsi (x : ℝ) : A.chebyshevTheta x ≤ A.chebyshevPsi x := by
  classical
  have hsub : A.primeFinset x ⊆ A.elemFinset x := fun _ hp ↦
    A.mem_elemFinset.mpr (A.mem_primeFinset.mp hp).2
  calc A.chebyshevTheta x
      = ∑ p ∈ A.primeFinset x, A.vonMangoldt p := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have h1 := A.vonMangoldt_prime_pow (A.mem_primeFinset.mp hp).1 le_rfl
        simpa using h1.symm
    _ ≤ A.chebyshevPsi x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ A.vonMangoldt_nonneg _

/-- **Chebyshev's identity**: for every `x : ℝ`,
`∑_{|g| ≤ x} log |g| = ∑_{|a| ≤ x} Λ_G(a) * N_G(x / |a|)`. -/
theorem sum_log_norm_eq_sum_vonMangoldt_mul_elemCount (x : ℝ) :
    (∑ g ∈ A.elemFinset x, Real.log (A.norm g)) =
      ∑ a ∈ A.elemFinset x, A.vonMangoldt a * (A.elemCount (x / A.norm a) : ℝ) := by
  classical
  have h1 : (∑ g ∈ A.elemFinset x, Real.log (A.norm g)) =
      ∑ y ∈ (A.elemFinset x).sigma (fun g ↦ (A.elemFinset (A.norm g)).filter (· ∣ g)),
        A.vonMangoldt y.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hdvd := (A.sum_vonMangoldt_dvd_eq_log_norm g).symm
    have hcongr : (∑ d ∈ A.elemFinset (A.norm g) with d ∣ g, A.vonMangoldt d) =
        ∑ d ∈ (A.elemFinset (A.norm g)).filter (· ∣ g), A.vonMangoldt d := by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d; simp
    rwa [hcongr] at hdvd
  have h2 : (∑ a ∈ A.elemFinset x, A.vonMangoldt a * (A.elemCount (x / A.norm a) : ℝ)) =
      ∑ z ∈ (A.elemFinset x).sigma (fun a ↦ A.elemFinset (x / A.norm a)),
        A.vonMangoldt z.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [elemCount_def, Finset.sum_const (A.vonMangoldt a), nsmul_eq_mul, mul_comm]
  rw [h1, h2]
  refine Finset.sum_bij
    (fun y (hy : y ∈ (A.elemFinset x).sigma fun g ↦ (A.elemFinset (A.norm g)).filter (· ∣ g)) ↦
      (⟨y.2, Classical.choose (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2⟩ :
        (_ : G) × G))
    ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨g, a⟩ hy
    rw [Finset.mem_sigma, mem_elemFinset, Finset.mem_filter, mem_elemFinset] at hy
    dsimp only at hy
    set c := Classical.choose hy.2.2
    have hgc : g = a * c := Classical.choose_spec hy.2.2
    have ha_pos : 0 < A.norm a := A.norm_pos a
    have hmul : A.norm a * A.norm c = A.norm g := by rw [hgc, A.norm_mul]
    rw [Finset.mem_sigma, mem_elemFinset, mem_elemFinset, le_div_iff₀ ha_pos, mul_comm]
    refine ⟨?_, hmul.symm ▸ hy.1⟩
    calc A.norm a ≤ A.norm a * A.norm c := le_mul_of_one_le_right ha_pos.le (A.one_le_norm c)
      _ = A.norm g := hmul
      _ ≤ x := hy.1
  · rintro ⟨g₁, a₁⟩ hy₁ ⟨g₂, a₂⟩ hy₂ heq
    rw [Finset.mem_sigma, Finset.mem_filter] at hy₁ hy₂
    dsimp only at hy₁ hy₂ heq
    have ha : a₁ = a₂ := congrArg Sigma.fst heq
    have hc : Classical.choose hy₁.2.2 = Classical.choose hy₂.2.2 := by
      simpa [ha] using congrArg Sigma.snd heq
    have hg : g₁ = g₂ := by
      rw [Classical.choose_spec hy₁.2.2, Classical.choose_spec hy₂.2.2]
      exact congrArg₂ (· * ·) ha hc
    exact Sigma.ext hg (heq_of_eq ha)
  · rintro ⟨a, c⟩ hz
    rw [Finset.mem_sigma, mem_elemFinset, mem_elemFinset] at hz
    have ha_pos : 0 < A.norm a := A.norm_pos a
    have hnorm_ac : A.norm (a * c) ≤ x := by
      rw [A.norm_mul, mul_comm, ← le_div_iff₀ ha_pos]
      exact hz.2
    have ha_mem : a ∈ (A.elemFinset (A.norm (a * c))).filter (· ∣ a * c) := by
      rw [Finset.mem_filter, mem_elemFinset, A.norm_mul]
      exact ⟨le_mul_of_one_le_right ha_pos.le (A.one_le_norm c), dvd_mul_right a c⟩
    refine ⟨⟨a * c, a⟩, Finset.mem_sigma.mpr ⟨A.mem_elemFinset.mpr hnorm_ac, ha_mem⟩, ?_⟩
    have hc_eq : Classical.choose (Finset.mem_filter.mp ha_mem).2 = c :=
      A.mul_left_cancel (Classical.choose_spec (Finset.mem_filter.mp ha_mem).2).symm
    simp [hc_eq]

private lemma prime_pow_mem_prime_and_Icc {q₀ x p : ℝ} (hq₀1 : 1 < q₀) (hx : 2 ≤ x)
    (hp1 : 1 < p) (hq₀p : q₀ ≤ p) {k : ℕ} (hk2 : 2 ≤ k) (hpk : p ^ k ≤ x) :
    p ≤ Real.sqrt x ∧ k ≤ ⌊Real.log x / Real.log q₀⌋₊ := by
  have hx0 : 0 < x := by linarith
  have hlogq : 0 < Real.log q₀ := Real.log_pos hq₀1
  have hsq_le : p ^ 2 ≤ x :=
    (pow_le_pow_right₀ hp1.le hk2).trans hpk
  have hp_sqrt : p ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by linarith) hx0.le, sq]
    simpa [sq] using hsq_le
  have hqk_le : q₀ ^ k ≤ x :=
    (pow_le_pow_left₀ (by linarith) hq₀p k).trans hpk
  have hkK : k ≤ ⌊Real.log x / Real.log q₀⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlogq]
    have hlog_le : Real.log (q₀ ^ k) ≤ Real.log x :=
      Real.log_le_log (pow_pos (by linarith) k) hqk_le
    rwa [Real.log_pow] at hlog_le
  exact ⟨hp_sqrt, hkK⟩

private lemma sum_image_le_sum {α β : Type*} [DecidableEq β] (dom : Finset α) (f : α → β)
    (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) :
    ∑ b ∈ dom.image f, w b ≤ ∑ a ∈ dom, w (f a) := by
  classical
  by_cases hne : dom.Nonempty
  · obtain ⟨a₀, _⟩ := hne
    let g : β → α := fun b ↦
      if hb : b ∈ dom.image f then Classical.choose (Finset.mem_image.mp hb) else a₀
    have hg_mem : ∀ b ∈ dom.image f, g b ∈ dom ∧ f (g b) = b := fun b hb ↦ by
      simp only [g, hb, ↓reduceDIte]
      exact Classical.choose_spec (Finset.mem_image.mp hb)
    have hg_inj : ∀ b₁ ∈ dom.image f, ∀ b₂ ∈ dom.image f, g b₁ = g b₂ → b₁ = b₂ :=
      fun b₁ hb₁ b₂ hb₂ heq ↦ by
        rw [← (hg_mem b₁ hb₁).2, ← (hg_mem b₂ hb₂).2, heq]
    calc ∑ b ∈ dom.image f, w b
        = ∑ b ∈ dom.image f, w (f (g b)) :=
          Finset.sum_congr rfl fun b hb ↦ by rw [(hg_mem b hb).2]
      _ = ∑ a ∈ (dom.image f).image g, w (f a) :=
          (Finset.sum_image (f := fun a ↦ w (f a)) (g := g) hg_inj).symm
      _ ≤ ∑ a ∈ dom, w (f a) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun a ha ↦ by
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
              exact (hg_mem b hb).1)
            (fun _ _ _ ↦ hw _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Bound on `ψ_G(x) - ϑ_G(x)` whenever `1 < q₀ ≤ |p|` for all `p ∈ A.primes` and `2 ≤ x`:
each prime power `p ^ k` (`k ≥ 2`) with `|p|^k ≤ x` satisfies `|p| ≤ √x` and
`k ≤ log x / log q₀`. -/
theorem chebyshevPsi_sub_chebyshevTheta_le {q₀ : ℝ} (hq₀1 : 1 < q₀)
    (hq₀ : ∀ p ∈ A.primes, q₀ ≤ A.norm p) {x : ℝ} (hx : 2 ≤ x) :
    A.chebyshevPsi x - A.chebyshevTheta x ≤
      (Real.log x / Real.log q₀) * Real.log x * (A.primeCount (Real.sqrt x) : ℝ) := by
  classical
  have hx0 : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogq : 0 < Real.log q₀ := Real.log_pos hq₀1
  have hsub : A.primeFinset x ⊆ A.elemFinset x := fun _ hp ↦
    A.mem_elemFinset.mpr (A.mem_primeFinset.mp hp).2
  have htheta_eq : A.chebyshevTheta x = ∑ p ∈ A.primeFinset x, A.vonMangoldt p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h1 := A.vonMangoldt_prime_pow (A.mem_primeFinset.mp hp).1 le_rfl
    simpa using h1.symm
  rw [chebyshevPsi_def, htheta_eq, ← Finset.sum_sdiff hsub]
  simp only [add_sub_cancel_right]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊Real.log x / Real.log q₀⌋₊ := ⟨_, rfl⟩
  let S2 := A.elemFinset x \ A.primeFinset x
  let dom := (A.primeFinset (Real.sqrt x)) ×ˢ Finset.Icc 2 K
  let f : G × ℕ → G := fun pk ↦ pk.1 ^ pk.2
  have hsub2 : S2.filter (fun a ↦ A.vonMangoldt a ≠ 0) ⊆ dom.image f := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_sdiff, mem_elemFinset, mem_primeFinset] at ha
    obtain ⟨⟨hax, hnotp⟩, hne0⟩ := ha
    have hex : ∃ p ∈ A.primes, ∃ k : ℕ, 1 ≤ k ∧ p ^ k = a := by
      by_contra hnot
      exact hne0 (A.vonMangoldt_eq_zero_of_not_prime_pow hnot)
    obtain ⟨p, hp, k, hk1, hpk_eq⟩ := hex
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_eq : k = 1 := by omega
      have ha_eq : a = p := by rw [← hpk_eq, hk_eq, pow_one]
      subst ha_eq
      exact hnotp ⟨hp, hax⟩
    subst hpk_eq
    have hnorm_pk : (A.norm p) ^ k ≤ x := by simpa [A.norm_pow] using hax
    obtain ⟨hp_sqrt, hkK⟩ := prime_pow_mem_prime_and_Icc hq₀1 hx
      (A.one_lt_norm_prime hp) (hq₀ p hp) hk2 hnorm_pk
    rw [← hK] at hkK
    exact Finset.mem_image.mpr ⟨(p, k),
      Finset.mem_product.mpr ⟨A.mem_primeFinset.mpr ⟨hp, hp_sqrt⟩,
        Finset.mem_Icc.mpr ⟨hk2, hkK⟩⟩, rfl⟩
  have hsum_eq : ∑ a ∈ S2, A.vonMangoldt a =
      ∑ a ∈ S2.filter (fun a ↦ A.vonMangoldt a ≠ 0), A.vonMangoldt a := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha' ↦ ?_).symm
    simp only [Finset.mem_filter, not_and, not_not] at ha'
    exact ha' ‹_›
  have hsqrt_le : Real.sqrt x ≤ x :=
    Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith⟩
  have hstep1 : ∑ a ∈ S2.filter (fun a ↦ A.vonMangoldt a ≠ 0), A.vonMangoldt a ≤
      ∑ a ∈ dom.image f, A.vonMangoldt a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ A.vonMangoldt_nonneg _
  have hstep2 : ∑ a ∈ dom.image f, A.vonMangoldt a ≤ ∑ pk ∈ dom, A.vonMangoldt (f pk) :=
    sum_image_le_sum dom f A.vonMangoldt A.vonMangoldt_nonneg
  have hstep3 : ∑ pk ∈ dom, A.vonMangoldt (f pk) ≤ ∑ _pk ∈ dom, Real.log x := by
    refine Finset.sum_le_sum fun pk hpk ↦ ?_
    obtain ⟨hp, hk⟩ := Finset.mem_product.mp hpk
    obtain ⟨hpp, hpsqrt⟩ := A.mem_primeFinset.mp hp
    have hk2 : 2 ≤ pk.2 := (Finset.mem_Icc.mp hk).1
    dsimp only [f]
    rw [A.vonMangoldt_prime_pow hpp (by omega)]
    exact Real.log_le_log (A.norm_pos _) (hpsqrt.trans hsqrt_le)
  have hIcc : ((K + 1 - 2 : ℕ) : ℝ) ≤ Real.log x / Real.log q₀ := by
    have hsub_le : K + 1 - 2 ≤ K := by omega
    exact (Nat.cast_le.mpr hsub_le).trans (hK ▸ Nat.floor_le (div_nonneg hlogx hlogq.le))
  rw [hsum_eq]
  calc ∑ a ∈ S2.filter (fun a ↦ A.vonMangoldt a ≠ 0), A.vonMangoldt a
      ≤ ∑ a ∈ dom.image f, A.vonMangoldt a := hstep1
    _ ≤ ∑ pk ∈ dom, A.vonMangoldt (f pk) := hstep2
    _ ≤ ∑ _pk ∈ dom, Real.log x := hstep3
    _ = (dom.card : ℝ) * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (A.primeCount (Real.sqrt x) : ℝ) * ((K + 1 - 2 : ℕ) : ℝ) * Real.log x := by
        simp [dom, Finset.card_product, Nat.card_Icc, ← primeCount_def]
    _ ≤ (A.primeCount (Real.sqrt x) : ℝ) * (Real.log x / Real.log q₀) * Real.log x := by
        gcongr
    _ = (Real.log x / Real.log q₀) * Real.log x * (A.primeCount (Real.sqrt x) : ℝ) := by
        ring

end ArithmeticSemigroup

/-! ### Semigroup Zeta Function and Dyadic Shell Convergence -/
section ZetaConvergence
variable {G : Type*} [CommMonoid G]

/-- The zeta function $\zeta_G(s) = \sum_{g \in G} |g|^{-s}$ of an arithmetic semigroup `G` with
real-valued norm `|·|`. -/
noncomputable def semigroupZeta (A : ArithmeticSemigroup G) (s : ℂ) : ℂ :=
  ∑' g : G, (A.norm g : ℂ) ^ (-s)

/-- Unfolding definition of `semigroupZeta`. -/
theorem semigroupZeta_def (A : ArithmeticSemigroup G) (s : ℂ) :
    semigroupZeta A s = ∑' g : G, (A.norm g : ℂ) ^ (-s) :=
  rfl

/-- Every arithmetic semigroup carrier `G` is countable because `G = ⋃ n : ℕ, {g | |g| ≤ n + 1}`. -/
theorem ArithmeticSemigroup.countable_carrier (A : ArithmeticSemigroup G) : Countable G := by
  have hunion : (Set.univ : Set G) = ⋃ n : ℕ, (A.elemFinset (n + 1 : ℝ) : Set G) := by
    ext g
    simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_coe, ArithmeticSemigroup.mem_elemFinset,
      true_iff]
    obtain ⟨n, hn⟩ := exists_nat_ge (A.norm g)
    exact ⟨n, hn.trans (by linarith)⟩
  have hcount : (Set.univ : Set G).Countable := by
    rw [hunion]
    exact Set.countable_iUnion fun n ↦ (A.elemFinset (n + 1 : ℝ)).countable_toSet
  exact (Equiv.Set.univ G).countable_iff.mp (Set.countable_coe_iff.mp hcount)

private noncomputable def dyadicShellIndex (A : ArithmeticSemigroup G) (g : G) : ℕ :=
  ⌊Real.log (A.norm g) / Real.log 2⌋₊

private lemma dyadicShellIndex_bounds (A : ArithmeticSemigroup G) (g : G) :
    Real.exp ((dyadicShellIndex A g : ℝ) * Real.log 2) ≤ A.norm g ∧
      A.norm g < Real.exp (((dyadicShellIndex A g : ℝ) + 1) * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnonneg : 0 ≤ Real.log (A.norm g) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (A.one_le_norm g)) hlog2.le
  have hle : (dyadicShellIndex A g : ℝ) ≤ Real.log (A.norm g) / Real.log 2 :=
    Nat.floor_le hnonneg
  have hlt : Real.log (A.norm g) / Real.log 2 < (dyadicShellIndex A g : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [le_div_iff₀ hlog2] at hle
  rw [div_lt_iff₀ hlog2] at hlt
  refine ⟨?_, ?_⟩
  · calc Real.exp ((dyadicShellIndex A g : ℝ) * Real.log 2)
        ≤ Real.exp (Real.log (A.norm g)) := Real.exp_le_exp.mpr hle
      _ = A.norm g := Real.exp_log (A.norm_pos g)
  · calc A.norm g = Real.exp (Real.log (A.norm g)) := (Real.exp_log (A.norm_pos g)).symm
      _ < Real.exp (((dyadicShellIndex A g : ℝ) + 1) * Real.log 2) := Real.exp_lt_exp.mpr hlt

private lemma dyadicShell_tsum_le (A : ArithmeticSemigroup G)
    {C₀ δ σ : ℝ} (hδ : 0 < δ) (hδσ : δ < σ)
    (hbound : ∀ t ≥ 1, (A.elemCount t : ℝ) ≤ C₀ * t ^ δ) (n : ℕ) :
    Summable (fun x : {g : G // dyadicShellIndex A g = n} ↦ (A.norm x.val) ^ (-σ)) ∧
      ∑' x : {g : G // dyadicShellIndex A g = n}, (A.norm x.val) ^ (-σ) ≤
        C₀ * Real.exp (δ * Real.log 2) * (Real.exp ((δ - σ) * Real.log 2)) ^ n := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let shell : Finset G :=
    (A.elemFinset (Real.exp (((n : ℝ) + 1) * Real.log 2))).filter
      (fun g ↦ dyadicShellIndex A g = n)
  have hshell_mem (g : G) : g ∈ shell ↔ dyadicShellIndex A g = n := by
    simp only [shell, Finset.mem_filter, ArithmeticSemigroup.mem_elemFinset]
    refine ⟨fun h ↦ h.2, fun hkn ↦ ⟨?_, hkn⟩⟩
    have hlt := (dyadicShellIndex_bounds A g).2
    rw [hkn] at hlt
    exact hlt.le
  have hfin : Set.Finite {g : G | dyadicShellIndex A g = n} :=
    Set.Finite.subset shell.finite_toSet fun g hg ↦ (hshell_mem g).mpr hg
  let _ : Fintype {g : G // dyadicShellIndex A g = n} := hfin.fintype
  refine ⟨Summable.of_finite, ?_⟩
  rw [tsum_fintype]
  have hsub_card : Fintype.card {g : G // dyadicShellIndex A g = n} ≤
      A.elemCount (Real.exp (((n : ℝ) + 1) * Real.log 2)) := by
    rw [ArithmeticSemigroup.elemCount_def, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective
      (fun x ↦ ⟨x.val, (Finset.mem_filter.mp ((hshell_mem x.val).mpr x.property)).1⟩)
      (fun a b h ↦ Subtype.ext (Subtype.mk.inj h))
  have hge1 : 1 ≤ Real.exp (((n : ℝ) + 1) * Real.log 2) := Real.one_le_exp (by positivity)
  have hcard : (Fintype.card {g : G // dyadicShellIndex A g = n} : ℝ) ≤
      C₀ * Real.exp (δ * Real.log 2) * Real.exp (δ * Real.log 2 * n) := by
    calc (Fintype.card {g : G // dyadicShellIndex A g = n} : ℝ)
        ≤ (A.elemCount (Real.exp (((n : ℝ) + 1) * Real.log 2)) : ℝ) := by exact_mod_cast hsub_card
      _ ≤ C₀ * (Real.exp (((n : ℝ) + 1) * Real.log 2)) ^ δ := hbound _ hge1
      _ = C₀ * Real.exp (((n : ℝ) + 1) * Real.log 2 * δ) := by rw [← Real.exp_mul]
      _ = C₀ * Real.exp (δ * Real.log 2) * Real.exp (δ * Real.log 2 * n) := by
          rw [mul_assoc C₀, ← Real.exp_add]; congr 2; ring
  have hσ0 : 0 < σ := hδ.trans hδσ
  have hterm_le : ∀ x : {g : G // dyadicShellIndex A g = n},
      (A.norm x.val) ^ (-σ) ≤ Real.exp (-σ * Real.log 2 * n) := by
    intro x
    have hlow := (dyadicShellIndex_bounds A x.val).1
    rw [x.property] at hlow
    calc (A.norm x.val) ^ (-σ) ≤ (Real.exp ((n : ℝ) * Real.log 2)) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hlow (by linarith)
      _ = Real.exp (-σ * Real.log 2 * n) := by rw [← Real.exp_mul]; congr 1; ring
  calc ∑ x : {g : G // dyadicShellIndex A g = n}, (A.norm x.val) ^ (-σ)
      ≤ ∑ _x : {g : G // dyadicShellIndex A g = n}, Real.exp (-σ * Real.log 2 * n) :=
        Finset.sum_le_sum fun x _ ↦ hterm_le x
    _ = (Fintype.card {g : G // dyadicShellIndex A g = n} : ℝ) *
          Real.exp (-σ * Real.log 2 * n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (C₀ * Real.exp (δ * Real.log 2) * Real.exp (δ * Real.log 2 * n)) *
          Real.exp (-σ * Real.log 2 * n) := by gcongr
    _ = C₀ * Real.exp (δ * Real.log 2) * (Real.exp ((δ - σ) * Real.log 2)) ^ n := by
        rw [← Real.exp_natCast_mul, mul_assoc (C₀ * Real.exp (δ * Real.log 2)), ← Real.exp_add]
        congr 2; ring

private lemma summable_rpow_neg_of_elemCount_le (A : ArithmeticSemigroup G)
    {C₀ δ σ : ℝ} (hδ : 0 < δ)
    (hδσ : δ < σ) (hbound : ∀ t ≥ 1, (A.elemCount t : ℝ) ≤ C₀ * t ^ δ) :
    Summable fun g : G ↦ (A.norm g) ^ (-σ) := by
  have : Countable G := A.countable_carrier
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq0 : 0 ≤ Real.exp ((δ - σ) * Real.log 2) := (Real.exp_pos _).le
  have hq1 : Real.exp ((δ - σ) * Real.log 2) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hlog2)
  have hgeom : Summable fun n : ℕ ↦
      C₀ * Real.exp (δ * Real.log 2) * (Real.exp ((δ - σ) * Real.log 2)) ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hfiber : ∀ n : ℕ,
      Summable (fun x : {g : G // dyadicShellIndex A g = n} ↦ (A.norm x.val) ^ (-σ)) ∧
        ∑' x : {g : G // dyadicShellIndex A g = n}, (A.norm x.val) ^ (-σ) ≤
          C₀ * Real.exp (δ * Real.log 2) * (Real.exp ((δ - σ) * Real.log 2)) ^ n :=
    dyadicShell_tsum_le A hδ hδσ hbound
  have hsum_shells : Summable fun n : ℕ ↦
      ∑' x : {g : G // dyadicShellIndex A g = n}, (A.norm x.val) ^ (-σ) :=
    hgeom.of_nonneg_of_le
      (fun n ↦ tsum_nonneg fun x ↦ Real.rpow_nonneg (A.norm_pos x.val).le _)
      (fun n ↦ (hfiber n).2)
  exact (summable_partition
    (s := fun n : ℕ ↦ {g : G | dyadicShellIndex A g = n})
    (fun g ↦ Real.rpow_nonneg (A.norm_pos g).le _)
    (fun g ↦ ⟨dyadicShellIndex A g, rfl, fun _ h ↦ h.symm⟩)).mpr
    ⟨fun n ↦ (hfiber n).1, hsum_shells⟩

/-- Under Axiom A with exponent `δ`, `∑' g : G, (A.norm g : ℂ) ^ (-s)` converges absolutely on
`Re s > δ`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.summable_norm_cpow_neg
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ}
    (h : A.SatisfiesAxiomA A₀ δ η) {s : ℂ} (hs : δ < s.re) :
    Summable fun g : G ↦ (A.norm g : ℂ) ^ (-s) := by
  obtain ⟨C₀, _, hbound⟩ := ArithmeticSemigroup.SatisfiesAxiomA.exists_elemCount_le_mul_rpow A h
  have hδ : 0 < δ := h.2.1
  have hreal := summable_rpow_neg_of_elemCount_le A hδ hs hbound
  refine Summable.of_norm (hreal.congr fun g ↦ ?_)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (A.norm_pos g), Complex.neg_re]

/-- `0 ≤ A.vonMangoldt g ≤ Real.log (A.norm g)` for every `g : G`. -/
theorem ArithmeticSemigroup.vonMangoldt_le_log_norm (A : ArithmeticSemigroup G) (g : G) :
    A.vonMangoldt g ≤ Real.log (A.norm g) := by
  classical
  by_cases hex : ∃ p ∈ A.primes, ∃ k : ℕ, 1 ≤ k ∧ p ^ k = g
  · obtain ⟨p, hp, k, hk, rfl⟩ := hex
    rw [A.vonMangoldt_prime_pow hp hk, A.norm_pow, Real.log_pow]
    have hlogp : 0 ≤ Real.log (A.norm p) := Real.log_nonneg (A.one_lt_norm_prime hp).le
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  · rw [A.vonMangoldt_eq_zero_of_not_prime_pow hex]
    exact Real.log_nonneg (A.one_le_norm g)

/-- Under Axiom A with exponent `δ`, `∑' g : G, (A.vonMangoldt g : ℂ) * (A.norm g : ℂ) ^ (-s)`
converges absolutely on `Re s > δ`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.summable_vonMangoldt_mul_norm_cpow_neg
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ}
    (h : A.SatisfiesAxiomA A₀ δ η) {s : ℂ} (hs : δ < s.re) :
    Summable fun g : G ↦ (A.vonMangoldt g : ℂ) * (A.norm g : ℂ) ^ (-s) := by
  have hδ : 0 < δ := h.2.1
  set ε : ℝ := (s.re - δ) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hδ' : δ < s.re - ε := by dsimp [ε]; linarith
  have hsum := h.summable_norm_cpow_neg (s := ((s.re - ε : ℝ) : ℂ)) (by simpa using hδ')
  have hsum_real : Summable fun g : G ↦ (A.norm g) ^ (-(s.re - ε)) := by
    refine hsum.norm.congr fun g ↦ ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (A.norm_pos g), Complex.neg_re, Complex.ofReal_re]
  refine Summable.of_norm ((hsum_real.mul_left (1 / ε)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun g ↦ ?_)
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (A.vonMangoldt_nonneg g),
    Complex.norm_cpow_eq_rpow_re_of_pos (A.norm_pos g), Complex.neg_re]
  have hlog_le : Real.log (A.norm g) ≤ (1 / ε) * (A.norm g) ^ ε := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (A.norm_pos g) ε)
    rw [Real.log_rpow (A.norm_pos g)] at h1
    have h2 : ε * Real.log (A.norm g) ≤ (A.norm g) ^ ε := by linarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hε, mul_comm]
    exact h2
  calc A.vonMangoldt g * (A.norm g) ^ (-s.re)
      ≤ ((1 / ε) * (A.norm g) ^ ε) * (A.norm g) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right ((A.vonMangoldt_le_log_norm g).trans hlog_le)
          (Real.rpow_nonneg (A.norm_pos g).le _)
    _ = (1 / ε) * (A.norm g) ^ (-(s.re - ε)) := by
        rw [mul_assoc, ← Real.rpow_add (A.norm_pos g)]
        congr 2; ring

end ZetaConvergence

/-! ### Laplace-Transform Representations of `ζ_G(s)` and `-ζ_G'(s) / ζ_G(s)` -/
section LaplaceRepresentations
variable {G : Type*} [CommMonoid G]

private lemma complex_exp_neg_mul_log_norm (A : ArithmeticSemigroup G) {s : ℂ} (g : G) :
    Complex.exp (-s * (Real.log (A.norm g) : ℂ)) = (A.norm g : ℂ) ^ (-s) := by
  have hpos := A.norm_pos g
  have hne : (A.norm g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hpos.le, mul_comm (-s)]

private lemma Ioi_inter_Ici_ae_eq_Ioi {a : ℝ} (ha : 0 ≤ a) :
    (Ioi (0 : ℝ) ∩ Ici a : Set ℝ) =ᵐ[volume] Ioi a := by
  by_cases h0 : a = 0
  · subst h0
    have hinter : Ioi (0 : ℝ) ∩ Ici (0 : ℝ) = Ioi (0 : ℝ) := by
      ext u
      simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.le⟩⟩
    rw [hinter]
  · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    have hinter : Ioi (0 : ℝ) ∩ Ici a = Ici a := by
      ext u
      simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hpos.trans_le h, h⟩⟩
    rw [hinter]
    exact Ioi_ae_eq_Ici.symm

private lemma integral_Ioi_indicator_Ici_exp_neg_mul (A : ArithmeticSemigroup G)
    {s : ℂ} (hs : 0 < s.re) (g : G) : ∫ u : ℝ in Ioi (0 : ℝ),
      (Ici (Real.log (A.norm g))).indicator (fun t ↦ Complex.exp (-s * (t : ℂ))) u =
        (A.norm g : ℂ) ^ (-s) / s := by
  have hs_neg : (-s).re < 0 := by simpa using hs
  have hlog0 : 0 ≤ Real.log (A.norm g) := Real.log_nonneg (A.one_le_norm g)
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ici,
    MeasureTheory.setIntegral_congr_set (Ioi_inter_Ici_ae_eq_Ioi hlog0),
    integral_exp_mul_complex_Ioi hs_neg, complex_exp_neg_mul_log_norm, neg_div, div_neg, neg_neg]

private lemma integrableOn_indicator_Ici_exp_neg_mul (A : ArithmeticSemigroup G)
    {s : ℂ} (hs : 0 < s.re) (g : G) : IntegrableOn
      ((Ici (Real.log (A.norm g))).indicator (fun t ↦ Complex.exp (-s * (t : ℂ))))
      (Ioi (0 : ℝ)) :=
  (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0).indicator measurableSet_Ici

private lemma lintegral_nnnorm_indicator_Ici_exp_neg_mul (A : ArithmeticSemigroup G)
    {s : ℂ} (hs : 0 < s.re) (g : G) : ∫⁻ u : ℝ in Ioi (0 : ℝ),
      (‖(Ici (Real.log (A.norm g))).indicator (fun t ↦ Complex.exp (-s * (t : ℂ))) u‖₊ : ℝ≥0∞) ≤
        ENNReal.ofReal ((A.norm g) ^ (-s.re) / s.re) := by
  have hlog0 : 0 ≤ Real.log (A.norm g) := Real.log_nonneg (A.one_le_norm g)
  have hnn : ∀ u : ℝ, (‖(Ici (Real.log (A.norm g))).indicator
        (fun t ↦ Complex.exp (-s * (t : ℂ))) u‖₊ : ℝ≥0∞) = ENNReal.ofReal
          ((Ici (Real.log (A.norm g))).indicator (fun t ↦ Real.exp (-s.re * t)) u) := by
    intro u
    by_cases hu : u ∈ Ici (Real.log (A.norm g))
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu,
        ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
      congr 1; ext
      simp [Complex.norm_exp, Complex.mul_re, Complex.neg_re]
    · simp [Set.indicator_of_notMem hu]
  simp_rw [hnn]
  have hint_real : IntegrableOn
      ((Ici (Real.log (A.norm g))).indicator (fun t ↦ Real.exp (-s.re * t))) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -s.re) (by linarith) 0).indicator measurableSet_Ici
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_real
    (Filter.Eventually.of_forall fun u ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : (∫ u : ℝ in Ioi (0 : ℝ),
      (Ici (Real.log (A.norm g))).indicator (fun t ↦ Real.exp (-s.re * t)) u) ≤
      ∫ u : ℝ in Ioi (Real.log (A.norm g)), Real.exp (-s.re * u) := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ici,
      MeasureTheory.setIntegral_congr_set (Ioi_inter_Ici_ae_eq_Ioi hlog0)]
  refine hle.trans_eq ?_
  rw [integral_exp_mul_Ioi (a := -s.re) (by linarith), neg_div, div_neg, neg_neg,
    Real.rpow_def_of_pos (A.norm_pos g), mul_comm]

private lemma integral_Ioi_sum_elemFinset_exp_eq (A : ArithmeticSemigroup G)
    {s : ℂ} (hs : 0 < s.re) (w : G → ℝ) (hw : Summable fun g : G ↦ |w g| * (A.norm g) ^ (-s.re)) :
    (∫ u : ℝ in Ioi (0 : ℝ),
      (∑ g ∈ A.elemFinset (Real.exp u), (w g : ℂ)) * Complex.exp (-s * (u : ℂ))) =
        (∑' g : G, (w g : ℂ) * (A.norm g : ℂ) ^ (-s)) / s := by
  have : Countable G := A.countable_carrier
  let f : G → ℝ → ℂ := fun g u ↦
    (w g : ℂ) * (Ici (Real.log (A.norm g))).indicator (fun t ↦ Complex.exp (-s * (t : ℂ))) u
  have hf_int : ∀ g : G, IntegrableOn (f g) (Ioi (0 : ℝ)) := fun g ↦
    (integrableOn_indicator_Ici_exp_neg_mul A hs g).const_mul (w g : ℂ)
  have hf_sum : (∑' g : G, ∫⁻ u : ℝ in Ioi (0 : ℝ), (‖f g u‖₊ : ℝ≥0∞)) ≠ ⊤ := by
    have hle : ∀ g : G, ∫⁻ u : ℝ in Ioi (0 : ℝ), (‖f g u‖₊ : ℝ≥0∞) ≤
        ENNReal.ofReal (|w g| * ((A.norm g) ^ (-s.re) / s.re)) := by
      intro g
      have h1 : ∀ u : ℝ, (‖f g u‖₊ : ℝ≥0∞) = ENNReal.ofReal |w g| *
          (‖(Ici (Real.log (A.norm g))).indicator
            (fun t ↦ Complex.exp (-s * (t : ℂ))) u‖₊ : ℝ≥0∞) := by
        intro u
        dsimp only [f]
        rw [nnNorm_mul, ENNReal.coe_mul, ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)]
        congr 2; ext
        simp [Real.norm_eq_abs]
      simp_rw [h1]
      rw [MeasureTheory.lintegral_const_mul' (ENNReal.ofReal |w g|) _ ENNReal.ofReal_ne_top]
      exact (mul_le_mul_of_nonneg_left (lintegral_nnnorm_indicator_Ici_exp_neg_mul A hs g)
        zero_le).trans_eq (ENNReal.ofReal_mul (abs_nonneg _)).symm
    have hsum_real : Summable fun g : G ↦ |w g| * ((A.norm g) ^ (-s.re) / s.re) := by
      simpa only [mul_div_assoc] using hw.div_const s.re
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun g ↦ mul_nonneg (abs_nonneg _) (div_nonneg (Real.rpow_nonneg (A.norm_pos g).le _) hs.le))
      hsum_real]
    exact ENNReal.ofReal_ne_top
  have htsum_int := MeasureTheory.integral_tsum (fun g ↦ (hf_int g).1) hf_sum
  have hpoint : EqOn (fun u : ℝ ↦ ∑' g : G, f g u)
      (fun u : ℝ ↦ (∑ g ∈ A.elemFinset (Real.exp u), (w g : ℂ)) * Complex.exp (-s * (u : ℂ)))
      (Ioi (0 : ℝ)) := by
    intro u _
    have hsupp : ∀ g : G, g ∉ A.elemFinset (Real.exp u) → f g u = 0 := by
      intro g hg
      rw [ArithmeticSemigroup.mem_elemFinset, ← Real.log_le_iff_le_exp (A.norm_pos g)] at hg
      simp [f, Set.indicator, Set.mem_Ici, hg]
    change (∑' g : G, f g u) = _
    rw [tsum_eq_sum hsupp]
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [ArithmeticSemigroup.mem_elemFinset, ← Real.log_le_iff_le_exp (A.norm_pos g)] at hg
    simp [f, Set.indicator, Set.mem_Ici, hg]
  rw [← setIntegral_congr_fun measurableSet_Ioi hpoint, htsum_int]
  have hterm_int : ∀ g : G, (∫ u : ℝ in Ioi (0 : ℝ), f g u) =
      ((w g : ℂ) * (A.norm g : ℂ) ^ (-s)) / s := by
    intro g
    dsimp only [f]
    rw [MeasureTheory.integral_const_mul, integral_Ioi_indicator_Ici_exp_neg_mul A hs g,
      mul_div_assoc]
  simp_rw [hterm_int]
  rw [tsum_div_const]

/-- Under Axiom A with exponent `δ`, for `Re s > δ`,
`ζ_G(s) = s * ∫ u in Ioi 0, (N_G(e^u) : ℂ) * exp(-s * u)`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.semigroupZeta_eq_mul_integral
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ}
    (h : A.SatisfiesAxiomA A₀ δ η) {s : ℂ} (hs : δ < s.re) : semigroupZeta A s =
      s * ∫ u : ℝ in Ioi (0 : ℝ), (A.elemCount (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) := by
  have hδ : 0 < δ := h.2.1
  have hs0 : s ≠ 0 := by intro h0; simp [h0] at hs; linarith
  have hsum := h.summable_norm_cpow_neg hs
  have hsum_real : Summable fun g : G ↦ |(1 : ℝ)| * (A.norm g) ^ (-s.re) := by
    refine hsum.norm.congr fun g ↦ ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (A.norm_pos g), Complex.neg_re, abs_one, one_mul]
  have hint := integral_Ioi_sum_elemFinset_exp_eq A (hδ.trans hs) (fun _ ↦ (1 : ℝ)) hsum_real
  have hcast : ∀ u : ℝ, (∑ _g ∈ A.elemFinset (Real.exp u), ((1 : ℝ) : ℂ)) =
      (A.elemCount (Real.exp u) : ℂ) := by
    intro u
    simp [ArithmeticSemigroup.elemCount_def]
  simp_rw [hcast, Complex.ofReal_one, one_mul] at hint
  rw [hint, semigroupZeta_def, mul_div_cancel₀ _ hs0]

/-- Under Axiom A with exponent `δ`, for `Re s > δ`,
`∫ u in Ioi 0, (ψ_G(e^u) : ℂ) * exp(-s * u) = (∑' g : G, Λ_G(g) * |g|^{-s}) / s`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.integral_chebyshevPsi_exp_eq
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ}
    (h : A.SatisfiesAxiomA A₀ δ η) {s : ℂ} (hs : δ < s.re) : (∫ u : ℝ in Ioi (0 : ℝ),
      (A.chebyshevPsi (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))) =
        (∑' g : G, (A.vonMangoldt g : ℂ) * (A.norm g : ℂ) ^ (-s)) / s := by
  have hδ : 0 < δ := h.2.1
  have hsum := h.summable_vonMangoldt_mul_norm_cpow_neg hs
  have hsum_real : Summable fun g : G ↦ |A.vonMangoldt g| * (A.norm g) ^ (-s.re) := by
    refine hsum.norm.congr fun g ↦ ?_
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (A.vonMangoldt_nonneg g),
      abs_of_nonneg (A.vonMangoldt_nonneg g),
      Complex.norm_cpow_eq_rpow_re_of_pos (A.norm_pos g), Complex.neg_re]
  have hint := integral_Ioi_sum_elemFinset_exp_eq A (hδ.trans hs) A.vonMangoldt hsum_real
  have hcast : ∀ u : ℝ, (∑ g ∈ A.elemFinset (Real.exp u), (A.vonMangoldt g : ℂ)) =
      (A.chebyshevPsi (Real.exp u) : ℂ) := by
    intro u
    rw [ArithmeticSemigroup.chebyshevPsi_def, Complex.ofReal_sum]
  simpa only [hcast] using hint

end LaplaceRepresentations

/-! ### Meromorphic Continuation, Euler Product, and `3-4-1` Nonvanishing -/
section ContinuationAndThreeFourOne
variable {G : Type*} [CommMonoid G]

private lemma integrableOn_mul_exp_neg_Ioi {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-α * u)) (Ioi (0 : ℝ)) := by
  have hmaj : IntegrableOn (fun u : ℝ ↦ (2 / α) * Real.exp (-(α / 2) * u)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -(α / 2)) (by linarith) 0).const_mul (2 / α)
  refine hmaj.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg (mul_nonneg hu.le (Real.exp_pos _).le)]
  have hexp_ge : (α / 2) * u ≤ Real.exp ((α / 2) * u) := by
    linarith [Real.add_one_le_exp ((α / 2) * u)]
  have hu_le : u ≤ (2 / α) * Real.exp ((α / 2) * u) := by
    calc u = (2 / α) * ((α / 2) * u) := by field_simp [hα.ne']
      _ ≤ (2 / α) * Real.exp ((α / 2) * u) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  calc u * Real.exp (-α * u) ≤ ((2 / α) * Real.exp ((α / 2) * u)) * Real.exp (-α * u) :=
        mul_le_mul_of_nonneg_right hu_le (Real.exp_pos _).le
    _ = (2 / α) * Real.exp (-(α / 2) * u) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring

/-- **Meromorphic continuation across `Re s = δ`**: under Axiom A, `ζ_G(s) - A₀ * δ / (s - δ)`
extends holomorphically to the open half-plane `Re s > η`. -/
theorem ArithmeticSemigroup.SatisfiesAxiomA.exists_differentiableOn_semigroupZeta_sub
    {A : ArithmeticSemigroup G} {A₀ δ η : ℝ} (h : A.SatisfiesAxiomA A₀ δ η) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | η < s.re} ∧ ∀ s : ℂ, δ < s.re →
        H s = semigroupZeta A s - ((A₀ * δ : ℝ) : ℂ) / (s - (δ : ℂ)) := by
  have ⟨hA₀, hδ, hη0, hηδ, _⟩ := h
  obtain ⟨C, hC0, hC⟩ := ArithmeticSemigroup.SatisfiesAxiomA.exists_abs_elemCount_sub_le A h
  let R : ℝ → ℝ := fun u ↦ (A.elemCount (Real.exp u) : ℝ) - A₀ * Real.exp (δ * u)
  have hR_bound : ∀ u ≥ (0 : ℝ), |R u| ≤ C * Real.exp (η * u) := by
    intro u hu
    have hexp1 : 1 ≤ Real.exp u := Real.one_le_exp hu
    have h1 := hC (Real.exp u) hexp1
    rw [← Real.exp_mul, mul_comm u δ] at h1
    simpa only [R, ← Real.exp_mul, mul_comm u η] using h1
  let I : ℂ → ℂ := fun s ↦ ∫ u : ℝ in Ioi (0 : ℝ), (R u : ℂ) * Complex.exp (-s * (u : ℂ))
  have hmeas_elem : Measurable (fun u : ℝ ↦ (A.elemCount (Real.exp u) : ℝ)) :=
    Monotone.measurable fun u₁ u₂ hu ↦ Nat.cast_le.mpr (A.elemCount_mono (Real.exp_le_exp.mpr hu))
  have hmeas_R : Measurable R := hmeas_elem.sub (by fun_prop)
  have hI_diff : DifferentiableOn ℂ I {s : ℂ | η < s.re} := by
    intro s₀ hs₀
    have hs₀_re : η < s₀.re := hs₀
    set r : ℝ := (s₀.re - η) / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hball : Metric.ball s₀ r ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hr
    have hhas : HasDerivAt I
        (∫ u : ℝ in Ioi (0 : ℝ), -(u : ℂ) * ((R u : ℂ) * Complex.exp (-s₀ * (u : ℂ)))) s₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
        (F := fun s u ↦ (R u : ℂ) * Complex.exp (-s * (u : ℂ)))
        (F' := fun s u ↦ -(u : ℂ) * ((R u : ℂ) * Complex.exp (-s * (u : ℂ))))
        (bound := fun u ↦ C * (u * Real.exp (-r * u))) hball ?_ ?_ ?_ ?_ ?_ ?_).2
      · filter_upwards [hball] with s _
        exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          hmeas_R.aestronglyMeasurable).mul (by fun_prop)).restrict
      · refine ((integrableOn_exp_mul_Ioi (a := -r) (by linarith) 0).const_mul C).mono'
          (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        have habsR := hR_bound u hu.le
        have hexp_le : Real.exp (-(s₀.re - η) * u) ≤ Real.exp (-r * u) :=
          Real.exp_le_exp.mpr (by dsimp [r]; nlinarith)
        calc |R u| * Real.exp (-s₀.re * u) ≤ (C * Real.exp (η * u)) * Real.exp (-s₀.re * u) :=
              mul_le_mul_of_nonneg_right habsR (Real.exp_pos _).le
          _ = C * Real.exp (-(s₀.re - η) * u) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ C * Real.exp (-r * u) := mul_le_mul_of_nonneg_left hexp_le hC0
      · exact ((by fun_prop : Measurable fun u : ℝ ↦ -(u : ℂ)).aestronglyMeasurable.mul
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable
            hmeas_R.aestronglyMeasurable).mul (by fun_prop))).restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) s hs_ball
        have hdist : |s.re - s₀.re| < r := by
          have h1 : |(s - s₀).re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
          rw [Complex.sub_re] at h1
          rw [Metric.mem_ball, dist_eq_norm] at hs_ball
          exact h1.trans_lt hs_ball
        have hs_re : η + r < s.re := by
          have := (abs_lt.mp hdist).1
          dsimp [r] at this ⊢; linarith
        rw [Complex.norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu.le,
          Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        have habsR := hR_bound u hu.le
        have hexp_le : Real.exp (-(s.re - η) * u) ≤ Real.exp (-r * u) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc u * (|R u| * Real.exp (-s.re * u))
            ≤ u * ((C * Real.exp (η * u)) * Real.exp (-s.re * u)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right habsR (Real.exp_pos _).le) hu.le
          _ = C * (u * Real.exp (-(s.re - η) * u)) := by
              rw [mul_assoc C, ← Real.exp_add]; ring_nf
          _ ≤ C * (u * Real.exp (-r * u)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hu.le) hC0
      · exact (integrableOn_mul_exp_neg_Ioi hr).const_mul C
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ s _
        have h1 : HasDerivAt (fun s' : ℂ ↦ -s' * (u : ℂ)) (-(u : ℂ)) s := by
          simpa using (hasDerivAt_id s).neg.mul_const (u : ℂ)
        have h2 := (Complex.hasDerivAt_exp (-s * (u : ℂ))).comp s h1
        have h3 := h2.const_mul (R u : ℂ)
        refine h3.congr_deriv ?_
        ring
    exact hhas.differentiableAt.differentiableWithinAt
  refine ⟨fun s ↦ s * I s + (A₀ : ℂ),
    (differentiableOn_id.mul hI_diff).add (differentiableOn_const _), fun s hs ↦ ?_⟩
  have hsd_ne : s - (δ : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hint_R :
      IntegrableOn (fun u : ℝ ↦ (R u : ℂ) * Complex.exp (-s * (u : ℂ))) (Ioi (0 : ℝ)) := by
    refine ((integrableOn_exp_mul_Ioi (a := -(s.re - η)) (by linarith) 0).const_mul C).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    calc |R u| * Real.exp (-s.re * u) ≤ (C * Real.exp (η * u)) * Real.exp (-s.re * u) :=
          mul_le_mul_of_nonneg_right (hR_bound u hu.le) (Real.exp_pos _).le
      _ = C * Real.exp (-(s.re - η) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint_exp : IntegrableOn
      (fun u : ℝ ↦ (A₀ : ℂ) * Complex.exp (-(s - (δ : ℂ)) * (u : ℂ))) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_complex_Ioi (a := -(s - (δ : ℂ))) (by simp; linarith) 0).const_mul _
  have hdecomp : (∫ u : ℝ in Ioi (0 : ℝ),
      (A.elemCount (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))) =
      I s + (A₀ : ℂ) / (s - (δ : ℂ)) := by
    have hfun : ∀ u : ℝ, (A.elemCount (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) =
        (R u : ℂ) * Complex.exp (-s * (u : ℂ)) +
          (A₀ : ℂ) * Complex.exp (-(s - (δ : ℂ)) * (u : ℂ)) := by
      intro u
      dsimp only [R]
      have hexp_eq : ((δ * u : ℝ) : ℂ) + -s * (u : ℂ) = -(s - (δ : ℂ)) * (u : ℂ) := by
        push_cast; ring
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_natCast,
        sub_mul, mul_assoc (A₀ : ℂ), ← Complex.exp_add, hexp_eq, sub_add_cancel]
    simp_rw [hfun]
    rw [integral_add hint_R hint_exp, MeasureTheory.integral_const_mul,
      integral_exp_mul_complex_Ioi (a := -(s - (δ : ℂ))) (by simp; linarith),
      neg_div, div_neg, neg_neg]
    simp [I, div_eq_mul_inv]
  rw [h.semigroupZeta_eq_mul_integral hs, hdecomp, mul_add]
  have halg : s * ((A₀ : ℂ) / (s - (δ : ℂ))) = (A₀ : ℂ) + ((A₀ * δ : ℝ) : ℂ) / (s - (δ : ℂ)) := by
    push_cast
    field_simp [hsd_ne]
    ring
  rw [halg]
  ring

end ContinuationAndThreeFourOne

end NumberTheory
