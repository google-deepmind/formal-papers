module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.PrimeExpSum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Analytic.VaughanIdentity
import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import PaperLib.NumberTheory.Sieve.BombieriVinogradov
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Circle-Method Arcs, Orthogonality, Parseval, Minor-Arc, and Major-Arc Bounds

This module develops the core analytic circle-method machinery for ternary Goldbach representations
on the unit interval, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `megatheorem` declarations and zero `sorry`:

- **Weighted ternary count and geometric exponential sum** (`namespace Goldbach`):
  - `Goldbach.weightedTernaryCount`, `Goldbach.weightedTernaryCount_def`: the von Mangoldt
    weighted ternary representation count
    $\sum_{n_1 + n_2 + n_3 = N} \Lambda(n_1)\Lambda(n_2)\Lambda(n_3)$.
  - `Goldbach.geomExpSum`, `Goldbach.geomExpSum_def`, `Goldbach.continuous_geomExpSum`,
    `Goldbach.geomExpSum_periodic`, `Goldbach.norm_geomExpSum_le`,
    `Goldbach.norm_geomExpSum_le_inv_abs`: the unweighted geometric exponential sum
    $\sum_{1 \le n \le N} e(n\beta)$ and its trivial and reciprocal bounds on $[-1/2, 1/2]$.
- **Orthogonality, circle-method identity, discrete singular integral, and Parseval**:
  - `Goldbach.integral_Ico_zero_one_stdExp_int_mul`,
    `Goldbach.integral_Ico_neg_half_half_stdExp_int_mul`: additive character orthogonality over
    $[0, 1)$ and $[-1/2, 1/2)$.
  - `Goldbach.weightedTernaryCount_eq_integral`: circle-method integral identity for
    `Goldbach.weightedTernaryCount N`.
  - `Goldbach.integral_Ico_neg_half_half_geomExpSum_cube`: exact discrete singular integral
    evaluation $\int_{-1/2}^{1/2} \bigl(\sum_{1 \le n \le N} e(n\beta)\bigr)^3 e(-N\beta)\,d\beta
    = \binom{N - 1}{2}$ for $N \ge 3$.
  - `Goldbach.integral_Ico_zero_one_norm_primeExpSum_sq_le`: Parseval $L^2$ mean-value bound
    $\int_0^1 |S(N, \alpha)|^2\,d\alpha \le N (\log N)^2$ for $N \ge 1$.
- **Minor-arc cancellation and Siegel–Walfisz major-arc approximation**:
  - `Goldbach.exists_minorArc_integral_bound`: cubic minor-arc cancellation bound
    $\bigl|\int_{\mathfrak{m}(Q, K)} S(N, \alpha)^3 e(-N\alpha)\,d\alpha\bigr| \le
    C N^2 / (\log N)^2$ for $Q = \lfloor (\log N)^{16} \rfloor$ and $K = N / (\log N)^{34}$.
  - `Goldbach.exists_primeExpSum_majorArc_approx`: Siegel–Walfisz + Abel partial summation
    major-arc approximation
    $\bigl|S(N, a/q + \beta) - \frac{\mu(q)}{\varphi(q)} \sum_{1 \le n \le N} e(n\beta)\bigr| \le
    C N (1 + N |\beta|) / (\log N)^B$ for $1 \le q \le (\log N)^A$ and $\gcd(a, q) = 1$.

## References

* John M. Campbell, *On a problem on partitions into distinct primes*, arXiv:2610.19534 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Goldbach

/-! ### 1. Weighted Ternary Count and Geometric Exponential Sum -/

/-- The von Mangoldt weighted ternary representation count
$\sum_{n_1 + n_2 + n_3 = N} \Lambda(n_1)\Lambda(n_2)\Lambda(n_3)$ over
$1 \le n_1, n_2, n_3 \le N$. -/
noncomputable def weightedTernaryCount (N : ℕ) : ℝ :=
  ∑ t ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun t ↦ t.1 + t.2.1 + t.2.2 = N),
    ArithmeticFunction.vonMangoldt t.1 *
      ArithmeticFunction.vonMangoldt t.2.1 *
      ArithmeticFunction.vonMangoldt t.2.2

/-- Definitional unfolding of `Goldbach.weightedTernaryCount`. -/
theorem weightedTernaryCount_def (N : ℕ) :
    weightedTernaryCount N =
      ∑ t ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
          (fun t ↦ t.1 + t.2.1 + t.2.2 = N),
        ArithmeticFunction.vonMangoldt t.1 *
          ArithmeticFunction.vonMangoldt t.2.1 *
          ArithmeticFunction.vonMangoldt t.2.2 := by
  rfl

/-- The unweighted geometric exponential sum $\sum_{1 \le n \le N} e(n\beta)$. -/
noncomputable def geomExpSum (N : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * β)

/-- Definitional unfolding of `Goldbach.geomExpSum`. -/
theorem geomExpSum_def (N : ℕ) (β : ℝ) :
    geomExpSum N β = ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * β) := by
  rfl

/-- Continuity of `Goldbach.geomExpSum N` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_geomExpSum (N : ℕ) : Continuous (geomExpSum N) := by
  rw [show geomExpSum N =
      fun β ↦ ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * β)
    from funext (geomExpSum_def N)]
  fun_prop

/-- Periodicity of `Goldbach.geomExpSum N` with period $1$. -/
theorem geomExpSum_periodic (N : ℕ) : Function.Periodic (geomExpSum N) 1 := by
  intro β
  simp only [geomExpSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (β + 1) = (n : ℝ) * β + (n : ℤ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- Trivial triangle-inequality bound $\bigl|\sum_{1 \le n \le N} e(n\beta)\bigr| \le N$. -/
theorem norm_geomExpSum_le (N : ℕ) (β : ℝ) : ‖geomExpSum N β‖ ≤ N := by
  rw [geomExpSum_def]
  calc ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * β)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖CircleMethod.stdExp ((n : ℝ) * β)‖ := norm_sum_le _ _
    _ = N := by simp

private lemma distInt_eq_abs_of_abs_le_half {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    Real.distInt β = |β| := by
  refine le_antisymm (by simpa using Real.distInt_le_abs_sub_int β 0) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq β
  rw [hm]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have htri : |(m : ℝ)| - |β| ≤ |β - m| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (m : ℝ) β
    linarith [abs_nonneg β]

/-- Reciprocal bound $\bigl|\sum_{1 \le n \le N} e(n\beta)\bigr| \le |\beta|^{-1}$ for
$0 < |\beta| \le 1/2$. -/
theorem norm_geomExpSum_le_inv_abs {N : ℕ} {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖geomExpSum N β‖ ≤ |β|⁻¹ := by
  rw [geomExpSum_def]
  have hsum : ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * β) =
      ∑ k ∈ Finset.Ioc (0 : ℤ) N, CircleMethod.stdExp ((k : ℝ) * β) := by
    refine Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
      omega
    · intro n₁ _ n₂ _ h
      exact Nat.cast_injective h
    · intro k hk
      simp only [Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
      exact ⟨k.toNat, by omega, by omega⟩
    · intro n _
      simp
  rw [hsum]
  have hcap := CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (by omega : (0 : ℤ) ≤ N) β
  have hdist : Real.distInt β = |β| := distInt_eq_abs_of_abs_le_half hβ
  have hpos : 0 < Real.distInt β := hdist ▸ abs_pos.mpr hβ0
  exact hcap.trans ((Real.expSumCap_le_inv_distInt hpos).trans_eq (congrArg Inv.inv hdist))

/-! ### 2. Orthogonality, Circle-Method Identity, Discrete Singular Integral, and Parseval -/

private lemma integral_Ico_add_one_stdExp_int_mul (k : ℤ) (a : ℝ) :
    ∫ α in Set.Ico a (a + 1), CircleMethod.stdExp ((k : ℝ) * α) =
      if k = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1)]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hderiv : ∀ x ∈ Set.uIcc a (a + 1),
        HasDerivAt (fun α : ℝ ↦ CircleMethod.stdExp ((k : ℝ) * α) / c)
          (CircleMethod.stdExp ((k : ℝ) * x)) x := by
      intro x _
      have h1 := CircleMethod.hasDerivAt_stdExp ((k : ℝ) * x)
      have h2 : HasDerivAt (fun α : ℝ ↦ (k : ℝ) * α) (k : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (k : ℝ)
      have h3 : HasDerivAt (fun α : ℝ ↦ CircleMethod.stdExp ((k : ℝ) * α) / c)
          (((k : ℂ) * (2 * Real.pi * Complex.I * CircleMethod.stdExp ((k : ℝ) * x))) / c) x := by
        simpa [Complex.real_smul] using (h1.scomp x h2).div_const (c : ℂ)
      convert h3 using 1
      simp only [c]
      field_simp [hc]
    have hint : IntervalIntegrable (fun α : ℝ ↦ CircleMethod.stdExp ((k : ℝ) * α))
        MeasureTheory.volume a (a + 1) :=
      (by fun_prop : Continuous fun α : ℝ ↦ CircleMethod.stdExp ((k : ℝ) * α)).intervalIntegrable
        a (a + 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : CircleMethod.stdExp ((k : ℝ) * (a + 1)) = CircleMethod.stdExp ((k : ℝ) * a) := by
      rw [show (k : ℝ) * (a + 1) = (k : ℝ) * a + (k : ℤ) by ring,
        CircleMethod.stdExp_add_intCast]
    rw [hper, sub_self]

/-- Additive-character orthogonality $\int_0^1 e(k\alpha)\,d\alpha = \mathbf{1}_{k = 0}$ for
$k \in \mathbb{Z}$. -/
theorem integral_Ico_zero_one_stdExp_int_mul (k : ℤ) :
    ∫ α in Set.Ico (0 : ℝ) 1, CircleMethod.stdExp ((k : ℝ) * α) =
      if k = 0 then 1 else 0 := by
  simpa using integral_Ico_add_one_stdExp_int_mul k 0

/-- Shifted additive-character orthogonality
$\int_{-1/2}^{1/2} e(k\beta)\,d\beta = \mathbf{1}_{k = 0}$ for $k \in \mathbb{Z}$. -/
theorem integral_Ico_neg_half_half_stdExp_int_mul (k : ℤ) :
    ∫ β in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), CircleMethod.stdExp ((k : ℝ) * β) =
      if k = 0 then 1 else 0 := by
  have h := integral_Ico_add_one_stdExp_int_mul k (-(1 / 2 : ℝ))
  rwa [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h

private lemma integral_Ico_add_one_cube_mul_stdExp (c : ℕ → ℂ) (N : ℕ) (a : ℝ) :
    ∫ α in Set.Ico a (a + 1),
      (∑ n ∈ Finset.Icc 1 N, c n * CircleMethod.stdExp ((n : ℝ) * α)) ^ 3 *
        CircleMethod.stdExp (-(N : ℝ) * α) =
      ∑ t ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
          (fun t ↦ t.1 + t.2.1 + t.2.2 = N),
        c t.1 * c t.2.1 * c t.2.2 := by
  let S : Finset (ℕ × ℕ × ℕ) := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)
  let term : (ℕ × ℕ × ℕ) → ℝ → ℂ := fun t α ↦
    (c t.1 * c t.2.1 * c t.2.2) *
      CircleMethod.stdExp (((t.1 : ℤ) + (t.2.1 : ℤ) + (t.2.2 : ℤ) - (N : ℤ) : ℤ) * α)
  have hexpand : ∀ α : ℝ,
      (∑ n ∈ Finset.Icc 1 N, c n * CircleMethod.stdExp ((n : ℝ) * α)) ^ 3 *
        CircleMethod.stdExp (-(N : ℝ) * α) = ∑ t ∈ S, term t α := by
    intro α
    have hcube : (∑ n ∈ Finset.Icc 1 N, c n * CircleMethod.stdExp ((n : ℝ) * α)) ^ 3 =
        ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N,
          (c n₁ * c n₂ * c n₃) *
            (CircleMethod.stdExp ((n₁ : ℝ) * α) * CircleMethod.stdExp ((n₂ : ℝ) * α) *
              CircleMethod.stdExp ((n₃ : ℝ) * α)) := by
      rw [pow_three]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
      refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
      refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
      ring
    rw [hcube, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    symm
    dsimp only [S]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
    simp only [term]
    have hexp :
        CircleMethod.stdExp ((n₁ : ℝ) * α) * CircleMethod.stdExp ((n₂ : ℝ) * α) *
          CircleMethod.stdExp ((n₃ : ℝ) * α) * CircleMethod.stdExp (-(N : ℝ) * α) =
          CircleMethod.stdExp
            (((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ) - (N : ℤ) : ℤ) * α) := by
      rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
      congr 1
      push_cast
      ring
    calc (c n₁ * c n₂ * c n₃) *
          CircleMethod.stdExp (((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ) - (N : ℤ) : ℤ) * α)
        = (c n₁ * c n₂ * c n₃) *
            (CircleMethod.stdExp ((n₁ : ℝ) * α) * CircleMethod.stdExp ((n₂ : ℝ) * α) *
              CircleMethod.stdExp ((n₃ : ℝ) * α) * CircleMethod.stdExp (-(N : ℝ) * α)) := by
          rw [hexp]
      _ = (c n₁ * c n₂ * c n₃) *
            (CircleMethod.stdExp ((n₁ : ℝ) * α) * CircleMethod.stdExp ((n₂ : ℝ) * α) *
              CircleMethod.stdExp ((n₃ : ℝ) * α)) *
            CircleMethod.stdExp (-(N : ℝ) * α) := by
          ring
  simp_rw [hexpand]
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1)]
  have hint : ∀ t ∈ S, IntervalIntegrable (term t) MeasureTheory.volume a (a + 1) := by
    intro t _
    exact (by fun_prop : Continuous (term t)).intervalIntegrable a (a + 1)
  rw [intervalIntegral.integral_finsetSum hint]
  have hterm_int : ∀ t ∈ S,
      (∫ α in a..(a + 1), term t α) =
        if t.1 + t.2.1 + t.2.2 = N then c t.1 * c t.2.1 * c t.2.2 else 0 := by
    intro t _
    simp only [term, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ a + 1),
      ← MeasureTheory.integral_Ico_eq_integral_Ioc, integral_Ico_add_one_stdExp_int_mul]
    have hiff : (t.1 : ℤ) + (t.2.1 : ℤ) + (t.2.2 : ℤ) - (N : ℤ) = 0 ↔
        t.1 + t.2.1 + t.2.2 = N := by omega
    by_cases hsum : t.1 + t.2.1 + t.2.2 = N
    · have hz : (t.1 : ℤ) + (t.2.1 : ℤ) + (t.2.2 : ℤ) - (N : ℤ) = 0 := hiff.mpr hsum
      simp [hsum, hz]
    · have hnz : (t.1 : ℤ) + (t.2.1 : ℤ) + (t.2.2 : ℤ) - (N : ℤ) ≠ 0 := mt hiff.mp hsum
      simp [hsum, hnz]
  rw [Finset.sum_congr rfl hterm_int, ← Finset.sum_filter]

/-- Circle-method integral representation of `Goldbach.weightedTernaryCount N` over $[0, 1)$. -/
theorem weightedTernaryCount_eq_integral (N : ℕ) :
    (weightedTernaryCount N : ℂ) =
      ∫ α in Set.Ico (0 : ℝ) 1,
        (CircleMethod.primeExpSum (N : ℝ) α) ^ 3 * CircleMethod.stdExp (-(N : ℝ) * α) := by
  have hsum : ∀ α : ℝ, CircleMethod.primeExpSum (N : ℝ) α =
      ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α) := by
    intro α
    rw [CircleMethod.primeExpSum_def, Nat.floor_natCast]
  simp_rw [hsum]
  have hint := integral_Ico_add_one_cube_mul_stdExp
    (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) N 0
  rw [zero_add] at hint
  rw [hint, weightedTernaryCount_def]
  push_cast
  rfl

private def ternaryNatTriples (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
    (fun t ↦ t.1 + t.2.1 + t.2.2 = N)

private lemma mem_ternaryNatTriples_iff {N : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ ternaryNatTriples N ↔ 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = N := by
  simp only [ternaryNatTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma card_ternaryNatTriples {N : ℕ} (hN : 3 ≤ N) :
    (ternaryNatTriples N).card = (N - 1) * (N - 2) / 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h3 : ternaryNatTriples 3 = {(1, 1, 1)} := by decide
    rw [h3, Finset.card_singleton]
  | succ N hN ih =>
    have hpart := Finset.card_filter_add_card_filter_not
      (s := ternaryNatTriples (N + 1)) (fun t ↦ t.2.2 = 1)
    have h1 : ((ternaryNatTriples (N + 1)).filter (fun t ↦ t.2.2 = 1)).card = N - 1 := by
      have hbij : ((ternaryNatTriples (N + 1)).filter (fun t ↦ t.2.2 = 1)).card =
          (Finset.Icc 1 (N - 1)).card := by
        refine (Finset.card_bij (fun (a : ℕ) _ ↦ (a, N - a, 1)) ?_ ?_ ?_).symm
        · intro a ha
          rw [Finset.mem_Icc] at ha
          rw [Finset.mem_filter, mem_ternaryNatTriples_iff]
          dsimp only
          exact ⟨⟨ha.1, by omega, le_rfl, by omega⟩, rfl⟩
        · intro a₁ _ a₂ _ h
          exact (Prod.mk.inj h).1
        · rintro ⟨a, b, c⟩ ht
          rw [Finset.mem_filter, mem_ternaryNatTriples_iff] at ht
          rcases ht with ⟨⟨ha, hb, hc, hsum⟩, rfl⟩
          dsimp only at ha hb hc hsum
          refine ⟨a, Finset.mem_Icc.mpr ⟨ha, by omega⟩, ?_⟩
          exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
      rw [hbij, Nat.card_Icc]
      omega
    have h2 : ((ternaryNatTriples (N + 1)).filter (fun t ↦ ¬ t.2.2 = 1)).card =
        (ternaryNatTriples N).card := by
      refine (Finset.card_bij (fun (t : ℕ × ℕ × ℕ) _ ↦ (t.1, t.2.1, t.2.2 + 1)) ?_ ?_ ?_).symm
      · intro t ht
        rw [mem_ternaryNatTriples_iff] at ht
        rw [Finset.mem_filter, mem_ternaryNatTriples_iff]
        dsimp only
        exact ⟨⟨ht.1, ht.2.1, by omega, by omega⟩, by omega⟩
      · intro t₁ _ t₂ _ h
        rcases Prod.mk.inj h with ⟨h1, h23⟩
        rcases Prod.mk.inj h23 with ⟨h2, h3⟩
        exact Prod.ext h1 (Prod.ext h2 (by omega))
      · rintro ⟨a, b, c⟩ ht
        rw [Finset.mem_filter, mem_ternaryNatTriples_iff] at ht
        rcases ht with ⟨⟨ha, hb, hc, hsum⟩, hc1⟩
        dsimp only at ha hb hc hsum hc1
        refine ⟨(a, b, c - 1), ?_, ?_⟩
        · rw [mem_ternaryNatTriples_iff]
          dsimp only
          exact ⟨ha, hb, by omega, by omega⟩
        · exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    have heven : 2 ∣ (N - 1) * (N - 2) := by
      rcases Nat.even_or_odd (N - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (N - 2), by rw [hk]; ring⟩
      · have hsub : N - 2 = 2 * k := by omega
        exact ⟨(N - 1) * k, by rw [hsub]; ring⟩
    have hmul : 2 * ((N - 1) * (N - 2) / 2 + (N - 1)) = (N + 1 - 1) * (N + 1 - 2) := by
      rw [mul_add, Nat.mul_div_cancel' heven]
      rcases Nat.exists_eq_add_of_le hN with ⟨k, rfl⟩
      have h3k0 : 3 + k - 1 = k + 2 := by omega
      have h3k2 : 3 + k - 2 = k + 1 := by omega
      have h3k3 : 3 + k + 1 - 1 = k + 3 := by omega
      have h3k1 : 3 + k + 1 - 2 = k + 2 := by omega
      rw [h3k0, h3k2, h3k3, h3k1]
      ring
    have hdiv : (N - 1) * (N - 2) / 2 + (N - 1) = (N + 1 - 1) * (N + 1 - 2) / 2 :=
      (Nat.div_eq_of_eq_mul_left zero_lt_two (hmul.symm.trans (mul_comm 2 _))).symm
    omega

/-- Discrete singular integral identity for the unweighted geometric exponential sum cube on
$[-1/2, 1/2)$. -/
theorem integral_Ico_neg_half_half_geomExpSum_cube {N : ℕ} (hN : 3 ≤ N) :
    ∫ β in Set.Ico (-(1 / 2 : ℝ)) (1 / 2),
      (geomExpSum N β) ^ 3 * CircleMethod.stdExp (-(N : ℝ) * β) =
      (((N - 1) * (N - 2) / 2 : ℕ) : ℂ) := by
  have hsum : ∀ β : ℝ, geomExpSum N β =
      ∑ n ∈ Finset.Icc 1 N, (1 : ℂ) * CircleMethod.stdExp ((n : ℝ) * β) := by
    intro β
    simp [geomExpSum_def]
  simp_rw [hsum]
  have hint := integral_Ico_add_one_cube_mul_stdExp (fun _ ↦ (1 : ℂ)) N (-(1 / 2 : ℝ))
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hint
  rw [hint]
  have hcard : (∑ t ∈ ternaryNatTriples N, (1 : ℂ) * 1 * 1) =
      (((N - 1) * (N - 2) / 2 : ℕ) : ℂ) := by
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul, card_ternaryNatTriples hN]
  exact hcard

private lemma integral_Ico_zero_one_norm_trigSum_sq (c : ℕ → ℂ) (N : ℕ) :
    ∫ α in Set.Ico (0 : ℝ) 1,
      ‖∑ n ∈ Finset.Icc 1 N, c n * CircleMethod.stdExp ((n : ℝ) * α)‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
  let f : ℝ → ℂ := fun α ↦ ∑ n ∈ Finset.Icc 1 N, c n * CircleMethod.stdExp ((n : ℝ) * α)
  have hsq : ∀ α : ℝ, ((‖f α‖ ^ 2 : ℝ) : ℂ) = star (f α) * f α := by
    intro α
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hexpand : ∀ α : ℝ, star (f α) * f α =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (star (c m) * c n) * CircleMethod.stdExp (((n : ℤ) - (m : ℤ) : ℤ) * α) := by
    intro α
    simp only [f, star_sum, star_mul, CircleMethod.star_stdExp]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp : CircleMethod.stdExp (-((m : ℝ) * α)) * CircleMethod.stdExp ((n : ℝ) * α) =
        CircleMethod.stdExp (((n : ℤ) - (m : ℤ) : ℤ) * α) := by
      rw [← CircleMethod.stdExp_add]
      congr 1
      push_cast
      ring
    calc (CircleMethod.stdExp (-((m : ℝ) * α)) * star (c m)) *
          (c n * CircleMethod.stdExp ((n : ℝ) * α))
        = (star (c m) * c n) *
            (CircleMethod.stdExp (-((m : ℝ) * α)) * CircleMethod.stdExp ((n : ℝ) * α)) := by
          ring
      _ = (star (c m) * c n) *
            CircleMethod.stdExp (((n : ℤ) - (m : ℤ) : ℤ) * α) := by
          rw [hexp]
  have hint_c : ∫ α in (0 : ℝ)..1, ((‖f α‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hsq, hexpand]
    have hint_outer : ∀ m ∈ Finset.Icc 1 N, IntervalIntegrable
        (fun α ↦ ∑ n ∈ Finset.Icc 1 N,
          (star (c m) * c n) * CircleMethod.stdExp (((n : ℤ) - (m : ℤ) : ℤ) * α))
        MeasureTheory.volume 0 1 := by
      intro m _
      exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum hint_outer]
    have hinner : ∀ m ∈ Finset.Icc 1 N,
        (∫ α in (0 : ℝ)..1, ∑ n ∈ Finset.Icc 1 N,
          (star (c m) * c n) * CircleMethod.stdExp (((n : ℤ) - (m : ℤ) : ℤ) * α)) =
          ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
      intro m hm
      have hint_in : ∀ n ∈ Finset.Icc 1 N, IntervalIntegrable
          (fun α ↦ (star (c m) * c n) * CircleMethod.stdExp (((n : ℤ) - (m : ℤ) : ℤ) * α))
          MeasureTheory.volume 0 1 := by
        intro n _
        exact (by fun_prop : Continuous _).intervalIntegrable 0 1
      rw [intervalIntegral.integral_finsetSum hint_in]
      have hterm : ∀ n ∈ Finset.Icc 1 N,
          (∫ α in (0 : ℝ)..1,
            (star (c m) * c n) * CircleMethod.stdExp (((n : ℤ) - (m : ℤ) : ℤ) * α)) =
            if n = m then ((‖c m‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro n _
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le zero_le_one,
          ← MeasureTheory.integral_Ico_eq_integral_Ioc, integral_Ico_zero_one_stdExp_int_mul]
        by_cases hnm : n = m
        · subst hnm
          simp [Complex.conj_mul']
        · have hnz : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
          simp [hnm, hnz]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ (fun _ ↦ ((‖c m‖ ^ 2 : ℝ) : ℂ))]
      simp [hm]
    rw [Finset.sum_congr rfl hinner]
    push_cast
    rfl
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_ofReal] at hint_c
  exact Complex.ofReal_injective hint_c

/-- Parseval mean-square bound $\int_0^1 |S(N, \alpha)|^2\,d\alpha \le N (\log N)^2$ for
$N \ge 1$. -/
theorem integral_Ico_zero_one_norm_primeExpSum_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∫ α in Set.Ico (0 : ℝ) 1, ‖CircleMethod.primeExpSum (N : ℝ) α‖ ^ 2 ≤
      (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hsum : ∀ α : ℝ, CircleMethod.primeExpSum (N : ℝ) α =
      ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α) := by
    intro α
    rw [CircleMethod.primeExpSum_def, Nat.floor_natCast]
  simp_rw [hsum]
  rw [integral_Ico_zero_one_norm_trigSum_sq (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) N]
  have hnorm : ∑ n ∈ Finset.Icc 1 N, ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊, (ArithmeticFunction.vonMangoldt n) ^ 2 := by
    rw [Nat.floor_natCast]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact ArithmeticFunction.sum_Icc_vonMangoldt_sq_le (by exact_mod_cast hN)

/-! ### 3. Minor-Arc Cancellation Bound -/

private lemma eventually_mul_log_pow_le_rpow (c : ℝ) (hc : 0 < c) (k : ℕ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ x : ℝ in Filter.atTop, c * (Real.log x) ^ k ≤ x ^ p := by
  have ho := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hp).bound (inv_pos.mpr hc)
  filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hx0 : 0 ≤ x ^ p := Real.rpow_nonneg (by linarith) p
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hx0] at hx
  calc c * (Real.log x) ^ k
      = c * (Real.log x) ^ (k : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ c * (c⁻¹ * x ^ p) := mul_le_mul_of_nonneg_left hx hc.le
    _ = x ^ p := by field_simp [hc.ne']

private lemma norm_primeExpSum_le_on_minorArcs {N : ℕ}
    (hL3 : 3 ≤ Real.log (N : ℝ))
    (h50 : 3 * (Real.log (N : ℝ)) ^ (50 : ℕ) ≤ (N : ℝ))
    (h8 : (Real.log (N : ℝ)) ^ (8 : ℕ) ≤ (N : ℝ) ^ (1 / 5 : ℝ))
    {α : ℝ}
    (hα : α ∈ CircleMethod.minorArcs
      ⌊(Real.log (N : ℝ)) ^ (16 : ℕ)⌋₊
      ((N : ℝ) / (Real.log (N : ℝ)) ^ (34 : ℕ))) :
    ‖CircleMethod.primeExpSum (N : ℝ) α‖ ≤
      (1200 * (Real.sqrt 2 + 2)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 4 := by
  set L : ℝ := Real.log (N : ℝ)
  set Q : ℕ := ⌊L ^ (16 : ℕ)⌋₊
  set K : ℝ := (N : ℝ) / L ^ (34 : ℕ)
  have hL_pos : 0 < L := by linarith
  have hL50_pos : 0 < L ^ (50 : ℕ) := by positivity
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h50
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
    have hL50_1 : (1 : ℝ) ≤ L ^ (50 : ℕ) := one_le_pow₀ (by linarith)
    linarith
  have hL16_ge : (2 : ℝ) ≤ L ^ (16 : ℕ) := by
    have : (2 : ℝ) ≤ 3 ^ (16 : ℕ) := by norm_num
    exact this.trans (pow_le_pow_left₀ (by positivity) hL3 16)
  have hQ1 : 1 ≤ Q := Nat.floor_pos.mpr (by linarith)
  have hQ_le : (Q : ℝ) ≤ L ^ (16 : ℕ) := Nat.floor_le (by positivity)
  have hQ_ge : (1 / 2 : ℝ) * L ^ (16 : ℕ) ≤ Q := by
    have hlt := Nat.sub_one_lt_floor (L ^ (16 : ℕ))
    linarith
  have hK_gt : 2 * (Q : ℝ) < K := by
    have h16_50 : 2 * (Q : ℝ) * L ^ (34 : ℕ) < N := by
      calc 2 * (Q : ℝ) * L ^ (34 : ℕ)
          ≤ 2 * L ^ (16 : ℕ) * L ^ (34 : ℕ) := by gcongr
        _ = 2 * L ^ (50 : ℕ) := by ring
        _ < 3 * L ^ (50 : ℕ) := by linarith
        _ ≤ N := h50
    rw [lt_div_iff₀ (by positivity)]
    exact h16_50
  have hminor := CircleMethod.norm_primeExpSum_le_of_mem_minorArcs hN2 hQ1 hK_gt hα
  have h1L : (1 + L) ^ 4 ≤ 16 * L ^ 4 := by
    have h1 : 1 + L ≤ 2 * L := by linarith
    calc (1 + L) ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = 16 * L ^ 4 := by ring
  have hQ_rpow : (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 / L ^ 8 := by
    have hle := Real.rpow_le_rpow_of_nonpos (z := -(1 / 2 : ℝ))
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * L ^ 16) hQ_ge (by norm_num)
    have heq : ((1 / 2 : ℝ) * L ^ (16 : ℕ)) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / L ^ 8 := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast L 16,
        ← Real.rpow_mul hL_pos.le, show ((16 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -((8 : ℕ) : ℝ) by
          norm_num,
        Real.rpow_neg hL_pos.le, Real.rpow_natCast,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
        Real.rpow_neg zero_le_two, inv_inv, Real.sqrt_eq_rpow, div_eq_mul_inv]
      norm_num
    exact hle.trans_eq heq
  have hN45 : (N : ℝ) ^ (4 / 5 : ℝ) ≤ (N : ℝ) / L ^ 8 := by
    have hdiv : (N : ℝ) / (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) / L ^ 8 :=
      div_le_div_of_nonneg_left hN_pos.le (by positivity) h8
    have hpow : (N : ℝ) / (N : ℝ) ^ (1 / 5 : ℝ) = (N : ℝ) ^ (4 / 5 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hN_pos.le, ← Real.rpow_one_add' hN_pos.le (by norm_num)]
      norm_num
    exact hpow ▸ hdiv
  have hNK : (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) ≤ (N : ℝ) / L ^ 8 := by
    have hK_eq : (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) = (N : ℝ) / L ^ 17 := by
      rw [show K = (N : ℝ) / L ^ (34 : ℕ) by rfl,
        Real.div_rpow hN_pos.le (by positivity),
        ← Real.rpow_natCast L 34, ← Real.rpow_mul hL_pos.le,
        show ((34 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← mul_div_assoc, ← Real.rpow_add hN_pos,
        show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hL8_17 : L ^ 8 ≤ L ^ 17 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact hK_eq ▸ div_le_div_of_nonneg_left hN_pos.le (by positivity) hL8_17
  have hsum3 : (N : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (4 / 5 : ℝ) +
      (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) ≤ (Real.sqrt 2 + 2) * (N : ℝ) / L ^ 8 := by
    have h1 : (N : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * (N : ℝ) / L ^ 8 := by
      calc (N : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (N : ℝ) * (Real.sqrt 2 / L ^ 8) := mul_le_mul_of_nonneg_left hQ_rpow hN_pos.le
        _ = Real.sqrt 2 * (N : ℝ) / L ^ 8 := by ring
    calc (N : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (4 / 5 : ℝ) +
          (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)
        ≤ Real.sqrt 2 * (N : ℝ) / L ^ 8 + (N : ℝ) / L ^ 8 + (N : ℝ) / L ^ 8 := by gcongr
      _ = (Real.sqrt 2 + 2) * (N : ℝ) / L ^ 8 := by ring
  calc ‖CircleMethod.primeExpSum (N : ℝ) α‖
      ≤ 75 * (1 + L) ^ 4 * ((N : ℝ) * (Q : ℝ) ^ (-(1 / 2 : ℝ)) +
          (N : ℝ) ^ (4 / 5 : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) := hminor
    _ ≤ 75 * (16 * L ^ 4) * ((Real.sqrt 2 + 2) * (N : ℝ) / L ^ 8) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1L (by norm_num)) hsum3 (by positivity)
          (by positivity)
    _ = (1200 * (Real.sqrt 2 + 2)) * (N : ℝ) / L ^ 4 := by
        field_simp [hL_pos.ne']
        ring

/-- Cubic minor-arc cancellation bound: for $Q = \lfloor (\log N)^{16} \rfloor$ and
$K = N / (\log N)^{34}$, the minor-arc integral of $S(N, \alpha)^3 e(-N\alpha)$ is
$O(N^2 / (\log N)^2)$ for all sufficiently large $N$. -/
theorem exists_minorArc_integral_bound :
    ∃ C : ℝ, ∃ N₀ : ℕ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let Q := ⌊(Real.log (N : ℝ)) ^ (16 : ℕ)⌋₊;
      let K := (N : ℝ) / (Real.log (N : ℝ)) ^ (34 : ℕ);
      ‖∫ α in CircleMethod.minorArcs Q K,
        (CircleMethod.primeExpSum (N : ℝ) α) ^ 3 * CircleMethod.stdExp (-(N : ℝ) * α)‖ ≤
        C * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
  let C : ℝ := 1200 * (Real.sqrt 2 + 2)
  have hC_pos : 0 < C := by positivity
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp 3 ≤ x ∧
      3 * (Real.log x) ^ (50 : ℕ) ≤ x ∧
      (Real.log x) ^ (8 : ℕ) ≤ x ^ (1 / 5 : ℝ) := by
    refine (Filter.eventually_ge_atTop (Real.exp 3)).and
      ((eventually_mul_log_pow_le_rpow 3 (by norm_num) 50 zero_lt_one |>.mono
        fun x hx ↦ by simpa using hx).and
        (eventually_mul_log_pow_le_rpow 1 zero_lt_one 8 (p := (1 / 5 : ℝ)) (by norm_num) |>.mono
          fun x hx ↦ by simpa using hx))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨C, max 3 N₁, hC_pos, le_max_left 3 N₁, fun N hN ↦ ?_⟩
  rcases hN₁ N ((le_max_right 3 N₁).trans hN) with ⟨hexp3, hlog50, hlog8⟩
  set L : ℝ := Real.log (N : ℝ)
  set Q : ℕ := ⌊L ^ (16 : ℕ)⌋₊
  set K : ℝ := (N : ℝ) / L ^ (34 : ℕ)
  have hL3 : 3 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 3) hexp3
    simpa [L] using this
  have hL_pos : 0 < L := by linarith
  have h1N : 1 ≤ N := (le_max_left 3 N₁ |>.trans hN).trans' (by decide)
  let M : ℝ := C * (N : ℝ) / L ^ 4
  have hM_nn : 0 ≤ M := by positivity
  let f : ℝ → ℂ := fun α ↦
    (CircleMethod.primeExpSum (N : ℝ) α) ^ 3 * CircleMethod.stdExp (-(N : ℝ) * α)
  let g : ℝ → ℝ := fun α ↦ M * ‖CircleMethod.primeExpSum (N : ℝ) α‖ ^ 2
  have hf_int : MeasureTheory.IntegrableOn f (CircleMethod.minorArcs Q K) :=
    (by fun_prop : Continuous f).continuousOn.integrableOn_Icc.mono_set
      (Set.Subset.trans (CircleMethod.minorArcs_subset_Ico Q K) Set.Ico_subset_Icc_self)
  have hg_int_Ico : MeasureTheory.IntegrableOn g (Set.Ico (0 : ℝ) 1) :=
    (by fun_prop : Continuous g).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hg_int_minor : MeasureTheory.IntegrableOn g (CircleMethod.minorArcs Q K) :=
    hg_int_Ico.mono_set (CircleMethod.minorArcs_subset_Ico Q K)
  have hpt : ∀ α ∈ CircleMethod.minorArcs Q K, ‖f α‖ ≤ g α := by
    intro α hα
    simp only [f, g, norm_mul, norm_pow, CircleMethod.norm_stdExp, mul_one]
    rw [show ‖CircleMethod.primeExpSum (N : ℝ) α‖ ^ 3 =
        ‖CircleMethod.primeExpSum (N : ℝ) α‖ * ‖CircleMethod.primeExpSum (N : ℝ) α‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right
      (norm_primeExpSum_le_on_minorArcs hL3 hlog50 hlog8 hα) (sq_nonneg _)
  have hint_le : ‖∫ α in CircleMethod.minorArcs Q K, f α‖ ≤
      ∫ α in Set.Ico (0 : ℝ) 1, g α := by
    calc ‖∫ α in CircleMethod.minorArcs Q K, f α‖
        ≤ ∫ α in CircleMethod.minorArcs Q K, ‖f α‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ α in CircleMethod.minorArcs Q K, g α :=
          MeasureTheory.setIntegral_mono_on hf_int.norm hg_int_minor
            (CircleMethod.measurableSet_minorArcs Q K) hpt
      _ ≤ ∫ α in Set.Ico (0 : ℝ) 1, g α :=
          MeasureTheory.setIntegral_mono_set hg_int_Ico
            (Filter.Eventually.of_forall fun α ↦ mul_nonneg hM_nn (sq_nonneg _))
            (CircleMethod.minorArcs_subset_Ico Q K).eventuallySubset
  have hparseval := integral_Ico_zero_one_norm_primeExpSum_sq_le h1N
  calc ‖∫ α in CircleMethod.minorArcs Q K, f α‖
      ≤ ∫ α in Set.Ico (0 : ℝ) 1, g α := hint_le
    _ = M * ∫ α in Set.Ico (0 : ℝ) 1, ‖CircleMethod.primeExpSum (N : ℝ) α‖ ^ 2 := by
        simp only [g, MeasureTheory.integral_const_mul]
    _ ≤ M * ((N : ℝ) * L ^ 2) := mul_le_mul_of_nonneg_left hparseval hM_nn
    _ = C * (N : ℝ) ^ 2 / L ^ 2 := by
        simp only [M]
        field_simp [hL_pos.ne']

/-! ### 4. Siegel–Walfisz and Abel Summation Major-Arc Approximation -/

private noncomputable def majorArcPrefixError (q a n : ℕ) : ℂ :=
  (∑ m ∈ Finset.Icc 1 n,
    (ArithmeticFunction.vonMangoldt m : ℂ) *
      CircleMethod.stdExp ((m : ℝ) * (a : ℝ) / (q : ℝ))) -
    ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * (n : ℂ)

private lemma majorArcPrefixError_zero (q a : ℕ) : majorArcPrefixError q a 0 = 0 := by
  simp [majorArcPrefixError]

private lemma majorArcPrefixError_sub_pred (q a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    majorArcPrefixError q a n - majorArcPrefixError q a (n - 1) =
      (ArithmeticFunction.vonMangoldt n : ℂ) *
        CircleMethod.stdExp ((n : ℝ) * (a : ℝ) / (q : ℝ)) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) := by
  simp only [majorArcPrefixError]
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hsum : (∑ m ∈ Finset.Icc 1 n,
      (ArithmeticFunction.vonMangoldt m : ℂ) *
        CircleMethod.stdExp ((m : ℝ) * (a : ℝ) / (q : ℝ))) =
      (∑ m ∈ Finset.Icc 1 (n - 1),
        (ArithmeticFunction.vonMangoldt m : ℂ) *
          CircleMethod.stdExp ((m : ℝ) * (a : ℝ) / (q : ℝ))) +
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          CircleMethod.stdExp ((n : ℝ) * (a : ℝ) / (q : ℝ)) := by
    have hsub' : n = (n - 1) + 1 := hsub.symm
    conv_lhs => rw [hsub']
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n - 1 + 1), hsub]
  have hcast : (n : ℂ) = ((n - 1 : ℕ) : ℂ) + 1 := by
    exact_mod_cast hsub.symm
  rw [hsum, hcast]
  ring

private lemma abel_summation_Icc (E g : ℕ → ℂ) (hE0 : E 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (E n - E (n - 1)) * g n =
      E N * g N + ∑ n ∈ Finset.Ico 1 N, E n * (g n - g (n + 1)) := by
  induction N with
  | zero => simp [hE0]
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hE0]
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Nat.add_sub_cancel,
        Finset.sum_Ico_succ_top hN]
      ring

private lemma norm_majorArcPrefixError_le_triv {q a n N : ℕ} (hq : 1 ≤ q) (hnN : n ≤ N)
    (hN1 : 1 ≤ N) :
    ‖majorArcPrefixError q a n‖ ≤ (n : ℝ) * (Real.log (N : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [majorArcPrefixError_zero]
  have htri : ‖majorArcPrefixError q a n‖ ≤
      ‖∑ m ∈ Finset.Icc 1 n,
        (ArithmeticFunction.vonMangoldt m : ℂ) *
          CircleMethod.stdExp ((m : ℝ) * (a : ℝ) / (q : ℝ))‖ +
        ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * (n : ℂ)‖ :=
    norm_sub_le _ _
  have hsum_le :
      ‖∑ m ∈ Finset.Icc 1 n,
        (ArithmeticFunction.vonMangoldt m : ℂ) *
          CircleMethod.stdExp ((m : ℝ) * (a : ℝ) / (q : ℝ))‖ ≤
        (n : ℝ) * Real.log (N : ℝ) := by
    calc ‖∑ m ∈ Finset.Icc 1 n,
          (ArithmeticFunction.vonMangoldt m : ℂ) *
            CircleMethod.stdExp ((m : ℝ) * (a : ℝ) / (q : ℝ))‖
        ≤ ∑ m ∈ Finset.Icc 1 n,
            ‖(ArithmeticFunction.vonMangoldt m : ℂ) *
              CircleMethod.stdExp ((m : ℝ) * (a : ℝ) / (q : ℝ))‖ := norm_sum_le _ _
      _ = ∑ m ∈ Finset.Icc 1 ⌊(n : ℝ)⌋₊, ArithmeticFunction.vonMangoldt m := by
          rw [Nat.floor_natCast]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ (n : ℝ) * Real.log (n : ℝ) :=
          ArithmeticFunction.sum_Icc_vonMangoldt_le (by exact_mod_cast hn)
      _ ≤ (n : ℝ) * Real.log (N : ℝ) := by
          gcongr
  have hmu_le :
      ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * (n : ℂ)‖ ≤ (n : ℝ) := by
    rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast, Complex.norm_natCast]
    have hmu1 : (|(ArithmeticFunction.moebius q : ℤ)| : ℝ) ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have htot1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq
    have hdiv1 : (|(ArithmeticFunction.moebius q : ℤ)| : ℝ) / (q.totient : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (hmu1.trans htot1)
    calc (|(ArithmeticFunction.moebius q : ℤ)| : ℝ) / (q.totient : ℝ) * (n : ℝ)
        ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hdiv1 (Nat.cast_nonneg n)
      _ = (n : ℝ) := one_mul _
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  linarith [hlogN_nn]

private lemma sum_noncoprime_mod_vonMangoldt_le (n q : ℕ) :
    ∑ r ∈ (Finset.range q).filter (fun r ↦ ¬ Nat.Coprime r q),
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
        ArithmeticFunction.vonMangoldt m ≤ (q : ℝ) * Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hterm : ∀ r ∈ (Finset.range q).filter (fun r ↦ ¬ Nat.Coprime r q),
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
        ArithmeticFunction.vonMangoldt m ≤ Real.log (n : ℝ) := by
    intro r hr
    rw [Finset.mem_filter] at hr
    set d : ℕ := Nat.gcd r q
    have hd1 : d ≠ 1 := hr.2
    have hp : d.minFac.Prime := Nat.minFac_prime hd1
    have hpr : d.minFac ∣ r := (Nat.minFac_dvd d).trans (Nat.gcd_dvd_left r q)
    have hpq : d.minFac ∣ q := (Nat.minFac_dvd d).trans (Nat.gcd_dvd_right r q)
    have hsub : (Finset.Icc 1 n).filter (fun m ↦ m % q = r) ⊆
        (Finset.Icc 1 n).filter (fun m ↦ d.minFac ∣ m) := by
      intro m hm
      rw [Finset.mem_filter] at hm ⊢
      refine ⟨hm.1, ?_⟩
      have hdiv : m = q * (m / q) + r := by
        rw [← hm.2]
        exact (Nat.div_add_mod m q).symm
      rw [hdiv]
      exact dvd_add (hpq.mul_right _) hpr
    calc ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r), ArithmeticFunction.vonMangoldt m
        ≤ ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ d.minFac ∣ m),
            ArithmeticFunction.vonMangoldt m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ Real.log (n : ℝ) := Chebyshev.sum_Icc_vonMangoldt_dvd_prime_le_log hp n
  calc ∑ r ∈ (Finset.range q).filter (fun r ↦ ¬ Nat.Coprime r q),
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
          ArithmeticFunction.vonMangoldt m
      ≤ ∑ _r ∈ (Finset.range q).filter (fun r ↦ ¬ Nat.Coprime r q), Real.log (n : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.range q).filter (fun r ↦ ¬ Nat.Coprime r q)).card : ℝ) * Real.log (n : ℝ) := by
        simp
    _ ≤ (q : ℝ) * Real.log (n : ℝ) := by
        gcongr
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)

private lemma majorArcPrefixError_eq_split {q a n : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    majorArcPrefixError q a n =
      (∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        (((∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
          ArithmeticFunction.vonMangoldt m) - (n : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
          CircleMethod.stdExp ((r : ℝ) * (a : ℝ) / (q : ℝ))) +
      (∑ r ∈ (Finset.range q).filter (fun r ↦ ¬ Nat.Coprime r q),
        ((∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
          ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
          CircleMethod.stdExp ((r : ℝ) * (a : ℝ) / (q : ℝ))) := by
  let hnq : NeZero q := ⟨by omega⟩
  have hsplit : (∑ m ∈ Finset.Icc 1 n,
      (ArithmeticFunction.vonMangoldt m : ℂ) *
        CircleMethod.stdExp ((m : ℝ) * (a : ℝ) / (q : ℝ))) =
      ∑ r ∈ Finset.range q,
        ((∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
          ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
          CircleMethod.stdExp ((r : ℝ) * (a : ℝ) / (q : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun m ↦ m % q) (fun m _ ↦ Finset.mem_range.mpr (Nat.mod_lt m hq))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm
    let k : ℕ := m / q
    have hmod : m = q * k + r := by
      rw [← hm.2]
      exact (Nat.div_add_mod m q).symm
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have harg : (m : ℝ) * (a : ℝ) / (q : ℝ) =
        (r : ℝ) * (a : ℝ) / (q : ℝ) + ((k * a : ℕ) : ℤ) := by
      have hm_cast : (m : ℝ) = (q : ℝ) * (k : ℝ) + (r : ℝ) := by
        exact_mod_cast hmod
      rw [hm_cast]
      push_cast
      rw [add_mul, add_div, mul_assoc, mul_div_cancel_left₀ _ hq0]
      ring
    rw [harg, CircleMethod.stdExp_add_intCast]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun r ↦ Nat.Coprime r q)]
    at hsplit
  have hram : ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      (((n : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
        CircleMethod.stdExp ((r : ℝ) * (a : ℝ) / (q : ℝ)) =
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * (n : ℂ) := by
    rw [← Finset.mul_sum]
    have hsum_ram : ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        CircleMethod.stdExp ((r : ℝ) * (a : ℝ) / (q : ℝ)) =
        ZMod.ramanujanSum q (a : ZMod q) := by
      rw [ZMod.ramanujanSum_eq_sum_coprime]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show (r : ℝ) * (a : ℝ) / (q : ℝ) = (((a * r : ℕ) : ℤ) : ℝ) / (q : ℝ) by
        push_cast; ring, CircleMethod.stdExp_div_eq_stdAddChar]
      push_cast
      rfl
    have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
    rw [hsum_ram, ZMod.ramanujanSum_of_isUnit ha_unit]
    push_cast
    ring
  rw [majorArcPrefixError, hsplit, ← hram]
  simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  ring

private lemma norm_majorArcPrefixError_le_of_le_sqrt {q a n N : ℕ} {B : ℝ}
    (hq : 1 ≤ q) (hN1 : 1 ≤ N) (hL_pos : 0 < Real.log (N : ℝ))
    (hnN : n ≤ N) (hn_sqrt : (n : ℝ) ≤ Real.sqrt (N : ℝ))
    (hlog_B : (Real.log (N : ℝ) + 1) * (Real.log (N : ℝ)) ^ B ≤ Real.sqrt (N : ℝ)) :
    ‖majorArcPrefixError q a n‖ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have htriv := norm_majorArcPrefixError_le_triv (a := a) hq hnN hN1
  have hsqrt_le : Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) ≤
      (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos B)]
    calc Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) * (Real.log (N : ℝ)) ^ B
        = Real.sqrt (N : ℝ) * ((Real.log (N : ℝ) + 1) * (Real.log (N : ℝ)) ^ B) := by ring
      _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_B (Real.sqrt_nonneg _)
      _ = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
  calc ‖majorArcPrefixError q a n‖
      ≤ (n : ℝ) * (Real.log (N : ℝ) + 1) := htriv
    _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hn_sqrt (by linarith)
    _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ B := hsqrt_le

private lemma norm_majorArcPrefixError_le_of_gt_sqrt {q a n N : ℕ} {A B C_SW : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hq : 1 ≤ q) (hq_le : (q : ℝ) ≤ (Real.log (N : ℝ)) ^ A) (hcop : Nat.Coprime a q)
    (hnN : n ≤ N) (hn_sqrt : Real.sqrt (N : ℝ) < (n : ℝ))
    (hlog4 : 4 ≤ Real.log (N : ℝ))
    (hpow2 : (2 : ℝ) ^ (A + B + 3) ≤ (Real.log (N : ℝ)) ^ (B + 3))
    (hkAB : (Real.log (N : ℝ)) ^ ⌈A + B + 1⌉₊ ≤ (N : ℝ))
    (hSW : ∀ (n' q' a' : ℕ), 3 ≤ n' → 1 ≤ q' →
      (q' : ℝ) ≤ (Real.log (n' : ℝ)) ^ (A + B + 3) → Nat.Coprime a' q' →
      |(∑ m ∈ (Finset.Icc 1 n').filter (fun m ↦ m % q' = a' % q'),
        ArithmeticFunction.vonMangoldt m) - (n' : ℝ) / q'.totient| ≤
        C_SW * (n' : ℝ) / (Real.log (n' : ℝ)) ^ (A + B + 3))
    (hCSW : 0 < C_SW) :
    ‖majorArcPrefixError q a n‖ ≤
      (1 + 2 ^ (A + B + 3) * C_SW) * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
  let A₁ : ℝ := A + B + 3
  have hA₁ : 0 < A₁ := by positivity
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < N :=
    lt_of_le_of_lt (Real.sqrt_nonneg _) (hn_sqrt.trans_le (by exact_mod_cast hnN))
  have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (Real.sqrt_nonneg _) hn_sqrt
  have hsqrt9 : (3 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hlog9 : Real.log (9 : ℝ) ≤ Real.log (N : ℝ) := by
      have h1e : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have h9e : (9 : ℝ) ≤ Real.exp 4 := by
        calc (9 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two h1e.le 4
          _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
      exact (Real.log_le_log (by norm_num) h9e).trans (by simpa using hlog4)
    have h9 : (9 : ℝ) ≤ (N : ℝ) := (Real.log_le_log_iff (by norm_num) hN_pos).mp hlog9
    have hsqrt3 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt3]
    exact Real.sqrt_le_sqrt h9
  have hn3 : 3 ≤ n := by
    have : (3 : ℝ) < (n : ℝ) := lt_of_le_of_lt hsqrt9 hn_sqrt
    exact_mod_cast this.le
  have hlog_n_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hn_sqrt.le
    rwa [Real.sqrt_eq_rpow, Real.log_rpow hN_pos] at h1
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by linarith
  have hhalf_A₁ : ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ A₁ =
      (Real.log (N : ℝ)) ^ A * ((Real.log (N : ℝ)) ^ (B + 3) / (2 : ℝ) ^ A₁) := by
    rw [Real.mul_rpow (by positivity) hL_pos.le,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
      show A₁ = A + (B + 3) by ring, Real.rpow_add hL_pos]
    ring
  have hq_n : (q : ℝ) ≤ (Real.log (n : ℝ)) ^ A₁ := by
    have h1 : (Real.log (N : ℝ)) ^ A ≤ ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ A₁ := by
      rw [hhalf_A₁]
      have hdiv1 : 1 ≤ (Real.log (N : ℝ)) ^ (B + 3) / (2 : ℝ) ^ A₁ :=
        (one_le_div (by positivity)).mpr hpow2
      simpa using mul_le_mul_of_nonneg_left hdiv1 (by positivity)
    exact hq_le.trans (h1.trans (Real.rpow_le_rpow (by positivity) hlog_n_ge hA₁.le))
  have hcop_norm :
      ‖∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        (((∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
          ArithmeticFunction.vonMangoldt m) - (n : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
          CircleMethod.stdExp ((r : ℝ) * (a : ℝ) / (q : ℝ))‖ ≤
        2 ^ A₁ * C_SW * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
    have hterm : ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ‖(((∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
          ArithmeticFunction.vonMangoldt m) - (n : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
          CircleMethod.stdExp ((r : ℝ) * (a : ℝ) / (q : ℝ))‖ ≤
          C_SW * (n : ℝ) / (Real.log (n : ℝ)) ^ A₁ := by
      intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hsw := hSW n q r hn3 hq hq_n hr.2
      rwa [Nat.mod_eq_of_lt hr.1] at hsw
    have h1 :
        ‖∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          (((∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
            ArithmeticFunction.vonMangoldt m) - (n : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
            CircleMethod.stdExp ((r : ℝ) * (a : ℝ) / (q : ℝ))‖ ≤
          (q : ℝ) * (C_SW * (n : ℝ) / (Real.log (n : ℝ)) ^ A₁) := by
      calc ‖∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), _‖
          ≤ ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), _ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
              (C_SW * (n : ℝ) / (Real.log (n : ℝ)) ^ A₁) := Finset.sum_le_sum hterm
        _ = (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) *
              (C_SW * (n : ℝ) / (Real.log (n : ℝ)) ^ A₁) := by simp
        _ ≤ (q : ℝ) * (C_SW * (n : ℝ) / (Real.log (n : ℝ)) ^ A₁) := by
            gcongr
            exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
    have hden : (Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ B / (2 : ℝ) ^ A₁ ≤
        (Real.log (n : ℝ)) ^ A₁ := by
      have hpow3 : (Real.log (N : ℝ)) ^ B ≤ (Real.log (N : ℝ)) ^ (B + 3) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
      have hle1 : (Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ B / (2 : ℝ) ^ A₁ ≤
          ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ A₁ := by
        rw [hhalf_A₁, mul_div_assoc']
        gcongr
      exact hle1.trans (Real.rpow_le_rpow (by positivity) hlog_n_ge hA₁.le)
    calc ‖∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          (((∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
            ArithmeticFunction.vonMangoldt m) - (n : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
            CircleMethod.stdExp ((r : ℝ) * (a : ℝ) / (q : ℝ))‖
        ≤ (q : ℝ) * (C_SW * (n : ℝ) / (Real.log (n : ℝ)) ^ A₁) := h1
      _ ≤ (Real.log (N : ℝ)) ^ A *
            (C_SW * (N : ℝ) /
              ((Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ B / (2 : ℝ) ^ A₁)) := by
          gcongr
      _ = 2 ^ A₁ * C_SW * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
          field_simp [hL_pos.ne']
  have hnoncop_norm :
      ‖∑ r ∈ (Finset.range q).filter (fun r ↦ ¬ Nat.Coprime r q),
        ((∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
          ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
          CircleMethod.stdExp ((r : ℝ) * (a : ℝ) / (q : ℝ))‖ ≤
        1 * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
    have h1 :
        ‖∑ r ∈ (Finset.range q).filter (fun r ↦ ¬ Nat.Coprime r q),
          ((∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
            ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
            CircleMethod.stdExp ((r : ℝ) * (a : ℝ) / (q : ℝ))‖ ≤
          (q : ℝ) * Real.log (n : ℝ) := by
      calc ‖∑ r ∈ (Finset.range q).filter (fun r ↦ ¬ Nat.Coprime r q), _‖
          ≤ ∑ r ∈ (Finset.range q).filter (fun r ↦ ¬ Nat.Coprime r q),
              ‖((∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
                ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
                CircleMethod.stdExp ((r : ℝ) * (a : ℝ) / (q : ℝ))‖ := norm_sum_le _ _
        _ = ∑ r ∈ (Finset.range q).filter (fun r ↦ ¬ Nat.Coprime r q),
              ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ m % q = r),
                ArithmeticFunction.vonMangoldt m := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
                ArithmeticFunction.vonMangoldt_nonneg)]
        _ ≤ (q : ℝ) * Real.log (n : ℝ) := sum_noncoprime_mod_vonMangoldt_le n q
    have h2 : (q : ℝ) * Real.log (n : ℝ) * (Real.log (N : ℝ)) ^ B ≤ (N : ℝ) := by
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast hnN)
      have hpow_k : (Real.log (N : ℝ)) ^ (A + B + 1) ≤ (Real.log (N : ℝ)) ^ ⌈A + B + 1⌉₊ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hlog1 (Nat.le_ceil (A + B + 1))
      calc (q : ℝ) * Real.log (n : ℝ) * (Real.log (N : ℝ)) ^ B
          ≤ (Real.log (N : ℝ)) ^ A * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ B := by
            gcongr
        _ = (Real.log (N : ℝ)) ^ (A + B + 1) := by
            rw [show A + B + 1 = A + 1 + B by ring,
              Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
        _ ≤ (Real.log (N : ℝ)) ^ ⌈A + B + 1⌉₊ := hpow_k
        _ ≤ (N : ℝ) := hkAB
    rw [one_mul, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
  rw [majorArcPrefixError_eq_split hq hcop]
  calc ‖_ + _‖
      ≤ _ + _ := norm_add_le _ _
    _ ≤ 2 ^ A₁ * C_SW * (N : ℝ) / (Real.log (N : ℝ)) ^ B +
          1 * (N : ℝ) / (Real.log (N : ℝ)) ^ B := add_le_add hcop_norm hnoncop_norm
    _ = (1 + 2 ^ A₁ * C_SW) * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by ring

private lemma norm_majorArcPrefixError_le_of_siegelWalfisz (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (N q a n : ℕ),
      3 ≤ N → 1 ≤ q → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ A → Nat.Coprime a q →
      1 ≤ n → n ≤ N →
      ‖majorArcPrefixError q a n‖ ≤ C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
  let A₁ : ℝ := A + B + 3
  have hA₁ : 0 < A₁ := by positivity
  obtain ⟨C_SW, hCSW_pos, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_prime_ap A₁ hA₁
  let kB : ℕ := ⌈B⌉₊ + 1
  let kAB : ℕ := ⌈A + B + 1⌉₊
  let thresh : ℝ := Real.exp (max 4 ((2 : ℝ) ^ (A₁ / (B + 3))))
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      thresh ≤ x ∧
      2 * (Real.log x) ^ kB ≤ x ^ (1 / 2 : ℝ) ∧
      1 * (Real.log x) ^ kAB ≤ x ^ (1 : ℝ) := by
    refine (Filter.eventually_ge_atTop thresh).and
      ((eventually_mul_log_pow_le_rpow 2 zero_lt_two kB (by norm_num)).and
        (eventually_mul_log_pow_le_rpow 1 zero_lt_one kAB zero_lt_one))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  let N_fin : ℕ := max 3 N₁
  let C_fin : ℝ := (Real.log (N_fin : ℝ) + 1) * (Real.log (N_fin : ℝ)) ^ B
  let C₁ : ℝ := max (1 + 2 ^ A₁ * C_SW) C_fin
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₁, hC₁_pos, fun N q a n hN3 hq hq_le hcop _hn1 hnN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN_pos : (0 : ℝ) < N := by positivity
  by_cases hN_large : N₁ ≤ N
  · rcases hN₁ N hN_large with ⟨hthresh, hkB, hkAB⟩
    have hlog_ge : max 4 ((2 : ℝ) ^ (A₁ / (B + 3))) ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hthresh
      simpa [thresh] using this
    have hlog4 : 4 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlog_ge
    have hlog1 : 1 ≤ Real.log (N : ℝ) := by linarith
    have hpow2 : (2 : ℝ) ^ A₁ ≤ (Real.log (N : ℝ)) ^ (B + 3) := by
      have hbase : (2 : ℝ) ^ (A₁ / (B + 3)) ≤ Real.log (N : ℝ) :=
        (le_max_right _ _).trans hlog_ge
      have hrp := Real.rpow_le_rpow (by positivity) hbase (by positivity : 0 ≤ B + 3)
      rw [← Real.rpow_mul zero_le_two,
        show (A₁ / (B + 3)) * (B + 3) = A₁ by field_simp [show B + 3 ≠ 0 by positivity]] at hrp
      exact hrp
    by_cases hn_sqrt : (n : ℝ) ≤ Real.sqrt (N : ℝ)
    · have hlog_B : (Real.log (N : ℝ) + 1) * (Real.log (N : ℝ)) ^ B ≤ Real.sqrt (N : ℝ) := by
        have h1 : Real.log (N : ℝ) + 1 ≤ 2 * Real.log (N : ℝ) := by linarith
        have h2 : (Real.log (N : ℝ)) ^ B ≤ (Real.log (N : ℝ)) ^ (⌈B⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (Nat.le_ceil B)
        have h3 : (Real.log (N : ℝ) + 1) * (Real.log (N : ℝ)) ^ B ≤
            2 * (Real.log (N : ℝ)) ^ kB := by
          calc (Real.log (N : ℝ) + 1) * (Real.log (N : ℝ)) ^ B
              ≤ (2 * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ (⌈B⌉₊ : ℝ) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = 2 * (Real.log (N : ℝ)) ^ kB := by
                rw [Real.rpow_natCast]
                simp only [kB, pow_succ']
                ring
        exact h3.trans (hkB.trans_eq (Real.sqrt_eq_rpow (N : ℝ)).symm)
      have hle1 : (1 : ℝ) ≤ C₁ := by
        have : (1 : ℝ) ≤ 1 + 2 ^ A₁ * C_SW := by linarith [show 0 ≤ 2 ^ A₁ * C_SW by positivity]
        exact this.trans (le_max_left _ _)
      calc ‖majorArcPrefixError q a n‖
          ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ B :=
            norm_majorArcPrefixError_le_of_le_sqrt hq hN1 hL_pos hnN hn_sqrt hlog_B
        _ = 1 * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by ring
        _ ≤ C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by gcongr
    · push Not at hn_sqrt
      have hgt := norm_majorArcPrefixError_le_of_gt_sqrt hA hB hq hq_le hcop hnN hn_sqrt
        hlog4 hpow2 (by simpa using hkAB) hSW hCSW_pos
      exact hgt.trans (by gcongr; exact le_max_left _ _)
  · have hN_le : N ≤ N_fin := (not_le.mp hN_large).le.trans (le_max_right 3 N₁)
    have htriv := norm_majorArcPrefixError_le_triv (a := a) hq hnN hN1
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (N_fin : ℝ) :=
      Real.log_le_log hN_pos (by exact_mod_cast hN_le)
    have hpow_le : (Real.log (N : ℝ)) ^ B ≤ (Real.log (N_fin : ℝ)) ^ B :=
      Real.rpow_le_rpow hL_pos.le hlog_le hB.le
    have hCfin : (Real.log (N : ℝ) + 1) * (Real.log (N : ℝ)) ^ B ≤ C₁ := by
      have h1 : (Real.log (N : ℝ) + 1) * (Real.log (N : ℝ)) ^ B ≤ C_fin :=
        mul_le_mul (by linarith) hpow_le (by positivity) (by positivity)
      exact h1.trans (le_max_right _ _)
    rw [le_div_iff₀ (by positivity)]
    calc ‖majorArcPrefixError q a n‖ * (Real.log (N : ℝ)) ^ B
        ≤ ((n : ℝ) * (Real.log (N : ℝ) + 1)) * (Real.log (N : ℝ)) ^ B :=
          mul_le_mul_of_nonneg_right htriv (by positivity)
      _ ≤ ((N : ℝ) * (Real.log (N : ℝ) + 1)) * (Real.log (N : ℝ)) ^ B := by
          gcongr
      _ = (N : ℝ) * ((Real.log (N : ℝ) + 1) * (Real.log (N : ℝ)) ^ B) := by ring
      _ ≤ (N : ℝ) * C₁ := mul_le_mul_of_nonneg_left hCfin hN_pos.le
      _ = C₁ * (N : ℝ) := mul_comm _ _

/-- **Siegel–Walfisz + Abel Summation Major-Arc Approximation**: for any $A, B > 0$, there exists
$C > 0$ such that for all $N \ge 3$, $1 \le q \le (\log N)^A$, $\gcd(a, q) = 1$, and
$\beta \in \mathbb{R}$,
$\bigl|S(N, a/q + \beta) - \frac{\mu(q)}{\varphi(q)} \sum_{1 \le n \le N} e(n\beta)\bigr| \le
C N (1 + N |\beta|) / (\log N)^B$. -/
theorem exists_primeExpSum_majorArc_approx (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N q a : ℕ) (β : ℝ),
      3 ≤ N → 1 ≤ q → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ A → Nat.Coprime a q →
      ‖CircleMethod.primeExpSum (N : ℝ) ((a : ℝ) / q + β) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * geomExpSum N β‖ ≤
        C * (N : ℝ) * (1 + (N : ℝ) * |β|) / (Real.log (N : ℝ)) ^ B := by
  obtain ⟨C₁, hC₁_pos, hE_bound⟩ := norm_majorArcPrefixError_le_of_siegelWalfisz A B hA hB
  refine ⟨2 * Real.pi * C₁, by positivity, fun N q a β hN3 hq hq_le hcop ↦ ?_⟩
  have hdiff_eq :
      CircleMethod.primeExpSum (N : ℝ) ((a : ℝ) / q + β) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * geomExpSum N β =
      ∑ n ∈ Finset.Icc 1 N,
        (majorArcPrefixError q a n - majorArcPrefixError q a (n - 1)) *
          CircleMethod.stdExp ((n : ℝ) * β) := by
    rw [CircleMethod.primeExpSum_def, Nat.floor_natCast, geomExpSum_def, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [majorArcPrefixError_sub_pred q a hn.1,
      show (n : ℝ) * ((a : ℝ) / (q : ℝ) + β) = (n : ℝ) * (a : ℝ) / (q : ℝ) + (n : ℝ) * β by ring,
      CircleMethod.stdExp_add]
    ring
  rw [hdiff_eq, abel_summation_Icc (majorArcPrefixError q a)
    (fun n ↦ CircleMethod.stdExp ((n : ℝ) * β)) (majorArcPrefixError_zero q a) N]
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set M : ℝ := C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ B
  have hM_nn : 0 ≤ M := by positivity
  have hEN : ‖majorArcPrefixError q a N * CircleMethod.stdExp ((N : ℝ) * β)‖ ≤ M := by
    rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
    exact hE_bound N q a N hN3 hq hq_le hcop (by omega) le_rfl
  have hsum_ico :
      ‖∑ n ∈ Finset.Ico 1 N, majorArcPrefixError q a n *
        (CircleMethod.stdExp ((n : ℝ) * β) -
          CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * β))‖ ≤
        M * (2 * Real.pi * (N : ℝ) * |β|) := by
    have hterm : ∀ n ∈ Finset.Ico 1 N,
        ‖majorArcPrefixError q a n *
          (CircleMethod.stdExp ((n : ℝ) * β) -
            CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * β))‖ ≤
          M * (2 * Real.pi * |β|) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      rw [norm_mul]
      have hEn : ‖majorArcPrefixError q a n‖ ≤ M :=
        hE_bound N q a n hN3 hq hq_le hcop hn.1 hn.2.le
      have hexp : ‖CircleMethod.stdExp ((n : ℝ) * β) -
          CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
        have h1 := CircleMethod.norm_stdExp_sub_stdExp_le
          ((n : ℝ) * β) (((n + 1 : ℕ) : ℝ) * β)
        have h2 : |(n : ℝ) * β - ((n + 1 : ℕ) : ℝ) * β| = |β| := by
          push_cast
          rw [show (n : ℝ) * β - ((n : ℝ) + 1) * β = -β by ring, abs_neg]
        exact h2 ▸ h1
      exact mul_le_mul hEn hexp (norm_nonneg _) hM_nn
    calc ‖∑ n ∈ Finset.Ico 1 N, _‖
        ≤ ∑ n ∈ Finset.Ico 1 N, _ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico 1 N, M * (2 * Real.pi * |β|) := Finset.sum_le_sum hterm
      _ = ((Finset.Ico 1 N).card : ℝ) * (M * (2 * Real.pi * |β|)) := by simp
      _ ≤ (N : ℝ) * (M * (2 * Real.pi * |β|)) := by
          gcongr
          rw [Nat.card_Ico]
          exact_mod_cast Nat.sub_le N 1
      _ = M * (2 * Real.pi * (N : ℝ) * |β|) := by ring
  have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  calc ‖majorArcPrefixError q a N * CircleMethod.stdExp ((N : ℝ) * β) +
        ∑ n ∈ Finset.Ico 1 N, majorArcPrefixError q a n *
          (CircleMethod.stdExp ((n : ℝ) * β) -
            CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * β))‖
      ≤ ‖majorArcPrefixError q a N * CircleMethod.stdExp ((N : ℝ) * β)‖ +
          ‖∑ n ∈ Finset.Ico 1 N, majorArcPrefixError q a n *
            (CircleMethod.stdExp ((n : ℝ) * β) -
              CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * β))‖ := norm_add_le _ _
    _ ≤ M + M * (2 * Real.pi * (N : ℝ) * |β|) := add_le_add hEN hsum_ico
    _ ≤ 2 * Real.pi * M + M * (2 * Real.pi * (N : ℝ) * |β|) := by
        gcongr
        simpa using mul_le_mul_of_nonneg_right hpi1 hM_nn
    _ = (2 * Real.pi * C₁) * (N : ℝ) * (1 + (N : ℝ) * |β|) / (Real.log (N : ℝ)) ^ B := by
        simp only [M]
        ring

end PaperLib.Goldbach
