module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Asymptotic Partial Sums of Euler's Totient Function Along Arithmetic Progressions

This module develops the classical analytic number theory of partial sums and weighted partial sums
of Euler's totient function $\varphi(n)$ and its arithmetic-progression multiples $\varphi(Qn)$:

1. **Möbius reciprocal-square series**: proves `ArithmeticFunction.hasSum_moebius_div_sq`,
   $\sum_{n=1}^\infty \mu(n) / n^2 = 6 / \pi^2$, under standard Lean axioms via absolute
   convergence and the
   Dirichlet-convolution product against Basel's identity $\sum_{n=1}^\infty 1/n^2 = \pi^2 / 6$.
2. **Unweighted totient partial sums**: defines `Nat.totientPartialSum N = ∑ n ∈ Icc 1 N, φ n`
   with basic API and proves the classical Mertens--Walfisz-type asymptotic
   `Nat.exists_abs_totientPartialSum_sub_le`:
   $|\sum_{n=1}^N \varphi(n) - \frac{3}{\pi^2} N^2| \le C N \log N$ for all $N \ge 2$.
3. **Weighted totient sums**: proves matching upper and lower order bounds
   ($\asymp \log N$ for $\alpha = 2$, and $\asymp N^{2 - \alpha}$ for $\alpha < 2$) for
   $\sum_{n=1}^N \varphi(n) / n^\alpha$ (`Nat.exists_sum_totient_div_rpow_bounds`).
4. **Arithmetic-multiple totient sums and coprime residue sums**: defines
   `Nat.totientMulPartialSum Q N = ∑ n ∈ Icc 1 N, φ (Q * n)`, establishes the exact symmetric
   pairing identity `Nat.two_mul_sum_coprime_Icc` for integers coprime to $Q \ge 2$ in $[1, kQ-1]$,
   proves quadratic upper and lower bounds (`Nat.totientMulPartialSum_le`,
   `Nat.exists_totientMulPartialSum_ge`), and derives weighted asymptotic bounds
   `Nat.exists_sum_totient_mul_div_rpow_bounds` for all $Q \ge 1$ and $\alpha \le 2$.

## Main declarations

- `ArithmeticFunction.hasSum_moebius_div_sq`, `ArithmeticFunction.tsum_moebius_div_sq`:
  $\sum_{n=1}^\infty \mu(n) / n^2 = 6 / \pi^2$.
- `Nat.cast_totient_eq_sum_moebius`: Möbius inversion identity for Euler's totient.
- `Nat.totientPartialSum`, `Nat.exists_abs_totientPartialSum_sub_le`,
  `Nat.exists_totientPartialSum_ge`: unweighted totient partial sums and asymptotic error bound.
- `Nat.exists_sum_totient_div_sq_bounds`, `Nat.exists_sum_totient_div_rpow_of_lt`,
  `Nat.exists_sum_totient_div_rpow_bounds`: weighted totient partial sums for $\alpha \le 2$.
- `Nat.totientMulPartialSum`, `Nat.two_mul_sum_coprime_Icc`, `Nat.totientMulPartialSum_le`,
  `Nat.exists_totientMulPartialSum_ge`, `Nat.exists_sum_totient_mul_div_sq_bounds`,
  `Nat.exists_sum_totient_mul_div_rpow_of_lt`, `Nat.exists_sum_totient_mul_div_rpow_bounds`:
  coprime interval sum identity and unweighted/weighted bounds for $\varphi(Qn)$.

## References

* Valeria Banica, Daniel Eceizabarrena, Andrea R. Nahmod, Luis Vega, *Multifractality and
  intermittency in the limit evolution of polygonal vortex filaments*, arXiv:2309.08114 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ArithmeticFunction

section MoebiusZetaTwo

open scoped Moebius

/-- The sequence `n ↦ ‖(μ n : ℝ) / n ^ 2‖` is summable by comparison with `∑ 1 / n ^ 2`. -/
theorem summable_norm_moebius_div_sq :
    Summable fun n : ℕ ↦ ‖(μ n : ℝ) / (n : ℝ) ^ 2‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hasSum_zeta_two.summable
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hn]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : |μ n| ≤ 1 := abs_moebius_le_one
  exact_mod_cast h1

/-- The series `∑' n, (μ n : ℝ) / n ^ 2` is summable. -/
theorem summable_moebius_div_sq :
    Summable fun n : ℕ ↦ (μ n : ℝ) / (n : ℝ) ^ 2 :=
  summable_norm_moebius_div_sq.of_norm

private lemma tsum_moebius_div_sq_fiber (n : ℕ) :
    (∑' z : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {n},
        ((μ z.val.1 : ℝ) / (z.val.1 : ℝ) ^ 2) * ((1 : ℝ) / (z.val.2 : ℝ) ^ 2)) =
      if n = 1 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hzero : ∀ z : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {0},
        ((μ z.val.1 : ℝ) / (z.val.1 : ℝ) ^ 2) * ((1 : ℝ) / (z.val.2 : ℝ) ^ 2) = 0 := by
      rintro ⟨⟨a, b⟩, hab⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mul_eq_zero] at hab
      rcases hab with rfl | rfl <;> simp
    rw [tsum_congr hzero, tsum_zero]
    simp
  · have hbij : (n.divisorsAntidiagonal : Set (ℕ × ℕ)) =
        (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {n} := by
      ext p
      simp [Nat.mem_divisorsAntidiagonal, hn0]
    let e : (n.divisorsAntidiagonal : Set (ℕ × ℕ)) ≃
        ((fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {n}) :=
      ⟨fun z ↦ ⟨z.val, hbij ▸ z.property⟩, fun z ↦ ⟨z.val, hbij.symm ▸ z.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have htsum : (∑' z : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {n},
          ((μ z.val.1 : ℝ) / (z.val.1 : ℝ) ^ 2) * ((1 : ℝ) / (z.val.2 : ℝ) ^ 2)) =
        ∑ p ∈ n.divisorsAntidiagonal,
          ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
      rw [← Finset.tsum_subtype' n.divisorsAntidiagonal
        (fun p : ℕ × ℕ ↦ ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2))]
      exact (Equiv.tsum_eq e _).symm
    rw [htsum]
    have hterm : ∑ p ∈ n.divisorsAntidiagonal,
          ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) =
        (∑ p ∈ n.divisorsAntidiagonal, (μ p.1 : ℝ)) / (n : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [← hmul, Nat.cast_mul, mul_pow]
      ring
    rw [hterm, Nat.sum_divisorsAntidiagonal (f := fun d _ ↦ (μ d : ℝ))]
    have hmz : (∑ d ∈ n.divisors, (μ d : ℤ)) = if n = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) moebius_mul_coe_zeta
      rw [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
      exact h
    have hmzR : (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then 1 else 0 := by
      have hr := congrArg (Int.cast : ℤ → ℝ) hmz
      simpa using hr
    rw [hmzR]
    split_ifs with hn1
    · subst hn1; norm_num
    · simp

/-- The Dirichlet series of the Möbius function at `s = 2` converges to `6 / π ^ 2`. -/
theorem hasSum_moebius_div_sq :
    HasSum (fun n : ℕ ↦ (μ n : ℝ) / (n : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  let f : ℕ → ℝ := fun n ↦ (μ n : ℝ) / (n : ℝ) ^ 2
  let g : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 2
  have hf_norm : Summable fun n ↦ ‖f n‖ := summable_norm_moebius_div_sq
  have hg_norm : Summable fun n ↦ ‖g n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hasSum_zeta_two.summable
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hprod_sum : Summable fun z : ℕ × ℕ ↦ f z.1 * g z.2 :=
    summable_mul_of_summable_norm hf_norm hg_norm
  have hprod : HasSum (fun z : ℕ × ℕ ↦ f z.1 * g z.2) ((∑' d, f d) * (∑' m, g m)) :=
    hf_norm.of_norm.hasSum.mul hg_norm.of_norm.hasSum hprod_sum
  have hfib : HasSum (fun n : ℕ ↦ ∑' z : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {n},
      f z.val.1 * g z.val.2) ((∑' d, f d) * (∑' m, g m)) :=
    hprod.tsum_fiberwise (fun p : ℕ × ℕ ↦ p.1 * p.2)
  have hfib' : HasSum (fun n : ℕ ↦ if n = 1 then (1 : ℝ) else 0)
      ((∑' d, f d) * (∑' m, g m)) :=
    hfib.congr_fun fun n ↦ (tsum_moebius_div_sq_fiber n).symm
  have hmul_one : (∑' d, f d) * (∑' m, g m) = 1 :=
    hfib'.unique (hasSum_ite_eq 1 1)
  have hzeta : ∑' m, g m = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  rw [hzeta] at hmul_one
  have hpi2 : Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  have htsum : ∑' d, f d = 6 / Real.pi ^ 2 := by
    field_simp [hpi2]
    linarith
  rw [← htsum]
  exact hf_norm.of_norm.hasSum

/-- The sum `∑' n : ℕ, (μ n : ℝ) / n ^ 2` equals `6 / π ^ 2`. -/
@[simp]
theorem tsum_moebius_div_sq :
    ∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 = 6 / Real.pi ^ 2 :=
  hasSum_moebius_div_sq.tsum_eq

end MoebiusZetaTwo

end ArithmeticFunction

namespace Nat

section TotientPartialSum

open scoped ArithmeticFunction.Moebius

/-- Möbius inversion identity for Euler's totient function:
`(n.totient : ℤ) = ∑ x ∈ n.divisorsAntidiagonal, μ x.1 * (x.2 : ℤ)`. -/
theorem cast_totient_eq_sum_moebius (n : ℕ) :
    (n.totient : ℤ) =
      ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (x.2 : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
        (f := fun k ↦ (k.totient : ℤ)) (g := fun k ↦ (k : ℤ))).mp
        (fun k _ ↦ by exact_mod_cast Nat.sum_totient k) n (Nat.pos_of_ne_zero hn)
    exact h.symm

/-- The partial sum `∑ n ∈ Finset.Icc 1 N, n.totient` of Euler's totient function. -/
def totientPartialSum (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, n.totient

/-- Definitional equality for `Nat.totientPartialSum`. -/
theorem totientPartialSum_def (N : ℕ) :
    totientPartialSum N = ∑ n ∈ Finset.Icc 1 N, n.totient :=
  rfl

/-- At `N = 0`, `totientPartialSum 0 = 0`. -/
@[simp, grind =]
theorem totientPartialSum_zero : totientPartialSum 0 = 0 := by
  simp [totientPartialSum_def]

/-- At `N = 1`, `totientPartialSum 1 = 1`. -/
@[simp, grind =]
theorem totientPartialSum_one : totientPartialSum 1 = 1 := by
  simp [totientPartialSum_def]

/-- Step recurrence for `Nat.totientPartialSum`. -/
theorem totientPartialSum_succ (N : ℕ) :
    totientPartialSum (N + 1) = totientPartialSum N + (N + 1).totient := by
  rw [totientPartialSum_def, totientPartialSum_def, Finset.sum_Icc_succ_top (by omega)]

/-- `Nat.totientPartialSum` is monotone. -/
theorem totientPartialSum_mono : Monotone totientPartialSum := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)

/-- `totientPartialSum N` is positive if and only if `0 < N`. -/
@[simp, grind =]
theorem totientPartialSum_pos_iff {N : ℕ} : 0 < totientPartialSum N ↔ 0 < N := by
  constructor
  · intro h
    by_contra hN
    have h0 : N = 0 := by omega
    subst h0
    simp at h
  · intro hN
    have h1 : 1 ≤ totientPartialSum N := by
      simpa using totientPartialSum_mono hN
    omega

/-- Elementary quadratic upper bound `totientPartialSum N ≤ N ^ 2`. -/
theorem totientPartialSum_le (N : ℕ) : totientPartialSum N ≤ N ^ 2 := by
  rw [totientPartialSum_def]
  calc ∑ n ∈ Finset.Icc 1 N, n.totient
      ≤ ∑ _n ∈ Finset.Icc 1 N, N := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        exact (Nat.totient_le n).trans (Finset.mem_Icc.mp hn).2
    _ = N ^ 2 := by simp [sq]

private lemma cast_totientPartialSum_eq_sum_moebius (N : ℕ) :
    (totientPartialSum N : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) *
        (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
  have h1 : (totientPartialSum N : ℤ) =
      ∑ n ∈ Finset.Icc 1 N,
        ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (x.2 : ℤ) := by
    rw [totientPartialSum_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ cast_totient_eq_sum_moebius n
  have h2 : (∑ n ∈ Finset.Icc 1 N,
        ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (x.2 : ℤ)) =
      ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d *
        ∑ m ∈ Finset.Icc 1 (N / d), (m : ℤ) := by
    let S := Finset.Icc 1 N
    have lhs_eq : (∑ n ∈ S, ∑ x ∈ n.divisorsAntidiagonal,
          ArithmeticFunction.moebius x.1 * (x.2 : ℤ)) =
        ∑ p ∈ S.sigma fun n ↦ n.divisorsAntidiagonal,
          ArithmeticFunction.moebius p.2.1 * (p.2.2 : ℤ) :=
      Finset.sum_sigma' S (fun n ↦ n.divisorsAntidiagonal)
        (fun _ x ↦ ArithmeticFunction.moebius x.1 * (x.2 : ℤ))
    have rhs_eq : (∑ d ∈ S, ArithmeticFunction.moebius d *
          ∑ m ∈ Finset.Icc 1 (N / d), (m : ℤ)) =
        ∑ p ∈ S.sigma fun d ↦ Finset.Icc 1 (N / d),
          ArithmeticFunction.moebius p.1 * (p.2 : ℤ) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_sigma' S (fun d ↦ Finset.Icc 1 (N / d))
        (fun d m ↦ ArithmeticFunction.moebius d * (m : ℤ))
    rw [lhs_eq, rhs_eq]
    refine Finset.sum_bij
      (fun p _ ↦ ⟨p.2.1, p.2.2⟩)
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun q hq ↦ ?_)
      (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal, S] at hp ⊢
      rcases hp with ⟨⟨_, hnN⟩, ⟨hprod, hne⟩⟩
      have hdpos : 0 < p.2.1 := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [← hprod, h0])
      have hmpos : 0 < p.2.2 := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [← hprod, h0])
      refine ⟨⟨hdpos, ?_⟩, hmpos, ?_⟩
      · calc p.2.1 ≤ p.2.1 * p.2.2 := Nat.le_mul_of_pos_right p.2.1 hmpos
          _ = p.1 := hprod
          _ ≤ N := hnN
      · exact (Nat.le_div_iff_mul_le hdpos).mpr (by simpa [mul_comm, hprod] using hnN)
    · simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, S] at hp₁ hp₂
      have hd : p₁.2.1 = p₂.2.1 := congrArg Sigma.fst h
      have hm : p₁.2.2 = p₂.2.2 := by
        simpa [hd] using (Sigma.ext_iff.mp h).2
      have hn : p₁.1 = p₂.1 := by
        rw [← hp₁.2.1, ← hp₂.2.1, hd, hm]
      exact Sigma.ext hn (heq_of_eq (Prod.ext hd hm))
    · simp only [Finset.mem_sigma, Finset.mem_Icc, S] at hq
      rcases hq with ⟨⟨hd1, _⟩, ⟨hm1, hmdiv⟩⟩
      refine ⟨⟨q.1 * q.2, (q.1, q.2)⟩, ?_, rfl⟩
      have hmulN : q.1 * q.2 ≤ N :=
        ((Nat.le_div_iff_mul_le hd1).mp hmdiv).trans' (by rw [mul_comm])
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hm1, hmulN⟩,
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hd1 hm1).ne'⟩⟩
  have h12 : (totientPartialSum N : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ Finset.Icc 1 (N / d), (m : ℝ) := by
    have hr := congrArg (Int.cast : ℤ → ℝ) (h1.trans h2)
    simpa using hr
  rw [h12]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  have htri : 2 * ∑ m ∈ Finset.Icc 1 (N / d), m = (N / d) * ((N / d) + 1) := by
    induction (N / d) with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  have htriR := congrArg (Nat.cast : ℕ → ℝ) htri
  push_cast at htriR
  linarith

private lemma abs_sum_moebius_div_sq_tail_le {N : ℕ} (_hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        6 / Real.pi ^ 2| ≤ (N : ℝ)⁻¹ := by
  have htsum : ∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2 = 6 / Real.pi ^ 2 :=
    ArithmeticFunction.tsum_moebius_div_sq
  have hsplit := ArithmeticFunction.summable_moebius_div_sq.sum_add_tsum_nat_add (N + 1)
  have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hrange : (∑ d ∈ Finset.range (N + 1), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) =
      ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := by
    rw [hset, Finset.sum_insert (by simp)]
    simp
  rw [hrange, htsum] at hsplit
  have hdiff : ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        6 / Real.pi ^ 2 =
      -∑' k : ℕ, (ArithmeticFunction.moebius (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
    linarith
  rw [hdiff, abs_neg]
  have hnorm_sum : Summable fun k : ℕ ↦
      ‖(ArithmeticFunction.moebius (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ :=
    (summable_nat_add_iff (N + 1)).mpr ArithmeticFunction.summable_norm_moebius_div_sq
  have hbound : ‖∑' k : ℕ,
        (ArithmeticFunction.moebius (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ ≤
      ∑' k : ℕ, ‖(ArithmeticFunction.moebius (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ :=
    norm_tsum_le_tsum_norm hnorm_sum
  rw [Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  have htel : HasSum (fun k : ℕ ↦ ((N + k : ℕ) : ℝ)⁻¹ - ((N + k + 1 : ℕ) : ℝ)⁻¹)
      ((N : ℝ)⁻¹) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _).mpr ?_
    · have hk1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
      have hk2 : ((N + k : ℕ) : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      exact sub_nonneg.mpr (inv_anti₀ hk1 hk2)
    · have hpart : ∀ m : ℕ,
          (∑ k ∈ Finset.range m, (((N + k : ℕ) : ℝ)⁻¹ - ((N + k + 1 : ℕ) : ℝ)⁻¹)) =
            (N : ℝ)⁻¹ - ((N + m : ℕ) : ℝ)⁻¹ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          simp [Nat.cast_add]
          ring
      simp_rw [hpart]
      have ht : Filter.Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        simpa only [Nat.cast_add] using
          Filter.tendsto_atTop_add_const_left Filter.atTop (N : ℝ) tendsto_natCast_atTop_atTop
      have htend : Filter.Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ht
      simpa using tendsto_const_nhds.sub htend
  rw [← htel.tsum_eq]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_sum htel.summable
  have hk_nonneg : (0 : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hk_nonneg]
  have hmu : |(ArithmeticFunction.moebius (k + (N + 1)) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k + (N + 1))
  have hden : ((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
    have h1 : ((N + k : ℕ) : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + k ≤ k + (N + 1))
    have h2 : ((N + k + 1 : ℕ) : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + k + 1 ≤ k + (N + 1))
    nlinarith
  have hpos1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := by positivity
  calc |(ArithmeticFunction.moebius (k + (N + 1)) : ℝ)| / ((k + (N + 1) : ℕ) : ℝ) ^ 2
      ≤ 1 / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right hmu (by positivity)
    _ ≤ 1 / (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos hpos1 hpos2) hden
    _ = ((N + k : ℕ) : ℝ)⁻¹ - ((N + k + 1 : ℕ) : ℝ)⁻¹ := by
        have ha : ((N + k : ℕ) : ℝ) ≠ 0 := hpos1.ne'
        have hb : ((N + k + 1 : ℕ) : ℝ) ≠ 0 := hpos2.ne'
        field_simp [ha, hb]
        push_cast
        ring

private lemma abs_half_div_mul_sub_sq_le {N d : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    |((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - ((N : ℝ) / (d : ℝ)) ^ 2 / 2| ≤
      (N : ℝ) / (d : ℝ) := by
  set M : ℝ := ((N / d : ℕ) : ℝ)
  set x : ℝ := (N : ℝ) / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hM_le_x : M ≤ x := by
    rw [le_div_iff₀ hd_pos]
    dsimp [M]
    exact_mod_cast Nat.div_mul_le_self N d
  have hx_lt_M1 : x < M + 1 := by
    rw [div_lt_iff₀ hd_pos]
    have hlt : N < (N / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := N) (b := d) hd
      linarith [Nat.add_one_mul (N / d) d]
    dsimp [M]
    exact_mod_cast hlt
  have hx_ge_one : 1 ≤ x := by
    rw [le_div_iff₀ hd_pos, one_mul]
    exact_mod_cast hdN
  have hM_nonneg : 0 ≤ M := by positivity
  have hupper : M * (M + 1) / 2 - x ^ 2 / 2 ≤ x := by
    have h1 : M * (M + 1) - x ^ 2 ≤ M * (M + 1) - M ^ 2 := by nlinarith
    linarith
  have hlower : -x ≤ M * (M + 1) / 2 - x ^ 2 / 2 := by
    have h1 : x ^ 2 ≤ (M + 1) ^ 2 := by nlinarith
    have h2 : M * (M + 1) - x ^ 2 ≥ -(M + 1) := by linarith
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Classical asymptotic for the partial sums of Euler's totient function:
there exists `C > 0` such that for all `N ≥ 2`,
`|(totientPartialSum N : ℝ) - 3 / π ^ 2 * N ^ 2| ≤ C * N * log N`. -/
theorem exists_abs_totientPartialSum_sub_le :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      |(totientPartialSum N : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2| ≤
        C * (N : ℝ) * Real.log N := by
  refine ⟨3 / (2 * Real.log 2) + 1, by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)],
    fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hdecomp : (totientPartialSum N : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2 =
      ((N : ℝ) ^ 2 / 2) *
        (∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
          6 / Real.pi ^ 2) +
      ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) *
        (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - ((N : ℝ) / (d : ℝ)) ^ 2 / 2) := by
    rw [cast_totientPartialSum_eq_sum_moebius]
    have hsum1 : ((N : ℝ) ^ 2 / 2) *
          ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
        ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) *
          (((N : ℝ) / (d : ℝ)) ^ 2 / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    rw [mul_sub, hsum1, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    have hsplit : ∑ d ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius d : ℝ) * (((N : ℝ) / (d : ℝ)) ^ 2 / 2) +
          (ArithmeticFunction.moebius d : ℝ) *
            (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - ((N : ℝ) / (d : ℝ)) ^ 2 / 2)) =
        ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) *
          (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    rw [hsplit]
    ring
  rw [hdecomp]
  have hterm1 : |((N : ℝ) ^ 2 / 2) *
      (∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        6 / Real.pi ^ 2)| ≤ (N : ℝ) / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc ((N : ℝ) ^ 2 / 2) *
          |∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
            6 / Real.pi ^ 2|
        ≤ ((N : ℝ) ^ 2 / 2) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (abs_sum_moebius_div_sq_tail_le hN1) (by positivity)
      _ = (N : ℝ) / 2 := by field_simp [hNpos.ne']
  have hterm2 : |∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) *
      (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - ((N : ℝ) / (d : ℝ)) ^ 2 / 2)| ≤
      (N : ℝ) * (1 + Real.log N) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Finset.Icc 1 N, |(ArithmeticFunction.moebius d : ℝ) *
            (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - ((N : ℝ) / (d : ℝ)) ^ 2 / 2)|
        ≤ ∑ d ∈ Finset.Icc 1 N, (N : ℝ) / (d : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [abs_mul]
          have hd_mem := Finset.mem_Icc.mp hd
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hhalf := abs_half_div_mul_sub_sq_le hd_mem.1 hd_mem.2
          calc |(ArithmeticFunction.moebius d : ℝ)| *
                |((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 -
                  ((N : ℝ) / (d : ℝ)) ^ 2 / 2|
              ≤ 1 * ((N : ℝ) / (d : ℝ)) := mul_le_mul hmu hhalf (abs_nonneg _) zero_le_one
            _ = (N : ℝ) / (d : ℝ) := one_mul _
      _ = (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ div_eq_mul_inv (N : ℝ) (d : ℝ)
      _ = (N : ℝ) * (harmonic N : ℝ) := by
          rw [harmonic_eq_sum_Icc]
          simp [Rat.cast_sum]
      _ ≤ (N : ℝ) * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hNpos.le
  have h1_le : 1 ≤ Real.log N / Real.log 2 := (one_le_div hlog2).mpr hlogN
  have hadd_terms :
      |((N : ℝ) ^ 2 / 2) *
          (∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
            6 / Real.pi ^ 2)| +
        |∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) *
          (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 -
            ((N : ℝ) / (d : ℝ)) ^ 2 / 2)| ≤
      (N : ℝ) / 2 + (N : ℝ) * (1 + Real.log N) := by
    linarith [hterm1, hterm2]
  calc |((N : ℝ) ^ 2 / 2) *
        (∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
          6 / Real.pi ^ 2) +
        ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) *
          (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - ((N : ℝ) / (d : ℝ)) ^ 2 / 2)|
      ≤ |((N : ℝ) ^ 2 / 2) *
          (∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
            6 / Real.pi ^ 2)| +
        |∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) *
          (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - ((N : ℝ) / (d : ℝ)) ^ 2 / 2)| :=
        abs_add_le _ _
    _ ≤ (N : ℝ) / 2 + (N : ℝ) * (1 + Real.log N) := hadd_terms
    _ = (3 / 2) * (N : ℝ) * 1 + (N : ℝ) * Real.log N := by ring
    _ ≤ (3 / 2) * (N : ℝ) * (Real.log N / Real.log 2) + (N : ℝ) * Real.log N := by
        gcongr
    _ = (3 / (2 * Real.log 2) + 1) * (N : ℝ) * Real.log N := by ring

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← hsq, Real.log_pow]
    norm_num
  linarith

private lemma le_sqrt_of_ceil_sq_le {M : ℝ} (hM : 0 ≤ M) {N : ℕ}
    (hN : Nat.ceil (M ^ 2) + 1 ≤ N) : M ≤ Real.sqrt N := by
  have hNM : M ^ 2 ≤ (N : ℝ) := by
    have h2 : M ^ 2 ≤ (Nat.ceil (M ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (M ^ 2) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (M ^ 2) ≤ N)
    linarith
  rw [← Real.sqrt_sq hM]
  exact Real.sqrt_le_sqrt hNM

/-- Quadratic lower bound for `Nat.totientPartialSum` for all sufficiently large `N`. -/
theorem exists_totientPartialSum_ge :
    ∃ c > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, c * (N : ℝ) ^ 2 ≤ (totientPartialSum N : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_totientPartialSum_sub_le
  let c : ℝ := 3 / (2 * Real.pi ^ 2)
  have hc : 0 < c := by positivity [Real.pi_pos]
  let M : ℝ := 2 * C / c
  let N₀ : ℕ := max 2 (Nat.ceil (M ^ 2) + 1)
  refine ⟨c, hc, N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hsqrt : M ≤ Real.sqrt N :=
    le_sqrt_of_ceil_sq_le (by positivity) ((le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog : Real.log N ≤ 2 * Real.sqrt N := log_le_two_mul_sqrt hNpos
  have hmul : C * Real.log N ≤ c * (N : ℝ) := by
    have hsqrt_sq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    calc C * Real.log N ≤ C * (2 * Real.sqrt N) := mul_le_mul_of_nonneg_left hlog hC.le
      _ = (c * M) * Real.sqrt N := by
          dsimp [M]
          field_simp [hc.ne']
      _ ≤ (c * Real.sqrt N) * Real.sqrt N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hc.le) (Real.sqrt_nonneg _)
      _ = c * (N : ℝ) := by rw [mul_assoc, hsqrt_sq]
  have habs := hbound N hN2
  have hsub : 3 / Real.pi ^ 2 * (N : ℝ) ^ 2 - C * (N : ℝ) * Real.log N ≤
      (totientPartialSum N : ℝ) := by
    linarith [(abs_le.mp habs).1]
  have herr : C * (N : ℝ) * Real.log N ≤ c * (N : ℝ) ^ 2 := by
    calc C * (N : ℝ) * Real.log N = (N : ℝ) * (C * Real.log N) := by ring
      _ ≤ (N : ℝ) * (c * (N : ℝ)) := mul_le_mul_of_nonneg_left hmul hNpos.le
      _ = c * (N : ℝ) ^ 2 := by ring
  have hmain : 3 / Real.pi ^ 2 * (N : ℝ) ^ 2 = 2 * c * (N : ℝ) ^ 2 := by
    dsimp [c]; ring
  linarith

end TotientPartialSum

section WeightedTotientSums

private lemma sum_Icc_mul_eq_abel (a b : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, a n * b n) =
      (∑ k ∈ Finset.Icc 1 N, a k) * b N +
        ∑ n ∈ Finset.Icc 1 (N - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (b n - b (n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
      simp only [Nat.succ_eq_add_one]
      have hsucc1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hsucc2 : m + 1 - 1 = m := by omega
      have hpart1 := Finset.sum_Icc_succ_top (f := a) (by omega : 1 ≤ m + 1 + 1)
      have hpart2 := Finset.sum_Icc_succ_top
        (f := fun n ↦ (∑ k ∈ Finset.Icc 1 n, a k) * (b n - b (n + 1))) (by omega : 1 ≤ m + 1)
      rw [hsucc1, hsucc2, hpart1, hpart2]
      ring

private lemma sum_Icc_rpow_le {r : ℝ} (hr : -1 < r) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ r ≤ (1 + (r + 1)⁻¹) * (N : ℝ) ^ (r + 1) := by
  have hr1 : 0 < r + 1 := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hOne_le_Nr : 1 ≤ (N : ℝ) ^ (r + 1) :=
    Real.one_le_rpow (by exact_mod_cast hN) hr1.le
  rcases le_or_gt 0 r with hr0 | hr0
  · calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ r
        ≤ ∑ _n ∈ Finset.Icc 1 N, (N : ℝ) ^ r := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Finset.mem_Icc.mp hn).2) hr0
      _ = (N : ℝ) * (N : ℝ) ^ r := by simp
      _ = (N : ℝ) ^ (r + 1) := by
          rw [← Real.rpow_one_add' (by positivity) (by linarith : (1 : ℝ) + r ≠ 0), add_comm]
      _ ≤ (1 + (r + 1)⁻¹) * (N : ℝ) ^ (r + 1) :=
          le_mul_of_one_le_left (by positivity) (by linarith [inv_pos.mpr hr1])
  · have hset : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hshift : ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ r =
        ∑ n ∈ Finset.Ico 1 N, ((n + 1 : ℕ) : ℝ) ^ r := by
      refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hn ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_Icc] at ha hb
        omega
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        have h : n - 1 + 1 = n := by omega
        rw [h]
    have hsplit : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ r =
        1 + ∑ n ∈ Finset.Ico 1 N, ((n + 1 : ℕ) : ℝ) ^ r := by
      rw [hset, Finset.sum_insert (by simp), hshift, Nat.cast_one, Real.one_rpow]
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ r) (Set.Icc (1 : ℕ) (N : ℕ)) := by
      intro x hx y hy hxy
      have hx1 : (1 : ℝ) ≤ x := by simpa using hx.1
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy hr0.le
    have hint_le := hanti.sum_le_integral_Ico hN
    have hint_eq : ∫ x in (1 : ℕ)..(N : ℕ), x ^ r = ((N : ℝ) ^ (r + 1) - 1) / (r + 1) := by
      simpa using integral_rpow (a := (1 : ℕ)) (b := (N : ℕ)) (Or.inl hr)
    have hsum_ico : ∑ n ∈ Finset.Ico 1 N, ((n + 1 : ℕ) : ℝ) ^ r ≤
        (r + 1)⁻¹ * (N : ℝ) ^ (r + 1) := by
      calc ∑ n ∈ Finset.Ico 1 N, ((n + 1 : ℕ) : ℝ) ^ r
          ≤ ((N : ℝ) ^ (r + 1) - 1) / (r + 1) := hint_eq ▸ hint_le
        _ ≤ (N : ℝ) ^ (r + 1) / (r + 1) :=
            div_le_div_of_nonneg_right (by linarith) hr1.le
        _ = (r + 1)⁻¹ * (N : ℝ) ^ (r + 1) := by ring
    linarith [hsplit, hOne_le_Nr, hsum_ico]

/-- Upper and lower logarithmic bounds for `∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / n ^ 2`. -/
theorem exists_sum_totient_div_sq_bounds :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀,
      c₁ * Real.log N ≤ ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ (2 : ℕ) ∧
        ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ (2 : ℕ) ≤ c₂ * Real.log N := by
  obtain ⟨c₀, hc₀, N₁, _, hT⟩ := exists_totientPartialSum_ge
  let H₁ : ℝ := (harmonic N₁ : ℝ)
  let N₀ : ℕ := max (N₁ + 1) (Nat.ceil (Real.exp (2 * H₁)) + 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c₀ / 2, by positivity, (Real.log 2)⁻¹ + 1, by positivity, N₀, ?_, fun N hN ↦ ?_⟩
  · exact le_trans (by omega : 2 ≤ N₁ + 1) (le_max_left _ _)
  · have hN2 : 2 ≤ N := (le_trans (by omega : 2 ≤ N₁ + 1) (le_max_left _ _)).trans hN
    have hN_gt_N₁ : N₁ + 1 ≤ N := (le_max_left _ _).trans hN
    have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
    have hupper : ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ (2 : ℕ) ≤
        ((Real.log 2)⁻¹ + 1) * Real.log N := by
      calc ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ (2 : ℕ)
          ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn_pos : (0 : ℝ) < (n : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp hn).1
            have hphi : (n.totient : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.totient_le n
            calc (n.totient : ℝ) / (n : ℝ) ^ (2 : ℕ)
                ≤ (n : ℝ) / (n : ℝ) ^ (2 : ℕ) :=
                  div_le_div_of_nonneg_right hphi (by positivity)
              _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
        _ = (harmonic N : ℝ) := by rw [harmonic_eq_sum_Icc]; simp [Rat.cast_sum]
        _ ≤ 1 + Real.log N := harmonic_le_one_add_log N
        _ ≤ (Real.log 2)⁻¹ * Real.log N + Real.log N := by
            gcongr
            rw [← div_eq_inv_mul, one_le_div hlog2]
            exact hlogN
        _ = ((Real.log 2)⁻¹ + 1) * Real.log N := by ring
    refine ⟨?_, hupper⟩
    have habel := sum_Icc_mul_eq_abel (fun n ↦ (n.totient : ℝ))
      (fun n ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹) N
    have hsum_eq : ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ (2 : ℕ) =
        (totientPartialSum N : ℝ) * ((N : ℝ) ^ (2 : ℕ))⁻¹ +
          ∑ n ∈ Finset.Icc 1 (N - 1), (totientPartialSum n : ℝ) *
            (((n : ℝ) ^ (2 : ℕ))⁻¹ - (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by
      simpa [div_eq_mul_inv, totientPartialSum_def] using habel
    have hdiff_nonneg : ∀ n ∈ Finset.Icc 1 (N - 1),
        0 ≤ (((n : ℝ) ^ (2 : ℕ))⁻¹ - (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnpos : (0 : ℝ) < (n : ℝ) ^ (2 : ℕ) := by positivity
      have hsq : (n : ℝ) ^ (2 : ℕ) ≤ ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
        exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) 2
      exact sub_nonneg.mpr (inv_anti₀ hnpos hsq)
    have htail : ∑ n ∈ Finset.Icc N₁ (N - 1), (totientPartialSum n : ℝ) *
          (((n : ℝ) ^ (2 : ℕ))⁻¹ - (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) ≤
        ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ (2 : ℕ) := by
      rw [hsum_eq]
      have h0 : 0 ≤ (totientPartialSum N : ℝ) * ((N : ℝ) ^ (2 : ℕ))⁻¹ := by positivity
      have hsub : Finset.Icc N₁ (N - 1) ⊆ Finset.Icc 1 (N - 1) :=
        Finset.Icc_subset_Icc_left (by omega)
      have hle : ∑ n ∈ Finset.Icc N₁ (N - 1), (totientPartialSum n : ℝ) *
            (((n : ℝ) ^ (2 : ℕ))⁻¹ - (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) ≤
          ∑ n ∈ Finset.Icc 1 (N - 1), (totientPartialSum n : ℝ) *
            (((n : ℝ) ^ (2 : ℕ))⁻¹ - (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦
          mul_nonneg (Nat.cast_nonneg _) (hdiff_nonneg n hn)
      linarith
    have hlower_sum : c₀ * ∑ n ∈ Finset.Icc N₁ (N - 1), ((n + 1 : ℕ) : ℝ)⁻¹ ≤
        ∑ n ∈ Finset.Icc N₁ (N - 1), (totientPartialSum n : ℝ) *
          (((n : ℝ) ^ (2 : ℕ))⁻¹ - (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn_mem := Finset.mem_Icc.mp hn
      have hn1 : 1 ≤ n := by omega
      have hTn := hT n hn_mem.1
      have hdiff_ge : c₀ * ((n + 1 : ℕ) : ℝ)⁻¹ ≤
          c₀ * (n : ℝ) ^ (2 : ℕ) *
            (((n : ℝ) ^ (2 : ℕ))⁻¹ - (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have halg : (n : ℝ) ^ (2 : ℕ) *
              (((n : ℝ) ^ (2 : ℕ))⁻¹ - (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) =
            (2 * (n : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
          have hne1 : (n : ℝ) ≠ 0 := hn_pos.ne'
          have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := hn1_pos.ne'
          field_simp [hne1, hne2]
          push_cast
          ring
        rw [mul_assoc, halg]
        refine mul_le_mul_of_nonneg_left ?_ hc₀.le
        rw [inv_eq_one_div, div_le_div_iff₀ hn1_pos (by positivity)]
        push_cast
        nlinarith
      refine hdiff_ge.trans ?_
      exact mul_le_mul_of_nonneg_right hTn
        (hdiff_nonneg n (Finset.Icc_subset_Icc_left (by omega) hn))
    have hharm_shift : ∑ n ∈ Finset.Icc N₁ (N - 1), ((n + 1 : ℕ) : ℝ)⁻¹ =
        (harmonic N : ℝ) - H₁ := by
      have hbij : ∑ n ∈ Finset.Icc N₁ (N - 1), ((n + 1 : ℕ) : ℝ)⁻¹ =
          ∑ m ∈ Finset.Icc (N₁ + 1) N, (m : ℝ)⁻¹ := by
        refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_Icc] at hn ⊢
          omega
        · intro a _ b _ hab; omega
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      have hsplit_harm : ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ =
          (∑ m ∈ Finset.Icc 1 N₁, (m : ℝ)⁻¹) + ∑ m ∈ Finset.Icc (N₁ + 1) N, (m : ℝ)⁻¹ := by
        simp_rw [← Finset.Ico_succ_right_eq_Icc]
        exact (Finset.sum_Ico_consecutive (f := fun m : ℕ ↦ (m : ℝ)⁻¹)
          (by omega : 1 ≤ N₁ + 1) (by omega : N₁ + 1 ≤ N + 1)).symm
      have hH : (harmonic N : ℝ) = ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹ := by
        rw [harmonic_eq_sum_Icc]; simp [Rat.cast_sum]
      have hH₁ : H₁ = ∑ m ∈ Finset.Icc 1 N₁, (m : ℝ)⁻¹ := by
        dsimp [H₁]; rw [harmonic_eq_sum_Icc]; simp [Rat.cast_sum]
      rw [hbij, hH, hH₁]
      linarith
    have hlog_ge_H : 2 * H₁ ≤ Real.log N := by
      have hN_exp : Real.exp (2 * H₁) ≤ (N : ℝ) := by
        have h1 : Nat.ceil (Real.exp (2 * H₁)) + 2 ≤ N := (le_max_right _ _).trans hN
        have h2 : Real.exp (2 * H₁) ≤ (Nat.ceil (Real.exp (2 * H₁)) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil (Real.exp (2 * H₁)) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (Real.exp (2 * H₁)) ≤ N)
        linarith
      calc 2 * H₁ = Real.log (Real.exp (2 * H₁)) := (Real.log_exp _).symm
        _ ≤ Real.log N := Real.log_le_log (Real.exp_pos _) hN_exp
    have hlog_le_harm : Real.log N ≤ (harmonic N : ℝ) := by
      have h1 : Real.log N ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
        refine Real.log_le_log (by positivity) ?_
        exact_mod_cast Nat.le_succ N
      exact h1.trans (log_add_one_le_harmonic N)
    calc (c₀ / 2) * Real.log N = c₀ * (Real.log N / 2) := by ring
      _ ≤ c₀ * (Real.log N - H₁) := by gcongr; linarith
      _ ≤ c₀ * ((harmonic N : ℝ) - H₁) := by gcongr
      _ = c₀ * ∑ n ∈ Finset.Icc N₁ (N - 1), ((n + 1 : ℕ) : ℝ)⁻¹ := by rw [hharm_shift]
      _ ≤ ∑ n ∈ Finset.Icc N₁ (N - 1), (totientPartialSum n : ℝ) *
            (((n : ℝ) ^ (2 : ℕ))⁻¹ - (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) := hlower_sum
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ (2 : ℕ) := htail

/-- Upper and lower polynomial bounds for `∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / n ^ α` when
`α < 2`. -/
theorem exists_sum_totient_div_rpow_of_lt {α : ℝ} (hα : α < 2) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀,
      c₁ * (N : ℝ) ^ (2 - α) ≤ ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ α ∧
        ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ α ≤ c₂ * (N : ℝ) ^ (2 - α) := by
  have hr : -1 < 1 - α := by linarith
  have hupper_all : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ α ≤
        (1 + (2 - α)⁻¹) * (N : ℝ) ^ (2 - α) := by
    intro N hN
    calc ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ α
        ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (1 - α) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hphi : (n.totient : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.totient_le n
          calc (n.totient : ℝ) / (n : ℝ) ^ α
              ≤ (n : ℝ) / (n : ℝ) ^ α := div_le_div_of_nonneg_right hphi (by positivity)
            _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ α := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ (1 - α) := (Real.rpow_sub hn_pos 1 α).symm
      _ ≤ (1 + (1 - α + 1)⁻¹) * (N : ℝ) ^ (1 - α + 1) := sum_Icc_rpow_le hr hN
      _ = (1 + (2 - α)⁻¹) * (N : ℝ) ^ (2 - α) := by ring_nf
  rcases le_or_gt 0 α with hα0 | hα0
  · obtain ⟨c₀, hc₀, N₀, hN₀, hT⟩ := exists_totientPartialSum_ge
    refine ⟨c₀, hc₀, 1 + (2 - α)⁻¹, by positivity, N₀, hN₀, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    refine ⟨?_, hupper_all N hN1⟩
    calc c₀ * (N : ℝ) ^ (2 - α)
        = c₀ * (N : ℝ) ^ 2 / (N : ℝ) ^ α := by
          rw [mul_div_assoc, ← Real.rpow_two (N : ℝ), ← Real.rpow_sub hNpos]
      _ ≤ (totientPartialSum N : ℝ) / (N : ℝ) ^ α :=
          div_le_div_of_nonneg_right (hT N hN) (by positivity)
      _ = ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (N : ℝ) ^ α := by
          rw [totientPartialSum_def, Nat.cast_sum, Finset.sum_div]
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ α := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn_mem := Finset.mem_Icc.mp hn
          have hnr : (n : ℝ) ^ α ≤ (N : ℝ) ^ α :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn_mem.2) hα0
          have hn_pos : (0 : ℝ) < (n : ℝ) ^ α := Real.rpow_pos_of_pos (by exact_mod_cast hn_mem.1) α
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn_pos hnr
  · obtain ⟨C, hC, hbound⟩ := exists_abs_totientPartialSum_sub_le
    let c₀ : ℝ := 9 / (8 * Real.pi ^ 2)
    have hc₀ : 0 < c₀ := by positivity [Real.pi_pos]
    let M : ℝ := 4 * C / c₀
    let N₀ : ℕ := max 4 (Nat.ceil (M ^ 2) + 1)
    refine ⟨c₀ * (2 : ℝ) ^ α, by positivity, 1 + (2 - α)⁻¹, by positivity, N₀,
      le_trans (by omega : 2 ≤ 4) (le_max_left _ _), fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := by omega
    have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
    refine ⟨?_, hupper_all N hN1⟩
    have hN2 : 2 ≤ N := by omega
    have hNd2 : 2 ≤ N / 2 := by omega
    have hsqrt : M ≤ Real.sqrt N :=
      le_sqrt_of_ceil_sq_le (by positivity) ((le_max_right _ _).trans hN)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN : Real.log N ≤ 2 * Real.sqrt N := log_le_two_mul_sqrt hNpos
    have hlog_half : Real.log (N / 2 : ℕ) ≤ Real.log N :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self N 2)
    have herr : C * (N : ℝ) * Real.log N + C * ((N / 2 : ℕ) : ℝ) * Real.log (N / 2 : ℕ) ≤
        c₀ * (N : ℝ) ^ 2 := by
      have hhalf_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N 2
      have hsum_err : C * (N : ℝ) * Real.log N +
            C * ((N / 2 : ℕ) : ℝ) * Real.log (N / 2 : ℕ) ≤
          2 * C * (N : ℝ) * Real.log N := by
        have h1 : C * ((N / 2 : ℕ) : ℝ) * Real.log (N / 2 : ℕ) ≤ C * (N : ℝ) * Real.log N := by
          gcongr
        linarith
      have hsqrt_sq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      calc C * (N : ℝ) * Real.log N + C * ((N / 2 : ℕ) : ℝ) * Real.log (N / 2 : ℕ)
          ≤ 2 * C * (N : ℝ) * Real.log N := hsum_err
        _ ≤ 2 * C * (N : ℝ) * (2 * Real.sqrt N) := by gcongr
        _ = (c₀ * M) * (N : ℝ) * Real.sqrt N := by
            dsimp [M]
            field_simp [hc₀.ne']
            ring
        _ ≤ (c₀ * Real.sqrt N) * (N : ℝ) * Real.sqrt N := by gcongr
        _ = c₀ * (N : ℝ) * (Real.sqrt N * Real.sqrt N) := by ring
        _ = c₀ * (N : ℝ) ^ 2 := by rw [hsqrt_sq]; ring
    have hTN := (abs_le.mp (hbound N hN2)).1
    have hTH := (abs_le.mp (hbound (N / 2) hNd2)).2
    have hNd_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
      rw [le_div_iff₀ zero_lt_two]
      exact_mod_cast Nat.div_mul_le_self N 2
    have hdiff_quad : 3 / Real.pi ^ 2 * ((N : ℝ) ^ 2 - ((N / 2 : ℕ) : ℝ) ^ 2) ≥
        2 * c₀ * (N : ℝ) ^ 2 := by
      have hsq : ((N / 2 : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) / 2) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) by positivity]
      have h1 : (N : ℝ) ^ 2 - ((N / 2 : ℕ) : ℝ) ^ 2 ≥ (3 / 4 : ℝ) * (N : ℝ) ^ 2 := by linarith
      have h2 : 3 / Real.pi ^ 2 * ((3 / 4 : ℝ) * (N : ℝ) ^ 2) = 2 * c₀ * (N : ℝ) ^ 2 := by
        dsimp [c₀]; ring
      nlinarith [show (0 : ℝ) < 3 / Real.pi ^ 2 by positivity [Real.pi_pos]]
    have hdiff_T : c₀ * (N : ℝ) ^ 2 ≤
        (totientPartialSum N : ℝ) - (totientPartialSum (N / 2) : ℝ) := by
      linarith
    have hsplit_sum : (totientPartialSum N : ℝ) - (totientPartialSum (N / 2) : ℝ) =
        ∑ n ∈ Finset.Icc (N / 2 + 1) N, (n.totient : ℝ) := by
      have h := Finset.sum_Ico_consecutive (f := fun n : ℕ ↦ (n.totient : ℝ))
        (by omega : 1 ≤ N / 2 + 1) (by omega : N / 2 + 1 ≤ N + 1)
      have hIco : ∀ a b : ℕ, Finset.Ico a (b + 1) = Finset.Icc a b := fun a b ↦ by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      simp only [hIco] at h
      rw [totientPartialSum_def, totientPartialSum_def, Nat.cast_sum, Nat.cast_sum]
      linarith
    have hsub_sum : ∑ n ∈ Finset.Icc (N / 2 + 1) N, (n.totient : ℝ) / (n : ℝ) ^ α ≤
        ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ α :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
        fun _ _ _ ↦ by positivity
    refine le_trans ?_ hsub_sum
    have hneg_alpha : 0 < -α := neg_pos.mpr hα0
    have hhalf_pos : (0 : ℝ) < (N : ℝ) / 2 := by positivity
    calc c₀ * (2 : ℝ) ^ α * (N : ℝ) ^ (2 - α)
        = c₀ * (N : ℝ) ^ 2 * ((N : ℝ) / 2) ^ (-α) := by
          rw [Real.div_rpow hNpos.le zero_le_two, Real.rpow_neg zero_le_two,
            Real.rpow_sub hNpos, Real.rpow_two, Real.rpow_neg hNpos.le]
          have h2a : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'
          have hNa : (N : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hNpos α).ne'
          field_simp [h2a, hNa]
      _ ≤ ((totientPartialSum N : ℝ) - (totientPartialSum (N / 2) : ℝ)) * ((N : ℝ) / 2) ^ (-α) :=
          mul_le_mul_of_nonneg_right hdiff_T (by positivity)
      _ = ∑ n ∈ Finset.Icc (N / 2 + 1) N, (n.totient : ℝ) * ((N : ℝ) / 2) ^ (-α) := by
          rw [hsplit_sum, Finset.sum_mul]
      _ ≤ ∑ n ∈ Finset.Icc (N / 2 + 1) N, (n.totient : ℝ) / (n : ℝ) ^ α := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn_mem := Finset.mem_Icc.mp hn
          have hhalf_le_n : (N : ℝ) / 2 ≤ (n : ℝ) := by
            rw [div_le_iff₀ zero_lt_two]
            exact_mod_cast (by omega : N ≤ n * 2)
          have hrpow_le : ((N : ℝ) / 2) ^ (-α) ≤ (n : ℝ) ^ (-α) :=
            Real.rpow_le_rpow hhalf_pos.le hhalf_le_n hneg_alpha.le
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          rw [div_eq_mul_inv (n.totient : ℝ) ((n : ℝ) ^ α), ← Real.rpow_neg hn_pos.le]
          exact mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg _)

/-- Combined upper and lower asymptotic bounds for `∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / n ^ α`
across all `α ≤ 2`. -/
theorem exists_sum_totient_div_rpow_bounds {α : ℝ} (hα : α ≤ 2) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀,
      (α = 2 → c₁ * Real.log N ≤ ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ (2 : ℝ) ∧
        ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ (2 : ℝ) ≤ c₂ * Real.log N) ∧
      (α < 2 → c₁ * (N : ℝ) ^ (2 - α) ≤ ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ α ∧
        ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ α ≤ c₂ * (N : ℝ) ^ (2 - α)) := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · obtain ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, hbound⟩ := exists_sum_totient_div_sq_bounds
    refine ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, fun N hN ↦ ⟨fun _ ↦ ?_, fun hlt ↦ absurd hlt (lt_irrefl _)⟩⟩
    simpa only [Real.rpow_two] using hbound N hN
  · obtain ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, hbound⟩ := exists_sum_totient_div_rpow_of_lt hlt
    refine ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, fun N hN ↦ ⟨fun heq ↦ absurd heq hlt.ne, fun _ ↦ ?_⟩⟩
    exact hbound N hN

end WeightedTotientSums

section TotientMulPartialSum

/-- The partial sum `∑ n ∈ Finset.Icc 1 N, (Q * n).totient` of Euler's totient along multiples
of `Q`. -/
def totientMulPartialSum (Q N : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, (Q * n).totient

/-- Definitional equality for `Nat.totientMulPartialSum`. -/
theorem totientMulPartialSum_def (Q N : ℕ) :
    totientMulPartialSum Q N = ∑ n ∈ Finset.Icc 1 N, (Q * n).totient :=
  rfl

/-- At `N = 0`, `totientMulPartialSum Q 0 = 0`. -/
@[simp, grind =]
theorem totientMulPartialSum_zero_right (Q : ℕ) : totientMulPartialSum Q 0 = 0 := by
  simp [totientMulPartialSum_def]

/-- At `Q = 0`, `totientMulPartialSum 0 N = 0`. -/
@[simp, grind =]
theorem totientMulPartialSum_zero_left (N : ℕ) : totientMulPartialSum 0 N = 0 := by
  simp [totientMulPartialSum_def]

/-- At `Q = 1`, `totientMulPartialSum 1 N` reduces to `totientPartialSum N`. -/
@[simp, grind =]
theorem totientMulPartialSum_one_left (N : ℕ) :
    totientMulPartialSum 1 N = totientPartialSum N := by
  simp [totientMulPartialSum_def, totientPartialSum_def]

/-- Step recurrence for `Nat.totientMulPartialSum`. -/
theorem totientMulPartialSum_succ (Q N : ℕ) :
    totientMulPartialSum Q (N + 1) = totientMulPartialSum Q N + (Q * (N + 1)).totient := by
  rw [totientMulPartialSum_def, totientMulPartialSum_def, Finset.sum_Icc_succ_top (by omega)]

/-- Super-multiplicative lower comparison
`Q.totient * totientPartialSum N ≤ totientMulPartialSum Q N`. -/
theorem totient_mul_totientPartialSum_le (Q N : ℕ) :
    Q.totient * totientPartialSum N ≤ totientMulPartialSum Q N := by
  rw [totientPartialSum_def, totientMulPartialSum_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ ↦ Nat.totient_super_multiplicative Q n

/-- Symmetric pairing identity for integers coprime to `Q ≥ 2` in `[1, k * Q - 1]`:
`2 * ∑ n ∈ (Finset.Icc 1 (k * Q - 1)).filter (Nat.Coprime Q), n = Q * Q.totient * k ^ 2`. -/
theorem two_mul_sum_coprime_Icc {Q : ℕ} (hQ : 2 ≤ Q) (k : ℕ) :
    2 * ∑ n ∈ (Finset.Icc 1 (k * Q - 1)).filter (Nat.Coprime Q), n =
      Q * Q.totient * k ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hQpos : 0 < Q := by omega
    have hkQ_pos : 0 < k * Q := Nat.mul_pos (Nat.pos_of_ne_zero hk0) hQpos
    let S := (Finset.Icc 1 (k * Q - 1)).filter (Nat.Coprime Q)
    have hcop_symm : ∀ {n : ℕ}, 1 ≤ n ∧ n ≤ k * Q - 1 →
        (Q.Coprime (k * Q - n) ↔ Q.Coprime n) := by
      intro n hn
      have hn_le : n ≤ k * Q := hn.2.trans (Nat.sub_le _ _)
      have h1 : Q ∣ k * Q := dvd_mul_left Q k
      have hadd : Q.gcd (k * Q - n) = Q.gcd n := by
        rw [Nat.gcd_comm Q (k * Q - n), Nat.gcd_comm Q n]
        refine Nat.dvd_antisymm ?_ ?_
        · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
          have hdvd : (k * Q - n).gcd Q ∣ Q := Nat.gcd_dvd_right _ _
          have hsub := Nat.dvd_sub (hdvd.trans h1) (Nat.gcd_dvd_left _ _)
          rwa [Nat.sub_sub_self hn_le] at hsub
        · exact Nat.dvd_gcd (Nat.dvd_sub ((Nat.gcd_dvd_right _ _).trans h1)
            (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
      simp [Nat.Coprime, hadd]
    have hflip : ∑ n ∈ S, n = ∑ n ∈ S, (k * Q - n) := by
      refine Finset.sum_bij (fun n _ ↦ k * Q - n) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        refine ⟨⟨by omega, by omega⟩, (hcop_symm hn.1).mpr hn.2⟩
      · intro a ha b hb hab
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at ha hb
        omega
      · intro m hm
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
        refine ⟨k * Q - m, ?_, by omega⟩
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, (hcop_symm hm.1).mpr hm.2⟩
      · intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
        omega
    have h2sum : 2 * ∑ n ∈ S, n = S.card * (k * Q) := by
      calc 2 * ∑ n ∈ S, n = ∑ n ∈ S, n + ∑ n ∈ S, (k * Q - n) := by
            rw [two_mul, hflip]
        _ = ∑ n ∈ S, (n + (k * Q - n)) := (Finset.sum_add_distrib).symm
        _ = ∑ _n ∈ S, k * Q := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hn_le : n ≤ k * Q :=
              ((Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans (Nat.sub_le _ _)
            omega
        _ = S.card * (k * Q) := by simp
    have hS_eq : S = (Finset.Ico 0 (k * Q)).filter (Nat.Coprime Q) := by
      ext n
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨_, hn2⟩, hcop⟩
        exact ⟨⟨Nat.zero_le n, by omega⟩, hcop⟩
      · rintro ⟨⟨_, hn2⟩, hcop⟩
        have hn0 : n ≠ 0 := by
          rintro rfl
          simp only [Nat.coprime_zero_right] at hcop
          omega
        exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hn0, by omega⟩, hcop⟩
    have hcard : S.card = k * Q.totient := by
      rw [hS_eq]
      clear hflip h2sum hS_eq hcop_symm hk0 hkQ_pos
      induction k with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Ico 0 ((k + 1) * Q) =
            Finset.Ico 0 (k * Q) ∪ Finset.Ico (k * Q) ((k + 1) * Q) := by
          rw [Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.mul_le_mul_right Q (Nat.le_succ k))]
        have hdisj : Disjoint (Finset.Ico 0 (k * Q)) (Finset.Ico (k * Q) ((k + 1) * Q)) :=
          Finset.Ico_disjoint_Ico_consecutive 0 (k * Q) ((k + 1) * Q)
        rw [hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
            (Finset.filter_subset _ _)), ih]
        have hblock : ((Finset.Ico (k * Q) ((k + 1) * Q)).filter (Nat.Coprime Q)).card =
            Q.totient := by
          have hadd : (k + 1) * Q = k * Q + Q := by ring
          rw [hadd]
          exact Nat.filter_coprime_Ico_eq_totient Q (k * Q)
        rw [hblock, Nat.add_one_mul]
    rw [h2sum, hcard]
    ring

/-- Quadratic upper bound `totientMulPartialSum Q N ≤ Q * N ^ 2`. -/
theorem totientMulPartialSum_le (Q N : ℕ) : totientMulPartialSum Q N ≤ Q * N ^ 2 := by
  rw [totientMulPartialSum_def]
  calc ∑ n ∈ Finset.Icc 1 N, (Q * n).totient
      ≤ ∑ _n ∈ Finset.Icc 1 N, Q * N := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        exact (Nat.totient_le (Q * n)).trans (Nat.mul_le_mul_left Q (Finset.mem_Icc.mp hn).2)
    _ = Q * N ^ 2 := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
        ring

/-- Quadratic lower bound with `N log N` error for `totientMulPartialSum Q N` when `1 ≤ Q`. -/
theorem exists_totientMulPartialSum_ge {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ c > 0, ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      c * (N : ℝ) ^ 2 - C * (N : ℝ) * Real.log N ≤ (totientMulPartialSum Q N : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_totientPartialSum_sub_le
  have hQphi : 0 < (Q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hQ
  refine ⟨(Q.totient : ℝ) * (3 / Real.pi ^ 2), by positivity [Real.pi_pos],
    (Q.totient : ℝ) * C, by positivity, fun N hN ↦ ?_⟩
  have hsuper : (Q.totient : ℝ) * (totientPartialSum N : ℝ) ≤ (totientMulPartialSum Q N : ℝ) := by
    exact_mod_cast totient_mul_totientPartialSum_le Q N
  have hTN := (abs_le.mp (hbound N hN)).1
  calc (Q.totient : ℝ) * (3 / Real.pi ^ 2) * (N : ℝ) ^ 2 -
        (Q.totient : ℝ) * C * (N : ℝ) * Real.log N
      = (Q.totient : ℝ) * (3 / Real.pi ^ 2 * (N : ℝ) ^ 2 - C * (N : ℝ) * Real.log N) := by ring
    _ ≤ (Q.totient : ℝ) * (totientPartialSum N : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) hQphi.le
    _ ≤ (totientMulPartialSum Q N : ℝ) := hsuper

/-- Upper and lower logarithmic bounds for `∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / n ^ 2`
when `1 ≤ Q`. -/
theorem exists_sum_totient_mul_div_sq_bounds {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀,
      c₁ * Real.log N ≤ ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ (2 : ℕ) ∧
        ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ (2 : ℕ) ≤ c₂ * Real.log N := by
  obtain ⟨c₁, hc₁, _, _, N₀, hN₀, hbound⟩ := exists_sum_totient_div_sq_bounds
  have hQphi : 0 < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Q.totient : ℝ) * c₁, by positivity, (Q : ℝ) * ((Real.log 2)⁻¹ + 1),
    by positivity, N₀, hN₀, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := hN₀.trans hN
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have hlower : (Q.totient : ℝ) * c₁ * Real.log N ≤
      ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ (2 : ℕ) := by
    calc (Q.totient : ℝ) * c₁ * Real.log N
        = (Q.totient : ℝ) * (c₁ * Real.log N) := by ring
      _ ≤ (Q.totient : ℝ) * ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_left (hbound N hN).1 hQphi.le
      _ = ∑ n ∈ Finset.Icc 1 N, (Q.totient : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ (2 : ℕ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ (2 : ℕ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.totient_super_multiplicative Q n
  have hupper : ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ (2 : ℕ) ≤
      (Q : ℝ) * ((Real.log 2)⁻¹ + 1) * Real.log N := by
    calc ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ (2 : ℕ)
        ≤ ∑ n ∈ Finset.Icc 1 N, (Q : ℝ) * (n : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hphi : ((Q * n).totient : ℝ) ≤ (Q : ℝ) * (n : ℝ) := by
            exact_mod_cast Nat.totient_le (Q * n)
          calc ((Q * n).totient : ℝ) / (n : ℝ) ^ (2 : ℕ)
              ≤ (Q : ℝ) * (n : ℝ) / (n : ℝ) ^ (2 : ℕ) :=
                div_le_div_of_nonneg_right hphi (by positivity)
            _ = (Q : ℝ) * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
      _ = (Q : ℝ) * (harmonic N : ℝ) := by
          rw [← Finset.mul_sum, harmonic_eq_sum_Icc]; simp [Rat.cast_sum]
      _ ≤ (Q : ℝ) * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hQpos.le
      _ ≤ (Q : ℝ) * ((Real.log 2)⁻¹ * Real.log N + Real.log N) := by
          gcongr
          rw [← div_eq_inv_mul, one_le_div hlog2]
          exact hlogN
      _ = (Q : ℝ) * ((Real.log 2)⁻¹ + 1) * Real.log N := by ring
  exact ⟨hlower, hupper⟩

/-- Upper and lower polynomial bounds for
`∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / n ^ α` when `1 ≤ Q` and `α < 2`. -/
theorem exists_sum_totient_mul_div_rpow_of_lt {Q : ℕ} (hQ : 1 ≤ Q) {α : ℝ} (hα : α < 2) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀,
      c₁ * (N : ℝ) ^ (2 - α) ≤ ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ α ∧
        ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ α ≤ c₂ * (N : ℝ) ^ (2 - α) := by
  obtain ⟨c₁, hc₁, _, _, N₀, hN₀, hbound⟩ := exists_sum_totient_div_rpow_of_lt hα
  have hQphi : 0 < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hr : -1 < 1 - α := by linarith
  refine ⟨(Q.totient : ℝ) * c₁, by positivity, (Q : ℝ) * (1 + (2 - α)⁻¹),
    by positivity, N₀, hN₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hlower : (Q.totient : ℝ) * c₁ * (N : ℝ) ^ (2 - α) ≤
      ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ α := by
    calc (Q.totient : ℝ) * c₁ * (N : ℝ) ^ (2 - α)
        = (Q.totient : ℝ) * (c₁ * (N : ℝ) ^ (2 - α)) := by ring
      _ ≤ (Q.totient : ℝ) * ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) ^ α :=
          mul_le_mul_of_nonneg_left (hbound N hN).1 hQphi.le
      _ = ∑ n ∈ Finset.Icc 1 N, (Q.totient : ℝ) * (n.totient : ℝ) / (n : ℝ) ^ α := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ α := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.totient_super_multiplicative Q n
  have hupper : ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ α ≤
      (Q : ℝ) * (1 + (2 - α)⁻¹) * (N : ℝ) ^ (2 - α) := by
    calc ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ α
        ≤ ∑ n ∈ Finset.Icc 1 N, (Q : ℝ) * (n : ℝ) ^ (1 - α) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hphi : ((Q * n).totient : ℝ) ≤ (Q : ℝ) * (n : ℝ) := by
            exact_mod_cast Nat.totient_le (Q * n)
          calc ((Q * n).totient : ℝ) / (n : ℝ) ^ α
              ≤ (Q : ℝ) * (n : ℝ) / (n : ℝ) ^ α :=
                div_le_div_of_nonneg_right hphi (by positivity)
            _ = (Q : ℝ) * ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ α) := by
                rw [Real.rpow_one]; ring
            _ = (Q : ℝ) * (n : ℝ) ^ (1 - α) := by rw [Real.rpow_sub hn_pos 1 α]
      _ = (Q : ℝ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (1 - α) := (Finset.mul_sum _ _ _).symm
      _ ≤ (Q : ℝ) * ((1 + (1 - α + 1)⁻¹) * (N : ℝ) ^ (1 - α + 1)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_le hr hN1) hQpos.le
      _ = (Q : ℝ) * (1 + (2 - α)⁻¹) * (N : ℝ) ^ (2 - α) := by ring_nf
  exact ⟨hlower, hupper⟩

/-- Combined upper and lower asymptotic bounds for
`∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / n ^ α` across all `1 ≤ Q` and `α ≤ 2`. -/
theorem exists_sum_totient_mul_div_rpow_bounds {Q : ℕ} (hQ : 1 ≤ Q) {α : ℝ} (hα : α ≤ 2) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀,
      (α = 2 → c₁ * Real.log N ≤ ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ (2 : ℝ) ∧
        ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ (2 : ℝ) ≤ c₂ * Real.log N) ∧
      (α < 2 → c₁ * (N : ℝ) ^ (2 - α) ≤ ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ α ∧
        ∑ n ∈ Finset.Icc 1 N, ((Q * n).totient : ℝ) / (n : ℝ) ^ α ≤ c₂ * (N : ℝ) ^ (2 - α)) := by
  rcases eq_or_lt_of_le hα with rfl | hlt
  · obtain ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, hbound⟩ := exists_sum_totient_mul_div_sq_bounds hQ
    refine ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, fun N hN ↦ ⟨fun _ ↦ ?_, fun hlt ↦ absurd hlt (lt_irrefl _)⟩⟩
    simpa only [Real.rpow_two] using hbound N hN
  · obtain ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, hbound⟩ := exists_sum_totient_mul_div_rpow_of_lt hQ hlt
    refine ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀, fun N hN ↦ ⟨fun heq ↦ absurd heq hlt.ne, fun _ ↦ ?_⟩⟩
    exact hbound N hN

end TotientMulPartialSum

section Witnesses

/-- Concrete evaluation `totientPartialSum 4 = 6`. -/
theorem totientPartialSum_four : totientPartialSum 4 = 6 := by
  decide

/-- Concrete evaluation `totientMulPartialSum 2 3 = 5`. -/
theorem totientMulPartialSum_two_three : totientMulPartialSum 2 3 = 5 := by
  decide

/-- Sharpness witness for `2 ≤ N` in `exists_abs_totientPartialSum_sub_le`: at `N = 1`, the error
`C * 1 * log 1 = 0` fails to bound `|1 - 3 / π ^ 2| > 0`. -/
theorem not_abs_totientPartialSum_sub_le_at_one (C : ℝ) :
    ¬ |(totientPartialSum 1 : ℝ) - 3 / Real.pi ^ 2 * (1 : ℝ) ^ 2| ≤
      C * (1 : ℝ) * Real.log 1 := by
  simp only [totientPartialSum_one, Nat.cast_one, one_pow, mul_one, Real.log_one, mul_zero]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpos : 0 < 1 - 3 / Real.pi ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  rw [abs_of_pos hpos]
  linarith

/-- Sharpness witness for `2 ≤ Q` in `two_mul_sum_coprime_Icc`: at `Q = 1` and `k = 1`, the left
side is `0` while `Q * Q.totient * k ^ 2 = 1`. -/
theorem not_two_mul_sum_coprime_Icc_at_one :
    2 * ∑ n ∈ (Finset.Icc 1 (1 * 1 - 1)).filter (Nat.Coprime 1), n ≠
      1 * (1 : ℕ).totient * 1 ^ 2 := by
  decide

/-- Sharpness witness for `1 ≤ Q` in `exists_totientMulPartialSum_ge`: at `Q = 0`, the partial sum
vanishes identically while `c * N ^ 2 - C * N * log N` is positive for large `N`. -/
theorem not_totientMulPartialSum_ge_at_zero (c C : ℝ) (hc : 0 < c) :
    ¬ ∀ N : ℕ, 2 ≤ N →
      c * (N : ℝ) ^ 2 - C * (N : ℝ) * Real.log N ≤ (totientMulPartialSum 0 N : ℝ) := by
  intro h
  let M : ℝ := 2 * |C| / c + 2
  let N : ℕ := max 2 (Nat.ceil (M ^ 2) + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsqrt : M ≤ Real.sqrt N := le_sqrt_of_ceil_sq_le (by positivity) (le_max_right _ _)
  have hlog : Real.log N ≤ 2 * Real.sqrt N := log_le_two_mul_sqrt hNpos
  have hlog_nonneg : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hsqrt_sq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNpos.le
  have hbound : C * (N : ℝ) * Real.log N < c * (N : ℝ) ^ 2 := by
    have hC_le : C * (N : ℝ) * Real.log N ≤ |C| * (N : ℝ) * Real.log N := by
      gcongr
      exact le_abs_self C
    have hstrict : |C| * (N : ℝ) * Real.log N < c * (N : ℝ) ^ 2 := by
      have h1 : |C| * Real.log N ≤ |C| * (2 * Real.sqrt N) :=
        mul_le_mul_of_nonneg_left hlog (abs_nonneg C)
      have h2 : |C| * (2 * Real.sqrt N) < c * (N : ℝ) := by
        have hM_gt : 2 * |C| / c < M := by dsimp [M]; linarith
        have h3 : 2 * |C| < c * Real.sqrt N := by
          calc 2 * |C| = c * (2 * |C| / c) := by field_simp [hc.ne']
            _ < c * M := mul_lt_mul_of_pos_left hM_gt hc
            _ ≤ c * Real.sqrt N := mul_le_mul_of_nonneg_left hsqrt hc.le
        have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
        calc |C| * (2 * Real.sqrt N) = (2 * |C|) * Real.sqrt N := by ring
          _ < (c * Real.sqrt N) * Real.sqrt N := mul_lt_mul_of_pos_right h3 hsqrt_pos
          _ = c * (N : ℝ) := by rw [mul_assoc, hsqrt_sq]
      calc |C| * (N : ℝ) * Real.log N = (N : ℝ) * (|C| * Real.log N) := by ring
        _ ≤ (N : ℝ) * (|C| * (2 * Real.sqrt N)) := mul_le_mul_of_nonneg_left h1 hNpos.le
        _ < (N : ℝ) * (c * (N : ℝ)) := mul_lt_mul_of_pos_left h2 hNpos
        _ = c * (N : ℝ) ^ 2 := by ring
    linarith
  have hN := h N hN2
  simp only [totientMulPartialSum_zero_left, Nat.cast_zero] at hN
  linarith

end Witnesses

end Nat
