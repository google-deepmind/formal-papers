module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

import PaperLib.NumberTheory.Transcendental.Baker
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Periodic Harmonic Sums and the Fourier–Logarithm Evaluation

This module develops the analytic and transcendence foundations for ordered periodic harmonic
series $\sum_{n=1}^{\infty} f(n)/n$, where $f : \mathbb{N} \to \mathbb{C}$ is periodic of period
$q$ and has mean zero over a full period. Grouping terms into blocks of length $q$ yields an
absolutely convergent series and proves conditional convergence of the ordered partial sums.
Combining Dirichlet's test on the unit circle with Abel's limit theorem evaluates
$\sum_{n=1}^{\infty} z^n / n = -\log(1 - z)$ for every $z \in \mathbb{C}$ with $\|z\| = 1$ and
$z \neq 1$. Finite Fourier inversion on $\mathbb{Z}/q\mathbb{Z}$ then expresses every mean-zero
periodic harmonic sum as an explicit linear combination of principal logarithms
$\log(1 - \zeta_q^j)$ ($1 \le j < q$), yielding the Baker zero-or-transcendental dichotomy for
algebraic-valued periodic functions and a Galois-invariance principle for vanishing linear forms in
`TauCeti.algebraicLogs`.

## Main declarations

- `PaperLib.NumberTheory.HasOrderedHarmonicSum`, `PaperLib.NumberTheory.periodicHarmonicSum`:
  ordered partial-sum convergence and value of $\sum_{n=1}^{\infty} f(n)/n$, together with
  linearity, congruence, and block-summation theorems
  (`PaperLib.NumberTheory.summable_periodic_block`,
  `PaperLib.NumberTheory.hasOrderedHarmonicSum_of_periodic`,
  `PaperLib.NumberTheory.periodicHarmonicSum_eq_tsum_block`).
- `PaperLib.NumberTheory.stdRootOfUnity`: the standard primitive $q$-th root of unity
  $\zeta_q = \exp(2\pi i / q)$, with primitivity, unit norm, slit-plane membership for
  $1 - \zeta_q^j$, algebraicity, and membership of $\log(1 - \zeta_q^j)$ in
  `TauCeti.algebraicLogs`.
- `PaperLib.NumberTheory.hasOrderedHarmonicSum_pow_unitCircle`: evaluation
  $\sum_{n=1}^{\infty} z^n / n = -\log(1 - z)$ for $\|z\| = 1$, $z \neq 1$.
- `PaperLib.NumberTheory.periodicHarmonicSum_eq_fourier_log`: finite Fourier–logarithm formula
  expressing `periodicHarmonicSum f` as a linear combination of $\log(1 - \zeta_q^j)$.
- `PaperLib.NumberTheory.eq_zero_or_transcendental_periodicHarmonicSum`: Baker
  zero-or-transcendental dichotomy for mean-zero periodic harmonic sums with algebraic values.
- `PaperLib.NumberTheory.sum_algHom_mul_eq_zero_of_sum_mul_eq_zero`: Galois invariance of
  vanishing linear forms in `TauCeti.algebraicLogs`.
- `PaperLib.NumberTheory.periodicHarmonicSum_alternating`,
  `PaperLib.NumberTheory.transcendental_periodicHarmonicSum_alternating`: concrete evaluation and
  transcendence of the alternating harmonic series $\sum_{n=1}^{\infty} (-1)^{n-1}/n = \log 2$.

## References

* Pingzhi Yuan, Juan Li, *On the transcendence of some infinite sums*, arXiv:0909.2387 (2009)
  (source licensed under CC BY 3.0).
-/

public section

open Filter
open scoped Topology

namespace PaperLib.NumberTheory

/-! ### Ordered Harmonic Sums and Periodic Block Summation -/

/-- The predicate that the ordered partial sums $\sum_{n=1}^{N} f(n)/n$ converge to `S` as
$N \to \infty$. -/
def HasOrderedHarmonicSum (f : ℕ → ℂ) (S : ℂ) : Prop :=
  Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n / (n : ℂ)) atTop (𝓝 S)

/-- Definitional characterization of `HasOrderedHarmonicSum`. -/
theorem hasOrderedHarmonicSum_def (f : ℕ → ℂ) (S : ℂ) :
    HasOrderedHarmonicSum f S ↔
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n / (n : ℂ)) atTop (𝓝 S) :=
  Iff.rfl

/-- Uniqueness of the ordered harmonic sum limit. -/
theorem HasOrderedHarmonicSum.unique {f : ℕ → ℂ} {S₁ S₂ : ℂ}
    (h₁ : HasOrderedHarmonicSum f S₁) (h₂ : HasOrderedHarmonicSum f S₂) : S₁ = S₂ :=
  tendsto_nhds_unique h₁ h₂

/-- The identically zero function has ordered harmonic sum `0`. -/
theorem hasOrderedHarmonicSum_zero : HasOrderedHarmonicSum (fun _ ↦ (0 : ℂ)) 0 := by
  rw [hasOrderedHarmonicSum_def]
  simp

/-- Pointwise addition preserves ordered harmonic sums. -/
theorem HasOrderedHarmonicSum.add {f g : ℕ → ℂ} {S T : ℂ}
    (hf : HasOrderedHarmonicSum f S) (hg : HasOrderedHarmonicSum g T) :
    HasOrderedHarmonicSum (fun n ↦ f n + g n) (S + T) := by
  rw [hasOrderedHarmonicSum_def] at hf hg ⊢
  convert hf.add hg using 1
  ext N
  simp only [add_div, Finset.sum_add_distrib]

/-- Pointwise subtraction preserves ordered harmonic sums. -/
theorem HasOrderedHarmonicSum.sub {f g : ℕ → ℂ} {S T : ℂ}
    (hf : HasOrderedHarmonicSum f S) (hg : HasOrderedHarmonicSum g T) :
    HasOrderedHarmonicSum (fun n ↦ f n - g n) (S - T) := by
  rw [hasOrderedHarmonicSum_def] at hf hg ⊢
  convert hf.sub hg using 1
  ext N
  simp only [sub_div, Finset.sum_sub_distrib]

/-- Pointwise negation preserves ordered harmonic sums. -/
theorem HasOrderedHarmonicSum.neg {f : ℕ → ℂ} {S : ℂ}
    (hf : HasOrderedHarmonicSum f S) :
    HasOrderedHarmonicSum (fun n ↦ -f n) (-S) := by
  rw [hasOrderedHarmonicSum_def] at hf ⊢
  convert hf.neg using 1
  ext N
  simp only [neg_div, Finset.sum_neg_distrib]

/-- Left scalar multiplication preserves ordered harmonic sums. -/
theorem HasOrderedHarmonicSum.const_mul {f : ℕ → ℂ} {S : ℂ}
    (hf : HasOrderedHarmonicSum f S) (c : ℂ) :
    HasOrderedHarmonicSum (fun n ↦ c * f n) (c * S) := by
  rw [hasOrderedHarmonicSum_def] at hf ⊢
  convert hf.const_mul c using 1
  ext N
  simp only [mul_div_assoc, Finset.mul_sum]

/-- Finite sums preserve ordered harmonic sums. -/
theorem hasOrderedHarmonicSum_sum {ι : Type*} {s : Finset ι} {f : ι → ℕ → ℂ} {S : ι → ℂ}
    (hf : ∀ i ∈ s, HasOrderedHarmonicSum (f i) (S i)) :
    HasOrderedHarmonicSum (fun n ↦ ∑ i ∈ s, f i n) (∑ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasOrderedHarmonicSum_zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Congruence of `HasOrderedHarmonicSum` for functions agreeing on all positive integers. -/
theorem HasOrderedHarmonicSum.congr {f g : ℕ → ℂ} {S : ℂ}
    (hf : HasOrderedHarmonicSum f S) (hfg : ∀ n, 1 ≤ n → f n = g n) :
    HasOrderedHarmonicSum g S := by
  rw [hasOrderedHarmonicSum_def] at hf ⊢
  refine hf.congr fun N ↦ Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hfg n (Finset.mem_Icc.mp hn).1]

/-- The value of the ordered harmonic series $\sum_{n=1}^{\infty} f(n)/n$, defined as the limit
of the ordered partial sums $\sum_{n=1}^{N} f(n)/n$ as $N \to \infty$. -/
noncomputable def periodicHarmonicSum (f : ℕ → ℂ) : ℂ :=
  limUnder atTop (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n / (n : ℂ))

/-- Definitional unfolding of `periodicHarmonicSum`. -/
theorem periodicHarmonicSum_def (f : ℕ → ℂ) :
    periodicHarmonicSum f =
      limUnder atTop (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n / (n : ℂ)) := by
  rfl

/-- If `f` has ordered harmonic sum `S`, then `periodicHarmonicSum f = S`. -/
theorem HasOrderedHarmonicSum.periodicHarmonicSum_eq {f : ℕ → ℂ} {S : ℂ}
    (hf : HasOrderedHarmonicSum f S) : periodicHarmonicSum f = S :=
  hf.limUnder_eq

/-- The ordered harmonic sum of the zero function is `0`. -/
@[simp]
theorem periodicHarmonicSum_zero : periodicHarmonicSum (fun _ ↦ (0 : ℂ)) = 0 :=
  hasOrderedHarmonicSum_zero.periodicHarmonicSum_eq

/-- Two functions agreeing on all positive integers have the same `periodicHarmonicSum`. -/
theorem periodicHarmonicSum_congr {f g : ℕ → ℂ} (hfg : ∀ n, 1 ≤ n → f n = g n) :
    periodicHarmonicSum f = periodicHarmonicSum g := by
  rw [periodicHarmonicSum_def, periodicHarmonicSum_def]
  congr 1
  ext N
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hfg n (Finset.mem_Icc.mp hn).1]

private lemma periodic_mul_add {q : ℕ} {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n) :
    ∀ m r : ℕ, f (q * m + r) = f r := by
  intro m r
  induction m with
  | zero => simp
  | succ m ih =>
    have hidx : q * (m + 1) + r = (q * m + r) + q := by ring
    rw [hidx, hper, ih]

private lemma sum_Icc_mul_eq_sum_range_blocks (g : ℕ → ℂ) (q N : ℕ) :
    ∑ m ∈ Finset.Icc 1 (q * N), g m =
      ∑ n ∈ Finset.range N, ∑ r ∈ Finset.Icc 1 q, g (q * n + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hmul : q * (N + 1) = q * N + q := by ring
    rw [hmul]
    have hdisj : Disjoint (Finset.Icc 1 (q * N)) (Finset.Icc (q * N + 1) (q * N + q)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_Icc.mp hx1).2
      have h2 := (Finset.mem_Icc.mp hx2).1
      omega
    have hunion :
        Finset.Icc 1 (q * N + q) =
          Finset.Icc 1 (q * N) ∪ Finset.Icc (q * N + 1) (q * N + q) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    refine (Finset.sum_nbij (fun r ↦ q * N + r) ?_ ?_ ?_ ?_).symm
    · intro r hr
      simp only [Finset.mem_Icc] at hr ⊢
      omega
    · intro a _ b _ hab
      dsimp only at hab
      omega
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_Icc] at hy
      exact ⟨y - q * N, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
    · intro _ _
      rfl

private lemma sum_Icc_eq_blocks_add_rem (g : ℕ → ℂ) (q M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, g m =
      (∑ n ∈ Finset.range (M / q), ∑ r ∈ Finset.Icc 1 q, g (q * n + r)) +
        ∑ r ∈ Finset.Icc 1 (M % q), g (q * (M / q) + r) := by
  have hdiv : q * (M / q) + M % q = M := Nat.div_add_mod M q
  have hdisj : Disjoint (Finset.Icc 1 (q * (M / q))) (Finset.Icc (q * (M / q) + 1) M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_Icc.mp hx1).2
    have h2 := (Finset.mem_Icc.mp hx2).1
    omega
  have hunion : Finset.Icc 1 M = Finset.Icc 1 (q * (M / q)) ∪ Finset.Icc (q * (M / q) + 1) M := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [hunion, Finset.sum_union hdisj, sum_Icc_mul_eq_sum_range_blocks]
  congr 1
  refine (Finset.sum_nbij (fun r ↦ q * (M / q) + r) ?_ ?_ ?_ ?_).symm
  · intro r hr
    simp only [Finset.mem_Icc] at hr ⊢
    omega
  · intro a _ b _ hab
    dsimp only at hab
    omega
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_Icc] at hy
    exact ⟨y - q * (M / q), Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)),
      by dsimp only; omega⟩
  · intro _ _
    rfl

/-- Grouping a mean-zero sequence over blocks of length `q` produces an absolutely summable series
of blocks `n ↦ ∑ r ∈ Icc 1 q, f r / (q * n + r)`, because cancellation against `(q * n + q)⁻¹`
yields $O((n + 1)^{-2})$ decay. -/
theorem summable_periodic_block {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) :
    Summable (fun n : ℕ ↦ ∑ r ∈ Finset.Icc 1 q, f r / ((q * n + r : ℕ) : ℂ)) := by
  let C : ℝ := (∑ r ∈ Finset.Icc 1 q, ‖f r‖) * (q : ℝ)
  have hinv_sq : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ C * ((n + 1 : ℝ) ^ 2)⁻¹)
    (hinv_sq.mul_left C) fun n ↦ ?_
  have hzero :
      ∑ r ∈ Finset.Icc 1 q, f r / ((q * n + q : ℕ) : ℂ) = 0 := by
    rw [← Finset.sum_div, hsum, zero_div]
  have hdiff :
      ∑ r ∈ Finset.Icc 1 q, f r / ((q * n + r : ℕ) : ℂ) =
        ∑ r ∈ Finset.Icc 1 q,
          f r * ((((q * n + r : ℕ) : ℂ))⁻¹ - (((q * n + q : ℕ) : ℂ))⁻¹) := by
    rw [← sub_zero (∑ r ∈ Finset.Icc 1 q, f r / ((q * n + r : ℕ) : ℂ)), ← hzero,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hdiff]
  calc
    ‖∑ r ∈ Finset.Icc 1 q,
        f r * ((((q * n + r : ℕ) : ℂ))⁻¹ - (((q * n + q : ℕ) : ℂ))⁻¹)‖
      ≤ ∑ r ∈ Finset.Icc 1 q,
          ‖f r * ((((q * n + r : ℕ) : ℂ))⁻¹ - (((q * n + q : ℕ) : ℂ))⁻¹)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 q, ‖f r‖ * ((q : ℝ) * ((n + 1 : ℝ) ^ 2)⁻¹) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrq : r ≤ q := (Finset.mem_Icc.mp hr).2
        have hnr_pos : (0 : ℝ) < (q * n + r : ℕ) := by
          exact_mod_cast (by positivity : 0 < q * n + r)
        have hnq_pos : (0 : ℝ) < (q * n + q : ℕ) := by
          exact_mod_cast (by positivity : 0 < q * n + q)
        have hnr_ge : (n + 1 : ℝ) ≤ (q * n + r : ℕ) := by
          have hnat : n + 1 ≤ q * n + r := by nlinarith
          exact_mod_cast hnat
        have hnq_ge : (n + 1 : ℝ) ≤ (q * n + q : ℕ) := by
          have hnat : n + 1 ≤ q * n + q := by nlinarith
          exact_mod_cast hnat
        have hsub_eq :
            (((q * n + r : ℕ) : ℂ))⁻¹ - (((q * n + q : ℕ) : ℂ))⁻¹ =
              ((((q : ℝ) - (r : ℝ)) /
                (((q * n + r : ℕ) : ℝ) * ((q * n + q : ℕ) : ℝ)) : ℝ) : ℂ) := by
          have h1 : (((q * n + r : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hnr_pos.ne'
          have h2 : (((q * n + q : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hnq_pos.ne'
          rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
            Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_natCast]
          rw [inv_sub_inv h1 h2]
          congr 1
          push_cast
          ring
        rw [norm_mul, hsub_eq, Complex.norm_real, Real.norm_of_nonneg]
        · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [div_eq_mul_inv]
          have hnum : (q : ℝ) - (r : ℝ) ≤ (q : ℝ) := by linarith
          have hden : (n + 1 : ℝ) ^ 2 ≤ ((q * n + r : ℕ) : ℝ) * ((q * n + q : ℕ) : ℝ) := by
            rw [sq]
            exact mul_le_mul hnr_ge hnq_ge (by positivity) (by positivity)
          have hinv : (((q * n + r : ℕ) : ℝ) * ((q * n + q : ℕ) : ℝ))⁻¹ ≤
              ((n + 1 : ℝ) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) hden
          exact mul_le_mul hnum hinv (by positivity) (by positivity)
        · have hrqR : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq
          exact div_nonneg (sub_nonneg.mpr hrqR) (mul_nonneg hnr_pos.le hnq_pos.le)
    _ = C * ((n + 1 : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.sum_mul, ← mul_assoc]

/-- Every mean-zero periodic sequence `f` of period `q > 0` has an ordered harmonic sum equal to
the infinite sum of its period-$q$ blocks. -/
theorem hasOrderedHarmonicSum_of_periodic {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) :
    HasOrderedHarmonicSum f (∑' n : ℕ, ∑ r ∈ Finset.Icc 1 q, f r / ((q * n + r : ℕ) : ℂ)) := by
  rw [hasOrderedHarmonicSum_def]
  let block : ℕ → ℂ := fun n ↦ ∑ r ∈ Finset.Icc 1 q, f r / ((q * n + r : ℕ) : ℂ)
  have hblocks : Summable block := summable_periodic_block hq hsum
  have hdiv_tendsto : Tendsto (fun M : ℕ ↦ M / q) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨q * b, fun M hM ↦ (Nat.le_div_iff_mul_le hq).mpr (by simpa [mul_comm] using hM)⟩
  have hmain :
      Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M / q), block n) atTop (𝓝 (∑' n, block n)) :=
    hblocks.hasSum.tendsto_sum_nat.comp hdiv_tendsto
  let B : ℝ := ∑ r ∈ Finset.Icc 1 q, ‖f r‖
  have hrem_zero :
      Tendsto
        (fun M : ℕ ↦ ∑ r ∈ Finset.Icc 1 (M % q),
          f (q * (M / q) + r) / ((q * (M / q) + r : ℕ) : ℂ))
        atTop (𝓝 0) := by
    have hbound_zero : Tendsto (fun M : ℕ ↦ B / ((q * (M / q) + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hden : Tendsto (fun M : ℕ ↦ ((q * (M / q) + 1 : ℕ) : ℝ)) atTop atTop := by
        refine tendsto_natCast_atTop_atTop.comp ?_
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hdiv_tendsto b
        exact ⟨N, fun M hM ↦ by have := hN M hM; nlinarith⟩
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul B
    refine squeeze_zero_norm (fun M ↦ ?_) hbound_zero
    calc
      ‖∑ r ∈ Finset.Icc 1 (M % q), f (q * (M / q) + r) / ((q * (M / q) + r : ℕ) : ℂ)‖
        ≤ ∑ r ∈ Finset.Icc 1 (M % q),
            ‖f (q * (M / q) + r) / ((q * (M / q) + r : ℕ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.Icc 1 (M % q), ‖f r‖ / ((q * (M / q) + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [periodic_mul_add hper, norm_div, Complex.norm_natCast]
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hle : ((q * (M / q) + 1 : ℕ) : ℝ) ≤ ((q * (M / q) + r : ℕ) : ℝ) := by
            exact_mod_cast (by omega : q * (M / q) + 1 ≤ q * (M / q) + r)
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hle
      _ ≤ ∑ r ∈ Finset.Icc 1 q, ‖f r‖ / ((q * (M / q) + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          exact Finset.Icc_subset_Icc_right (Nat.mod_lt M hq).le
      _ = B / ((q * (M / q) + 1 : ℕ) : ℝ) := by rw [← Finset.sum_div]
  have htot := hmain.add hrem_zero
  rw [add_zero] at htot
  refine htot.congr fun M ↦ ?_
  rw [sum_Icc_eq_blocks_add_rem (fun m ↦ f m / (m : ℂ)) q M]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [periodic_mul_add hper]

/-- Evaluation of `periodicHarmonicSum f` as the infinite block sum for a mean-zero periodic
function `f` of period `q > 0`. -/
theorem periodicHarmonicSum_eq_tsum_block {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) :
    periodicHarmonicSum f = ∑' n : ℕ, ∑ r ∈ Finset.Icc 1 q, f r / ((q * n + r : ℕ) : ℂ) :=
  (hasOrderedHarmonicSum_of_periodic hq hper hsum).periodicHarmonicSum_eq

/-- Additivity of `periodicHarmonicSum` on mean-zero periodic functions of period `q > 0`. -/
theorem periodicHarmonicSum_add {q : ℕ} (hq : 0 < q) {f g : ℕ → ℂ}
    (hf : ∀ n, f (n + q) = f n) (hg : ∀ n, g (n + q) = g n)
    (hfs : ∑ r ∈ Finset.Icc 1 q, f r = 0) (hgs : ∑ r ∈ Finset.Icc 1 q, g r = 0) :
    periodicHarmonicSum (fun n ↦ f n + g n) = periodicHarmonicSum f + periodicHarmonicSum g := by
  have h1 := hasOrderedHarmonicSum_of_periodic hq hf hfs
  have h2 := hasOrderedHarmonicSum_of_periodic hq hg hgs
  rw [h1.periodicHarmonicSum_eq, h2.periodicHarmonicSum_eq, (h1.add h2).periodicHarmonicSum_eq]

/-- Subtractivity of `periodicHarmonicSum` on mean-zero periodic functions of period `q > 0`. -/
theorem periodicHarmonicSum_sub {q : ℕ} (hq : 0 < q) {f g : ℕ → ℂ}
    (hf : ∀ n, f (n + q) = f n) (hg : ∀ n, g (n + q) = g n)
    (hfs : ∑ r ∈ Finset.Icc 1 q, f r = 0) (hgs : ∑ r ∈ Finset.Icc 1 q, g r = 0) :
    periodicHarmonicSum (fun n ↦ f n - g n) = periodicHarmonicSum f - periodicHarmonicSum g := by
  have h1 := hasOrderedHarmonicSum_of_periodic hq hf hfs
  have h2 := hasOrderedHarmonicSum_of_periodic hq hg hgs
  rw [h1.periodicHarmonicSum_eq, h2.periodicHarmonicSum_eq, (h1.sub h2).periodicHarmonicSum_eq]

/-- Scalar homogeneity of `periodicHarmonicSum` on mean-zero periodic functions of period
`q > 0`. -/
theorem periodicHarmonicSum_const_mul {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) (c : ℂ) :
    periodicHarmonicSum (fun n ↦ c * f n) = c * periodicHarmonicSum f := by
  have h := hasOrderedHarmonicSum_of_periodic hq hper hsum
  rw [h.periodicHarmonicSum_eq, (h.const_mul c).periodicHarmonicSum_eq]

/-- Negation law for `periodicHarmonicSum` on mean-zero periodic functions of period `q > 0`. -/
theorem periodicHarmonicSum_neg {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) :
    periodicHarmonicSum (fun n ↦ -f n) = -periodicHarmonicSum f := by
  have h := hasOrderedHarmonicSum_of_periodic hq hper hsum
  rw [h.periodicHarmonicSum_eq, h.neg.periodicHarmonicSum_eq]

/-! ### Standard Roots of Unity and Unit-Circle Logarithm Series -/

/-- The standard primitive $q$-th root of unity $\zeta_q = \exp(2\pi i / q)$ in `ℂ`. -/
noncomputable def stdRootOfUnity (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / q)

/-- Definitional unfolding of `stdRootOfUnity`. -/
theorem stdRootOfUnity_def (q : ℕ) :
    stdRootOfUnity q = Complex.exp (2 * Real.pi * Complex.I / q) := by
  rfl

/-- `stdRootOfUnity q` is nonzero for every `q : ℕ`. -/
@[simp]
theorem stdRootOfUnity_ne_zero (q : ℕ) : stdRootOfUnity q ≠ 0 :=
  Complex.exp_ne_zero _

/-- `stdRootOfUnity q` lies on the unit circle for every `q : ℕ`. -/
@[simp]
theorem norm_stdRootOfUnity (q : ℕ) : ‖stdRootOfUnity q‖ = 1 := by
  rw [stdRootOfUnity_def]
  have harg : (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)) =
      ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- For `0 < q`, `stdRootOfUnity q` is a primitive `q`-th root of unity. -/
theorem isPrimitiveRoot_stdRootOfUnity {q : ℕ} (hq : 0 < q) :
    IsPrimitiveRoot (stdRootOfUnity q) q :=
  Complex.isPrimitiveRoot_exp q hq.ne'

/-- Every natural power of `stdRootOfUnity q` has norm `1`. -/
theorem norm_stdRootOfUnity_pow (q k : ℕ) : ‖stdRootOfUnity q ^ k‖ = 1 := by
  simp

/-- For `1 ≤ j < q`, the power `(stdRootOfUnity q) ^ j` is not equal to `1`. -/
theorem stdRootOfUnity_pow_ne_one {q j : ℕ} (hj1 : 1 ≤ j) (hjq : j < q) :
    stdRootOfUnity q ^ j ≠ 1 :=
  (isPrimitiveRoot_stdRootOfUnity (by omega)).pow_ne_one_of_pos_of_lt (by omega) hjq

private lemma one_sub_mem_slitPlane_of_norm_eq_one {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hns : Complex.normSq z = 1 := by
      rw [← Complex.sq_norm, hz_norm, one_pow]
    simpa [Complex.normSq_apply, sq] using hns
  have hre_le : z.re ≤ 1 := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]
  have hre_lt : z.re < 1 := by
    rcases lt_or_eq_of_le hre_le with hlt | heq
    · exact hlt
    · exfalso
      have him0 : z.im = 0 := by nlinarith
      apply hz_ne
      exact Complex.ext heq him0
  simpa [Complex.sub_re] using sub_pos.mpr hre_lt

/-- For `1 ≤ j < q`, the point `1 - (stdRootOfUnity q) ^ j` lies in `Complex.slitPlane`
(having strictly positive real part). -/
theorem one_sub_stdRootOfUnity_pow_mem_slitPlane {q j : ℕ} (hj1 : 1 ≤ j) (hjq : j < q) :
    1 - stdRootOfUnity q ^ j ∈ Complex.slitPlane :=
  one_sub_mem_slitPlane_of_norm_eq_one (norm_stdRootOfUnity_pow q j)
    (stdRootOfUnity_pow_ne_one hj1 hjq)

/-- For `0 < q`, `stdRootOfUnity q` is algebraic over `ℚ`. -/
theorem isAlgebraic_stdRootOfUnity {q : ℕ} (hq : 0 < q) :
    IsAlgebraic ℚ (stdRootOfUnity q) :=
  IsAlgebraic.of_pow hq
    (by rw [(isPrimitiveRoot_stdRootOfUnity hq).pow_eq_one]; exact isAlgebraic_one)

/-- For `1 ≤ j < q`, the principal logarithm `Complex.log (1 - (stdRootOfUnity q) ^ j)` belongs to
`TauCeti.algebraicLogs`. -/
theorem log_one_sub_stdRootOfUnity_pow_mem_algebraicLogs {q j : ℕ} (hj1 : 1 ≤ j) (hjq : j < q) :
    Complex.log (1 - stdRootOfUnity q ^ j) ∈ TauCeti.algebraicLogs := by
  have hne : 1 - stdRootOfUnity q ^ j ≠ 0 :=
    sub_ne_zero.mpr (stdRootOfUnity_pow_ne_one hj1 hjq).symm
  rw [TauCeti.mem_algebraicLogs, Complex.exp_log hne]
  exact isAlgebraic_one.sub ((isAlgebraic_stdRootOfUnity (by omega)).pow j)

/-- **Unit-circle logarithm series**: for every `z : ℂ` with `‖z‖ = 1` and `z ≠ 1`, the ordered
harmonic series $\sum_{n=1}^{\infty} z^n / n$ converges to $-\log(1 - z)$. -/
theorem hasOrderedHarmonicSum_pow_unitCircle {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 1) :
    HasOrderedHarmonicSum (fun n : ℕ ↦ z ^ n) (-Complex.log (1 - z)) := by
  have hbound : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, z ^ (i + 1)‖ ≤ 2 / ‖z - 1‖ := by
    intro n
    have hgeom : ∑ i ∈ Finset.range n, z ^ (i + 1) = z * ((z ^ n - 1) / (z - 1)) := by
      have hfactor : ∑ i ∈ Finset.range n, z ^ (i + 1) = z * ∑ i ∈ Finset.range n, z ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']
      rw [hfactor, geom_sum_eq hz_ne]
    rw [hgeom, norm_mul, norm_div, hz_norm, one_mul]
    have hnum : ‖z ^ n - 1‖ ≤ 2 := by
      calc ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num
    exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
  have hanti : Antitone (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) := by
    intro a b hab
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have hzero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hcauchy : CauchySeq (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ((i + 1 : ℝ))⁻¹ • z ^ (i + 1)) :=
    hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hzero hbound
  obtain ⟨L, hL_range⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hsum_eq : ∀ N : ℕ,
      ∑ n ∈ Finset.Icc 1 N, z ^ n / (n : ℂ) =
        ∑ i ∈ Finset.range N, ((i + 1 : ℝ))⁻¹ • z ^ (i + 1) := by
    intro N
    refine Finset.sum_nbij (fun n ↦ n - 1) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
    · intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hns : n - 1 + 1 = n := Nat.sub_add_cancel hn1
      rw [Complex.real_smul, hns, div_eq_inv_mul]
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hns
      rw [hcast]
      push_cast
      rfl
  have hL : HasOrderedHarmonicSum (fun n : ℕ ↦ z ^ n) L := by
    rw [hasOrderedHarmonicSum_def]
    simpa only [hsum_eq] using hL_range
  have hL_range0 : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, z ^ i / (i : ℂ)) atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine Filter.Tendsto.congr (fun N ↦ ?_) hL
    rw [Finset.sum_range_succ', Nat.cast_zero, div_zero, add_zero, hsum_eq N]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.real_smul, div_eq_inv_mul]
    push_cast
    rfl
  have habel : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, (z ^ n / (n : ℂ)) * (r : ℂ) ^ n) (𝓝[<] 1) (𝓝 L) :=
    tendsto_map'_iff.mp (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hL_range0)
  have hlog_lim : Tendsto (fun r : ℝ ↦ -Complex.log (1 - (r : ℂ) * z)) (𝓝[<] 1) (𝓝 L) := by
    refine habel.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hrz : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hz_norm, mul_one]
      exact hr.2
    have hts := (Complex.hasSum_taylorSeries_neg_log hrz).tsum_eq
    rw [← hts]
    congr 1
    ext n
    rw [mul_pow, div_mul_eq_mul_div, mul_comm (z ^ n)]
  have hcont :
      Tendsto (fun r : ℝ ↦ -Complex.log (1 - (r : ℂ) * z)) (𝓝[<] 1) (𝓝 (-Complex.log (1 - z))) := by
    have hinner : Tendsto (fun r : ℝ ↦ 1 - (r : ℂ) * z) (𝓝 1) (𝓝 (1 - z)) := by
      have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝 (1 : ℝ)) (𝓝 (1 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto
      simpa [one_mul] using tendsto_const_nhds.sub (h1.mul_const z)
    have hslit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_norm_eq_one hz_norm hz_ne
    exact (hinner.clog hslit).neg.mono_left nhdsWithin_le_nhds
  have heq : L = -Complex.log (1 - z) := tendsto_nhds_unique hlog_lim hcont
  rwa [heq] at hL

/-! ### Finite Fourier–Logarithm Evaluation and Baker Dichotomy -/

private lemma fourier_inversion_mean_zero {q : ℕ} (hq : 1 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (hsum : ∑ a ∈ Finset.Icc 1 q, f a = 0) (n : ℕ) :
    f n = (q : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 (q - 1),
      (∑ a ∈ Finset.Icc 1 q, f a * (stdRootOfUnity q) ^ (-(a * j : ℤ))) *
        (stdRootOfUnity q ^ j) ^ n := by
  have hq0 : 0 < q := by omega
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  set ζ : ℂ := stdRootOfUnity q
  have hprim : IsPrimitiveRoot ζ q := isPrimitiveRoot_stdRootOfUnity hq0
  have hζ0 : ζ ≠ 0 := stdRootOfUnity_ne_zero q
  have hrange : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 (q - 1) := by simp
  have hdrop0 :
      ∑ j ∈ Finset.Icc 1 (q - 1),
          (∑ a ∈ Finset.Icc 1 q, f a * ζ ^ (-(a * j : ℤ))) * (ζ ^ j) ^ n =
        ∑ j ∈ Finset.range q,
          (∑ a ∈ Finset.Icc 1 q, f a * ζ ^ (-(a * j : ℤ))) * (ζ ^ j) ^ n := by
    rw [hrange, Finset.sum_insert h0not]
    simp [hsum]
  rw [hdrop0]
  have hswap :
      ∑ j ∈ Finset.range q,
          (∑ a ∈ Finset.Icc 1 q, f a * ζ ^ (-(a * j : ℤ))) * (ζ ^ j) ^ n =
        ∑ a ∈ Finset.Icc 1 q,
          f a * ∑ j ∈ Finset.range q, (ζ ^ ((n : ℤ) - (a : ℤ))) ^ j := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, ← zpow_natCast ζ (j * n), ← zpow_add₀ hζ0, ← zpow_natCast _ j, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [hswap]
  let a₀ : ℕ := if n % q = 0 then q else n % q
  have ha₀_mem : a₀ ∈ Finset.Icc 1 q := by
    simp only [Finset.mem_Icc, a₀]
    split_ifs with h
    · omega
    · have := Nat.mod_lt n hq0
      omega
  have hfa₀ : f a₀ = f n := by
    have hmod : f n = f (n % q) := by
      conv_lhs => rw [← Nat.div_add_mod n q]
      exact periodic_mul_add hper (n / q) (n % q)
    rw [hmod]
    simp only [a₀]
    split_ifs with h
    · rw [h]
      simpa using hper 0
    · rfl
  have hdvd_iff : ∀ a ∈ Finset.Icc 1 q, ((q : ℤ) ∣ (n : ℤ) - (a : ℤ)) ↔ a = a₀ := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q := (Finset.mem_Icc.mp ha).2
    have hmod_n : (n : ℤ) % (q : ℤ) = ((n % q : ℕ) : ℤ) := by
      exact_mod_cast Int.natCast_emod n q
    have ha₀_mod : ((n : ℤ) - (a₀ : ℤ)) % (q : ℤ) = 0 := by
      simp only [a₀]
      split_ifs with h
      · have hnd : (q : ℤ) ∣ (n : ℤ) := by
          rw [Int.dvd_iff_emod_eq_zero, hmod_n, h]; rfl
        exact Int.dvd_iff_emod_eq_zero.mp (dvd_sub hnd dvd_rfl)
      · have hmod_mod : ((n % q : ℕ) : ℤ) % (q : ℤ) = ((n % q : ℕ) : ℤ) :=
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast Nat.mod_lt n hq0)
        rw [Int.sub_emod, hmod_n, hmod_mod, sub_self, Int.zero_emod]
    constructor
    · intro hdvd
      have hdvd_diff : (q : ℤ) ∣ (a₀ : ℤ) - (a : ℤ) := by
        have hdvd_a₀ : (q : ℤ) ∣ (n : ℤ) - (a₀ : ℤ) := Int.dvd_iff_emod_eq_zero.mpr ha₀_mod
        have hsub : (a₀ : ℤ) - (a : ℤ) = ((n : ℤ) - (a : ℤ)) - ((n : ℤ) - (a₀ : ℤ)) := by ring
        rw [hsub]
        exact dvd_sub hdvd hdvd_a₀
      have ha₀1 : 1 ≤ a₀ := (Finset.mem_Icc.mp ha₀_mem).1
      have ha₀q : a₀ ≤ q := (Finset.mem_Icc.mp ha₀_mem).2
      obtain ⟨k, hk⟩ := hdvd_diff
      have hk0 : k = 0 := by
        by_contra hk_ne
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have : (q : ℤ) * k ≤ -(q : ℤ) := by nlinarith
          omega
        · have : (q : ℤ) ≤ (q : ℤ) * k := by nlinarith
          omega
      have hdiff0 : (a₀ : ℤ) - (a : ℤ) = 0 := by rw [hk, hk0, mul_zero]
      omega
    · rintro rfl
      exact Int.dvd_iff_emod_eq_zero.mpr ha₀_mod
  have hcollapse :
      ∑ a ∈ Finset.Icc 1 q, f a * ∑ j ∈ Finset.range q, (ζ ^ ((n : ℤ) - (a : ℤ))) ^ j =
        f a₀ * (q : ℂ) := by
    rw [Finset.sum_eq_single a₀]
    · have h1 : ζ ^ ((n : ℤ) - (a₀ : ℤ)) = 1 :=
        (hprim.zpow_eq_one_iff_dvd _).mpr ((hdvd_iff a₀ ha₀_mem).mpr rfl)
      simp [h1]
    · intro a ha hne
      have hw_ne : ζ ^ ((n : ℤ) - (a : ℤ)) ≠ 1 := by
        intro h1
        exact hne ((hdvd_iff a ha).mp ((hprim.zpow_eq_one_iff_dvd _).mp h1))
      have hw_pow : (ζ ^ ((n : ℤ) - (a : ℤ))) ^ q = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hprim.pow_eq_one,
          one_zpow]
      rw [geom_sum_eq hw_ne, hw_pow, sub_self, zero_div, mul_zero]
    · intro hnot
      exact absurd ha₀_mem hnot
  rw [hcollapse, hfa₀, ← mul_assoc, mul_comm (q : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hqC, mul_one]

/-- **Fourier–logarithm evaluation of periodic harmonic sums**: for every `1 < q` and every
mean-zero `q`-periodic function `f : ℕ → ℂ`, the ordered harmonic sum `periodicHarmonicSum f`
equals an explicit linear combination of principal logarithms $\log(1 - \zeta_q^j)$
($1 \le j \le q - 1$). -/
theorem periodicHarmonicSum_eq_fourier_log {q : ℕ} (hq : 1 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (hsum : ∑ a ∈ Finset.Icc 1 q, f a = 0) :
    periodicHarmonicSum f =
      -(q : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 (q - 1),
        (∑ a ∈ Finset.Icc 1 q, f a * (stdRootOfUnity q) ^ (-(a * j : ℤ))) *
          Complex.log (1 - stdRootOfUnity q ^ j) := by
  let c : ℕ → ℂ := fun j ↦ ∑ a ∈ Finset.Icc 1 q, f a * (stdRootOfUnity q) ^ (-(a * j : ℤ))
  have hterm : ∀ j ∈ Finset.Icc 1 (q - 1),
      HasOrderedHarmonicSum (fun n ↦ c j * (stdRootOfUnity q ^ j) ^ n)
        (c j * (-Complex.log (1 - stdRootOfUnity q ^ j))) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjq : j < q := by have := (Finset.mem_Icc.mp hj).2; omega
    exact (hasOrderedHarmonicSum_pow_unitCircle (norm_stdRootOfUnity_pow q j)
      (stdRootOfUnity_pow_ne_one hj1 hjq)).const_mul (c j)
  have hsum_ord := (hasOrderedHarmonicSum_sum hterm).const_mul (q : ℂ)⁻¹
  have hf_ord :
      HasOrderedHarmonicSum f
        ((q : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 (q - 1),
          c j * (-Complex.log (1 - stdRootOfUnity q ^ j))) :=
    hsum_ord.congr fun n _ ↦ (fourier_inversion_mean_zero hq hper hsum n).symm
  rw [hf_ord.periodicHarmonicSum_eq]
  simp only [c, mul_neg, Finset.sum_neg_distrib, neg_mul]

/-- **Zero-or-transcendental dichotomy for periodic harmonic sums**: if `f : ℕ → ℂ` is periodic of
period `q > 1`, has mean zero over a period, and takes algebraic values over `ℚ`, then
`periodicHarmonicSum f` is either `0` or transcendental over `ℚ`. -/
theorem eq_zero_or_transcendental_periodicHarmonicSum {q : ℕ} (hq : 1 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (hsum : ∑ a ∈ Finset.Icc 1 q, f a = 0)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a)) :
    periodicHarmonicSum f = 0 ∨ Transcendental ℚ (periodicHarmonicSum f) := by
  have hq0 : 0 < q := by omega
  let β : {j : ℕ // j ∈ Finset.Icc 1 (q - 1)} → ℂ := fun j ↦
    -(q : ℂ)⁻¹ * ∑ a ∈ Finset.Icc 1 q, f a * (stdRootOfUnity q) ^ (-(a * j.val : ℤ))
  let l : {j : ℕ // j ∈ Finset.Icc 1 (q - 1)} → ℂ := fun j ↦
    Complex.log (1 - stdRootOfUnity q ^ j.val)
  have heval : periodicHarmonicSum f = ∑ j : {j : ℕ // j ∈ Finset.Icc 1 (q - 1)}, β j * l j := by
    rw [periodicHarmonicSum_eq_fourier_log hq hper hsum, Finset.mul_sum,
      ← Finset.sum_attach (Finset.Icc 1 (q - 1))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [β, l, mul_assoc]
  have hl : ∀ j : {j : ℕ // j ∈ Finset.Icc 1 (q - 1)}, l j ∈ TauCeti.algebraicLogs := fun j ↦ by
    have hj1 : 1 ≤ j.val := (Finset.mem_Icc.mp j.property).1
    have hjq : j.val < q := by have := (Finset.mem_Icc.mp j.property).2; omega
    exact log_one_sub_stdRootOfUnity_pow_mem_algebraicLogs hj1 hjq
  have hβ : ∀ j : {j : ℕ // j ∈ Finset.Icc 1 (q - 1)}, IsAlgebraic ℚ (β j) := fun j ↦ by
    have hcoeff : IsAlgebraic ℚ (-(q : ℂ)⁻¹) := (isAlgebraic_natCast (R := ℚ) (A := ℂ) q).inv.neg
    have hinner :
        IsAlgebraic ℚ (∑ a ∈ Finset.Icc 1 q, f a * (stdRootOfUnity q) ^ (-(a * j.val : ℤ))) := by
      have hterm : ∀ a ∈ Finset.Icc 1 q,
          IsAlgebraic ℚ (f a * (stdRootOfUnity q) ^ (-(a * j.val : ℤ))) := fun a ha ↦ by
        have hpow : IsAlgebraic ℚ ((stdRootOfUnity q) ^ (-(a * j.val : ℤ))) := by
          rw [zpow_neg, show (a * j.val : ℤ) =
              ((a * j.val : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
          exact ((isAlgebraic_stdRootOfUnity hq0).pow (a * j.val)).inv
        exact (halg a ha).mul hpow
      exact Finset.sum_induction _ (fun x ↦ IsAlgebraic ℚ x)
        (fun _ _ hx hy ↦ hx.add hy) isAlgebraic_zero hterm
    exact hcoeff.mul hinner
  rw [heval]
  exact TauCeti.eq_zero_or_transcendental_sum_mul_algebraicLogs hl hβ

/-! ### Concrete Benchmark Witness: The Alternating Harmonic Series -/

/-- The alternating periodic harmonic series $\sum_{n=1}^{\infty} (-1)^{n-1}/n$ evaluates to
$\log 2$. -/
theorem periodicHarmonicSum_alternating :
    periodicHarmonicSum (fun n : ℕ ↦ if n % 2 = 1 then (1 : ℂ) else -1) = (Real.log 2 : ℂ) := by
  let f : ℕ → ℂ := fun n ↦ if n % 2 = 1 then 1 else -1
  have hper : ∀ n, f (n + 2) = f n := fun n ↦ by simp [f, Nat.add_mod_right]
  have hsum : ∑ a ∈ Finset.Icc 1 2, f a = 0 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc]
    norm_num [f]
  have hζ2 : stdRootOfUnity 2 = -1 := by
    rw [stdRootOfUnity_def]
    have harg : (2 * (Real.pi : ℂ) * Complex.I / (2 : ℕ)) = (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  change periodicHarmonicSum f = (Real.log 2 : ℂ)
  rw [periodicHarmonicSum_eq_fourier_log (by omega : 1 < 2) hper hsum, hζ2]
  have hIcc1 : Finset.Icc 1 (2 - 1) = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc1, hIcc2, Finset.sum_singleton, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
  have hlog2 : Complex.log (1 - (-1 : ℂ) ^ (1 : ℕ)) = (Real.log 2 : ℂ) := by
    rw [pow_one, sub_neg_eq_add, one_add_one_eq_two, ← Complex.ofReal_ofNat 2,
      Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hlog2]
  norm_num [f]
  ring

/-- The alternating harmonic sum $\sum_{n=1}^{\infty} (-1)^{n-1}/n = \log 2$ is transcendental over
`ℚ`. -/
theorem transcendental_periodicHarmonicSum_alternating :
    Transcendental ℚ (periodicHarmonicSum (fun n : ℕ ↦ if n % 2 = 1 then (1 : ℂ) else -1)) := by
  let f : ℕ → ℂ := fun n ↦ if n % 2 = 1 then 1 else -1
  have hper : ∀ n, f (n + 2) = f n := fun n ↦ by simp [f, Nat.add_mod_right]
  have hsum : ∑ a ∈ Finset.Icc 1 2, f a = 0 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc]
    norm_num [f]
  have halg : ∀ a ∈ Finset.Icc 1 2, IsAlgebraic ℚ (f a) := fun a _ ↦ by
    dsimp only [f]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_one.neg
  have hne : periodicHarmonicSum f ≠ 0 := by
    rw [periodicHarmonicSum_alternating]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  exact
    (eq_zero_or_transcendental_periodicHarmonicSum (by omega : 1 < 2) hper hsum halg).resolve_left
      hne

/-! ### Galois Invariance of Vanishing Linear Forms in Logarithms -/

/-- **Galois invariance of vanishing linear forms in `TauCeti.algebraicLogs`**: if
`φ, ψ : L →ₐ[ℚ] ℂ` are two `ℚ`-algebra embeddings of a field `L` into `ℂ`, `l : ι → ℂ` takes values
in `TauCeti.algebraicLogs`, each `φ (β i)` is algebraic over `ℚ`, and `∑ i, φ (β i) * l i = 0`,
then `∑ i, ψ (β i) * l i = 0`. -/
theorem sum_algHom_mul_eq_zero_of_sum_mul_eq_zero {ι : Type*} [Fintype ι]
    {L : Type*} [Field L] [Algebra ℚ L] (φ ψ : L →ₐ[ℚ] ℂ)
    {β : ι → L} {l : ι → ℂ}
    (hl : ∀ i, l i ∈ TauCeti.algebraicLogs)
    (hβ : ∀ i, IsAlgebraic ℚ (φ (β i)))
    (hzero : ∑ i, φ (β i) * l i = 0) :
    ∑ i, ψ (β i) * l i = 0 := by
  classical
  let W : Submodule ℚ ℂ := Submodule.span ℚ (Set.range l)
  have hW_fg : W.FG := Submodule.fg_span (Set.finite_range l)
  have : Module.Finite ℚ W := Module.Finite.iff_fg.mpr hW_fg
  let m : ℕ := Module.finrank ℚ W
  let b : Module.Basis (Fin m) ℚ W := Module.finBasis ℚ W
  let u : Fin m → ℂ := fun r ↦ (b r : ℂ)
  have hu_li : LinearIndependent ℚ u := b.linearIndependent.map' W.subtype W.ker_subtype
  have hW_le : W ≤ TauCeti.algebraicLogs :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hl i)
  have hu_mem : ∀ r, u r ∈ TauCeti.algebraicLogs := fun r ↦ hW_le (b r).property
  have hu_alg : LinearIndependent (integralClosure ℚ ℂ) u :=
    (TauCeti.linearIndependent_algebraic_iff_rat_of_algebraicLogs hu_mem).mpr hu_li
  let w : ι → W := fun i ↦ ⟨l i, Submodule.subset_span ⟨i, rfl⟩⟩
  let q : ι → Fin m → ℚ := fun i r ↦ b.repr (w i) r
  have hl_expand : ∀ i : ι, l i = ∑ r : Fin m, ((q i r : ℚ) : ℂ) * u r := fun i ↦ by
    have hrep := congrArg W.subtype (b.sum_repr (w i))
    rw [map_sum] at hrep
    simpa only [Submodule.coe_subtype, map_smul, Rat.smul_def, w, u, q] using hrep.symm
  let γbar : Fin m → integralClosure ℚ ℂ := fun r ↦
    ∑ i : ι, ⟨φ (β i), (hβ i).isIntegral⟩ * algebraMap ℚ (integralClosure ℚ ℂ) (q i r)
  have hrel : ∑ r : Fin m, γbar r • u r = 0 := by
    calc ∑ r : Fin m, γbar r • u r
      _ = ∑ r : Fin m, (γbar r : ℂ) * u r := by
          refine Finset.sum_congr rfl fun r _ ↦ rfl
      _ = ∑ r : Fin m, ∑ i : ι, (φ (β i) * ((q i r : ℚ) : ℂ)) * u r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_mul]
          congr 1
          simp [γbar]
      _ = ∑ i : ι, ∑ r : Fin m, (φ (β i) * ((q i r : ℚ) : ℂ)) * u r := Finset.sum_comm
      _ = ∑ i : ι, φ (β i) * ∑ r : Fin m, ((q i r : ℚ) : ℂ) * u r := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ mul_assoc _ _ _
      _ = ∑ i : ι, φ (β i) * l i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hl_expand i]
      _ = 0 := hzero
  have hγ_zero : ∀ r : Fin m, ∑ i : ι, β i * algebraMap ℚ L (q i r) = 0 := fun r ↦ by
    have hcr : γbar r = 0 := Fintype.linearIndependent_iff.mp hu_alg γbar hrel r
    have hcrC : (γbar r : ℂ) = 0 := congrArg Subtype.val hcr
    have hφ_sum : φ (∑ i : ι, β i * algebraMap ℚ L (q i r)) = 0 := by
      rw [map_sum]
      simpa [γbar, map_mul, AlgHom.commutes] using hcrC
    exact φ.toRingHom.injective (by rwa [map_zero])
  calc ∑ i : ι, ψ (β i) * l i
    _ = ∑ i : ι, ψ (β i) * ∑ r : Fin m, ((q i r : ℚ) : ℂ) * u r := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hl_expand i]
    _ = ∑ i : ι, ∑ r : Fin m, (ψ (β i) * ((q i r : ℚ) : ℂ)) * u r := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ (mul_assoc _ _ _).symm
    _ = ∑ r : Fin m, ∑ i : ι, (ψ (β i) * ((q i r : ℚ) : ℂ)) * u r := Finset.sum_comm
    _ = ∑ r : Fin m, (∑ i : ι, ψ (β i) * ((q i r : ℚ) : ℂ)) * u r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_mul]
    _ = ∑ r : Fin m, 0 * u r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        have hψ_sum : ψ (∑ i : ι, β i * algebraMap ℚ L (q i r)) = 0 := by
          rw [hγ_zero r, map_zero]
        rw [map_sum] at hψ_sum
        simpa [map_mul, AlgHom.commutes] using hψ_sum
    _ = 0 := by simp

end PaperLib.NumberTheory
