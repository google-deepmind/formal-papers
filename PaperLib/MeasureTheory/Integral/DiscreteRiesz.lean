module

public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.WeylCounting
public import PaperLib.Combinatorics.Grid.IntLattice

import PaperLib.MeasureTheory.Function.BrezisLieb
import PaperLib.MeasureTheory.Integral.RieszPositivity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor

/-!
# Discrete $\ell^p$ Monotonicity, Brezis–Lieb Lemma, and Hardy–Littlewood–Sobolev Inequalities

This module develops reusable discrete harmonic-analysis and variational infrastructure on
arbitrary index types `ι` and on the $N$-dimensional integer lattice $\mathbb{Z}^N$ (`Fin N → ℤ`):

1. **Discrete $\ell^p$ norm monotonicity** (`MeasureTheory.summable_abs_rpow_of_le`,
   `MeasureTheory.rpow_tsum_abs_rpow_le_of_le`, `MeasureTheory.summable_abs_rpow_of_sq`,
   `MeasureTheory.rpow_tsum_abs_rpow_le_sq`): for any type `ι` and $0 < p \le q$, the embedding
   $\ell^p(\iota) \hookrightarrow \ell^q(\iota)$ has norm at most $1$.
2. **Discrete Fatou and Brezis–Lieb missing-term lemmas**
   (`MeasureTheory.summable_abs_rpow_of_tendsto_tsum_le`,
   `MeasureTheory.tsum_abs_rpow_le_of_tendsto`,
   `MeasureTheory.summable_abs_sub_rpow_of_summable`,
   `MeasureTheory.tendsto_tsum_abs_rpow_sub_abs`,
   `MeasureTheory.tendsto_tsum_abs_rpow_sub`): for any type `ι`, $q > 0$, and any $\ell^q(\iota)$-
   bounded sequence $u_n \to v$ pointwise, $v \in \ell^q(\iota)$ and the missing-term remainder
   $\sum_{x \in \iota} \bigl||u_n(x)|^q - |u_n(x) - v(x)|^q - |v(x)|^q\bigr|$ converges to $0$.
3. **Euclidean distance on $\mathbb{Z}^N$** (`MeasureTheory.intEuclidDist`, built on
   `MeasureTheory.intLatticePoint`) and its equivalence with `Combinatorics.Grid.intL1Dist` and
   `Combinatorics.Grid.intLInfDist`, together with the sharp lattice tail summability
   `MeasureTheory.summable_intEuclidDist_rpow_neg`.
4. **Discrete Hardy–Littlewood–Sobolev inequalities on $\mathbb{Z}^N$**
   (`MeasureTheory.discreteRieszSum`, `MeasureTheory.discreteL1RieszSum`,
   `MeasureTheory.exists_discreteRieszSum_le`, `MeasureTheory.exists_discreteL1RieszSum_le`):
   transferred from `MeasureTheory.exists_asymmetric_riesz_const` via unit-cube step functions and
   extended to the subcritical regime $1/r + 1/s + (N - \alpha)/N \ge 2$ via $\ell^p$ monotonicity.
5. **Discrete nonlocal Brézis–Lieb lemmas** (`MeasureTheory.tendsto_discreteKernelRiesz_sub`,
   `MeasureTheory.tendsto_discreteRieszSum_abs_rpow_sub`,
   `MeasureTheory.tendsto_discreteL1RieszSum_abs_rpow_sub`): splitting of discrete Riesz-type
   nonlocal energies along $\ell^q(\mathbb{Z}^N)$-bounded pointwise convergent sequences.

## Main declarations

* `MeasureTheory.summable_abs_rpow_of_le`, `MeasureTheory.rpow_tsum_abs_rpow_le_of_le`,
  `MeasureTheory.summable_abs_rpow_of_sq`, `MeasureTheory.rpow_tsum_abs_rpow_le_sq`.
* `MeasureTheory.summable_abs_rpow_of_tendsto_tsum_le`,
  `MeasureTheory.tsum_abs_rpow_le_of_tendsto`,
  `MeasureTheory.summable_abs_sub_rpow_of_summable`,
  `MeasureTheory.tendsto_tsum_abs_rpow_sub_abs`, `MeasureTheory.tendsto_tsum_abs_rpow_sub`.
* `MeasureTheory.intLatticePoint_add`, `MeasureTheory.intLatticePoint_sub`,
  `MeasureTheory.intLatticePoint_neg`,
  `MeasureTheory.intEuclidDist`, `MeasureTheory.intEuclidDist_def`,
  `MeasureTheory.one_le_intEuclidDist_of_ne`, `MeasureTheory.intEuclidDist_le_intL1Dist`,
  `MeasureTheory.intL1Dist_le_sqrt_mul_intEuclidDist`,
  `MeasureTheory.intLInfDist_le_intEuclidDist`, `MeasureTheory.summable_intEuclidDist_rpow_neg`.
* `MeasureTheory.discreteRieszSum`, `MeasureTheory.discreteRieszSum_def`,
  `MeasureTheory.discreteL1RieszSum`, `MeasureTheory.discreteL1RieszSum_def`,
  `MeasureTheory.exists_discreteRieszSum_le`, `MeasureTheory.exists_discreteL1RieszSum_le`.
* `MeasureTheory.tendsto_discreteKernelRiesz_sub`,
  `MeasureTheory.tendsto_discreteRieszSum_abs_rpow_sub`,
  `MeasureTheory.tendsto_discreteL1RieszSum_abs_rpow_sub`.

## References

* Yong Liu, Jun Wang, Kun Wang, Wen Yang, *Existence and nonexistence of minimizer for
  Thomas-Fermi-Dirac-Von Weizs\"{a}cker model on lattice graph*, arXiv:2304.12850 (2023) (source
  licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Combinatorics.Grid Filter Function Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Discrete $\ell^p$ norm monotonicity -/

section DiscreteLpMonotonicity

variable {ι : Type*}

private lemma abs_le_rpow_tsum {p : ℝ} (hp : 0 < p) {f : ι → ℝ}
    (hf : Summable (fun x ↦ |f x| ^ p)) (x : ι) :
    |f x| ≤ (∑' y, |f y| ^ p) ^ (1 / p) := by
  have hle := hf.le_tsum x (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hle
    (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow

private lemma abs_rpow_le_mul_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {f : ι → ℝ}
    (hf : Summable (fun x ↦ |f x| ^ p)) (hS : 0 < (∑' y, |f y| ^ p) ^ (1 / p)) (x : ι) :
    |f x| ^ q ≤ ((∑' y, |f y| ^ p) ^ (1 / p)) ^ (q - p) * |f x| ^ p := by
  set S : ℝ := (∑' y, |f y| ^ p) ^ (1 / p)
  have hpow := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hS.le)
    ((div_le_one hS).mpr (abs_le_rpow_tsum hp hf x)) hp.le hpq
  rw [Real.div_rpow (abs_nonneg _) hS.le, Real.div_rpow (abs_nonneg _) hS.le] at hpow
  exact ((div_le_iff₀ (Real.rpow_pos_of_pos hS q)).mp hpow).trans_eq
    (by rw [Real.rpow_sub hS]; ring)

/-- For `0 < p ≤ q` and any index type `ι`, $\ell^p(\iota)$ embeds into $\ell^q(\iota)$:
summability of `x ↦ |f x| ^ p` implies summability of `x ↦ |f x| ^ q`. -/
theorem summable_abs_rpow_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {f : ι → ℝ}
    (hf : Summable (fun x ↦ |f x| ^ p)) : Summable (fun x ↦ |f x| ^ q) := by
  set S : ℝ := (∑' y, |f y| ^ p) ^ (1 / p)
  have hS_nn : 0 ≤ S := Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  rcases hS_nn.eq_or_lt with hS0 | hSpos
  · have hzero : ∀ x, |f x| ^ q = 0 := fun x ↦ by
      have hx : |f x| = 0 :=
        le_antisymm ((abs_le_rpow_tsum hp hf x).trans hS0.symm.le) (abs_nonneg _)
      rw [hx, Real.zero_rpow (hp.trans_le hpq).ne']
    simp [hzero]
  · exact Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (abs_rpow_le_mul_of_le hp hpq hf hSpos) (hf.mul_left (S ^ (q - p)))

/-- **Discrete $\ell^p$ norm monotonicity.** For `0 < p ≤ q` and any `f : ι → ℝ` with
`Summable (fun x ↦ |f x| ^ p)`,
`(∑' x, |f x| ^ q) ^ (1 / q) ≤ (∑' x, |f x| ^ p) ^ (1 / p)`. -/
theorem rpow_tsum_abs_rpow_le_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {f : ι → ℝ}
    (hf : Summable (fun x ↦ |f x| ^ p)) :
    (∑' x, |f x| ^ q) ^ (1 / q) ≤ (∑' x, |f x| ^ p) ^ (1 / p) := by
  have hq : 0 < q := hp.trans_le hpq
  set S : ℝ := (∑' y, |f y| ^ p) ^ (1 / p)
  have hS_nn : 0 ≤ S := Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  rcases hS_nn.eq_or_lt with hS0 | hSpos
  · have hzero : ∀ x, |f x| ^ q = 0 := fun x ↦ by
      have hx : |f x| = 0 :=
        le_antisymm ((abs_le_rpow_tsum hp hf x).trans hS0.symm.le) (abs_nonneg _)
      rw [hx, Real.zero_rpow hq.ne']
    simp only [hzero, tsum_zero, Real.zero_rpow (by positivity : (1 / q) ≠ 0)]; exact hS_nn
  · have hSp : S ^ p = ∑' y, |f y| ^ p := by
      rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hp.ne', Real.rpow_one]
    have htsum_le : ∑' x, |f x| ^ q ≤ S ^ q :=
      calc ∑' x, |f x| ^ q
          ≤ ∑' x, S ^ (q - p) * |f x| ^ p :=
            (summable_abs_rpow_of_le hp hpq hf).tsum_le_tsum
              (abs_rpow_le_mul_of_le hp hpq hf hSpos) (hf.mul_left _)
        _ = S ^ q := by rw [tsum_mul_left, ← hSp, ← Real.rpow_add hSpos, sub_add_cancel]
    have hpow := Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      htsum_le (by positivity : 0 ≤ 1 / q)
    rwa [← Real.rpow_mul hSpos.le, mul_one_div_cancel hq.ne', Real.rpow_one] at hpow

/-- Convenience $\ell^2 \hookrightarrow \ell^q$ summability corollary for `2 ≤ q`. -/
theorem summable_abs_rpow_of_sq {q : ℝ} (hq : 2 ≤ q) {f : ι → ℝ}
    (hf : Summable (fun x ↦ (f x) ^ 2)) : Summable (fun x ↦ |f x| ^ q) :=
  summable_abs_rpow_of_le (by positivity : (0 : ℝ) < 2) hq
    (by simpa only [Real.rpow_two, sq_abs] using hf)

/-- Convenience $\ell^2 \hookrightarrow \ell^q$ norm comparison for `2 ≤ q`:
`(∑' x, |f x| ^ q) ^ (1 / q) ≤ (∑' x, (f x) ^ 2) ^ (1 / 2 : ℝ)`. -/
theorem rpow_tsum_abs_rpow_le_sq {q : ℝ} (hq : 2 ≤ q) {f : ι → ℝ}
    (hf : Summable (fun x ↦ (f x) ^ 2)) :
    (∑' x, |f x| ^ q) ^ (1 / q) ≤ (∑' x, (f x) ^ 2) ^ (1 / 2 : ℝ) := by
  simpa only [Real.rpow_two, sq_abs] using
    rpow_tsum_abs_rpow_le_of_le (by positivity : (0 : ℝ) < 2) hq
      (by simpa only [Real.rpow_two, sq_abs] using hf)

end DiscreteLpMonotonicity

/-! ### 2. Discrete Fatou and Brezis–Lieb missing-term lemmas -/

section DiscreteBrezisLieb

variable {ι : Type*}

private lemma add_rpow_le_two_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ q
      ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) h1 hq.le
    _ = (2 : ℝ) ^ q * (max a b) ^ q := Real.mul_rpow zero_le_two (ha.trans (le_max_left _ _))
    _ ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha q]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb q]

private lemma abs_sub_rpow_le {a b q : ℝ} (hq : 0 < q) :
    |a - b| ^ q ≤ (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q) :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_sub a b) hq.le).trans
    (add_rpow_le_two_rpow (abs_nonneg a) (abs_nonneg b) hq)

private lemma sum_abs_rpow_le_of_tendsto {q M : ℝ} (hq : 0 < q)
    {u : ℕ → ι → ℝ} {v : ι → ℝ}
    (hu_sum : ∀ n, Summable (fun x ↦ |u n x| ^ q))
    (hu_bdd : ∀ n, ∑' x, |u n x| ^ q ≤ M)
    (hlim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) (s : Finset ι) :
    ∑ x ∈ s, |v x| ^ q ≤ M := by
  have hfin : Tendsto (fun n ↦ ∑ x ∈ s, |u n x| ^ q) atTop (𝓝 (∑ x ∈ s, |v x| ^ q)) :=
    tendsto_finsetSum s fun x _ ↦
      (Real.continuousAt_rpow_const |v x| q (Or.inr hq.le)).tendsto.comp (hlim x).abs
  exact le_of_tendsto hfin (.of_forall fun n ↦
    ((hu_sum n).sum_le_tsum s (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).trans (hu_bdd n))

/-- **Discrete Fatou summability.** If `0 < q`, `u : ℕ → ι → ℝ` satisfies
`∀ n, Summable (fun x ↦ |u n x| ^ q)` and `∀ n, ∑' x, |u n x| ^ q ≤ M`, and `u n x → v x`
pointwise, then `x ↦ |v x| ^ q` is summable. -/
theorem summable_abs_rpow_of_tendsto_tsum_le {q M : ℝ} (hq : 0 < q)
    {u : ℕ → ι → ℝ} {v : ι → ℝ}
    (hu_sum : ∀ n, Summable (fun x ↦ |u n x| ^ q))
    (hu_bdd : ∀ n, ∑' x, |u n x| ^ q ≤ M)
    (hlim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    Summable (fun x ↦ |v x| ^ q) :=
  summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (sum_abs_rpow_le_of_tendsto hq hu_sum hu_bdd hlim)

/-- **Discrete Fatou inequality.** Under the hypotheses of
`summable_abs_rpow_of_tendsto_tsum_le`, `∑' x, |v x| ^ q ≤ M`. -/
theorem tsum_abs_rpow_le_of_tendsto {q M : ℝ} (hq : 0 < q)
    {u : ℕ → ι → ℝ} {v : ι → ℝ}
    (hu_sum : ∀ n, Summable (fun x ↦ |u n x| ^ q))
    (hu_bdd : ∀ n, ∑' x, |u n x| ^ q ≤ M)
    (hlim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    ∑' x, |v x| ^ q ≤ M :=
  (summable_abs_rpow_of_tendsto_tsum_le hq hu_sum hu_bdd hlim).tsum_le_of_sum_le
    (sum_abs_rpow_le_of_tendsto hq hu_sum hu_bdd hlim)

/-- For `0 < q`, if `|f x| ^ q` and `|g x| ^ q` are summable, then `|f x - g x| ^ q` is
summable. -/
theorem summable_abs_sub_rpow_of_summable {q : ℝ} (hq : 0 < q) {f g : ι → ℝ}
    (hf : Summable (fun x ↦ |f x| ^ q)) (hg : Summable (fun x ↦ |g x| ^ q)) :
    Summable (fun x ↦ |f x - g x| ^ q) :=
  Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (fun _ ↦ abs_sub_rpow_le hq) ((hf.add hg).mul_left ((2 : ℝ) ^ q))

private lemma tsum_abs_sub_rpow_le {q : ℝ} (hq : 0 < q) {f g : ι → ℝ}
    (hf : Summable (fun x ↦ |f x| ^ q)) (hg : Summable (fun x ↦ |g x| ^ q)) :
    ∑' x, |f x - g x| ^ q ≤ (2 : ℝ) ^ q * ((∑' x, |f x| ^ q) + ∑' x, |g x| ^ q) :=
  calc ∑' x, |f x - g x| ^ q
      ≤ ∑' x, (2 : ℝ) ^ q * (|f x| ^ q + |g x| ^ q) :=
        (summable_abs_sub_rpow_of_summable hq hf hg).tsum_le_tsum
          (fun _ ↦ abs_sub_rpow_le hq) ((hf.add hg).mul_left _)
    _ = (2 : ℝ) ^ q * ((∑' x, |f x| ^ q) + ∑' x, |g x| ^ q) := by
        rw [tsum_mul_left, hf.tsum_add hg]

private lemma tendsto_rpow_remainder_lp {p r M : ℝ} (hp : 0 < p) (hr : 0 < r)
    {u : ℕ → ι → ℝ} {v : ι → ℝ}
    (hu_sum : ∀ n, Summable (fun x ↦ |u n x| ^ (p * r)))
    (hu_bdd : ∀ n, ∑' x, |u n x| ^ (p * r) ≤ M)
    (hlim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    let R : ℕ → ι → ℝ := fun n x ↦ |u n x| ^ p - |u n x - v x| ^ p - |v x| ^ p
    (∀ n, Summable (fun x ↦ |R n x| ^ r)) ∧
      Tendsto (fun n ↦ ∑' x, |R n x| ^ r) atTop (𝓝 0) := by
  intro R
  have hq : 0 < p * r := mul_pos hp hr
  have hv_sum := summable_abs_rpow_of_tendsto_tsum_le hq hu_sum hu_bdd hlim
  have hv_le := tsum_abs_rpow_le_of_tendsto hq hu_sum hu_bdd hlim
  have hw_sum : ∀ n, Summable (fun x ↦ |u n x - v x| ^ (p * r)) := fun n ↦
    summable_abs_sub_rpow_of_summable hq (hu_sum n) hv_sum
  have hM_nn : 0 ≤ M := (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans (hu_bdd 0)
  set Mw : ℝ := (2 : ℝ) ^ (p * r) * (M + M)
  have hw_bdd : ∀ n, ∑' x, |u n x - v x| ^ (p * r) ≤ Mw := fun n ↦
    (tsum_abs_sub_rpow_le hq (hu_sum n) hv_sum).trans (by dsimp [Mw]; gcongr; exact hu_bdd n)
  have hR_sum : ∀ n, Summable (fun x ↦ |R n x| ^ r) := fun n ↦ by
    have hpt : ∀ x, |R n x| ^ r ≤
        (4 : ℝ) ^ r * (|u n x| ^ (p * r) + |u n x - v x| ^ (p * r) + |v x| ^ (p * r)) := fun x ↦ by
      have ha : 0 ≤ |u n x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
      have hb : 0 ≤ |u n x - v x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
      have hc : 0 ≤ |v x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
      have htri : |R n x| ≤ (|u n x| ^ p + |u n x - v x| ^ p) + |v x| ^ p := by
        have h1 := abs_sub (|u n x| ^ p - |u n x - v x| ^ p) (|v x| ^ p)
        have h2 := abs_sub (|u n x| ^ p) (|u n x - v x| ^ p)
        rw [abs_of_nonneg hc] at h1; rw [abs_of_nonneg ha, abs_of_nonneg hb] at h2
        dsimp [R]; linarith
      have h1 := (Real.rpow_le_rpow (abs_nonneg _) htri hr.le).trans
        (add_rpow_le_two_rpow (add_nonneg ha hb) hc hr)
      have h2 := add_rpow_le_two_rpow ha hb hr
      have hconv : ∀ a : ℝ, (|a| ^ p) ^ r = |a| ^ (p * r) := fun a ↦
        (Real.rpow_mul (abs_nonneg a) p r).symm
      rw [hconv, hconv] at h2; rw [hconv] at h1
      have h4 : (2 : ℝ) ^ r * (2 : ℝ) ^ r = (4 : ℝ) ^ r := by
        rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
      have h2le4 : (2 : ℝ) ^ r ≤ (4 : ℝ) ^ r :=
        Real.rpow_le_rpow zero_le_two (by norm_num) hr.le
      calc |R n x| ^ r
          ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ r * (|u n x| ^ (p * r) + |u n x - v x| ^ (p * r)) +
              |v x| ^ (p * r)) :=
            h1.trans (mul_le_mul_of_nonneg_left (add_le_add_left h2 _) (by positivity))
        _ = (4 : ℝ) ^ r * (|u n x| ^ (p * r) + |u n x - v x| ^ (p * r)) +
              (2 : ℝ) ^ r * |v x| ^ (p * r) := by rw [← h4]; ring
        _ ≤ (4 : ℝ) ^ r * (|u n x| ^ (p * r) + |u n x - v x| ^ (p * r) + |v x| ^ (p * r)) := by
            nlinarith [Real.rpow_nonneg (abs_nonneg (v x)) (p * r)]
    exact Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hpt
      ((((hu_sum n).add (hw_sum n)).add hv_sum).mul_left ((4 : ℝ) ^ r))
  refine ⟨hR_sum, ?_⟩
  rw [Metric.tendsto_nhds]; intro η hη
  set Br : ℝ := (2 : ℝ) ^ r * (Mw + 1)
  have hBr_pos : 0 < Br := by positivity
  set ε : ℝ := (η / (2 * Br)) ^ (1 / r)
  have hε : 0 < ε := Real.rpow_pos_of_pos (div_pos hη (mul_pos zero_lt_two hBr_pos)) _
  set C : ℝ := powerRemainderConst p ε
  have hC0 : 0 ≤ C := powerRemainderConst_nonneg p ε
  let W : ℕ → ι → ℝ := fun n x ↦
    max (|R n x| ^ r - (2 : ℝ) ^ r * ε ^ r * |u n x - v x| ^ (p * r)) 0
  have hW_le : ∀ n x, ‖W n x‖ ≤ (2 : ℝ) ^ r * (C + 1) ^ r * |v x| ^ (p * r) := fun n x ↦ by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have hrem := abs_norm_add_rpow_sub_le hp hε (u n x - v x) (v x)
    simp only [Real.norm_eq_abs, sub_add_cancel] at hrem
    have hR_le : |R n x| ≤ ε * |u n x - v x| ^ p + (C + 1) * |v x| ^ p := by
      have htri : |R n x| ≤ |(|u n x| ^ p - |u n x - v x| ^ p)| + |v x| ^ p :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
      linarith
    have hpow_le := (Real.rpow_le_rpow (abs_nonneg _) hR_le hr.le).trans
      (add_rpow_le_two_rpow (by positivity) (by positivity) hr)
    rw [Real.mul_rpow hε.le (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (by linarith) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)] at hpow_le
    linarith
  have hW_pt : ∀ x, Tendsto (fun n ↦ W n x) atTop (𝓝 0) := fun x ↦ by
    have hw0 : Tendsto (fun n ↦ |u n x - v x|) atTop (𝓝 0) := by
      simpa using ((hlim x).sub_const (v x)).abs
    have hw_p0 : Tendsto (fun n ↦ |u n x - v x| ^ p) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
        (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp hw0
    have hw_q0 : Tendsto (fun n ↦ |u n x - v x| ^ (p * r)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hq.ne'] using
        (Real.continuousAt_rpow_const 0 (p * r) (Or.inr hq.le)).tendsto.comp hw0
    have hu_p : Tendsto (fun n ↦ |u n x| ^ p) atTop (𝓝 (|v x| ^ p)) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_rpow_const |v x| p (Or.inr hp.le)).tendsto.comp (hlim x).abs
    have hR0 : Tendsto (fun n ↦ |R n x| ^ r) atTop (𝓝 0) := by
      have hR_abs : Tendsto (fun n ↦ |R n x|) atTop (𝓝 0) := by
        simpa [R] using ((hu_p.sub hw_p0).sub_const (|v x| ^ p)).abs
      simpa [Function.comp_def, Real.zero_rpow hr.ne'] using
        (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.comp hR_abs
    simpa [W] using (hR0.sub (hw_q0.const_mul ((2 : ℝ) ^ r * ε ^ r))).max
      (tendsto_const_nhds (x := (0 : ℝ)))
  have hW_lim : Tendsto (fun n ↦ ∑' x, W n x) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (hv_sum.mul_left ((2 : ℝ) ^ r * (C + 1) ^ r)) hW_pt (.of_forall hW_le)
  filter_upwards [hW_lim.eventually (gt_mem_nhds (half_pos hη))] with n hWn
  have hWn_sum : Summable (W n) :=
    Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun x ↦ (Real.le_norm_self _).trans (hW_le n x))
      (hv_sum.mul_left ((2 : ℝ) ^ r * (C + 1) ^ r))
  have htsum_le : ∑' x, |R n x| ^ r ≤
      (∑' x, W n x) + (2 : ℝ) ^ r * ε ^ r * ∑' x, |u n x - v x| ^ (p * r) := by
    rw [← tsum_mul_left, ← hWn_sum.tsum_add ((hw_sum n).mul_left _)]
    exact (hR_sum n).tsum_le_tsum (fun x ↦ by
      linarith [le_max_left (|R n x| ^ r - (2 : ℝ) ^ r * ε ^ r * |u n x - v x| ^ (p * r)) 0])
      (hWn_sum.add ((hw_sum n).mul_left _))
  have hεr : ε ^ r = η / (2 * Br) := by
    dsimp [ε]
    rw [← Real.rpow_mul (div_nonneg hη.le (mul_pos zero_lt_two hBr_pos).le),
      one_div_mul_cancel hr.ne', Real.rpow_one]
  have hmul : (2 : ℝ) ^ r * ε ^ r * ∑' x, |u n x - v x| ^ (p * r) ≤ η / 2 := by
    rw [hεr]
    calc (2 : ℝ) ^ r * (η / (2 * Br)) * ∑' x, |u n x - v x| ^ (p * r)
        ≤ ((2 : ℝ) ^ r * Mw) * (η / (2 * Br)) := by
          have := mul_le_mul_of_nonneg_left (hw_bdd n)
            (by positivity : 0 ≤ (2 : ℝ) ^ r * (η / (2 * Br)))
          linarith
      _ ≤ Br * (η / (2 * Br)) := mul_le_mul_of_nonneg_right
          (by dsimp [Br]; nlinarith [Real.rpow_pos_of_pos zero_lt_two r]) (by positivity)
      _ = η / 2 := by field_simp [hBr_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  linarith

/-- **Discrete Brezis–Lieb missing-term theorem ($\ell^1$ remainder form).**
For any type `ι`, `0 < q`, and any sequence `u : ℕ → ι → ℝ` bounded in $\ell^q(\iota)$ converging
pointwise to `v : ι → ℝ`,
`∑' x, |(|u n x| ^ q - |u n x - v x| ^ q - |v x| ^ q)| → 0` as `n → ∞`. -/
theorem tendsto_tsum_abs_rpow_sub_abs {q M : ℝ} (hq : 0 < q)
    {u : ℕ → ι → ℝ} {v : ι → ℝ}
    (hu_sum : ∀ n, Summable (fun x ↦ |u n x| ^ q))
    (hu_bdd : ∀ n, ∑' x, |u n x| ^ q ≤ M)
    (hlim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n ↦ ∑' x, |(|u n x| ^ q - |u n x - v x| ^ q - |v x| ^ q)|) atTop (𝓝 0) := by
  simpa only [mul_one, Real.rpow_one] using
    (tendsto_rpow_remainder_lp hq one_pos
      (by simpa only [mul_one] using hu_sum) (by simpa only [mul_one] using hu_bdd) hlim).2

/-- **Discrete Brezis–Lieb missing-term theorem (difference of sums form).**
For any type `ι`, `0 < q`, and any $\ell^q(\iota)$-bounded sequence `u : ℕ → ι → ℝ` converging
pointwise to `v : ι → ℝ`, `v` and every `u n - v` belong to $\ell^q(\iota)$ and
`(∑' x, |u n x| ^ q) - (∑' x, |u n x - v x| ^ q) → ∑' x, |v x| ^ q`. -/
theorem tendsto_tsum_abs_rpow_sub {q M : ℝ} (hq : 0 < q)
    {u : ℕ → ι → ℝ} {v : ι → ℝ}
    (hu_sum : ∀ n, Summable (fun x ↦ |u n x| ^ q))
    (hu_bdd : ∀ n, ∑' x, |u n x| ^ q ≤ M)
    (hlim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n ↦ (∑' x, |u n x| ^ q) - ∑' x, |u n x - v x| ^ q) atTop
      (𝓝 (∑' x, |v x| ^ q)) := by
  have hv_sum := summable_abs_rpow_of_tendsto_tsum_le hq hu_sum hu_bdd hlim
  have hsub_sum : ∀ n, Summable (fun x ↦ |u n x - v x| ^ q) := fun n ↦
    summable_abs_sub_rpow_of_summable hq (hu_sum n) hv_sum
  have hdiff : Tendsto (fun n ↦
      ((∑' x, |u n x| ^ q) - ∑' x, |u n x - v x| ^ q) - ∑' x, |v x| ^ q) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_tsum_abs_rpow_sub_abs hq hu_sum hu_bdd hlim)
    rw [← (hu_sum n).tsum_sub (hsub_sum n), ← ((hu_sum n).sub (hsub_sum n)).tsum_sub hv_sum]
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (((hu_sum n).sub (hsub_sum n)).sub hv_sum).norm
  simpa using hdiff.add_const (∑' x, |v x| ^ q)

end DiscreteBrezisLieb

/-! ### 3. Euclidean distance on $\mathbb{Z}^N$ and lattice summability -/

section IntEuclidDist

@[simp, grind =] lemma intLatticePoint_add {N : ℕ} (x y : Fin N → ℤ) :
    intLatticePoint (x + y) = intLatticePoint x + intLatticePoint y := by ext i; simp

@[simp, grind =] lemma intLatticePoint_sub {N : ℕ} (x y : Fin N → ℤ) :
    intLatticePoint (x - y) = intLatticePoint x - intLatticePoint y := by ext i; simp

@[simp, grind =] lemma intLatticePoint_neg {N : ℕ} (x : Fin N → ℤ) :
    intLatticePoint (-x) = -intLatticePoint x := by ext i; simp

/-- Euclidean distance `dist (intLatticePoint x) (intLatticePoint y)` on `Fin N → ℤ`. -/
def intEuclidDist {N : ℕ} (x y : Fin N → ℤ) : ℝ :=
  dist (intLatticePoint x) (intLatticePoint y)

/-- Definitional unfolding of `intEuclidDist`. -/
lemma intEuclidDist_def {N : ℕ} (x y : Fin N → ℤ) :
    intEuclidDist x y = dist (intLatticePoint x) (intLatticePoint y) := rfl

@[simp, grind =] lemma intEuclidDist_self {N : ℕ} (x : Fin N → ℤ) : intEuclidDist x x = 0 := by
  simp [intEuclidDist_def]

lemma intEuclidDist_comm {N : ℕ} (x y : Fin N → ℤ) : intEuclidDist x y = intEuclidDist y x :=
  dist_comm _ _

lemma intEuclidDist_nonneg {N : ℕ} (x y : Fin N → ℤ) : 0 ≤ intEuclidDist x y := dist_nonneg

lemma intEuclidDist_eq_zero_iff {N : ℕ} {x y : Fin N → ℤ} : intEuclidDist x y = 0 ↔ x = y := by
  rw [intEuclidDist_def, dist_eq_zero, intLatticePoint_injective.eq_iff]

lemma intEuclidDist_pos_iff {N : ℕ} {x y : Fin N → ℤ} : 0 < intEuclidDist x y ↔ x ≠ y := by
  rw [intEuclidDist_def, dist_pos, ne_eq, intLatticePoint_injective.eq_iff]

@[simp, grind =] lemma intEuclidDist_add_left {N : ℕ} (t x y : Fin N → ℤ) :
    intEuclidDist (t + x) (t + y) = intEuclidDist x y := by simp [intEuclidDist_def, dist_eq_norm]

@[simp, grind =] lemma intEuclidDist_add_right {N : ℕ} (x y t : Fin N → ℤ) :
    intEuclidDist (x + t) (y + t) = intEuclidDist x y := by simp [intEuclidDist_def, dist_eq_norm]

@[simp, grind =] lemma intEuclidDist_neg {N : ℕ} (x y : Fin N → ℤ) :
    intEuclidDist (-x) (-y) = intEuclidDist x y := by
  rw [intEuclidDist_def, intEuclidDist_def,
    intLatticePoint_neg, intLatticePoint_neg, dist_neg_neg]

lemma intEuclidDist_eq_sqrt_sum {N : ℕ} (x y : Fin N → ℤ) :
    intEuclidDist x y = √(∑ i : Fin N, ((x i - y i : ℤ) : ℝ) ^ 2) := by
  rw [intEuclidDist_def, EuclideanSpace.dist_eq]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.dist_eq, intLatticePoint_apply, intLatticePoint_apply, sq_abs]; push_cast; rfl

lemma intEuclidDist_sq {N : ℕ} (x y : Fin N → ℤ) :
    (intEuclidDist x y) ^ 2 = ∑ i : Fin N, ((x i - y i : ℤ) : ℝ) ^ 2 := by
  rw [intEuclidDist_eq_sqrt_sum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Comparison `(intLInfDist x y : ℝ) ≤ intEuclidDist x y` on $\mathbb{Z}^N$. -/
theorem intLInfDist_le_intEuclidDist {N : ℕ} (x y : Fin N → ℤ) :
    (intLInfDist x y : ℝ) ≤ intEuclidDist x y := by
  have hsq : ((intLInfDist x y : ℝ)) ^ 2 ≤ (intEuclidDist x y) ^ 2 := by
    rw [intEuclidDist_sq]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [intLInfDist_def, intLInfNorm_def]
    · obtain ⟨i, hi⟩ := exists_natAbs_eq_intLInfNorm hN (x - y)
      have hterm : ((intLInfDist x y : ℝ)) ^ 2 = ((x i - y i : ℤ) : ℝ) ^ 2 := by
        rw [intLInfDist_def, ← hi, Pi.sub_apply]
        have hnat : ((x i - y i).natAbs : ℝ) = |((x i - y i : ℤ) : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [hnat, sq_abs]
      rw [hterm]
      exact Finset.single_le_sum (f := fun j : Fin N ↦ ((x j - y j : ℤ) : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (intEuclidDist_nonneg x y)

/-- Distinct integer lattice points are at Euclidean distance at least `1`. -/
theorem one_le_intEuclidDist_of_ne {N : ℕ} {x y : Fin N → ℤ} (hxy : x ≠ y) :
    1 ≤ intEuclidDist x y := by
  have hpos : 1 ≤ intLInfDist x y :=
    Nat.one_le_iff_ne_zero.mpr (mt intLInfDist_eq_zero_iff.mp hxy)
  exact (by exact_mod_cast hpos : (1 : ℝ) ≤ intLInfDist x y).trans
    (intLInfDist_le_intEuclidDist x y)

/-- Comparison `intEuclidDist x y ≤ (intL1Dist x y : ℝ)` on $\mathbb{Z}^N$. -/
theorem intEuclidDist_le_intL1Dist {N : ℕ} (x y : Fin N → ℤ) :
    intEuclidDist x y ≤ (intL1Dist x y : ℝ) := by
  have hL1 : (intL1Dist x y : ℝ) = ∑ i : Fin N, |((x i - y i : ℤ) : ℝ)| := by
    simpa [Int.cast_abs] using congrArg (Int.cast (R := ℝ)) (natCast_intL1Dist x y)
  have hsq : (intEuclidDist x y) ^ 2 ≤ ((intL1Dist x y : ℝ)) ^ 2 := by
    rw [intEuclidDist_sq, hL1]
    simpa only [sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin N)))
        (f := fun i ↦ |((x i - y i : ℤ) : ℝ)|) (fun _ _ ↦ abs_nonneg _)
  exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)

/-- Cauchy–Schwarz comparison `(intL1Dist x y : ℝ) ≤ √N * intEuclidDist x y` on $\mathbb{Z}^N$. -/
theorem intL1Dist_le_sqrt_mul_intEuclidDist {N : ℕ} (x y : Fin N → ℤ) :
    (intL1Dist x y : ℝ) ≤ √(N : ℝ) * intEuclidDist x y := by
  have hL1 : (intL1Dist x y : ℝ) = ∑ i : Fin N, |((x i - y i : ℤ) : ℝ)| := by
    simpa [Int.cast_abs] using congrArg (Int.cast (R := ℝ)) (natCast_intL1Dist x y)
  have hsq : ((intL1Dist x y : ℝ)) ^ 2 ≤ (√(N : ℝ) * intEuclidDist x y) ^ 2 := by
    rw [hL1, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), intEuclidDist_sq]
    simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
        (f := fun i ↦ |((x i - y i : ℤ) : ℝ)|)
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (intEuclidDist_nonneg x y))

private lemma card_intLInfBall {N : ℕ} (c : Fin N → ℤ) (r : ℕ) :
    (intLInfBall c r).card = (2 * r + 1) ^ N := by
  rw [intLInfBall_def, Fintype.card_piFinset]
  have hcard : ∀ i : Fin N, (Finset.Icc (c i - (r : ℤ)) (c i + (r : ℤ))).card = 2 * r + 1 :=
    fun i ↦ by rw [Int.card_Icc]; omega
  simp [hcard]

private lemma card_intLInfSphere_le {N : ℕ} (c : Fin N → ℤ) (k : ℕ) :
    (intLInfSphere c (k + 1)).card ≤ 2 * N * (2 * k + 3) ^ (N - 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [intLInfSphere_def, intLInfDist_def, intLInfNorm_def]
  · rw [intLInfSphere_eq_sdiff, Finset.card_sdiff_of_subset (intLInfBall_mono c (Nat.le_succ k)),
      card_intLInfBall, card_intLInfBall, show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
    set a : ℕ := 2 * k + 3; set b : ℕ := 2 * k + 1
    have hge : b ≤ a := by omega
    have hdiff : a - b = 2 := by omega
    have hpow_le : ∀ m : ℕ, a ^ m - b ^ m ≤ 2 * m * a ^ (m - 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) := by
          have hb_le : b ^ m ≤ a ^ m := Nat.pow_le_pow_left hge m
          have : b * b ^ m ≤ b * a ^ m := Nat.mul_le_mul_left b hb_le
          have : b * a ^ m ≤ a * a ^ m := Nat.mul_le_mul_right _ hge
          have : a ^ (m + 1) = a * a ^ m := pow_succ' a m
          have : b ^ (m + 1) = b * b ^ m := pow_succ' b m
          have : (a - b) * a ^ m = a * a ^ m - b * a ^ m := Nat.sub_mul a b (a ^ m)
          have : b * (a ^ m - b ^ m) = b * a ^ m - b * b ^ m := Nat.mul_sub_left_distrib b _ _
          omega
        rw [hstep, hdiff, Nat.add_sub_cancel]
        rcases m with _ | m'
        · simp
        · calc 2 * a ^ (m' + 1) + b * (a ^ (m' + 1) - b ^ (m' + 1))
              ≤ 2 * a ^ (m' + 1) + a * (2 * (m' + 1) * a ^ m') :=
                Nat.add_le_add_left (Nat.mul_le_mul hge ih) _
            _ = 2 * (m' + 2) * a ^ (m' + 1) := by rw [pow_succ' a m']; ring
    exact hpow_le N

/-- **Lattice power-law summability.** For any dimension `N ≥ 1`, center `x : Fin N → ℤ`, and
exponent `γ > N`, `y ↦ if y = x then 0 else (intEuclidDist x y) ^ (-γ)` is summable. -/
theorem summable_intEuclidDist_rpow_neg {N : ℕ} (hN : 0 < N) {γ : ℝ} (hγ : (N : ℝ) < γ)
    (x : Fin N → ℤ) :
    Summable (fun y : Fin N → ℤ ↦ if y = x then (0 : ℝ) else (intEuclidDist x y) ^ (-γ)) := by
  set g : (Fin N → ℤ) → ℝ := fun y ↦ if y = x then 0 else (intEuclidDist x y) ^ (-γ)
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    dsimp [g]; split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (intEuclidDist_nonneg x y) _
  set C₀ : ℝ := 2 * (N : ℝ) * (3 : ℝ) ^ (N - 1); set p : ℝ := γ - ((N : ℝ) - 1)
  have hshell_le : ∀ k : ℕ, ∑ y ∈ intLInfSphere x (k + 1), g y ≤
      C₀ * ((k + 1 : ℕ) : ℝ) ^ (-p) := fun k ↦ by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hpt : ∀ y ∈ intLInfSphere x (k + 1), g y ≤ ((k + 1 : ℕ) : ℝ) ^ (-γ) := fun y hy ↦ by
      have hdist : intLInfDist x y = k + 1 := mem_intLInfSphere.mp hy
      have hne : y ≠ x := fun h ↦ by subst h; simp at hdist
      dsimp [g]; rw [ite_eq_right hne]
      exact Real.rpow_le_rpow_of_nonpos hk_pos
        (by rw [← hdist]; exact intLInfDist_le_intEuclidDist x y)
        (by linarith [Nat.cast_pos (α := ℝ).mpr hN])
    have hcard_r : ((intLInfSphere x (k + 1)).card : ℝ) ≤
        C₀ * ((k + 1 : ℕ) : ℝ) ^ (N - 1) := by
      have hnat2 : (intLInfSphere x (k + 1)).card ≤ 2 * N * (3 * (k + 1)) ^ (N - 1) :=
        (card_intLInfSphere_le x k).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 * k + 3 ≤ 3 * (k + 1)) _))
      have hcast : ((intLInfSphere x (k + 1)).card : ℝ) ≤
          ((2 * N * (3 * (k + 1)) ^ (N - 1) : ℕ) : ℝ) := by exact_mod_cast hnat2
      refine hcast.trans_eq ?_; dsimp [C₀]; push_cast; rw [mul_pow]; ring
    calc ∑ y ∈ intLInfSphere x (k + 1), g y
        ≤ ((intLInfSphere x (k + 1)).card : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-γ) := by
          simpa using Finset.sum_le_sum hpt
      _ ≤ (C₀ * ((k + 1 : ℕ) : ℝ) ^ (N - 1)) * ((k + 1 : ℕ) : ℝ) ^ (-γ) :=
          mul_le_mul_of_nonneg_right hcard_r (Real.rpow_nonneg hk_pos.le _)
      _ = C₀ * (((k + 1 : ℕ) : ℝ) ^ ((N - 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-γ)) := by
          rw [Real.rpow_natCast]; ring
      _ = C₀ * ((k + 1 : ℕ) : ℝ) ^ (-p) := by
          rw [← Real.rpow_add hk_pos, Nat.cast_sub hN, Nat.cast_one]; dsimp [p]; congr 2; ring
  have hp_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-p)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by dsimp [p]; linarith))).congr
      fun k ↦ (Real.rpow_neg (Nat.cast_nonneg _) p).symm
  refine summable_of_sum_le hg_nn (c := C₀ * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-p)) fun s ↦ ?_
  set R : ℕ := s.sup fun y ↦ intLInfDist x y
  have hs_sub : s ⊆ intLInfBall x R := fun y hy ↦
    mem_intLInfBall.mpr (Finset.le_sup (f := fun z ↦ intLInfDist x z) hy)
  have hball_eq : ∑ y ∈ intLInfBall x R, g y =
      ∑ k ∈ Finset.range R, ∑ y ∈ intLInfSphere x (k + 1), g y := by
    induction R with
    | zero =>
      rw [intLInfBall_zero, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty]; simp [g]
    | succ r ih =>
      rw [Finset.sum_range_succ, ← ih, intLInfSphere_eq_sdiff,
        Finset.sum_sdiff_eq_sub (intLInfBall_mono x (Nat.le_succ r)), add_sub_cancel]
  calc ∑ y ∈ s, g y
      ≤ ∑ y ∈ intLInfBall x R, g y :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ hg_nn _
    _ = ∑ k ∈ Finset.range R, ∑ y ∈ intLInfSphere x (k + 1), g y := hball_eq
    _ ≤ C₀ * ∑ k ∈ Finset.range R, ((k + 1 : ℕ) : ℝ) ^ (-p) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hshell_le k
    _ ≤ C₀ * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-p) :=
        mul_le_mul_of_nonneg_left
          (hp_sum.sum_le_tsum (Finset.range R) (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (by positivity)

end IntEuclidDist

/-! ### 4. Discrete Hardy–Littlewood–Sobolev inequalities on $\mathbb{Z}^N$ -/

section DiscreteHLS

/-- Discrete Riesz bilinear sum on $\mathbb{Z}^N$ with Euclidean distance kernel
`(intEuclidDist x y) ^ (-(N - α))` and diagonal excluded. -/
def discreteRieszSum {N : ℕ} (α : ℝ) (f g : (Fin N → ℤ) → ℝ) : ℝ :=
  ∑' z : (Fin N → ℤ) × (Fin N → ℤ),
    if z.1 = z.2 then 0 else f z.1 * g z.2 / (intEuclidDist z.1 z.2) ^ ((N : ℝ) - α)

/-- Definitional unfolding of `discreteRieszSum`. -/
lemma discreteRieszSum_def {N : ℕ} (α : ℝ) (f g : (Fin N → ℤ) → ℝ) :
    discreteRieszSum α f g =
      ∑' z : (Fin N → ℤ) × (Fin N → ℤ),
        if z.1 = z.2 then 0 else f z.1 * g z.2 / (intEuclidDist z.1 z.2) ^ ((N : ℝ) - α) := rfl

@[simp, grind =] lemma discreteRieszSum_zero_left {N : ℕ} (α : ℝ) (g : (Fin N → ℤ) → ℝ) :
    discreteRieszSum α 0 g = 0 := by simp [discreteRieszSum_def]

@[simp, grind =] lemma discreteRieszSum_zero_right {N : ℕ} (α : ℝ) (f : (Fin N → ℤ) → ℝ) :
    discreteRieszSum α f 0 = 0 := by simp [discreteRieszSum_def]

lemma discreteRieszSum_comm {N : ℕ} (α : ℝ) (f g : (Fin N → ℤ) → ℝ) :
    discreteRieszSum α f g = discreteRieszSum α g f := by
  rw [discreteRieszSum_def, discreteRieszSum_def,
    ← (Equiv.prodComm (Fin N → ℤ) (Fin N → ℤ)).tsum_eq]
  congr 1; ext ⟨x, y⟩
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, eq_comm, intEuclidDist_comm y x,
    mul_comm (f y) (g x)]

/-- Discrete Riesz bilinear sum on $\mathbb{Z}^N$ with $\ell_1$ lattice distance kernel
`(intL1Dist x y : ℝ) ^ (-(N - α))` and diagonal excluded. -/
def discreteL1RieszSum {N : ℕ} (α : ℝ) (f g : (Fin N → ℤ) → ℝ) : ℝ :=
  ∑' z : (Fin N → ℤ) × (Fin N → ℤ),
    if z.1 = z.2 then 0 else f z.1 * g z.2 / (intL1Dist z.1 z.2 : ℝ) ^ ((N : ℝ) - α)

/-- Definitional unfolding of `discreteL1RieszSum`. -/
lemma discreteL1RieszSum_def {N : ℕ} (α : ℝ) (f g : (Fin N → ℤ) → ℝ) :
    discreteL1RieszSum α f g =
      ∑' z : (Fin N → ℤ) × (Fin N → ℤ),
        if z.1 = z.2 then 0 else f z.1 * g z.2 / (intL1Dist z.1 z.2 : ℝ) ^ ((N : ℝ) - α) := rfl

@[simp, grind =] lemma discreteL1RieszSum_zero_left {N : ℕ} (α : ℝ) (g : (Fin N → ℤ) → ℝ) :
    discreteL1RieszSum α 0 g = 0 := by simp [discreteL1RieszSum_def]

@[simp, grind =] lemma discreteL1RieszSum_zero_right {N : ℕ} (α : ℝ) (f : (Fin N → ℤ) → ℝ) :
    discreteL1RieszSum α f 0 = 0 := by simp [discreteL1RieszSum_def]

lemma discreteL1RieszSum_comm {N : ℕ} (α : ℝ) (f g : (Fin N → ℤ) → ℝ) :
    discreteL1RieszSum α f g = discreteL1RieszSum α g f := by
  rw [discreteL1RieszSum_def, discreteL1RieszSum_def,
    ← (Equiv.prodComm (Fin N → ℤ) (Fin N → ℤ)).tsum_eq]
  congr 1; ext ⟨x, y⟩
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, eq_comm, intL1Dist_comm y x,
    mul_comm (f y) (g x)]

private def latticeUnitCube {N : ℕ} (x : Fin N → ℤ) : Set (EuclideanSpace ℝ (Fin N)) :=
  (WithLp.ofLp (p := 2)) ⁻¹' (Set.univ.pi fun i : Fin N ↦ Ico (x i : ℝ) ((x i : ℝ) + 1))

private lemma measurableSet_latticeUnitCube {N : ℕ} (x : Fin N → ℤ) :
    MeasurableSet (latticeUnitCube x) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin N)).measurable

private lemma volume_latticeUnitCube {N : ℕ} (x : Fin N → ℤ) : volume (latticeUnitCube x) = 1 := by
  have hpi : MeasurableSet (Set.univ.pi fun i : Fin N ↦ Ico (x i : ℝ) ((x i : ℝ) + 1)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  rw [latticeUnitCube, (PiLp.volume_preserving_ofLp (Fin N)).measure_preimage hpi.nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Ico]

private lemma latticeUnitCube_pairwiseDisjoint {N : ℕ} :
    Pairwise (Disjoint on (@latticeUnitCube N)) := by
  intro x y hxy; change Disjoint (latticeUnitCube x) (latticeUnitCube y); rw [Set.disjoint_left]
  intro ξ hx hy; apply hxy; ext i
  have hxi := hx i (Set.mem_univ i); have hyi := hy i (Set.mem_univ i)
  have h1 : x i < y i + 1 := by exact_mod_cast (lt_of_le_of_lt hxi.1 hyi.2)
  have h2 : y i < x i + 1 := by exact_mod_cast (lt_of_le_of_lt hyi.1 hxi.2)
  omega

private def floorLattice {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) : Fin N → ℤ := fun i ↦ ⌊ξ i⌋

private lemma mem_latticeUnitCube_iff_floor {N : ℕ} (x : Fin N → ℤ)
    (ξ : EuclideanSpace ℝ (Fin N)) : ξ ∈ latticeUnitCube x ↔ floorLattice ξ = x :=
  ⟨fun h ↦ funext fun i ↦ Int.floor_eq_iff.mpr (h i (Set.mem_univ i)),
    fun h i _ ↦ Int.floor_eq_iff.mp (congrFun h i)⟩

private lemma measurable_stepLattice {N : ℕ} (f : (Fin N → ℤ) → ℝ) :
    Measurable (fun ξ : EuclideanSpace ℝ (Fin N) ↦ f (floorLattice ξ)) :=
  (measurable_of_countable f).comp (measurable_pi_iff.mpr fun i ↦
    Int.measurable_floor.comp (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).measurable)

private lemma memLp_stepLattice {N : ℕ} {r : ℝ} (hr : 0 < r) (f : (Fin N → ℤ) → ℝ)
    (hf : Summable (fun x ↦ |f x| ^ r)) :
    let F : EuclideanSpace ℝ (Fin N) → ℝ := fun ξ ↦ |f (floorLattice ξ)|
    MemLp F (ENNReal.ofReal r) volume ∧
      (eLpNorm F (ENNReal.ofReal r) volume).toReal = (∑' x, |f x| ^ r) ^ (1 / r) := by
  intro F
  have hF_meas : Measurable F := measurable_stepLattice (fun x ↦ |f x|)
  have hcover : (⋃ x : Fin N → ℤ, latticeUnitCube x) = Set.univ := by
    ext ξ; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨floorLattice ξ, (mem_latticeUnitCube_iff_floor _ _).mpr rfl⟩
  have hlint : ∫⁻ ξ, ‖F ξ‖ₑ ^ r ∂volume = ENNReal.ofReal (∑' x, |f x| ^ r) := by
    rw [← setLIntegral_univ, ← hcover,
      lintegral_iUnion (fun x ↦ measurableSet_latticeUnitCube x) latticeUnitCube_pairwiseDisjoint]
    have hterm : ∀ x : Fin N → ℤ,
        ∫⁻ ξ in latticeUnitCube x, ‖F ξ‖ₑ ^ r ∂volume = ENNReal.ofReal (|f x| ^ r) := fun x ↦ by
      have hcongr : ∫⁻ ξ in latticeUnitCube x, ‖F ξ‖ₑ ^ r ∂volume =
          ∫⁻ _ξ in latticeUnitCube x, ENNReal.ofReal (|f x| ^ r) ∂volume := by
        refine setLIntegral_congr_fun (measurableSet_latticeUnitCube x) fun ξ hξ ↦ ?_
        dsimp [F]
        rw [(mem_latticeUnitCube_iff_floor x ξ).mp hξ, Real.eNorm_of_nonneg (abs_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
      rw [hcongr, setLIntegral_const, volume_latticeUnitCube, mul_one]
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hf).symm
  have heLp : eLpNorm F (ENNReal.ofReal r) volume =
      (ENNReal.ofReal (∑' x, |f x| ^ r)) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
      hF_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le, hlint]
  have hsum_nn : 0 ≤ ∑' x, |f x| ^ r := tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hmem : MemLp F (ENNReal.ofReal r) volume :=
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hr)).mpr
      (by rw [heLp]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  refine ⟨hmem, ?_⟩
  rw [heLp, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hsum_nn]

private lemma norm_sub_le_of_mem_latticeUnitCube {N : ℕ} {x y : Fin N → ℤ} (hxy : x ≠ y)
    {ξ η : EuclideanSpace ℝ (Fin N)} (hξ : ξ ∈ latticeUnitCube x) (hη : η ∈ latticeUnitCube y) :
    ‖ξ - η‖ ≤ (1 + √(N : ℝ)) * intEuclidDist x y := by
  have herr : ‖(ξ - η) - (intLatticePoint x - intLatticePoint y)‖ ≤ √(N : ℝ) := by
    rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
    calc ∑ i : Fin N, ‖((ξ - η) - (intLatticePoint x - intLatticePoint y)) i‖ ^ 2
        ≤ ∑ _i : Fin N, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hxi := hξ i (Set.mem_univ i); have hyi := hη i (Set.mem_univ i)
          have hle : |ξ i - η i - ((x i : ℝ) - (y i : ℝ))| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
          rw [Real.norm_eq_abs]
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg (abs_nonneg _)] using hle)
      _ = (N : ℝ) := by simp
  have h1 := norm_add_le (intLatticePoint x - intLatticePoint y)
    ((ξ - η) - (intLatticePoint x - intLatticePoint y))
  rw [add_sub_cancel, ← dist_eq_norm (intLatticePoint x) (intLatticePoint y),
    ← intEuclidDist_def] at h1
  nlinarith [Real.sqrt_nonneg (N : ℝ), one_le_intEuclidDist_of_ne hxy]

private lemma exists_discreteRieszSum_le_eq {N : ℕ} {α r s : ℝ}
    (hα₀ : 0 < α) (hαN : α < N) (hr : 1 < r) (hs : 1 < s)
    (heq : 1 / r + 1 / s + ((N : ℝ) - α) / (N : ℝ) = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : (Fin N → ℤ) → ℝ),
      Summable (fun x ↦ |f x| ^ r) → Summable (fun x ↦ |g x| ^ s) →
      Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
        if z.1 = z.2 then 0 else |f z.1| * |g z.2| / (intEuclidDist z.1 z.2) ^ ((N : ℝ) - α)) ∧
      discreteRieszSum α (fun x ↦ |f x|) (fun x ↦ |g x|) ≤
        C * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ s) ^ (1 / s) := by
  set μ : ℝ := (N : ℝ) - α
  have hμ₀ : 0 < μ := sub_pos.mpr hαN
  have hμN : μ < Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [finrank_euclideanSpace_fin]; dsimp [μ]; linarith
  have hsum' : 1 / r + 1 / s + μ / (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) = 2 := by
    rw [finrank_euclideanSpace_fin]; exact heq
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_asymmetric_riesz_const
    (E := EuclideanSpace ℝ (Fin N)) volume hμ₀ hμN hr hs hsum'
  set K : ℝ := (1 + √(N : ℝ)) ^ μ
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (by positivity) μ
  refine ⟨K * C₀, mul_pos hK_pos hC₀_pos, fun f g hf hg ↦ ?_⟩
  set F : EuclideanSpace ℝ (Fin N) → ℝ := fun ξ ↦ |f (floorLattice ξ)|
  set G : EuclideanSpace ℝ (Fin N) → ℝ := fun η ↦ |g (floorLattice η)|
  obtain ⟨hF_lp, hF_norm⟩ := memLp_stepLattice (zero_lt_one.trans hr) f hf
  obtain ⟨hG_lp, hG_norm⟩ := memLp_stepLattice (zero_lt_one.trans hs) g hg
  obtain ⟨hInt, hBnd⟩ := hC₀ F G hF_lp hG_lp
  rw [hF_norm, hG_norm, abs_of_nonneg (integral_nonneg fun z ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _))]
    at hBnd
  set term : (Fin N → ℤ) × (Fin N → ℤ) → ℝ := fun z ↦
    if z.1 = z.2 then 0 else |f z.1| * |g z.2| / (intEuclidDist z.1 z.2) ^ μ
  have hterm_nn : ∀ z, 0 ≤ term z := fun z ↦ by
    dsimp [term]; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (Real.rpow_nonneg (intEuclidDist_nonneg _ _) _)
  have hcube_bound : ∀ z : (Fin N → ℤ) × (Fin N → ℤ),
      term z ≤ K * ∫ w in latticeUnitCube z.1 ×ˢ latticeUnitCube z.2,
        F w.1 * G w.2 * ‖w.1 - w.2‖ ^ (-μ) ∂(volume.prod volume) := fun z ↦ by
    dsimp [term]; split_ifs with hxy
    · exact mul_nonneg hK_pos.le (setIntegral_nonneg
        ((measurableSet_latticeUnitCube z.1).prod (measurableSet_latticeUnitCube z.2))
        fun w _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (Real.rpow_nonneg (norm_nonneg _) _))
    · have hS_meas : MeasurableSet (latticeUnitCube z.1 ×ˢ latticeUnitCube z.2) :=
        (measurableSet_latticeUnitCube z.1).prod (measurableSet_latticeUnitCube z.2)
      have hS_vol : (volume.prod volume) (latticeUnitCube z.1 ×ˢ latticeUnitCube z.2) = 1 := by
        rw [Measure.prod_prod, volume_latticeUnitCube, volume_latticeUnitCube, mul_one]
      have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          |f z.1| * |g z.2| / (intEuclidDist z.1 z.2) ^ μ)
          (latticeUnitCube z.1 ×ˢ latticeUnitCube z.2) (volume.prod volume) :=
        integrableOn_const (by rw [hS_vol]; exact ENNReal.one_ne_top)
      have hconst_eq : ∫ _w in latticeUnitCube z.1 ×ˢ latticeUnitCube z.2,
          |f z.1| * |g z.2| / (intEuclidDist z.1 z.2) ^ μ ∂(volume.prod volume) =
          |f z.1| * |g z.2| / (intEuclidDist z.1 z.2) ^ μ := by
        rw [setIntegral_const, Measure.real, hS_vol, ENNReal.toReal_one, one_smul]
      rw [← hconst_eq, ← integral_const_mul]
      refine setIntegral_mono_on hconst_int (hInt.integrableOn.const_mul K) hS_meas fun w hw ↦ ?_
      have hfl1 : floorLattice w.1 = z.1 := (mem_latticeUnitCube_iff_floor z.1 w.1).mp hw.1
      have hfl2 : floorLattice w.2 = z.2 := (mem_latticeUnitCube_iff_floor z.2 w.2).mp hw.2
      dsimp only [F, G]; rw [hfl1, hfl2]
      have hpos_w : 0 < ‖w.1 - w.2‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hxy (by rw [← hfl1, ← hfl2, h]))
      have hpow_le : ((1 + √(N : ℝ)) * intEuclidDist z.1 z.2) ^ (-μ) ≤ ‖w.1 - w.2‖ ^ (-μ) :=
        Real.rpow_le_rpow_of_nonpos hpos_w
          (norm_sub_le_of_mem_latticeUnitCube hxy hw.1 hw.2) (by linarith)
      rw [Real.mul_rpow (by positivity) (intEuclidDist_nonneg _ _),
        Real.rpow_neg (by positivity), Real.rpow_neg (intEuclidDist_nonneg _ _)] at hpow_le
      have hinv_le : ((intEuclidDist z.1 z.2) ^ μ)⁻¹ ≤ K * ‖w.1 - w.2‖ ^ (-μ) := by
        have := mul_le_mul_of_nonneg_left hpow_le hK_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at this
      calc |f z.1| * |g z.2| / (intEuclidDist z.1 z.2) ^ μ
          = |f z.1| * |g z.2| * ((intEuclidDist z.1 z.2) ^ μ)⁻¹ := div_eq_mul_inv _ _
        _ ≤ |f z.1| * |g z.2| * (K * ‖w.1 - w.2‖ ^ (-μ)) :=
            mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = K * (|f z.1| * |g z.2| * ‖w.1 - w.2‖ ^ (-μ)) := by ring
  have hfin_bound : ∀ S : Finset ((Fin N → ℤ) × (Fin N → ℤ)),
      ∑ z ∈ S, term z ≤ K * C₀ * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ s) ^ (1 / s) := by
    intro S
    have hdisj : Set.PairwiseDisjoint (S : Set ((Fin N → ℤ) × (Fin N → ℤ)))
        (fun z ↦ latticeUnitCube z.1 ×ˢ latticeUnitCube z.2) := by
      intro z₁ _ z₂ _ hne
      rcases ne_or_eq z₁.1 z₂.1 with h1 | h1
      · exact (latticeUnitCube_pairwiseDisjoint h1).set_prod_left _ _
      · exact (latticeUnitCube_pairwiseDisjoint fun h ↦ hne (Prod.ext h1 h)).set_prod_right _ _
    have hsum_int : ∑ z ∈ S, ∫ w in latticeUnitCube z.1 ×ˢ latticeUnitCube z.2,
          F w.1 * G w.2 * ‖w.1 - w.2‖ ^ (-μ) ∂(volume.prod volume) =
        ∫ w in ⋃ z ∈ S, (latticeUnitCube z.1 ×ˢ latticeUnitCube z.2),
          F w.1 * G w.2 * ‖w.1 - w.2‖ ^ (-μ) ∂(volume.prod volume) :=
      (integral_biUnion_finset S (fun z _ ↦ (measurableSet_latticeUnitCube z.1).prod
        (measurableSet_latticeUnitCube z.2)) hdisj (fun _ _ ↦ hInt.integrableOn)).symm
    have hle_total := setIntegral_le_integral hInt (s := ⋃ z ∈ S,
      (latticeUnitCube z.1 ×ˢ latticeUnitCube z.2)) (.of_forall fun w ↦
        mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _))
    calc ∑ z ∈ S, term z
        ≤ K * ∫ w in ⋃ z ∈ S, (latticeUnitCube z.1 ×ˢ latticeUnitCube z.2),
            F w.1 * G w.2 * ‖w.1 - w.2‖ ^ (-μ) ∂(volume.prod volume) := by
          rw [← hsum_int, Finset.mul_sum]; exact Finset.sum_le_sum fun z _ ↦ hcube_bound z
      _ ≤ K * (C₀ * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ s) ^ (1 / s)) :=
          mul_le_mul_of_nonneg_left (hle_total.trans hBnd) hK_pos.le
      _ = K * C₀ * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ s) ^ (1 / s) := by ring
  have hsum_term : Summable term := summable_of_sum_le hterm_nn hfin_bound
  exact ⟨hsum_term, by rw [discreteRieszSum_def]; exact hsum_term.tsum_le_of_sum_le hfin_bound⟩

/-- **Discrete Hardy–Littlewood–Sobolev inequality on $\mathbb{Z}^N$ (Euclidean kernel).**
For `0 < α < N`, `1 < r`, `1 < s`, and `1 / r + 1 / s + (N - α) / N ≥ 2`, there exists `C > 0`
such that for all `f ∈ ℓ^r(ℤ^N)` and `g ∈ ℓ^s(ℤ^N)`, both absolute and signed discrete Riesz sums
are summable and bounded by `C * ‖f‖_r * ‖g‖_s`. -/
theorem exists_discreteRieszSum_le {N : ℕ} {α r s : ℝ}
    (hα₀ : 0 < α) (hαN : α < N) (hr : 1 < r) (hs : 1 < s)
    (hge : 2 ≤ 1 / r + 1 / s + ((N : ℝ) - α) / (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : (Fin N → ℤ) → ℝ),
      Summable (fun x ↦ |f x| ^ r) → Summable (fun x ↦ |g x| ^ s) →
      Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
        if z.1 = z.2 then 0 else |f z.1| * |g z.2| / (intEuclidDist z.1 z.2) ^ ((N : ℝ) - α)) ∧
      Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
        if z.1 = z.2 then 0 else f z.1 * g z.2 / (intEuclidDist z.1 z.2) ^ ((N : ℝ) - α)) ∧
      discreteRieszSum α (fun x ↦ |f x|) (fun x ↦ |g x|) ≤
        C * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ s) ^ (1 / s) ∧
      |discreteRieszSum α f g| ≤
        C * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ s) ^ (1 / s) := by
  have hN : (0 : ℝ) < N := hα₀.trans hαN
  have hr₀ : 0 < r := zero_lt_one.trans hr; have hs₀ : 0 < s := zero_lt_one.trans hs
  set t : ℝ := 2 - ((N : ℝ) - α) / (N : ℝ)
  have ht_pos : 0 < t := by
    have : ((N : ℝ) - α) / (N : ℝ) < 1 := (div_lt_one hN).mpr (by linarith)
    dsimp [t]; linarith
  have hinv_pos : 0 < 1 / r + 1 / s := by positivity
  set lam : ℝ := t / (1 / r + 1 / s)
  have hlam_pos : 0 < lam := div_pos ht_pos hinv_pos
  have hlam_le : lam ≤ 1 := (div_le_one hinv_pos).mpr (by dsimp [t]; linarith)
  set r' : ℝ := r / lam; set s' : ℝ := s / lam
  have hrr' : r ≤ r' := (le_div_iff₀ hlam_pos).mpr (by nlinarith)
  have hss' : s ≤ s' := (le_div_iff₀ hlam_pos).mpr (by nlinarith)
  have heq : 1 / r' + 1 / s' + ((N : ℝ) - α) / (N : ℝ) = 2 := by
    dsimp [r', s', lam, t]; field_simp [hN.ne', hr₀.ne', hs₀.ne', hinv_pos.ne']; ring
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_discreteRieszSum_le_eq hα₀ hαN (hr.trans_le hrr') (hs.trans_le hss') heq
  refine ⟨C, hC_pos, fun f g hf hg ↦ ?_⟩
  obtain ⟨habs_sum, habs_le⟩ :=
    hC f g (summable_abs_rpow_of_le hr₀ hrr' hf) (summable_abs_rpow_of_le hs₀ hss' hg)
  have hnorm_eq : ∀ z : (Fin N → ℤ) × (Fin N → ℤ),
      ‖if z.1 = z.2 then 0 else f z.1 * g z.2 / (intEuclidDist z.1 z.2) ^ ((N : ℝ) - α)‖ =
      if z.1 = z.2 then 0 else |f z.1| * |g z.2| / (intEuclidDist z.1 z.2) ^ ((N : ℝ) - α) :=
    fun z ↦ by
      split_ifs <;> [simp; rw [Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (intEuclidDist_nonneg _ _) _)]]
  have hnorm_sum : Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
      ‖if z.1 = z.2 then 0 else f z.1 * g z.2 / (intEuclidDist z.1 z.2) ^ ((N : ℝ) - α)‖) :=
    habs_sum.congr fun z ↦ (hnorm_eq z).symm
  have hbd_abs : discreteRieszSum α (fun x ↦ |f x|) (fun x ↦ |g x|) ≤
      C * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ s) ^ (1 / s) :=
    habs_le.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (rpow_tsum_abs_rpow_le_of_le hr₀ hrr' hf) hC_pos.le)
      (rpow_tsum_abs_rpow_le_of_le hs₀ hss' hg)
      (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      (mul_nonneg hC_pos.le
        (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)))
  have hbd_signed : |discreteRieszSum α f g| ≤
      discreteRieszSum α (fun x ↦ |f x|) (fun x ↦ |g x|) := by
    rw [discreteRieszSum_def, discreteRieszSum_def, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans_eq (tsum_congr hnorm_eq)
  exact ⟨habs_sum, hnorm_sum.of_norm, hbd_abs, hbd_signed.trans hbd_abs⟩

/-- **Discrete Hardy–Littlewood–Sobolev inequality on $\mathbb{Z}^N$ ($\ell_1$ kernel).**
Under the same hypotheses as `exists_discreteRieszSum_le`, the same constant bounds the $\ell_1$
Riesz bilinear sum `discreteL1RieszSum`. -/
theorem exists_discreteL1RieszSum_le {N : ℕ} {α r s : ℝ}
    (hα₀ : 0 < α) (hαN : α < N) (hr : 1 < r) (hs : 1 < s)
    (hge : 2 ≤ 1 / r + 1 / s + ((N : ℝ) - α) / (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : (Fin N → ℤ) → ℝ),
      Summable (fun x ↦ |f x| ^ r) → Summable (fun x ↦ |g x| ^ s) →
      Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
        if z.1 = z.2 then 0 else |f z.1| * |g z.2| / (intL1Dist z.1 z.2 : ℝ) ^ ((N : ℝ) - α)) ∧
      Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
        if z.1 = z.2 then 0 else f z.1 * g z.2 / (intL1Dist z.1 z.2 : ℝ) ^ ((N : ℝ) - α)) ∧
      discreteL1RieszSum α (fun x ↦ |f x|) (fun x ↦ |g x|) ≤
        C * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ s) ^ (1 / s) ∧
      |discreteL1RieszSum α f g| ≤
        C * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ s) ^ (1 / s) := by
  have hμ₀ : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  obtain ⟨C, hC_pos, hC⟩ := exists_discreteRieszSum_le hα₀ hαN hr hs hge
  refine ⟨C, hC_pos, fun f g hf hg ↦ ?_⟩
  obtain ⟨hE_abs, _, hE_bd, _⟩ := hC f g hf hg
  have hpt : ∀ z : (Fin N → ℤ) × (Fin N → ℤ),
      (if z.1 = z.2 then 0 else |f z.1| * |g z.2| / (intL1Dist z.1 z.2 : ℝ) ^ ((N : ℝ) - α)) ≤
      (if z.1 = z.2 then 0 else |f z.1| * |g z.2| / (intEuclidDist z.1 z.2) ^ ((N : ℝ) - α)) := by
    intro z; split_ifs with hxy
    · exact le_rfl
    · exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (Real.rpow_pos_of_pos (intEuclidDist_pos_iff.mpr hxy) _)
        (Real.rpow_le_rpow (intEuclidDist_nonneg _ _) (intEuclidDist_le_intL1Dist _ _) hμ₀.le)
  have hL1_abs : Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
      if z.1 = z.2 then 0 else |f z.1| * |g z.2| / (intL1Dist z.1 z.2 : ℝ) ^ ((N : ℝ) - α)) :=
    Summable.of_nonneg_of_le (fun z ↦ by
      split_ifs <;> [exact le_rfl; exact div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)]) hpt hE_abs
  have hnorm_eq : ∀ z : (Fin N → ℤ) × (Fin N → ℤ),
      ‖if z.1 = z.2 then 0 else f z.1 * g z.2 / (intL1Dist z.1 z.2 : ℝ) ^ ((N : ℝ) - α)‖ =
      if z.1 = z.2 then 0 else |f z.1| * |g z.2| / (intL1Dist z.1 z.2 : ℝ) ^ ((N : ℝ) - α) :=
    fun z ↦ by
      split_ifs <;> [simp; rw [Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]]
  have hnorm_sum : Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
      ‖if z.1 = z.2 then 0 else f z.1 * g z.2 / (intL1Dist z.1 z.2 : ℝ) ^ ((N : ℝ) - α)‖) :=
    hL1_abs.congr fun z ↦ (hnorm_eq z).symm
  have hL1_bd : discreteL1RieszSum α (fun x ↦ |f x|) (fun x ↦ |g x|) ≤
      C * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ s) ^ (1 / s) :=
    (hL1_abs.tsum_le_tsum hpt hE_abs).trans hE_bd
  have hL1_abs_le : |discreteL1RieszSum α f g| ≤
      discreteL1RieszSum α (fun x ↦ |f x|) (fun x ↦ |g x|) := by
    rw [discreteL1RieszSum_def, discreteL1RieszSum_def, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans_eq (tsum_congr hnorm_eq)
  exact ⟨hL1_abs, hnorm_sum.of_norm, hL1_bd, hL1_abs_le.trans hL1_bd⟩

end DiscreteHLS

/-! ### 5. Discrete nonlocal Brezis–Lieb lemmas on $\mathbb{Z}^N$ -/

section DiscreteNonlocalBrezisLieb

private lemma tsum_ite_finset {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) :
    (∑' x, if x ∈ S then f x else (0 : ℝ)) = ∑ x ∈ S, f x :=
  (tsum_eq_sum (s := S) fun _ hx ↦ ite_eq_right hx).trans
    (Finset.sum_congr rfl fun _ hx ↦ ite_eq_left hx)

private lemma exists_finset_tail_lt {ι : Type*} [DecidableEq ι] {f : ι → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf : Summable f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset ι, ∑' x, (if x ∈ S then (0 : ℝ) else f x) < δ := by
  have hhas := hf.hasSum; rw [HasSum, Metric.tendsto_nhds] at hhas
  obtain ⟨S, hS⟩ := (hhas δ hδ).exists
  refine ⟨S, ?_⟩
  have h1 : Summable (fun x ↦ if x ∈ S then f x else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := S) fun _ hx ↦ ite_eq_right hx
  have h2 : Summable (fun x ↦ if x ∈ S then (0 : ℝ) else f x) :=
    Summable.of_nonneg_of_le (fun x ↦ by split_ifs <;> [exact le_rfl; exact hf_nn x])
      (fun x ↦ by split_ifs <;> [exact hf_nn x; exact le_rfl]) hf
  have hadd : (∑' x, if x ∈ S then f x else (0 : ℝ)) +
      (∑' x, if x ∈ S then (0 : ℝ) else f x) = ∑' x, f x := by
    rw [← h1.tsum_add h2]; congr 1; ext x; split_ifs <;> ring
  rw [tsum_ite_finset] at hadd
  have hnn : 0 ≤ (∑' x, f x) - ∑ x ∈ S, f x :=
    sub_nonneg.mpr (hf.sum_le_tsum S fun x _ ↦ hf_nn x)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hnn] at hS; linarith

private lemma symmetric_hls_params {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hαN : α < N) :
    let r : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
    1 < r ∧ 2 ≤ 1 / r + 1 / r + ((N : ℝ) - α) / (N : ℝ) := by
  have hN : (0 : ℝ) < N := hα₀.trans hαN
  refine ⟨(one_lt_div (by positivity)).mpr (by linarith), ?_⟩
  exact (show 1 / (2 * (N : ℝ) / ((N : ℝ) + α)) + 1 / (2 * (N : ℝ) / ((N : ℝ) + α)) +
      ((N : ℝ) - α) / (N : ℝ) = 2 by
    field_simp [hN.ne', (by positivity : (N : ℝ) + α ≠ 0)]; ring).ge

private lemma exists_symmetric_kernel_hls {N : ℕ} {α C_K : ℝ} (hα₀ : 0 < α) (hαN : α < N)
    {K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (hK_nn : ∀ x y, 0 ≤ K x y) (hK_diag : ∀ x, K x x = 0)
    (hK_le : ∀ x y, x ≠ y → K x y ≤ C_K / (intEuclidDist x y) ^ ((N : ℝ) - α)) :
    let r : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : (Fin N → ℤ) → ℝ,
      Summable (fun x ↦ |f x| ^ r) → Summable (fun x ↦ |g x| ^ r) →
      Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦ K z.1 z.2 * f z.1 * g z.2) ∧
      |∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * f z.1 * g z.2| ≤
        C * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ r) ^ (1 / r) := by
  set r : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
  obtain ⟨hr_gt1, hge⟩ := symmetric_hls_params hα₀ hαN
  obtain ⟨C₀, hC₀_pos, hHLS⟩ := exists_discreteRieszSum_le hα₀ hαN hr_gt1 hr_gt1 hge
  refine ⟨max C_K 0 * C₀, mul_nonneg (le_max_right _ _) hC₀_pos.le, fun f g hf hg ↦ ?_⟩
  obtain ⟨hR_sum, _, hR_bd, _⟩ := hHLS f g hf hg
  have hpt : ∀ z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |f z.1| * |g z.2| ≤
      max C_K 0 * (if z.1 = z.2 then 0 else
        |f z.1| * |g z.2| / (intEuclidDist z.1 z.2) ^ ((N : ℝ) - α)) := fun z ↦ by
    split_ifs with hxy
    · rw [hxy, hK_diag]; simp
    · have hle : K z.1 z.2 ≤ max C_K 0 / (intEuclidDist z.1 z.2) ^ ((N : ℝ) - α) :=
        (hK_le z.1 z.2 hxy).trans (div_le_div_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (intEuclidDist_nonneg _ _) _))
      calc K z.1 z.2 * |f z.1| * |g z.2|
          ≤ (max C_K 0 / (intEuclidDist z.1 z.2) ^ ((N : ℝ) - α)) * (|f z.1| * |g z.2|) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hle (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = max C_K 0 * (|f z.1| * |g z.2| / (intEuclidDist z.1 z.2) ^ ((N : ℝ) - α)) := by ring
  have habs_sum : Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
      K z.1 z.2 * |f z.1| * |g z.2|) :=
    Summable.of_nonneg_of_le (fun z ↦ mul_nonneg (mul_nonneg (hK_nn _ _) (abs_nonneg _))
      (abs_nonneg _)) hpt (hR_sum.mul_left (max C_K 0))
  have hnorm_eq : ∀ z : (Fin N → ℤ) × (Fin N → ℤ),
      ‖K z.1 z.2 * f z.1 * g z.2‖ = K z.1 z.2 * |f z.1| * |g z.2| := fun z ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK_nn _ _)]
  have hnorm_sum : Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
      ‖K z.1 z.2 * f z.1 * g z.2‖) := habs_sum.congr fun z ↦ (hnorm_eq z).symm
  refine ⟨hnorm_sum.of_norm, ?_⟩
  calc |∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * f z.1 * g z.2|
      ≤ ∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |f z.1| * |g z.2| := by
        rw [← Real.norm_eq_abs]
        exact (norm_tsum_le_tsum_norm hnorm_sum).trans_eq (tsum_congr hnorm_eq)
    _ ≤ max C_K 0 * discreteRieszSum α (fun x ↦ |f x|) (fun x ↦ |g x|) := by
        rw [discreteRieszSum_def, ← tsum_mul_left]
        exact habs_sum.tsum_le_tsum hpt (hR_sum.mul_left _)
    _ ≤ max C_K 0 * C₀ * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ r) ^ (1 / r) :=
        (mul_le_mul_of_nonneg_left hR_bd (le_max_right C_K 0)).trans_eq (by dsimp [r]; ring)

private lemma tendsto_kernel_row_zero {N : ℕ} {α p M C_K : ℝ}
    (hα₀ : 0 < α) (hαN : α < N) (hp : 1 ≤ p)
    {K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (hK_nn : ∀ x y, 0 ≤ K x y) (hK_diag : ∀ x, K x x = 0)
    (hK_le : ∀ x y, x ≠ y → K x y ≤ C_K / (intEuclidDist x y) ^ ((N : ℝ) - α))
    {w : ℕ → (Fin N → ℤ) → ℝ}
    (hw_sum : ∀ n, Summable (fun x ↦ |w n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α))))
    (hw_bdd : ∀ n, ∑' x, |w n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α)) ≤ M)
    (hw_lim : ∀ x, Tendsto (fun n ↦ w n x) atTop (𝓝 0)) (x : Fin N → ℤ) :
    Tendsto (fun n ↦ ∑' y, K x y * |w n y| ^ p) atTop (𝓝 0) := by
  have hN_pos : 0 < N := by exact_mod_cast (hα₀.trans hαN)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set r : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
  have hr_gt1 : 1 < r := (symmetric_hls_params hα₀ hαN).1
  have hq_eq : 2 * (N : ℝ) * p / ((N : ℝ) + α) = p * r := by dsimp [r]; ring
  set r' : ℝ := r / (r - 1)
  have hr'_conj : r.HolderConjugate r' := Real.holderConjugate_iff.mpr ⟨hr_gt1, by
    dsimp [r']; field_simp [(zero_lt_one.trans hr_gt1).ne', (sub_pos.mpr hr_gt1).ne']; ring⟩
  have hK_r'_sum : Summable (fun y ↦ (K x y) ^ r') := by
    have hγ_gt : (N : ℝ) < ((N : ℝ) - α) * r' := by
      have hval : ((N : ℝ) - α) * r' = 2 * (N : ℝ) := by
        dsimp [r', r]; have hden : (N : ℝ) + α ≠ 0 := by positivity
        rw [show 2 * (N : ℝ) / ((N : ℝ) + α) - 1 = ((N : ℝ) - α) / ((N : ℝ) + α) by
          field_simp [hden]; ring]
        field_simp [hden, (sub_pos.mpr hαN).ne']
      rw [hval]; linarith [hα₀.trans hαN]
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (hK_nn _ _) _) (fun y ↦ ?_)
      ((summable_intEuclidDist_rpow_neg hN_pos hγ_gt x).mul_left ((max C_K 0) ^ r'))
    by_cases hyx : y = x
    · subst hyx; rw [hK_diag, Real.zero_rpow hr'_conj.symm.pos.ne', ite_eq_left rfl, mul_zero]
    · rw [ite_eq_right hyx]
      have hle : K x y ≤ max C_K 0 / (intEuclidDist x y) ^ ((N : ℝ) - α) :=
        (hK_le x y (Ne.symm hyx)).trans (div_le_div_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (intEuclidDist_nonneg _ _) _))
      calc (K x y) ^ r'
          ≤ (max C_K 0 / (intEuclidDist x y) ^ ((N : ℝ) - α)) ^ r' :=
            Real.rpow_le_rpow (hK_nn _ _) hle hr'_conj.symm.pos.le
        _ = (max C_K 0) ^ r' * (intEuclidDist x y) ^ (-(((N : ℝ) - α) * r')) := by
            rw [Real.div_rpow (le_max_right _ _) (Real.rpow_nonneg (intEuclidDist_nonneg _ _) _),
              ← Real.rpow_mul (intEuclidDist_nonneg _ _),
              Real.rpow_neg (intEuclidDist_nonneg _ _), div_eq_mul_inv]
  have hM_nn : 0 ≤ M := (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans (hw_bdd 0)
  rw [Metric.tendsto_nhds]; intro η hη
  set B₂ : ℝ := M ^ (1 / r) + 1
  have hB₂_pos : 0 < B₂ := by positivity
  obtain ⟨T, hKT_lt⟩ := exists_finset_tail_lt (fun _ ↦ Real.rpow_nonneg (hK_nn _ _) _) hK_r'_sum
    (Real.rpow_pos_of_pos (div_pos hη (mul_pos zero_lt_two hB₂_pos)) r')
  have hfin_lim : Tendsto (fun n ↦ ∑ y ∈ T, K x y * |w n y| ^ p) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _y ∈ T, (0 : ℝ) by simp]
    refine tendsto_finsetSum T fun y _ ↦ ?_
    have hw_abs : Tendsto (fun n ↦ |w n y|) atTop (𝓝 0) := by simpa using (hw_lim y).abs
    have hw_p0 : Tendsto (fun n ↦ |w n y| ^ p) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hp_pos.ne'] using
        (Real.continuousAt_rpow_const 0 p (Or.inr hp_pos.le)).tendsto.comp hw_abs
    simpa using hw_p0.const_mul (K x y)
  filter_upwards [hfin_lim.eventually (gt_mem_nhds (half_pos hη))] with n hn
  have hw_pr : Summable (fun y ↦ (|w n y| ^ p) ^ r) :=
    (hw_sum n).congr fun y ↦ by rw [← Real.rpow_mul (abs_nonneg _), ← hq_eq]
  have hK_tail_eq : ∀ y, (if y ∈ T then (0 : ℝ) else K x y) ^ r' =
      if y ∈ T then (0 : ℝ) else (K x y) ^ r' := fun y ↦ by
    split_ifs
    · rw [Real.zero_rpow hr'_conj.symm.pos.ne']
    · rfl
  have hK_tail_sum : Summable (fun y ↦ (if y ∈ T then (0 : ℝ) else K x y) ^ r') :=
    (Summable.of_nonneg_of_le (g := fun y ↦ if y ∈ T then (0 : ℝ) else (K x y) ^ r')
      (fun y ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hK_nn _ _) _])
      (fun y ↦ by split_ifs <;> [exact Real.rpow_nonneg (hK_nn _ _) _; exact le_rfl])
      hK_r'_sum).congr fun y ↦ (hK_tail_eq y).symm
  obtain ⟨h2_sum, hholder⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hr'_conj.symm
    (fun _ ↦ by split_ifs <;> [exact le_rfl; exact hK_nn _ _])
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hK_tail_sum hw_pr
  have hsplit : ∑' y, K x y * |w n y| ^ p =
      (∑ y ∈ T, K x y * |w n y| ^ p) +
      ∑' y, (if y ∈ T then (0 : ℝ) else K x y) * |w n y| ^ p := by
    have h1 : Summable (fun y ↦ if y ∈ T then K x y * |w n y| ^ p else 0) :=
      summable_of_ne_finset_zero (s := T) fun _ hy ↦ ite_eq_right hy
    rw [← tsum_ite_finset T (fun y ↦ K x y * |w n y| ^ p), ← h1.tsum_add h2_sum]
    congr 1; ext y; split_ifs <;> ring
  have hK_r'_pow : (∑' y, (if y ∈ T then (0 : ℝ) else K x y) ^ r') ^ (1 / r') ≤ η / (2 * B₂) := by
    rw [tsum_congr hK_tail_eq]
    have hle := Real.rpow_le_rpow
      (tsum_nonneg fun y ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (hK_nn _ _) _])
      hKT_lt.le (by positivity : 0 ≤ 1 / r')
    rwa [← Real.rpow_mul (div_nonneg hη.le (mul_pos zero_lt_two hB₂_pos).le),
      mul_one_div_cancel hr'_conj.symm.pos.ne', Real.rpow_one] at hle
  have hw_pow : (∑' y, (|w n y| ^ p) ^ r) ^ (1 / r) ≤ B₂ := by
    rw [tsum_congr fun y ↦ by rw [← Real.rpow_mul (abs_nonneg _), ← hq_eq]]
    exact (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (hw_bdd n)
      (by positivity)).trans (by dsimp [B₂]; linarith)
  have htail_bd : ∑' y, (if y ∈ T then (0 : ℝ) else K x y) * |w n y| ^ p ≤ η / 2 :=
    hholder.trans ((mul_le_mul hK_r'_pow hw_pow
      (Real.rpow_nonneg (tsum_nonneg fun _ ↦
        Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _) _)
      (div_nonneg hη.le (mul_pos zero_lt_two hB₂_pos).le)).trans_eq (by field_simp [hB₂_pos.ne']))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (tsum_nonneg fun _ ↦ mul_nonneg (hK_nn _ _) (Real.rpow_nonneg (abs_nonneg _) _)), hsplit]
  linarith

private lemma tendsto_kernel_cross_zero {N : ℕ} {α p M C_K : ℝ}
    (hα₀ : 0 < α) (hαN : α < N) (hp : 1 ≤ p)
    {K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (hK_nn : ∀ x y, 0 ≤ K x y) (hK_diag : ∀ x, K x x = 0)
    (hK_le : ∀ x y, x ≠ y → K x y ≤ C_K / (intEuclidDist x y) ^ ((N : ℝ) - α))
    {w : ℕ → (Fin N → ℤ) → ℝ} {v : (Fin N → ℤ) → ℝ}
    (hw_sum : ∀ n, Summable (fun x ↦ |w n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α))))
    (hw_bdd : ∀ n, ∑' x, |w n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α)) ≤ M)
    (hw_lim : ∀ x, Tendsto (fun n ↦ w n x) atTop (𝓝 0))
    (hv_sum : Summable (fun x ↦ |v x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α)))) :
    Tendsto (fun n ↦ ∑' z : (Fin N → ℤ) × (Fin N → ℤ),
        K z.1 z.2 * |v z.1| ^ p * |w n z.2| ^ p) atTop (𝓝 0) := by
  set r : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
  have hr_pos : 0 < r := zero_lt_one.trans (symmetric_hls_params hα₀ hαN).1
  have hq_eq : 2 * (N : ℝ) * p / ((N : ℝ) + α) = p * r := by dsimp [r]; ring
  obtain ⟨C, hC_nn, hKHLS⟩ := exists_symmetric_kernel_hls hα₀ hαN hK_nn hK_diag hK_le
  have hM_nn : 0 ≤ M := (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans (hw_bdd 0)
  have to_pr : ∀ {f : (Fin N → ℤ) → ℝ},
      Summable (fun x ↦ |f x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α))) →
      Summable (fun x ↦ (|(|f x| ^ p)|) ^ r) := fun hf ↦ hf.congr fun x ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _), ← hq_eq]
  set B : ℝ := C * M ^ (1 / r) + 1
  have hB_pos : 0 < B := by positivity
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨S, htail_lt⟩ := exists_finset_tail_lt
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hv_sum
    (Real.rpow_pos_of_pos (div_pos hε (mul_pos zero_lt_two hB_pos)) r)
  have hS_lim : Tendsto (fun n ↦ ∑ x ∈ S, |v x| ^ p * ∑' y, K x y * |w n y| ^ p) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _x ∈ S, (0 : ℝ) by simp]
    exact tendsto_finsetSum S fun x _ ↦ by
      have hr := tendsto_kernel_row_zero hα₀ hαN hp hK_nn hK_diag hK_le hw_sum hw_bdd hw_lim x
      simpa using hr.const_mul (|v x| ^ p)
  filter_upwards [hS_lim.eventually (gt_mem_nhds (half_pos hε))] with n hSn
  set vS : (Fin N → ℤ) → ℝ := fun x ↦ if x ∈ S then |v x| ^ p else 0
  set vT : (Fin N → ℤ) → ℝ := fun x ↦ if x ∈ S then 0 else |v x| ^ p
  have hvS_sum : Summable (fun x ↦ |vS x| ^ r) :=
    summable_of_ne_finset_zero (s := S) fun x hx ↦ by
      dsimp [vS]; rw [ite_eq_right hx, abs_zero, Real.zero_rpow hr_pos.ne']
  have hvT_sum : Summable (fun x ↦ |vT x| ^ r) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun x ↦ by
      dsimp [vT]; split_ifs
      · rw [abs_zero, Real.zero_rpow hr_pos.ne']; exact Real.rpow_nonneg (abs_nonneg _) _
      · exact le_rfl) (to_pr hv_sum)
  obtain ⟨hS_dbl, _⟩ := hKHLS vS (fun x ↦ |w n x| ^ p) hvS_sum (to_pr (hw_sum n))
  obtain ⟨hT_dbl, hT_bd⟩ := hKHLS vT (fun x ↦ |w n x| ^ p) hvT_sum (to_pr (hw_sum n))
  have hfull_eq : ∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |v z.1| ^ p * |w n z.2| ^ p =
      (∑ x ∈ S, |v x| ^ p * ∑' y, K x y * |w n y| ^ p) +
      ∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * vT z.1 * |w n z.2| ^ p := by
    have hS_eq : ∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * vS z.1 * |w n z.2| ^ p =
        ∑ x ∈ S, |v x| ^ p * ∑' y, K x y * |w n y| ^ p := by
      rw [hS_dbl.tsum_prod' fun x ↦ hS_dbl.prod_factor x,
        tsum_eq_sum (s := S) fun x hx ↦ by simp [vS, hx]]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← tsum_mul_left]; refine tsum_congr fun y ↦ ?_; dsimp [vS]; rw [ite_eq_left hx]; ring
    rw [← hS_eq, ← hS_dbl.tsum_add hT_dbl]
    congr 1; ext z; dsimp [vS, vT]; split_ifs <;> ring
  have hvT_pow : (∑' x, |vT x| ^ r) ^ (1 / r) ≤ ε / (2 * B) := by
    rw [tsum_congr fun x ↦ show |vT x| ^ r = if x ∈ S then (0 : ℝ) else
        |v x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α)) by
      dsimp [vT]; split_ifs
      · rw [abs_zero, Real.zero_rpow hr_pos.ne']
      · rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), ← hq_eq]]
    have hle := Real.rpow_le_rpow
      (tsum_nonneg fun x ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (abs_nonneg _) _])
      htail_lt.le (by positivity : 0 ≤ 1 / r)
    rwa [← Real.rpow_mul (div_nonneg hε.le (mul_pos zero_lt_two hB_pos).le),
      mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hle
  have hw_norm_le : (∑' x, (|(|w n x| ^ p)|) ^ r) ^ (1 / r) ≤ M ^ (1 / r) := by
    rw [tsum_congr fun x ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), ← hq_eq]]
    exact Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (hw_bdd n)
      (by positivity)
  have hT_le : ∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * vT z.1 * |w n z.2| ^ p ≤ ε / 2 := by
    rw [abs_of_nonneg (tsum_nonneg fun z ↦
      mul_nonneg (mul_nonneg (hK_nn _ _) (by dsimp [vT]; split_ifs <;> positivity))
        (Real.rpow_nonneg (abs_nonneg _) _))] at hT_bd
    calc ∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * vT z.1 * |w n z.2| ^ p
        ≤ (C * (∑' x, (|(|w n x| ^ p)|) ^ r) ^ (1 / r)) *
            (∑' x, |vT x| ^ r) ^ (1 / r) := hT_bd.trans_eq (by ring)
      _ ≤ B * (ε / (2 * B)) := mul_le_mul
          (by have := mul_le_mul_of_nonneg_left hw_norm_le hC_nn; dsimp [B]; linarith) hvT_pow
          (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hB_pos.le
      _ = ε / 2 := by field_simp [hB_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦
    mul_nonneg (mul_nonneg (hK_nn _ _) (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (abs_nonneg _) _)), hfull_eq]
  linarith

/-- **Discrete nonlocal Brezis–Lieb lemma for general Riesz-dominated symmetric kernels.**
Let `0 < α < N`, `1 ≤ p`, and `q = 2 N p / (N + α)`. Suppose `K : ℤ^N → ℤ^N → ℝ` is a symmetric
nonnegative kernel vanishing on the diagonal with `K x y ≤ C_K / (intEuclidDist x y) ^ (N - α)`
for `x ≠ y`. If `u : ℕ → ℤ^N → ℝ` is bounded in $\ell^q(\mathbb{Z}^N)$ and converges pointwise to
`v : ℤ^N → ℝ`, then `v ∈ ℓ^q(ℤ^N)`, all three nonlocal double sums for `u n`, `u n - v`, and `v`
are summable, and the nonlocal energy splits asymptotically. -/
theorem tendsto_discreteKernelRiesz_sub {N : ℕ} {α p M C_K : ℝ}
    (hα₀ : 0 < α) (hαN : α < N) (hp : 1 ≤ p)
    {K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (hK_nn : ∀ x y, 0 ≤ K x y) (hK_diag : ∀ x, K x x = 0)
    (hK_symm : ∀ x y, K x y = K y x)
    (hK_le : ∀ x y, x ≠ y → K x y ≤ C_K / (intEuclidDist x y) ^ ((N : ℝ) - α))
    {u : ℕ → (Fin N → ℤ) → ℝ} {v : (Fin N → ℤ) → ℝ}
    (hu_sum : ∀ n, Summable (fun x ↦ |u n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α))))
    (hu_bdd : ∀ n, ∑' x, |u n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α)) ≤ M)
    (hlim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    Summable (fun x ↦ |v x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α))) ∧
      (∀ n, Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
        K z.1 z.2 * |u n z.1| ^ p * |u n z.2| ^ p)) ∧
      (∀ n, Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
        K z.1 z.2 * |u n z.1 - v z.1| ^ p * |u n z.2 - v z.2| ^ p)) ∧
      Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦ K z.1 z.2 * |v z.1| ^ p * |v z.2| ^ p) ∧
      Tendsto (fun n ↦
          (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |u n z.1| ^ p * |u n z.2| ^ p) -
          (∑' z : (Fin N → ℤ) × (Fin N → ℤ),
            K z.1 z.2 * |u n z.1 - v z.1| ^ p * |u n z.2 - v z.2| ^ p))
        atTop (𝓝 (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |v z.1| ^ p * |v z.2| ^ p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set r : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
  have hr_pos : 0 < r := zero_lt_one.trans (symmetric_hls_params hα₀ hαN).1
  have hq_eq : 2 * (N : ℝ) * p / ((N : ℝ) + α) = p * r := by dsimp [r]; ring
  have hq_pos : 0 < 2 * (N : ℝ) * p / ((N : ℝ) + α) := by rw [hq_eq]; positivity
  obtain ⟨C, hC_nn, hKHLS⟩ := exists_symmetric_kernel_hls hα₀ hαN hK_nn hK_diag hK_le
  have hv_sum := summable_abs_rpow_of_tendsto_tsum_le hq_pos hu_sum hu_bdd hlim
  have hv_le := tsum_abs_rpow_le_of_tendsto hq_pos hu_sum hu_bdd hlim
  set w : ℕ → (Fin N → ℤ) → ℝ := fun n x ↦ u n x - v x
  have hw_sum : ∀ n, Summable (fun x ↦ |w n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α))) := fun n ↦
    summable_abs_sub_rpow_of_summable hq_pos (hu_sum n) hv_sum
  set Mw : ℝ := (2 : ℝ) ^ (2 * (N : ℝ) * p / ((N : ℝ) + α)) * (M + M)
  have hw_bdd : ∀ n, ∑' x, |w n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α)) ≤ Mw := fun n ↦
    (tsum_abs_sub_rpow_le hq_pos (hu_sum n) hv_sum).trans (by dsimp [Mw]; gcongr; exact hu_bdd n)
  have to_pr : ∀ {f : (Fin N → ℤ) → ℝ},
      Summable (fun x ↦ |f x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α))) →
      Summable (fun x ↦ (|(|f x| ^ p)|) ^ r) := fun hf ↦ hf.congr fun x ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _), ← hq_eq]
  have hu_dbl : ∀ n, Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
      K z.1 z.2 * |u n z.1| ^ p * |u n z.2| ^ p) := fun n ↦
    (hKHLS _ _ (to_pr (hu_sum n)) (to_pr (hu_sum n))).1
  have hw_dbl : ∀ n, Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
      K z.1 z.2 * |w n z.1| ^ p * |w n z.2| ^ p) := fun n ↦
    (hKHLS _ _ (to_pr (hw_sum n)) (to_pr (hw_sum n))).1
  have hv_dbl : Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
      K z.1 z.2 * |v z.1| ^ p * |v z.2| ^ p) := (hKHLS _ _ (to_pr hv_sum) (to_pr hv_sum)).1
  refine ⟨hv_sum, hu_dbl, hw_dbl, hv_dbl, ?_⟩
  let R : ℕ → (Fin N → ℤ) → ℝ := fun n x ↦ |u n x| ^ p - |u n x - v x| ^ p - |v x| ^ p
  obtain ⟨hR_sum, hR_tendsto⟩ := tendsto_rpow_remainder_lp hp_pos hr_pos
    (by simpa only [← hq_eq] using hu_sum) (by simpa only [← hq_eq] using hu_bdd) hlim
  have hterm_zero : ∀ (f : ℕ → (Fin N → ℤ) → ℝ) (B_f : ℝ),
      (∀ n, Summable (fun x ↦ |f n x| ^ r)) → (∀ n, ∑' x, |f n x| ^ r ≤ B_f) →
      Tendsto (fun n ↦ ∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * R n z.1 * f n z.2)
        atTop (𝓝 0) := fun f B_f hf_sum hf_bdd ↦ by
    have hR_norm : Tendsto (fun n ↦ (∑' x, |R n x| ^ r) ^ (1 / r)) atTop (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (1 / r) (Or.inr (by positivity))).tendsto.comp
        hR_tendsto
      rwa [Real.zero_rpow (by positivity)] at hc
    have hmul0 : Tendsto (fun n ↦ (C * B_f ^ (1 / r)) *
        (∑' x, |R n x| ^ r) ^ (1 / r)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hR_norm.const_mul (C * B_f ^ (1 / r))
    refine squeeze_zero_norm (fun n ↦ ?_) hmul0
    rw [Real.norm_eq_abs]
    have hfb : (∑' x, |f n x| ^ r) ^ (1 / r) ≤ B_f ^ (1 / r) :=
      Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (hf_bdd n)
        (by positivity)
    calc |∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * R n z.1 * f n z.2|
        ≤ C * (∑' x, |R n x| ^ r) ^ (1 / r) * B_f ^ (1 / r) :=
          (hKHLS _ _ (hR_sum n) (hf_sum n)).2.trans (mul_le_mul_of_nonneg_left hfb (mul_nonneg hC_nn
            (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)))
      _ = C * B_f ^ (1 / r) * (∑' x, |R n x| ^ r) ^ (1 / r) := by ring
  have pr_eq : ∀ f : (Fin N → ℤ) → ℝ,
      (∑' x, (|(|f x| ^ p)|) ^ r) = ∑' x, |f x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α)) := fun f ↦
    tsum_congr fun x ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), ← hq_eq]
  have h1 := hterm_zero (fun n x ↦ |u n x| ^ p) M (fun n ↦ to_pr (hu_sum n))
    (fun n ↦ by rw [pr_eq]; exact hu_bdd n)
  have h2 := hterm_zero (fun n x ↦ |w n x| ^ p) Mw (fun n ↦ to_pr (hw_sum n))
    (fun n ↦ by rw [pr_eq]; exact hw_bdd n)
  have h3 := hterm_zero (fun _ x ↦ |v x| ^ p) M (fun _ ↦ to_pr hv_sum)
    (fun _ ↦ by rw [pr_eq]; exact hv_le)
  have hcross := tendsto_kernel_cross_zero hα₀ hαN hp hK_nn hK_diag hK_le hw_sum hw_bdd
    (fun x ↦ by simpa [w] using (hlim x).sub_const (v x)) hv_sum
  have hcomb : Tendsto (fun n ↦
      (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * R n z.1 * |u n z.2| ^ p) +
      (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * R n z.1 * |w n z.2| ^ p) +
      (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * R n z.1 * |v z.2| ^ p) +
      2 * (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |v z.1| ^ p * |w n z.2| ^ p))
      atTop (𝓝 0) := by simpa using ((h1.add h2).add h3).add (hcross.const_mul 2)
  have hsymm_eq : ∀ (f g : (Fin N → ℤ) → ℝ),
      (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * f z.1 * g z.2) =
      ∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * g z.1 * f z.2 := fun f g ↦ by
    rw [← (Equiv.prodComm (Fin N → ℤ) (Fin N → ℤ)).tsum_eq]
    congr 1; ext ⟨x, y⟩; simp [hK_symm y x]; ring
  have hdiff_eq : ∀ n,
      ((∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |u n z.1| ^ p * |u n z.2| ^ p) -
        (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |w n z.1| ^ p * |w n z.2| ^ p)) -
        (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |v z.1| ^ p * |v z.2| ^ p) =
      (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * R n z.1 * |u n z.2| ^ p) +
      (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * R n z.1 * |w n z.2| ^ p) +
      (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * R n z.1 * |v z.2| ^ p) +
      2 * (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |v z.1| ^ p * |w n z.2| ^ p) := fun n ↦ by
    have s_Ru := (hKHLS _ _ (hR_sum n) (to_pr (hu_sum n))).1
    have s_wR := (hKHLS _ _ (to_pr (hw_sum n)) (hR_sum n)).1
    have s_vR := (hKHLS _ _ (to_pr hv_sum) (hR_sum n)).1
    have s_vw := (hKHLS _ _ (to_pr hv_sum) (to_pr (hw_sum n))).1
    have s_wv := (hKHLS _ _ (to_pr (hw_sum n)) (to_pr hv_sum)).1
    have h2vw : 2 * (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |v z.1| ^ p * |w n z.2| ^ p) =
        (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |w n z.1| ^ p * |v z.2| ^ p) +
        (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |v z.1| ^ p * |w n z.2| ^ p) := by
      rw [two_mul, hsymm_eq (fun x ↦ |w n x| ^ p) (fun x ↦ |v x| ^ p)]
    rw [hsymm_eq (R n) (fun x ↦ |w n x| ^ p), hsymm_eq (R n) (fun x ↦ |v x| ^ p), h2vw]
    rw [← (hu_dbl n).tsum_sub (hw_dbl n), ← ((hu_dbl n).sub (hw_dbl n)).tsum_sub hv_dbl,
      ← s_Ru.tsum_add s_wR, ← (s_Ru.add s_wR).tsum_add s_vR, ← s_wv.tsum_add s_vw,
      ← ((s_Ru.add s_wR).add s_vR).tsum_add (s_wv.add s_vw)]
    congr 1; ext z; dsimp [R, w]; ring
  simpa [w] using (hcomb.congr fun n ↦ (hdiff_eq n).symm).add_const
    (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * |v z.1| ^ p * |v z.2| ^ p)

/-- **Discrete nonlocal Brezis–Lieb lemma for the Euclidean Riesz sum `discreteRieszSum`.** -/
theorem tendsto_discreteRieszSum_abs_rpow_sub {N : ℕ} {α p M : ℝ}
    (hα₀ : 0 < α) (hαN : α < N) (hp : 1 ≤ p)
    {u : ℕ → (Fin N → ℤ) → ℝ} {v : (Fin N → ℤ) → ℝ}
    (hu_sum : ∀ n, Summable (fun x ↦ |u n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α))))
    (hu_bdd : ∀ n, ∑' x, |u n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α)) ≤ M)
    (hlim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n ↦
        discreteRieszSum α (fun x ↦ |u n x| ^ p) (fun x ↦ |u n x| ^ p) -
        discreteRieszSum α (fun x ↦ |u n x - v x| ^ p) (fun x ↦ |u n x - v x| ^ p))
      atTop (𝓝 (discreteRieszSum α (fun x ↦ |v x| ^ p) (fun x ↦ |v x| ^ p))) := by
  let K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ := fun x y ↦
    if x = y then 0 else 1 / (intEuclidDist x y) ^ ((N : ℝ) - α)
  have hmain := (tendsto_discreteKernelRiesz_sub (K := K) (C_K := 1) hα₀ hαN hp
    (fun x y ↦ by
      dsimp [K]; split_ifs
      · exact le_rfl
      · exact div_nonneg zero_le_one (Real.rpow_nonneg (intEuclidDist_nonneg _ _) _))
    (fun x ↦ by simp [K])
    (fun x y ↦ by
      dsimp [K]; rw [intEuclidDist_comm]; by_cases h : x = y
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)])
    (fun x y hxy ↦ by dsimp [K]; rw [ite_eq_right hxy]) hu_sum hu_bdd hlim).2.2.2.2
  have hrw : ∀ f : (Fin N → ℤ) → ℝ,
      (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * f z.1 * f z.2) = discreteRieszSum α f f :=
    fun f ↦ by rw [discreteRieszSum_def]; congr 1; ext z; dsimp [K]; split_ifs <;> ring
  rw [← hrw (fun x ↦ |v x| ^ p)]
  exact hmain.congr fun n ↦
    congrArg₂ (· - ·) (hrw (fun x ↦ |u n x| ^ p)) (hrw (fun x ↦ |u n x - v x| ^ p))

/-- **Discrete nonlocal Brezis–Lieb lemma for the $\ell_1$ Riesz sum `discreteL1RieszSum`.** -/
theorem tendsto_discreteL1RieszSum_abs_rpow_sub {N : ℕ} {α p M : ℝ}
    (hα₀ : 0 < α) (hαN : α < N) (hp : 1 ≤ p)
    {u : ℕ → (Fin N → ℤ) → ℝ} {v : (Fin N → ℤ) → ℝ}
    (hu_sum : ∀ n, Summable (fun x ↦ |u n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α))))
    (hu_bdd : ∀ n, ∑' x, |u n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α)) ≤ M)
    (hlim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n ↦
        discreteL1RieszSum α (fun x ↦ |u n x| ^ p) (fun x ↦ |u n x| ^ p) -
        discreteL1RieszSum α (fun x ↦ |u n x - v x| ^ p) (fun x ↦ |u n x - v x| ^ p))
      atTop (𝓝 (discreteL1RieszSum α (fun x ↦ |v x| ^ p) (fun x ↦ |v x| ^ p))) := by
  let K : (Fin N → ℤ) → (Fin N → ℤ) → ℝ := fun x y ↦
    if x = y then 0 else 1 / (intL1Dist x y : ℝ) ^ ((N : ℝ) - α)
  have hmain := (tendsto_discreteKernelRiesz_sub (K := K) (C_K := 1) hα₀ hαN hp
    (fun x y ↦ by
      dsimp [K]; split_ifs
      · exact le_rfl
      · exact div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun x ↦ by simp [K])
    (fun x y ↦ by
      dsimp [K]; rw [intL1Dist_comm]; by_cases h : x = y
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)])
    (fun x y hxy ↦ by
      dsimp [K]; rw [ite_eq_right hxy]
      exact div_le_div_of_nonneg_left zero_le_one
        (Real.rpow_pos_of_pos (intEuclidDist_pos_iff.mpr hxy) _)
        (Real.rpow_le_rpow (intEuclidDist_nonneg _ _) (intEuclidDist_le_intL1Dist _ _)
          (sub_pos.mpr hαN).le))
    hu_sum hu_bdd hlim).2.2.2.2
  have hrw : ∀ f : (Fin N → ℤ) → ℝ,
      (∑' z : (Fin N → ℤ) × (Fin N → ℤ), K z.1 z.2 * f z.1 * f z.2) = discreteL1RieszSum α f f :=
    fun f ↦ by rw [discreteL1RieszSum_def]; congr 1; ext z; dsimp [K]; split_ifs <;> ring
  rw [← hrw (fun x ↦ |v x| ^ p)]
  exact hmain.congr fun n ↦
    congrArg₂ (· - ·) (hrw (fun x ↦ |u n x| ^ p)) (hrw (fun x ↦ |u n x - v x| ^ p))

end DiscreteNonlocalBrezisLieb

end MeasureTheory
