module

public import PaperLib.Analysis.Fourier.SpectralBarron.CosineBasis
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spectral Barron Spaces $\mathcal{B}^s([0, 1]^d)$: Core Banach Space and Embeddings

This module defines the spectral Barron space `SpectralBarron d s` ($d \in \mathbb{N}$,
$s \in \mathbb{R}$) directly as the weighted $\ell^1$ Banach space of multidimensional
Fourier-cosine coefficient sequences with weight `barronWeight s k = 1 + π^s (∑ i, k_i)^s`,
and develops its pointwise evaluation, exact Fourier-cosine inversion, and dense continuous
embeddings into $C([0, 1]^d)$ and $L^2((0, 1)^d)$.

## Main declarations

* `barronWeight`: spectral Barron weight $w_s(k) = 1 + \pi^s (\sum_{i=1}^d k_i)^s$, with
  monotonicity, decay, eigenvalue, and submultiplicativity inequalities.
* `SpectralBarron`: Banach space of summable weighted cosine series on $[0, 1]^d$, equipped with
  an isometric linear equivalence `toWeightedLpEquiv` to `lp (fun _ : Fin d → ℕ ↦ ℝ) 1`.
* `SpectralBarron.eval`, `SpectralBarron.coeff_eq_integral`: pointwise Fourier-cosine synthesis and
  exact Fourier-cosine inversion formula on $(0, 1)^d$.
* `SpectralBarron.toContinuousMap`: bounded injective dense embedding into `C(unitClosedCube d, ℝ)`.
* `SpectralBarron.toL2`: bounded injective dense embedding into
  `Lp ℝ 2 (volume.restrict (unitOpenCube d))`.

## References

* Leon Frischauf, Otmar Scherzer, Cong Shi, *Classification with neural networks with quadratic
  decision functions*, arXiv:2401.10710 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace SpectralBarron

/-! ### Barron weights -/

section BarronWeight

/-- Spectral Barron weight $w_s(k) = 1 + \pi^s \left(\sum_{i=1}^d k_i\right)^s$ for
$s \in \mathbb{R}$ and $k : \mathrm{Fin}\,d \to \mathbb{N}$. -/
def barronWeight {d : ℕ} (s : ℝ) (k : Fin d → ℕ) : ℝ :=
  1 + π ^ s * (∑ i : Fin d, (k i : ℝ)) ^ s

/-- Definitional expansion of `barronWeight`. -/
lemma barronWeight_def {d : ℕ} (s : ℝ) (k : Fin d → ℕ) :
    barronWeight s k = 1 + π ^ s * (∑ i : Fin d, (k i : ℝ)) ^ s := rfl

/-- The sum of coordinates $\sum_i k_i$ is nonnegative. -/
private lemma sum_natCast_nonneg {d : ℕ} (k : Fin d → ℕ) : 0 ≤ ∑ i : Fin d, (k i : ℝ) :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- The Barron weight satisfies $1 \le w_s(k)$ for all $s \in \mathbb{R}$ and $k$. -/
lemma one_le_barronWeight {d : ℕ} (s : ℝ) (k : Fin d → ℕ) : 1 ≤ barronWeight s k := by
  rw [barronWeight_def]
  have h1 : 0 ≤ π ^ s := Real.rpow_nonneg Real.pi_pos.le s
  have h2 : 0 ≤ (∑ i : Fin d, (k i : ℝ)) ^ s := Real.rpow_nonneg (sum_natCast_nonneg k) s
  linarith [mul_nonneg h1 h2]

/-- The Barron weight is strictly positive for all $s \in \mathbb{R}$ and $k$. -/
lemma barronWeight_pos {d : ℕ} (s : ℝ) (k : Fin d → ℕ) : 0 < barronWeight s k :=
  lt_of_lt_of_le zero_lt_one (one_le_barronWeight s k)

/-- At $s = 0$, $w_0(k) = 2$ for every $k$. -/
@[simp]
lemma barronWeight_zero_order {d : ℕ} (k : Fin d → ℕ) : barronWeight 0 k = 2 := by
  simp [barronWeight_def]; norm_num

/-- At $k = 0$ and $s > 0$, $w_s(0) = 1$. -/
lemma barronWeight_zero_freq {d : ℕ} {s : ℝ} (hs : 0 < s) :
    barronWeight s (0 : Fin d → ℕ) = 1 := by
  simp [barronWeight_def, Real.zero_rpow hs.ne']

/-- At $s = 1$, $w_1(k) = 1 + \pi \sum_i k_i$. -/
@[simp]
lemma barronWeight_one {d : ℕ} (k : Fin d → ℕ) :
    barronWeight 1 k = 1 + π * ∑ i : Fin d, (k i : ℝ) := by
  simp [barronWeight_def]

/-- At $s = 2$, $w_2(k) = 1 + \pi^2 (\sum_i k_i)^2$. -/
@[simp]
lemma barronWeight_two {d : ℕ} (k : Fin d → ℕ) :
    barronWeight 2 k = 1 + π ^ 2 * (∑ i : Fin d, (k i : ℝ)) ^ 2 := by
  rw [barronWeight_def]
  norm_cast

/-- Monotonicity of `barronWeight s k` in the smoothness index $s \ge 0$ (up to a factor of $2$
when $s = 0$ and $k = 0$, and exact when $0 < s$ or $k \ne 0$). -/
lemma barronWeight_le_of_le {d : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (k : Fin d → ℕ) :
    barronWeight s k ≤ 2 * barronWeight t k := by
  rw [barronWeight_def, barronWeight_def]
  by_cases hk : ∑ i : Fin d, (k i : ℝ) = 0
  · rw [hk]
    have hpi : π ^ s * (0 : ℝ) ^ s ≤ 1 := by
      rcases eq_or_lt_of_le hs with rfl | hsp
      · simp
      · rw [Real.zero_rpow hsp.ne', mul_zero]; exact zero_le_one
    have hnonneg : 0 ≤ π ^ t * (0 : ℝ) ^ t := by positivity
    linarith
  · have hsum_ge_one : (1 : ℝ) ≤ ∑ i : Fin d, (k i : ℝ) := by
      have hne : ∃ i : Fin d, k i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hk
        simp [hall]
      obtain ⟨i, hi⟩ := hne
      have h1 : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
      exact h1.trans (Finset.single_le_sum (f := fun j : Fin d ↦ (k j : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i))
    have hprod_ge_one : (1 : ℝ) ≤ π * ∑ i : Fin d, (k i : ℝ) := by
      have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
      nlinarith
    have hrpow : (π * ∑ i : Fin d, (k i : ℝ)) ^ s ≤ (π * ∑ i : Fin d, (k i : ℝ)) ^ t :=
      Real.rpow_le_rpow_of_exponent_le hprod_ge_one hst
    rw [Real.mul_rpow Real.pi_pos.le (sum_natCast_nonneg k),
      Real.mul_rpow Real.pi_pos.le (sum_natCast_nonneg k)] at hrpow
    have hnonneg : 0 ≤ π ^ t * (∑ i : Fin d, (k i : ℝ)) ^ t := by positivity
    linarith

/-- Exact monotonicity $w_s(k) \le w_t(k)$ when $0 < s \le t$. -/
lemma barronWeight_le_barronWeight_of_pos {d : ℕ} {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (k : Fin d → ℕ) : barronWeight s k ≤ barronWeight t k := by
  rw [barronWeight_def, barronWeight_def]
  by_cases hk : ∑ i : Fin d, (k i : ℝ) = 0
  · rw [hk, Real.zero_rpow hs.ne', Real.zero_rpow (lt_of_lt_of_le hs hst).ne', mul_zero, mul_zero]
  · have hsum_ge_one : (1 : ℝ) ≤ ∑ i : Fin d, (k i : ℝ) := by
      have hne : ∃ i : Fin d, k i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hk; simp [hall]
      obtain ⟨i, hi⟩ := hne
      exact (show (1 : ℝ) ≤ (k i : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi).trans
        (Finset.single_le_sum (f := fun j : Fin d ↦ (k j : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i))
    have hprod_ge_one : (1 : ℝ) ≤ π * ∑ i : Fin d, (k i : ℝ) := by
      have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
      nlinarith
    have hrpow := Real.rpow_le_rpow_of_exponent_le hprod_ge_one hst
    rw [Real.mul_rpow Real.pi_pos.le (sum_natCast_nonneg k),
      Real.mul_rpow Real.pi_pos.le (sum_natCast_nonneg k)] at hrpow
    linarith

/-- Lower bound $\pi \sum_i k_i \le w_s(k)$ for $s \ge 1$. -/
lemma pi_mul_sum_le_barronWeight {d : ℕ} {s : ℝ} (hs : 1 ≤ s) (k : Fin d → ℕ) :
    π * ∑ i : Fin d, (k i : ℝ) ≤ barronWeight s k := by
  have h1 : barronWeight 1 k ≤ barronWeight s k :=
    barronWeight_le_barronWeight_of_pos zero_lt_one hs k
  rw [barronWeight_one] at h1
  linarith

/-- Lower bound $\pi^2 (\sum_i k_i)^2 \le w_s(k)$ for $s \ge 2$. -/
lemma pi_sq_mul_sum_sq_le_barronWeight {d : ℕ} {s : ℝ} (hs : 2 ≤ s) (k : Fin d → ℕ) :
    (π * ∑ i : Fin d, (k i : ℝ)) ^ 2 ≤ barronWeight s k := by
  have h2 : barronWeight 2 k ≤ barronWeight s k :=
    barronWeight_le_barronWeight_of_pos (by norm_num) hs k
  rw [barronWeight_two] at h2
  have heq : (π * ∑ i : Fin d, (k i : ℝ)) ^ 2 = π ^ 2 * (∑ i : Fin d, (k i : ℝ)) ^ 2 := by ring
  linarith

/-- Ratio decay of Barron weights for $0 \le s < t$: for any $\sum_i k_i \ge N \ge 1$,
$w_s(k) / w_t(k) \le 2 (\pi N)^{s - t}$. -/
lemma barronWeight_div_barronWeight_le {d : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    {N : ℝ} (hN : 1 ≤ N) {k : Fin d → ℕ} (hk : N ≤ ∑ i : Fin d, (k i : ℝ)) :
    barronWeight s k / barronWeight t k ≤ 2 * (π * N) ^ (s - t) := by
  have hsum_pos : 0 < ∑ i : Fin d, (k i : ℝ) := lt_of_lt_of_le zero_lt_one (hN.trans hk)
  have hprod_ge_one : 1 ≤ π * ∑ i : Fin d, (k i : ℝ) := by
    have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.two_le_pi]
    nlinarith
  have hnum : barronWeight s k ≤ 2 * (π * ∑ i : Fin d, (k i : ℝ)) ^ s := by
    rw [barronWeight_def, Real.mul_rpow Real.pi_pos.le hsum_pos.le]
    have h1 : 1 ≤ (π * ∑ i : Fin d, (k i : ℝ)) ^ s := Real.one_le_rpow hprod_ge_one hs
    rw [Real.mul_rpow Real.pi_pos.le hsum_pos.le] at h1
    linarith
  have hden : (π * ∑ i : Fin d, (k i : ℝ)) ^ t ≤ barronWeight t k := by
    rw [barronWeight_def, Real.mul_rpow Real.pi_pos.le hsum_pos.le]
    linarith
  have hden_pos : 0 < (π * ∑ i : Fin d, (k i : ℝ)) ^ t := Real.rpow_pos_of_pos (by positivity) t
  have hpiN_pos : 0 < π * N := mul_pos Real.pi_pos (lt_of_lt_of_le zero_lt_one hN)
  calc barronWeight s k / barronWeight t k
      ≤ (2 * (π * ∑ i : Fin d, (k i : ℝ)) ^ s) / (π * ∑ i : Fin d, (k i : ℝ)) ^ t :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = 2 * ((π * ∑ i : Fin d, (k i : ℝ)) ^ s / (π * ∑ i : Fin d, (k i : ℝ)) ^ t) := by ring
    _ = 2 * (π * ∑ i : Fin d, (k i : ℝ)) ^ (s - t) := by
        rw [Real.rpow_sub (by positivity)]
    _ ≤ 2 * (π * N) ^ (s - t) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hpiN_pos (mul_le_mul_of_nonneg_left hk Real.pi_pos.le)
            (sub_nonpos.mpr hst.le))
          zero_le_two

/-- Barron weight submultiplicativity inequality for $s \ge 0$:
$w_s(\mathrm{combine}(j, k, \sigma)) \le \max(1, 2^{s - 1}) \cdot w_s(j) \cdot w_s(k)$. -/
lemma barronWeight_combine_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (j k : Fin d → ℕ) (σ : Fin d → Bool) :
    barronWeight s (cosineModeCombine j k σ) ≤
      max 1 ((2 : ℝ) ^ (s - 1)) * barronWeight s j * barronWeight s k := by
  set a : ℝ := ∑ i : Fin d, (j i : ℝ)
  set b : ℝ := ∑ i : Fin d, (k i : ℝ)
  set c : ℝ := ∑ i : Fin d, (cosineModeCombine j k σ i : ℝ)
  have ha : 0 ≤ a := sum_natCast_nonneg j
  have hb : 0 ≤ b := sum_natCast_nonneg k
  have hc : 0 ≤ c := sum_natCast_nonneg (cosineModeCombine j k σ)
  have hcab : c ≤ a + b := sum_cosineModeCombine_le j k σ
  set C : ℝ := max 1 ((2 : ℝ) ^ (s - 1))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC2 : (2 : ℝ) ^ (s - 1) ≤ C := le_max_right _ _
  have hpow : (a + b) ^ s ≤ C * (a ^ s + b ^ s) := by
    by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [hab, ha0, hb0]
      rcases eq_or_lt_of_le hs with rfl | hsp
      · simp; linarith
      · simp [Real.zero_rpow hsp.ne']
    · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
      rcases le_or_gt s 1 with hs1 | hs1
      · have hsub : (a + b) ^ s ≤ a ^ s + b ^ s := by
          have h1 : a / (a + b) ≤ (a / (a + b)) ^ s := by
            by_cases ha0 : a = 0
            · rw [ha0, zero_div]; exact Real.rpow_nonneg le_rfl s
            · have hapos : 0 < a / (a + b) :=
                div_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hab_pos
              simpa only [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_ge hapos
                  (div_le_one_of_le₀ (by linarith) hab_pos.le) hs1
          have h2 : b / (a + b) ≤ (b / (a + b)) ^ s := by
            by_cases hb0 : b = 0
            · rw [hb0, zero_div]; exact Real.rpow_nonneg le_rfl s
            · have hbpos : 0 < b / (a + b) :=
                div_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hab_pos
              simpa only [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_ge hbpos
                  (div_le_one_of_le₀ (by linarith) hab_pos.le) hs1
          have hsum1 : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
          have hadd : (1 : ℝ) ≤ (a / (a + b)) ^ s + (b / (a + b)) ^ s := by linarith
          rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div,
            le_div_iff₀ (Real.rpow_pos_of_pos hab_pos s), one_mul] at hadd
          exact hadd
        exact hsub.trans (le_mul_of_one_le_left (add_nonneg (Real.rpow_nonneg ha s)
          (Real.rpow_nonneg hb s)) hC1)
      · have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ s) := convexOn_rpow hs1.le
        have hmid := hconv.2 ha hb (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num)
        simp only [smul_eq_mul] at hmid
        have h1 : (2⁻¹ * a + 2⁻¹ * b) ^ s = (2 : ℝ) ^ (-s) * (a + b) ^ s := by
          rw [← mul_add, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2⁻¹) (add_nonneg ha hb),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        rw [h1] at hmid
        have hmul := mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg zero_le_two s)
        rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul,
          ← mul_add, ← mul_assoc] at hmul
        have h2s : (2 : ℝ) ^ s * 2⁻¹ = (2 : ℝ) ^ (s - 1) := by
          rw [Real.rpow_sub zero_lt_two, Real.rpow_one, div_eq_mul_inv]
        rw [h2s] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_right hC2
          (add_nonneg (Real.rpow_nonneg ha s) (Real.rpow_nonneg hb s)))
  have hcs : c ^ s ≤ (a + b) ^ s := Real.rpow_le_rpow hc hcab hs
  have hpi : 0 ≤ π ^ s := Real.rpow_nonneg Real.pi_pos.le s
  have has : 0 ≤ a ^ s := Real.rpow_nonneg ha s
  have hbs : 0 ≤ b ^ s := Real.rpow_nonneg hb s
  rw [barronWeight_def, barronWeight_def, barronWeight_def]
  change 1 + π ^ s * c ^ s ≤ C * (1 + π ^ s * a ^ s) * (1 + π ^ s * b ^ s)
  have hexpand : C * (1 + π ^ s * a ^ s) * (1 + π ^ s * b ^ s) =
      C + C * (π ^ s * a ^ s + π ^ s * b ^ s) + C * (π ^ s * a ^ s) * (π ^ s * b ^ s) := by ring
  rw [hexpand]
  have hterm : π ^ s * c ^ s ≤ C * (π ^ s * a ^ s + π ^ s * b ^ s) := by
    calc π ^ s * c ^ s ≤ π ^ s * (a + b) ^ s := mul_le_mul_of_nonneg_left hcs hpi
      _ ≤ π ^ s * (C * (a ^ s + b ^ s)) := mul_le_mul_of_nonneg_left hpow hpi
      _ = C * (π ^ s * a ^ s + π ^ s * b ^ s) := by ring
  have hprod_nn : 0 ≤ C * (π ^ s * a ^ s) * (π ^ s * b ^ s) := by positivity
  linarith

end BarronWeight

/-! ### The Spectral Barron Banach space -/

section CoreSpace

/-- The weighted $\ell^1$ carrier type `lp (fun _ : Fin d → ℕ ↦ ℝ) 1`. -/
abbrev WeightedCoeffSpace (d : ℕ) := lp (fun _ : Fin d → ℕ ↦ ℝ) 1

/-- The spectral Barron space $\mathcal{B}^s([0, 1]^d)$ ($d \in \mathbb{N}$, $s \in \mathbb{R}$),
modeled directly via its weighted Fourier-cosine coefficient sequence in $\ell^1(\mathbb{N}^d)$.
An element $u \in \mathcal{B}^s([0, 1]^d)$ has cosine coefficients
`u.coeff k = u.toWeightedLp k / barronWeight s k` and norm
$\|u\|_{\mathcal{B}^s} = \sum_{k \in \mathbb{N}^d} w_s(k) |c_k(u)|$. -/
@[ext]
structure _root_.SpectralBarron (d : ℕ) (s : ℝ) where
  /-- Underlying weighted $\ell^1$ sequence $k \mapsto w_s(k) c_k(u)$. -/
  toWeightedLp : WeightedCoeffSpace d

end CoreSpace

end SpectralBarron

namespace SpectralBarron

section BanachStructure

variable {d : ℕ} {s : ℝ}

/-- Construct an element of `SpectralBarron d s` from a weighted $\ell^1$ sequence. -/
def ofWeightedLp (x : WeightedCoeffSpace d) : SpectralBarron d s := ⟨x⟩

@[simp]
lemma toWeightedLp_ofWeightedLp (x : WeightedCoeffSpace d) :
    (ofWeightedLp (s := s) x).toWeightedLp = x := rfl

@[simp]
lemma ofWeightedLp_toWeightedLp (u : SpectralBarron d s) :
    ofWeightedLp u.toWeightedLp = u := rfl

/-- The `k`-th unnormalized Fourier-cosine coefficient $c_k(u)$ of $u \in \mathcal{B}^s([0, 1]^d)$.
-/
def coeff (u : SpectralBarron d s) (k : Fin d → ℕ) : ℝ :=
  u.toWeightedLp k / barronWeight s k

/-- Definitional expansion of `SpectralBarron.coeff`. -/
lemma coeff_def (u : SpectralBarron d s) (k : Fin d → ℕ) :
    u.coeff k = u.toWeightedLp k / barronWeight s k := rfl

/-- Relationship `toWeightedLp u k = barronWeight s k * u.coeff k`. -/
lemma toWeightedLp_apply (u : SpectralBarron d s) (k : Fin d → ℕ) :
    u.toWeightedLp k = barronWeight s k * u.coeff k := by
  rw [coeff_def, mul_div_cancel₀ _ (barronWeight_pos s k).ne']

/-- Extensionality of `SpectralBarron d s` by Fourier-cosine coefficients. -/
@[ext]
lemma ext_coeff {u v : SpectralBarron d s} (h : ∀ k, u.coeff k = v.coeff k) : u = v := by
  apply SpectralBarron.ext
  ext k
  rw [toWeightedLp_apply, toWeightedLp_apply, h k]

/-- Construct an element of `SpectralBarron d s` from a coefficient family `c : (Fin d → ℕ) → ℝ`
satisfying `Summable (fun k ↦ barronWeight s k * |c k|)`. -/
def ofCoeff (c : (Fin d → ℕ) → ℝ) (hc : Summable fun k ↦ barronWeight s k * |c k|) :
    SpectralBarron d s :=
  ⟨⟨fun k ↦ barronWeight s k * c k,
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mpr (hc.congr fun k ↦ by
      simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (barronWeight_pos s k)])⟩⟩

/-- The Fourier-cosine coefficients of `ofCoeff c hc` equal `c`. -/
@[simp, grind =]
lemma coeff_ofCoeff (c : (Fin d → ℕ) → ℝ) (hc : Summable fun k ↦ barronWeight s k * |c k|)
    (k : Fin d → ℕ) : (ofCoeff (s := s) c hc).coeff k = c k := by
  change barronWeight s k * c k / barronWeight s k = c k
  exact mul_div_cancel_left₀ (c k) (barronWeight_pos s k).ne'

/-- Diamond-free `NormedAddCommGroup` structure on `SpectralBarron d s` induced directly from
`WeightedCoeffSpace d`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SpectralBarron d s) where
  zero := ⟨0⟩
  add u v := ⟨u.toWeightedLp + v.toWeightedLp⟩
  neg u := ⟨-u.toWeightedLp⟩
  sub u v := ⟨u.toWeightedLp - v.toWeightedLp⟩
  nsmul n u := ⟨n • u.toWeightedLp⟩
  zsmul n u := ⟨n • u.toWeightedLp⟩
  norm u := ‖u.toWeightedLp‖
  dist u v := dist u.toWeightedLp v.toWeightedLp
  edist u v := edist u.toWeightedLp v.toWeightedLp
  add_assoc u v w := SpectralBarron.ext (add_assoc u.toWeightedLp v.toWeightedLp w.toWeightedLp)
  zero_add u := SpectralBarron.ext (zero_add u.toWeightedLp)
  add_zero u := SpectralBarron.ext (add_zero u.toWeightedLp)
  nsmul_zero u := SpectralBarron.ext (zero_nsmul u.toWeightedLp)
  nsmul_succ n u := SpectralBarron.ext (succ_nsmul u.toWeightedLp n)
  zsmul_zero' u := SpectralBarron.ext (zero_zsmul u.toWeightedLp)
  zsmul_succ' n u := SpectralBarron.ext (by
    change (((n + 1 : ℕ) : ℤ) • u.toWeightedLp) = (n : ℤ) • u.toWeightedLp + u.toWeightedLp
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n u := SpectralBarron.ext (by
    change (Int.negSucc n • u.toWeightedLp) = -((n.succ : ℤ) • u.toWeightedLp)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel u := SpectralBarron.ext (neg_add_cancel u.toWeightedLp)
  add_comm u v := SpectralBarron.ext (add_comm u.toWeightedLp v.toWeightedLp)
  sub_eq_add_neg u v := SpectralBarron.ext (sub_eq_add_neg u.toWeightedLp v.toWeightedLp)
  dist_self u := dist_self u.toWeightedLp
  dist_comm u v := dist_comm u.toWeightedLp v.toWeightedLp
  dist_triangle u v w := dist_triangle u.toWeightedLp v.toWeightedLp w.toWeightedLp
  edist_dist u v := edist_dist u.toWeightedLp v.toWeightedLp
  eq_of_dist_eq_zero h := SpectralBarron.ext (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist u.toWeightedLp v.toWeightedLp = ‖-u.toWeightedLp + v.toWeightedLp‖
    rw [dist_eq_norm', neg_add_eq_sub]

instance instNormedSpace : NormedSpace ℝ (SpectralBarron d s) where
  smul c u := ⟨c • u.toWeightedLp⟩
  one_smul u := SpectralBarron.ext (one_smul ℝ u.toWeightedLp)
  mul_smul a b u := SpectralBarron.ext (mul_smul a b u.toWeightedLp)
  smul_zero a := SpectralBarron.ext (smul_zero a)
  smul_add a u v := SpectralBarron.ext (smul_add a u.toWeightedLp v.toWeightedLp)
  add_smul a b u := SpectralBarron.ext (add_smul a b u.toWeightedLp)
  zero_smul u := SpectralBarron.ext (zero_smul ℝ u.toWeightedLp)
  norm_smul_le a u := norm_smul_le a u.toWeightedLp

@[simp] lemma toWeightedLp_zero : (0 : SpectralBarron d s).toWeightedLp = 0 := rfl

@[simp] lemma toWeightedLp_add (u v : SpectralBarron d s) :
    (u + v).toWeightedLp = u.toWeightedLp + v.toWeightedLp := rfl

@[simp] lemma toWeightedLp_neg (u : SpectralBarron d s) :
    (-u).toWeightedLp = -u.toWeightedLp := rfl

@[simp] lemma toWeightedLp_sub (u v : SpectralBarron d s) :
    (u - v).toWeightedLp = u.toWeightedLp - v.toWeightedLp := rfl

@[simp] lemma toWeightedLp_smul (c : ℝ) (u : SpectralBarron d s) :
    (c • u).toWeightedLp = c • u.toWeightedLp := rfl

lemma norm_def (u : SpectralBarron d s) : ‖u‖ = ‖u.toWeightedLp‖ := rfl

/-- Isometric linear equivalence between `SpectralBarron d s` and `lp (fun _ : Fin d → ℕ ↦ ℝ) 1`.
-/
def toWeightedLpEquiv (d : ℕ) (s : ℝ) : SpectralBarron d s ≃ₗᵢ[ℝ] WeightedCoeffSpace d where
  toFun := SpectralBarron.toWeightedLp
  invFun := SpectralBarron.ofWeightedLp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
lemma toWeightedLpEquiv_apply (u : SpectralBarron d s) :
    toWeightedLpEquiv d s u = u.toWeightedLp := rfl

@[simp]
lemma toWeightedLpEquiv_symm_apply (x : WeightedCoeffSpace d) :
    (toWeightedLpEquiv d s).symm x = ofWeightedLp x := rfl

/-- `SpectralBarron d s` is a Banach space (`CompleteSpace`). -/
instance instCompleteSpace : CompleteSpace (SpectralBarron d s) :=
  (toWeightedLpEquiv d s).toIsometryEquiv.completeSpace_iff.mpr inferInstance

@[simp, grind =]
lemma coeff_zero (k : Fin d → ℕ) : (0 : SpectralBarron d s).coeff k = 0 := by
  simp [coeff_def]

@[simp, grind =]
lemma coeff_add (u v : SpectralBarron d s) (k : Fin d → ℕ) :
    (u + v).coeff k = u.coeff k + v.coeff k := by
  simp [coeff_def, add_div]

@[simp, grind =]
lemma coeff_neg (u : SpectralBarron d s) (k : Fin d → ℕ) :
    (-u).coeff k = -u.coeff k := by
  simp [coeff_def, neg_div]

@[simp, grind =]
lemma coeff_sub (u v : SpectralBarron d s) (k : Fin d → ℕ) :
    (u - v).coeff k = u.coeff k - v.coeff k := by
  simp [coeff_def, sub_div]

@[simp, grind =]
lemma coeff_smul (c : ℝ) (u : SpectralBarron d s) (k : Fin d → ℕ) :
    (c • u).coeff k = c * u.coeff k := by
  simp [coeff_def, mul_div_assoc]

/-- Summability of `k ↦ barronWeight s k * |u.coeff k|` for every `u : SpectralBarron d s`. -/
lemma summable_barronWeight_mul_abs_coeff (u : SpectralBarron d s) :
    Summable fun k : Fin d → ℕ ↦ barronWeight s k * |u.coeff k| := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp (lp.memℓp u.toWeightedLp)
  refine h.congr fun k ↦ ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, toWeightedLp_apply, abs_mul,
    abs_of_pos (barronWeight_pos s k)]

/-- Summability of `k ↦ |u.coeff k|` for every `u : SpectralBarron d s`. -/
lemma summable_abs_coeff (u : SpectralBarron d s) :
    Summable fun k : Fin d → ℕ ↦ |u.coeff k| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun k ↦ le_mul_of_one_le_left (abs_nonneg _) (one_le_barronWeight s k))
    (summable_barronWeight_mul_abs_coeff u)

/-- Summability of `k ↦ u.coeff k` for every `u : SpectralBarron d s`. -/
lemma summable_coeff (u : SpectralBarron d s) : Summable u.coeff :=
  (summable_abs_coeff u).of_abs

/-- Exact series formula for the Barron norm:
`‖u‖ = ∑' k, barronWeight s k * |u.coeff k|`. -/
theorem norm_eq_tsum (u : SpectralBarron d s) :
    ‖u‖ = ∑' k : Fin d → ℕ, barronWeight s k * |u.coeff k| := by
  rw [norm_def, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one, Real.norm_eq_abs]
  refine tsum_congr fun k ↦ ?_
  rw [toWeightedLp_apply, abs_mul, abs_of_pos (barronWeight_pos s k)]

/-- Termwise bound `barronWeight s k * |u.coeff k| ≤ ‖u‖`. -/
lemma barronWeight_mul_abs_coeff_le_norm (u : SpectralBarron d s) (k : Fin d → ℕ) :
    barronWeight s k * |u.coeff k| ≤ ‖u‖ := by
  rw [norm_eq_tsum]
  exact (summable_barronWeight_mul_abs_coeff u).le_tsum k fun j _ ↦
    mul_nonneg (barronWeight_pos s j).le (abs_nonneg _)

/-- Coefficient bound `|u.coeff k| ≤ ‖u‖`. -/
lemma abs_coeff_le_norm (u : SpectralBarron d s) (k : Fin d → ℕ) :
    |u.coeff k| ≤ ‖u‖ :=
  (le_mul_of_one_le_left (abs_nonneg _) (one_le_barronWeight s k)).trans
    (barronWeight_mul_abs_coeff_le_norm u k)

/-- Bound on the $\ell^1$ sum of coefficients: `∑' k, |u.coeff k| ≤ ‖u‖`. -/
lemma tsum_abs_coeff_le_norm (u : SpectralBarron d s) :
    (∑' k : Fin d → ℕ, |u.coeff k|) ≤ ‖u‖ := by
  rw [norm_eq_tsum]
  exact (summable_abs_coeff u).tsum_le_tsum
    (fun k ↦ le_mul_of_one_le_left (abs_nonneg _) (one_le_barronWeight s k))
    (summable_barronWeight_mul_abs_coeff u)

/-- Single cosine mode element of `SpectralBarron d s` with coefficient `c` at frequency `k`. -/
def single (k : Fin d → ℕ) (c : ℝ) : SpectralBarron d s :=
  ofCoeff (fun j ↦ if j = k then c else 0) (by
    refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
    have hne : j ≠ k := Finset.notMem_singleton.mp hj
    simp [hne])

/-- Coefficient evaluation of `SpectralBarron.single`. -/
@[simp, grind =]
lemma coeff_single (k : Fin d → ℕ) (c : ℝ) (j : Fin d → ℕ) :
    (single (s := s) k c).coeff j = if j = k then c else 0 :=
  coeff_ofCoeff _ _ j

/-- Exact Barron norm of a single cosine mode: `‖single k c‖ = barronWeight s k * |c|`. -/
@[simp]
lemma norm_single (k : Fin d → ℕ) (c : ℝ) :
    ‖single (s := s) k c‖ = barronWeight s k * |c| := by
  rw [norm_eq_tsum]
  have h : (fun j : Fin d → ℕ ↦ barronWeight s j * |(single (s := s) k c).coeff j|) =
      fun j ↦ if j = k then barronWeight s k * |c| else 0 := by
    ext j; rw [coeff_single]; split_ifs with hjk
    · subst hjk; rfl
    · simp
  rw [h, tsum_ite_eq]

/-- Constant-one element of `SpectralBarron d s`, equal to `single 0 1`. -/
def one (d : ℕ) (s : ℝ) : SpectralBarron d s := single 0 1

instance : One (SpectralBarron d s) := ⟨one d s⟩

lemma one_def : (1 : SpectralBarron d s) = single 0 1 := rfl

@[simp, grind =]
lemma coeff_one (j : Fin d → ℕ) :
    (1 : SpectralBarron d s).coeff j = if j = 0 then 1 else 0 :=
  coeff_single 0 1 j

/-- Exact norm of `1 : SpectralBarron d s`: `‖1‖ = barronWeight s 0`. -/
lemma norm_one_eq : ‖(1 : SpectralBarron d s)‖ = barronWeight s (0 : Fin d → ℕ) := by
  rw [one_def, norm_single, abs_one, mul_one]

/-- `SpectralBarron d s` is nontrivial for every `d` and `s`. -/
instance instNontrivial : Nontrivial (SpectralBarron d s) :=
  ⟨⟨1, 0, fun h ↦ by
    have h0 := congrArg (fun u : SpectralBarron d s ↦ u.coeff 0) h
    simp at h0⟩⟩

end BanachStructure

/-! ### Pointwise evaluation, Fourier inversion, and injectivity -/

section EvalAndInversion

variable {d : ℕ} {s : ℝ}

/-- Pointwise evaluation of $u \in \mathcal{B}^s([0, 1]^d)$ on $\mathbb{R}^d$ as the absolutely
convergent Fourier-cosine series `∑' k, u.coeff k * cosineMode k x`. -/
def eval (u : SpectralBarron d s) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' k : Fin d → ℕ, u.coeff k * cosineMode k x

/-- Definitional expansion of `SpectralBarron.eval`. -/
lemma eval_def (u : SpectralBarron d s) (x : EuclideanSpace ℝ (Fin d)) :
    u.eval x = ∑' k : Fin d → ℕ, u.coeff k * cosineMode k x := rfl

/-- Summability of the cosine series defining `u.eval x` at every $x \in \mathbb{R}^d$. -/
lemma summable_eval_term (u : SpectralBarron d s) (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : Fin d → ℕ ↦ u.coeff k * cosineMode k x :=
  Summable.of_norm_bounded (summable_abs_coeff u) fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cosineMode_le_one k x)

@[simp, grind =]
lemma eval_zero (x : EuclideanSpace ℝ (Fin d)) : (0 : SpectralBarron d s).eval x = 0 := by
  simp [eval_def]

@[simp, grind =]
lemma eval_add (u v : SpectralBarron d s) (x : EuclideanSpace ℝ (Fin d)) :
    (u + v).eval x = u.eval x + v.eval x := by
  simp only [eval_def, coeff_add, add_mul]
  exact (summable_eval_term u x).tsum_add (summable_eval_term v x)

@[simp, grind =]
lemma eval_neg (u : SpectralBarron d s) (x : EuclideanSpace ℝ (Fin d)) :
    (-u).eval x = -u.eval x := by
  simp only [eval_def, coeff_neg, neg_mul, tsum_neg]

@[simp, grind =]
lemma eval_sub (u v : SpectralBarron d s) (x : EuclideanSpace ℝ (Fin d)) :
    (u - v).eval x = u.eval x - v.eval x := by
  rw [sub_eq_add_neg u v, eval_add, eval_neg, ← sub_eq_add_neg]

@[simp, grind =]
lemma eval_smul (c : ℝ) (u : SpectralBarron d s) (x : EuclideanSpace ℝ (Fin d)) :
    (c • u).eval x = c * u.eval x := by
  simp only [eval_def, coeff_smul, mul_assoc, tsum_mul_left]

@[simp, grind =]
lemma eval_single (k : Fin d → ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (single (s := s) k c).eval x = c * cosineMode k x := by
  rw [eval_def]
  have h : (fun j : Fin d → ℕ ↦ (single (s := s) k c).coeff j * cosineMode j x) =
      fun j ↦ if j = k then c * cosineMode k x else 0 := by
    ext j; rw [coeff_single]; split_ifs with hjk
    · subst hjk; rfl
    · simp
  rw [h, tsum_ite_eq]

@[simp, grind =]
lemma eval_one (x : EuclideanSpace ℝ (Fin d)) : (1 : SpectralBarron d s).eval x = 1 := by
  rw [one_def, eval_single, cosineMode_zero, mul_one]

/-- Uniform pointwise bound $|u(x)| \le \|u\|_{\mathcal{B}^s}$ for all $x \in \mathbb{R}^d$. -/
theorem abs_eval_le_norm (u : SpectralBarron d s) (x : EuclideanSpace ℝ (Fin d)) :
    |u.eval x| ≤ ‖u‖ := by
  rw [eval_def]
  calc |∑' k : Fin d → ℕ, u.coeff k * cosineMode k x|
      ≤ ∑' k : Fin d → ℕ, |u.coeff k * cosineMode k x| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (summable_eval_term u x).norm
    _ ≤ ∑' k : Fin d → ℕ, |u.coeff k| :=
        (summable_eval_term u x).abs.tsum_le_tsum
          (fun k ↦ by
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_cosineMode_le_one k x))
          (summable_abs_coeff u)
    _ ≤ ‖u‖ := tsum_abs_coeff_le_norm u

/-- Global continuity of `u.eval` on $\mathbb{R}^d$. -/
lemma continuous_eval (u : SpectralBarron d s) : Continuous u.eval :=
  continuous_tsum (fun k ↦ continuous_const.mul (continuous_cosineMode k))
    (summable_abs_coeff u) fun k x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cosineMode_le_one k x)

/-- Coordinatewise evenness of `u.eval` on $\mathbb{R}^d$. -/
lemma eval_update_neg (u : SpectralBarron d s) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (t : ℝ) :
    u.eval (WithLp.toLp 2 (Function.update x.ofLp i (-t))) =
      u.eval (WithLp.toLp 2 (Function.update x.ofLp i t)) := by
  simp only [eval_def, cosineMode_update_neg]

/-- Coordinatewise $2$-periodicity of `u.eval` on $\mathbb{R}^d$. -/
lemma eval_update_add_two (u : SpectralBarron d s) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (t : ℝ) :
    u.eval (WithLp.toLp 2 (Function.update x.ofLp i (t + 2))) =
      u.eval (WithLp.toLp 2 (Function.update x.ofLp i t)) := by
  simp only [eval_def, cosineMode_update_add_two]

/-- Exact Fourier-cosine inversion formula on $(0, 1)^d$:
$c_k(u) = 2^{\#\{i \mid k_i \neq 0\}} \int_{(0, 1)^d} u(x) \Phi_k(x)\,dx$. -/
theorem coeff_eq_integral (u : SpectralBarron d s) (k : Fin d → ℕ) :
    u.coeff k =
      (2 : ℝ) ^ (Finset.univ.filter (fun i : Fin d ↦ k i ≠ 0)).card *
        ∫ x in unitOpenCube d, u.eval x * cosineMode k x := by
  have hint : ∫ x in unitOpenCube d, u.eval x * cosineMode k x =
      ∑' j : Fin d → ℕ, ∫ x in unitOpenCube d, (u.coeff j * cosineMode j x) * cosineMode k x := by
    have hmul : ∀ x, u.eval x * cosineMode k x =
        ∑' j : Fin d → ℕ, (u.coeff j * cosineMode j x) * cosineMode k x := fun x ↦ by
      rw [eval_def, ← tsum_mul_right]
    simp_rw [hmul]
    refine (integral_tsum_of_summable_integral_norm
      (F := fun j x ↦ (u.coeff j * cosineMode j x) * cosineMode k x)
      (fun j ↦ ((continuous_const.mul (continuous_cosineMode j)).mul
        (continuous_cosineMode k)).continuousOn.integrableOn_compact (isCompact_unitClosedCube d)
        |>.mono_set (unitOpenCube_subset_unitClosedCube d)) ?_).symm
    refine Summable.of_nonneg_of_le
      (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (summable_abs_coeff u)
    calc ∫ x in unitOpenCube d, ‖(u.coeff j * cosineMode j x) * cosineMode k x‖
        ≤ ∫ _x in unitOpenCube d, |u.coeff j| := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp))
            (isOpen_unitOpenCube d).measurableSet fun x _ ↦ ?_
          · exact (((continuous_const.mul (continuous_cosineMode j)).mul
              (continuous_cosineMode k)).norm).continuousOn.integrableOn_compact
              (isCompact_unitClosedCube d) |>.mono_set (unitOpenCube_subset_unitClosedCube d)
          · rw [Real.norm_eq_abs, abs_mul, abs_mul]
            calc |u.coeff j| * |cosineMode j x| * |cosineMode k x|
                ≤ |u.coeff j| * 1 * 1 := by
                  gcongr
                  · exact abs_cosineMode_le_one j x
                  · exact abs_cosineMode_le_one k x
              _ = |u.coeff j| := by ring
      _ = |u.coeff j| := by simp [Measure.real]
  rw [hint]
  have hterm : ∀ j : Fin d → ℕ,
      ∫ x in unitOpenCube d, (u.coeff j * cosineMode j x) * cosineMode k x =
        if j = k then
          u.coeff k * (2 : ℝ)⁻¹ ^ (Finset.univ.filter (fun i : Fin d ↦ k i ≠ 0)).card
        else 0 := fun j ↦ by
    have hrew : (fun x ↦ (u.coeff j * cosineMode j x) * cosineMode k x) =
        fun x ↦ u.coeff j * (cosineMode j x * cosineMode k x) := by ext x; ring
    rw [hrew, integral_const_mul, setIntegral_unitOpenCube_cosineMode_mul]
    split_ifs with hjk
    · subst hjk; rfl
    · rw [mul_zero]
  simp_rw [hterm, tsum_ite_eq]
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ _) (u.coeff k), mul_assoc, ← mul_pow,
    mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]

/-- Two elements of `SpectralBarron d s` are equal iff their evaluations agree on `unitOpenCube d`.
-/
theorem eq_iff_eqOn_unitOpenCube {u v : SpectralBarron d s} :
    EqOn u.eval v.eval (unitOpenCube d) ↔ u = v := by
  refine ⟨fun h ↦ ext_coeff fun k ↦ ?_, fun h ↦ by subst h; exact eqOn_refl _ _⟩
  rw [coeff_eq_integral u k, coeff_eq_integral v k]
  congr 1
  exact setIntegral_congr_fun (isOpen_unitOpenCube d).measurableSet fun x hx ↦ by rw [h hx]

/-- Two elements of `SpectralBarron d s` are equal iff their evaluations agree on
`unitClosedCube d`. -/
theorem eq_iff_eqOn_unitClosedCube {u v : SpectralBarron d s} :
    EqOn u.eval v.eval (unitClosedCube d) ↔ u = v :=
  ⟨fun h ↦ eq_iff_eqOn_unitOpenCube.mp (h.mono (unitOpenCube_subset_unitClosedCube d)),
    fun h ↦ by subst h; exact eqOn_refl _ _⟩

end EvalAndInversion

/-! ### Continuous and $L^2$ embeddings -/

section ContinuousAndL2Embeddings

variable {d : ℕ} {s : ℝ}

/-- Continuous linear embedding `SpectralBarron d s →L[ℝ] C(unitClosedCube d, ℝ)`. -/
def toContinuousMap (d : ℕ) (s : ℝ) : SpectralBarron d s →L[ℝ] C(unitClosedCube d, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun x : unitClosedCube d ↦ u.eval x.val,
        u.continuous_eval.comp continuous_subtypeVal⟩
      map_add' := fun u v ↦ by ext x; exact eval_add u v x.val
      map_smul' := fun c u ↦ by ext x; exact eval_smul c u x.val }
    1 fun u ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg u)]
      intro x
      exact abs_eval_le_norm u x.val

/-- Pointwise evaluation of `toContinuousMap`. -/
@[simp, grind =]
lemma toContinuousMap_apply (u : SpectralBarron d s) (x : unitClosedCube d) :
    toContinuousMap d s u x = u.eval x.val := rfl

/-- Norm bound `‖toContinuousMap d s u‖ ≤ ‖u‖`. -/
lemma norm_toContinuousMap_le (u : SpectralBarron d s) :
    ‖toContinuousMap d s u‖ ≤ ‖u‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg u)]
  intro x
  exact abs_eval_le_norm u x.val

/-- Injectivity of `toContinuousMap d s`. -/
lemma toContinuousMap_injective : Function.Injective (toContinuousMap d s) := fun _ _ h ↦
  eq_iff_eqOn_unitClosedCube.mp fun x hx ↦ DFunLike.congr_fun h ⟨x, hx⟩

/-- The range of `toContinuousMap d s` is dense in `C(unitClosedCube d, ℝ)`. -/
theorem dense_range_toContinuousMap (d : ℕ) (s : ℝ) :
    Dense (Set.range (toContinuousMap d s)) := by
  refine (dense_span_cosineMode_continuousMap d).mono ?_
  have hsub : (Submodule.span ℝ (Set.range fun k : Fin d → ℕ ↦
      (⟨fun x : unitClosedCube d ↦ cosineMode k x.val,
        (continuous_cosineMode k).comp continuous_subtypeVal⟩ :
          C(unitClosedCube d, ℝ)))) ≤ LinearMap.range (toContinuousMap d s).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨single k 1, ?_⟩
    ext x
    simp
  exact hsub

/-- `u.eval` belongs to $L^2((0, 1)^d)$. -/
lemma memLp_eval (u : SpectralBarron d s) :
    MemLp u.eval 2 (volume.restrict (unitOpenCube d)) :=
  MemLp.of_bound u.continuous_eval.aestronglyMeasurable ‖u‖
    (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_eval_le_norm u x)

/-- Continuous linear embedding
`SpectralBarron d s →L[ℝ] Lp ℝ 2 (volume.restrict (unitOpenCube d))`. -/
def toL2 (d : ℕ) (s : ℝ) :
    SpectralBarron d s →L[ℝ] Lp ℝ 2 (volume.restrict (unitOpenCube d)) :=
  LinearMap.mkContinuous
    { toFun := fun (u : SpectralBarron d s) ↦ (memLp_eval u).toLp u.eval
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(memLp_eval (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_eval u).toLp u.eval) ((memLp_eval v).toLp v.eval),
          (memLp_eval u).coeFn_toLp, (memLp_eval v).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, eval_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_eval (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_eval u).toLp u.eval),
          (memLp_eval u).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, eval_smul] }
    1 fun u ↦ by
      rw [one_mul]
      have h := Lp.norm_le_of_ae_bound (f := (memLp_eval u).toLp u.eval) (norm_nonneg u)
        ((memLp_eval u).coeFn_toLp.mono fun x hx ↦ by
          rw [hx, Real.norm_eq_abs]; exact abs_eval_le_norm u x)
      simpa [measureUnivNNReal] using h

/-- Almost-everywhere representative of `toL2 d s u`. -/
lemma coeFn_toL2 (u : SpectralBarron d s) :
    ⇑(toL2 d s u) =ᵐ[volume.restrict (unitOpenCube d)] u.eval :=
  (memLp_eval u).coeFn_toLp

/-- Norm bound `‖toL2 d s u‖ ≤ ‖u‖`. -/
lemma norm_toL2_le (u : SpectralBarron d s) : ‖toL2 d s u‖ ≤ ‖u‖ := by
  have h := Lp.norm_le_of_ae_bound (f := toL2 d s u) (norm_nonneg u)
    ((coeFn_toL2 u).mono fun x hx ↦ by
      rw [hx, Real.norm_eq_abs]; exact abs_eval_le_norm u x)
  simpa [measureUnivNNReal] using h

/-- Injectivity of `toL2 d s`. -/
theorem toL2_injective : Function.Injective (toL2 d s) := fun u v h ↦ by
  apply ext_coeff
  intro k
  rw [coeff_eq_integral u k, coeff_eq_integral v k]
  congr 1
  refine integral_congr_ae ?_
  have hae : u.eval =ᵐ[volume.restrict (unitOpenCube d)] v.eval :=
    (coeFn_toL2 u).symm.trans ((Lp.ext_iff.mp h).trans (coeFn_toL2 v))
  filter_upwards [hae] with x hx
  rw [hx]

/-- Equivalence `toL2 d s u = toL2 d s v ↔ u = v`. -/
@[simp]
lemma toL2_eq_iff {u v : SpectralBarron d s} : toL2 d s u = toL2 d s v ↔ u = v :=
  toL2_injective.eq_iff

/-- The range of `toL2 d s` is dense in $L^2((0, 1)^d)$. -/
theorem dense_range_toL2 (d : ℕ) (s : ℝ) :
    Dense (Set.range (toL2 d s)) := by
  have hspan : Submodule.span ℝ (Set.range (cosineHilbertBasis d)) ≤
      LinearMap.range (toL2 d s).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨single k (cosineModeNormFactor k), ?_⟩
    change toL2 d s (single k (cosineModeNormFactor k)) = cosineHilbertBasis d k
    apply Lp.ext
    filter_upwards [coeFn_toL2 (single (s := s) k (cosineModeNormFactor k)),
      coeFn_cosineHilbertBasis k] with x h1 h2
    rw [h1, h2, eval_single, normCosineMode_apply]
  have hdense : Dense (Submodule.span ℝ (Set.range (cosineHilbertBasis d)) :
      Set (Lp ℝ 2 (volume.restrict (unitOpenCube d)))) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (cosineHilbertBasis d).dense_span
  exact hdense.mono hspan

end ContinuousAndL2Embeddings

end SpectralBarron
