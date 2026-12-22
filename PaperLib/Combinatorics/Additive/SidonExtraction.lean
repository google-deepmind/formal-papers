module

public import PaperLib.Combinatorics.Additive.Sidon

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Sidon Subset Extraction and Erdős–Turán Asymptotics

This module establishes asymptotic lower bounds for Sidon subsets of `[1, n]` via shifted Erdős
parabola constructions and the rational Prime Number Theorem, together with the
Komlós–Sulyok–Szemerédi (1975) affine-projection extraction theorem showing that every finite
subset `A : Finset ℕ` contains an additive Sidon subset of cardinality at least
`(1 / 40) * Real.sqrt #A`.

## Main declarations

* `Finset.exists_subset_Icc_isAddSidon_card_ge_of_prime`: shifting `Finset.erdosParabolaSidon p`
  by `+ 1` yields a `p`-element additive Sidon subset of `Finset.Icc 1 n` whenever `p` is an odd
  prime satisfying `2 * p ^ 2 ≤ n`.
* `Finset.erdos_turan_sidon_asymptotic`: for every `ε > 0`, every sufficiently large `n` admits
  an additive Sidon subset `B ⊆ Finset.Icc 1 n` with `(1 / Real.sqrt 2 - ε) * Real.sqrt n ≤ #B`.
* `Finset.exists_subset_isAddSidon_card_ge`: every finite set `A : Finset ℕ` contains an additive
  Sidon subset `B ⊆ A` satisfying `(1 / 40 : ℝ) * Real.sqrt #A ≤ #B`.
* `Finset.komlos_sulyok_szemeredi_sidon`: existential constant form `∃ c > 0, ...` of the
  Komlós–Sulyok–Szemerédi Sidon extraction theorem.
* `Finset.erdosParabolaSidon_three_image_succ`, `Finset.exists_subset_Icc_one_eighteen_isAddSidon`,
  `Finset.not_isAddSidon_Icc_one_four`,
  `Finset.not_exists_subset_Icc_one_four_isAddSidon_card_four`:
  concrete non-vacuity and sharpness witnesses in `ℕ`.

## References

* Nataly Brukhim, Ariel Bruner, Orit E. Raz, *A note on the distinct distances problem over
  finite fields*, arXiv:2510.10869 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Finset

/-! ### 1. Shifted Parabola Construction and Erdős–Turán Asymptotic Lower Bound -/

section ErdosTuranAsymptotic

/-- For any odd prime `p` and natural number `n` with `2 * p ^ 2 ≤ n`, shifting Erdős's integer
parabola set `Finset.erdosParabolaSidon p` by `+ 1` produces a `p`-element additive Sidon subset
of `Finset.Icc 1 n`. -/
theorem exists_subset_Icc_isAddSidon_card_ge_of_prime {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : 2 * p ^ 2 ≤ n) :
    ∃ B ⊆ Finset.Icc 1 n, Set.IsAddSidon (B : Set ℕ) ∧ #B = p := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨(erdosParabolaSidon p).image (· + 1), ?_, ?_, ?_⟩
  · intro m hm
    rcases mem_image.mp hm with ⟨x, hx, rfl⟩
    have hx_lt : x < 2 * p ^ 2 := mem_range.mp (erdosParabolaSidon_subset_range p hx)
    rw [mem_Icc]
    omega
  · rw [Set.isAddSidon_iff]
    intro a ha b hb c hc d hd habcd
    simp only [coe_image, Set.mem_image, mem_coe] at ha hb hc hd
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    rcases hc with ⟨z, hz, rfl⟩
    rcases hd with ⟨w, hw, rfl⟩
    have hE := Set.isAddSidon_iff.mp (isAddSidon_erdosParabolaSidon (p := p) hp2)
    rcases hE hx hy hz hw (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rw [card_image_of_injective _ Nat.succ_injective, card_erdosParabolaSidon]

private lemma tendsto_log_div_log_mul_left {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ Real.log u / Real.log (c * u)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun u : ℝ ↦ Real.log c * (Real.log u)⁻¹ + 1)
      atTop (𝓝 (Real.log c * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with u hu
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have hu2c : 2 / c ≤ u := (le_max_right _ _).trans hu
  have hu0 : (0 : ℝ) < u := by linarith
  have hcu2 : 2 ≤ c * u := (div_le_iff₀' hc).mp hu2c
  have hlog_u : Real.log u ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlog_cu : Real.log (c * u) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul hc.ne' hu0.ne'] at hlog_cu ⊢
  field_simp [hlog_u, hlog_cu]

private lemma eventually_exists_prime_interval {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ᶠ u : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ c * u < (p : ℝ) ∧ (p : ℝ) ≤ u := by
  have hPNT := Nat.tendsto_primeCounting_floor_div_div_log
  have hPNTc :
      Tendsto (fun u : ℝ ↦ (Nat.primeCounting ⌊c * u⌋₊ : ℝ) / ((c * u) / Real.log (c * u)))
        atTop (𝓝 1) :=
    hPNT.comp (tendsto_id.const_mul_atTop hc0)
  have hc_term :
      Tendsto (fun u : ℝ ↦ (Nat.primeCounting ⌊c * u⌋₊ : ℝ) / (u / Real.log u))
        atTop (𝓝 c) := by
    have hprod := (hPNTc.mul (tendsto_log_div_log_mul_left hc0)).const_mul c
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with u hu
    have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
    have hu2c : 2 / c ≤ u := (le_max_right _ _).trans hu
    have hu0 : u ≠ 0 := by linarith
    have hcu2 : 2 ≤ c * u := (div_le_iff₀' hc0).mp hu2c
    have hlog_u : Real.log u ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlog_cu : Real.log (c * u) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hc0.ne', hu0, hlog_u, hlog_cu]
  have hdiff :
      Tendsto (fun u : ℝ ↦
        ((Nat.primeCounting ⌊u⌋₊ : ℝ) - (Nat.primeCounting ⌊c * u⌋₊ : ℝ)) / (u / Real.log u))
        atTop (𝓝 (1 - c)) :=
    (hPNT.sub hc_term).congr fun u ↦ (sub_div _ _ _).symm
  have hhalf : 0 < (1 - c) / 2 := by linarith
  have hdist := (Metric.tendsto_nhds.mp hdiff) ((1 - c) / 2) hhalf
  filter_upwards [eventually_ge_atTop (max 2 (3 / c)), hdist] with u hu hdu
  have hu2 : 2 ≤ u := (le_max_left _ _).trans hu
  have hu3c : 3 / c ≤ u := (le_max_right _ _).trans hu
  have hcu3 : 3 ≤ c * u := (div_le_iff₀' hc0).mp hu3c
  have hquot_pos : 0 < u / Real.log u := _root_.div_pos (by linarith) (Real.log_pos (by linarith))
  rw [Real.dist_eq] at hdu
  have hdiv_pos : 0 < ((Nat.primeCounting ⌊u⌋₊ : ℝ) - (Nat.primeCounting ⌊c * u⌋₊ : ℝ)) /
      (u / Real.log u) := by
    linarith [(abs_lt.mp hdu).1]
  have hsub_pos : 0 < (Nat.primeCounting ⌊u⌋₊ : ℝ) - (Nat.primeCounting ⌊c * u⌋₊ : ℝ) :=
    pos_of_mul_pos_left hdiv_pos (le_of_lt (inv_pos.mpr hquot_pos))
  have hpi_lt : Nat.primeCounting ⌊c * u⌋₊ < Nat.primeCounting ⌊u⌋₊ := by
    have hlt_real : (Nat.primeCounting ⌊c * u⌋₊ : ℝ) < (Nat.primeCounting ⌊u⌋₊ : ℝ) := by linarith
    exact_mod_cast hlt_real
  have hy_nn : 0 ≤ (1 - c) * u := mul_nonneg (by linarith) (by linarith)
  have hu_eq : c * u + (1 - c) * u = u := by ring
  have hcard : 0 < ((Ioc ⌊c * u⌋₊ ⌊u⌋₊).filter Nat.Prime).card := by
    have hc_eq := Nat.card_primes_Ioc_floor_eq_primeCounting_sub (c * u) hy_nn
    rw [hu_eq] at hc_eq
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  have hmem : p ∈ (Ioc ⌊c * u⌋₊ ⌊c * u + (1 - c) * u⌋₊).filter Nat.Prime := by
    rwa [hu_eq]
  obtain ⟨hp_prime, hcp, hpu⟩ := (Nat.mem_primes_Ioc_floor_iff (by linarith) hy_nn).mp hmem
  rw [hu_eq] at hpu
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    norm_num at hcp
    linarith
  exact ⟨p, hp_prime, hp2, hcp, hpu⟩

/-- **Erdős–Turán asymptotic lower bound for Sidon sets**: for every `ε > 0`, for all sufficiently
large `n : ℕ` there exists an additive Sidon subset `B ⊆ Finset.Icc 1 n` of size at least
`(1 / Real.sqrt 2 - ε) * Real.sqrt n`. -/
theorem erdos_turan_sidon_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      ∃ B ⊆ Finset.Icc 1 n, Set.IsAddSidon (B : Set ℕ) ∧
        (1 / Real.sqrt 2 - ε) * Real.sqrt n ≤ #B := by
  by_cases hle : 1 / Real.sqrt 2 ≤ ε
  · refine ⟨0, fun n _ ↦ ⟨∅, empty_subset _, by simp only [coe_empty, Set.isAddSidon_empty], ?_⟩⟩
    rw [card_empty, Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (Real.sqrt_nonneg n)
  · have hlt : ε < 1 / Real.sqrt 2 := lt_of_not_ge hle
    have hsqrt2_gt1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := by linarith
    have hc0 : 0 < 1 - ε := by
      have : 1 / Real.sqrt 2 < 1 := (div_lt_one hsqrt2_pos).mpr hsqrt2_gt1
      linarith
    have hc1 : 1 - ε < 1 := by linarith
    obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (eventually_exists_prime_interval hc0 hc1)
    let U₁ : ℝ := max U₀ 0
    refine ⟨⌈2 * U₁ ^ 2⌉₊, fun n hn ↦ ?_⟩
    have hn_gt : 2 * U₁ ^ 2 < (n : ℝ) := by
      have hceil : 2 * U₁ ^ 2 ≤ (⌈2 * U₁ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have hn_real : (⌈2 * U₁ ^ 2⌉₊ : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith
    let u : ℝ := Real.sqrt ((n : ℝ) / 2)
    have hU₁_nn : 0 ≤ U₁ := le_max_right _ _
    have hu_ge_U₁ : U₁ ≤ u := by
      have hsq : U₁ ^ 2 ≤ (n : ℝ) / 2 := by linarith
      simpa only [u, Real.sqrt_sq hU₁_nn] using Real.sqrt_le_sqrt hsq
    have hu_ge_U₀ : U₀ ≤ u := (le_max_left _ _).trans hu_ge_U₁
    obtain ⟨p, hp, hp2, hcu, hpu⟩ := hU₀ u hu_ge_U₀
    have hpn : 2 * p ^ 2 ≤ n := by
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hpsq : (p : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
      have husq : u ^ 2 = (n : ℝ) / 2 := Real.sq_sqrt (by positivity)
      have hreal : (2 * p ^ 2 : ℕ) ≤ (n : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
    obtain ⟨B, hBsub, hBSid, hBcard⟩ := exists_subset_Icc_isAddSidon_card_ge_of_prime hp hp2 hpn
    refine ⟨B, hBsub, hBSid, ?_⟩
    have hu_div : u = Real.sqrt n / Real.sqrt 2 := Real.sqrt_div (Nat.cast_nonneg n) 2
    have heps_div : ε / Real.sqrt 2 ≤ ε := div_le_self hε.le hsqrt2_gt1.le
    have hcoef : 1 / Real.sqrt 2 - ε ≤ (1 - ε) / Real.sqrt 2 := by
      have : (1 - ε) / Real.sqrt 2 = 1 / Real.sqrt 2 - ε / Real.sqrt 2 := sub_div 1 ε _
      linarith
    have hmain : (1 / Real.sqrt 2 - ε) * Real.sqrt n ≤ (1 - ε) * u := by
      calc
        (1 / Real.sqrt 2 - ε) * Real.sqrt n
            ≤ ((1 - ε) / Real.sqrt 2) * Real.sqrt n :=
              mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg n)
        _ = (1 - ε) * (Real.sqrt n / Real.sqrt 2) := by ring
        _ = (1 - ε) * u := by rw [← hu_div]
    rw [hBcard]
    linarith

end ErdosTuranAsymptotic

/-! ### 2. Komlós–Sulyok–Szemerédi Sidon Extraction -/

section KomlosSulyokSzemeredi

private def kssInterval (p L s : ℕ) : Finset (ZMod p) :=
  (Ico (4 * s * L) ((4 * s + 1) * L)).image (Nat.cast : ℕ → ZMod p)

private lemma kssInterval_upper_mul {r L s : ℕ} (hs : s < 2 * r ^ 2) :
    (4 * s + 1) * L ≤ 8 * r ^ 2 * L := by
  have h1 : 4 * s + 1 ≤ 8 * r ^ 2 := by omega
  exact Nat.mul_le_mul_right L h1

private lemma card_kssInterval {r p L s : ℕ} (hML : 16 * r ^ 2 * L ≤ p) (hs : s < 2 * r ^ 2) :
    #(kssInterval p L s) = L := by
  rw [kssInterval, card_image_of_injOn]
  · rw [Nat.card_Ico, show (4 * s + 1) * L - 4 * s * L = L by
      rw [add_mul, one_mul, Nat.add_sub_cancel_left]]
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [mem_coe, mem_Ico] at hk₁ hk₂
    have h8 : 8 * r ^ 2 * L ≤ 16 * r ^ 2 * L := Nat.mul_le_mul_right L (by omega)
    have hupper := (kssInterval_upper_mul hs).trans (h8.trans hML)
    have hk₁_lt : k₁ < p := hk₁.2.trans_le hupper
    have hk₂_lt : k₂ < p := hk₂.2.trans_le hupper
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hk₁_lt, ZMod.val_natCast_of_lt hk₂_lt] at hval

private lemma add_eq_add_of_mem_kssInterval {r p L s₁ s₂ s₃ s₄ : ℕ} {z₁ z₂ z₃ z₄ : ZMod p}
    (hML : 16 * r ^ 2 * L ≤ p)
    (hs₁ : s₁ < 2 * r ^ 2) (hs₂ : s₂ < 2 * r ^ 2)
    (hs₃ : s₃ < 2 * r ^ 2) (hs₄ : s₄ < 2 * r ^ 2)
    (hz₁ : z₁ ∈ kssInterval p L s₁) (hz₂ : z₂ ∈ kssInterval p L s₂)
    (hz₃ : z₃ ∈ kssInterval p L s₃) (hz₄ : z₄ ∈ kssInterval p L s₄)
    (hsum : z₁ + z₂ = z₃ + z₄) :
    s₁ + s₂ = s₃ + s₄ := by
  simp only [kssInterval, mem_image, mem_Ico] at hz₁ hz₂ hz₃ hz₄
  rcases hz₁ with ⟨k₁, ⟨hk₁_lo, hk₁_hi⟩, rfl⟩
  rcases hz₂ with ⟨k₂, ⟨hk₂_lo, hk₂_hi⟩, rfl⟩
  rcases hz₃ with ⟨k₃, ⟨hk₃_lo, hk₃_hi⟩, rfl⟩
  rcases hz₄ with ⟨k₄, ⟨hk₄_lo, hk₄_hi⟩, rfl⟩
  have hk₁_lt : k₁ < 8 * r ^ 2 * L := hk₁_hi.trans_le (kssInterval_upper_mul hs₁)
  have hk₂_lt : k₂ < 8 * r ^ 2 * L := hk₂_hi.trans_le (kssInterval_upper_mul hs₂)
  have hk₃_lt : k₃ < 8 * r ^ 2 * L := hk₃_hi.trans_le (kssInterval_upper_mul hs₃)
  have hk₄_lt : k₄ < 8 * r ^ 2 * L := hk₄_hi.trans_le (kssInterval_upper_mul hs₄)
  have hk₁₂_lt : k₁ + k₂ < p := by
    calc
      k₁ + k₂ < 8 * r ^ 2 * L + 8 * r ^ 2 * L := Nat.add_lt_add hk₁_lt hk₂_lt
      _ = 16 * r ^ 2 * L := by ring
      _ ≤ p := hML
  have hk₃₄_lt : k₃ + k₄ < p := by
    calc
      k₃ + k₄ < 8 * r ^ 2 * L + 8 * r ^ 2 * L := Nat.add_lt_add hk₃_lt hk₄_lt
      _ = 16 * r ^ 2 * L := by ring
      _ ≤ p := hML
  have hcast : ((k₁ + k₂ : ℕ) : ZMod p) = ((k₃ + k₄ : ℕ) : ZMod p) := by
    simpa only [Nat.cast_add] using hsum
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hk₁₂_lt, ZMod.val_natCast_of_lt hk₃₄_lt] at hval
  have hlt₁ : 4 * (s₁ + s₂) * L < (4 * (s₃ + s₄) + 2) * L := by
    calc
      4 * (s₁ + s₂) * L = 4 * s₁ * L + 4 * s₂ * L := by ring
      _ ≤ k₁ + k₂ := Nat.add_le_add hk₁_lo hk₂_lo
      _ = k₃ + k₄ := hval
      _ < (4 * s₃ + 1) * L + (4 * s₄ + 1) * L := Nat.add_lt_add hk₃_hi hk₄_hi
      _ = (4 * (s₃ + s₄) + 2) * L := by ring
  have hlt₂ : 4 * (s₃ + s₄) * L < (4 * (s₁ + s₂) + 2) * L := by
    calc
      4 * (s₃ + s₄) * L = 4 * s₃ * L + 4 * s₄ * L := by ring
      _ ≤ k₃ + k₄ := Nat.add_le_add hk₃_lo hk₄_lo
      _ = k₁ + k₂ := hval.symm
      _ < (4 * s₁ + 1) * L + (4 * s₂ + 1) * L := Nat.add_lt_add hk₁_hi hk₂_hi
      _ = (4 * (s₁ + s₂) + 2) * L := by ring
  have h1 : 4 * (s₁ + s₂) < 4 * (s₃ + s₄) + 2 := Nat.lt_of_mul_lt_mul_right hlt₁
  have h2 : 4 * (s₃ + s₄) < 4 * (s₁ + s₂) + 2 := Nat.lt_of_mul_lt_mul_right hlt₂
  omega

private lemma eq_of_mem_kssInterval {r p L s₁ s₂ : ℕ} {z : ZMod p}
    (hML : 16 * r ^ 2 * L ≤ p)
    (hs₁ : s₁ < 2 * r ^ 2) (hs₂ : s₂ < 2 * r ^ 2)
    (hz₁ : z ∈ kssInterval p L s₁) (hz₂ : z ∈ kssInterval p L s₂) :
    s₁ = s₂ := by
  have hsum := add_eq_add_of_mem_kssInterval hML hs₁ hs₁ hs₂ hs₂ hz₁ hz₁ hz₂ hz₂ rfl
  omega

private lemma two_mul_le_two_mul_ite_add_mul_pred (k : ℕ) :
    2 * k ≤ 2 * (if 0 < k then 1 else 0) + k * (k - 1) := by
  rcases k with _ | _ | k
  · simp
  · simp
  · simp only [Nat.add_pos_iff_pos_or_pos, Nat.zero_lt_one, or_true, ↓reduceIte,
      Nat.add_one_sub_one]
    nlinarith

private lemma kss_linear_sum {p L : ℕ} [NeZero p] (A E : Finset ℕ)
    (hcardJ : ∀ s ∈ E, #(kssInterval p L s) = L) :
    ∑ tu ∈ (univ.erase (0 : ZMod p)) ×ˢ (univ : Finset (ZMod p)),
      ∑ s ∈ E, #(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s) =
      #A * #E * (p - 1) * L := by
  let T : Finset (ZMod p) := univ.erase 0
  let U : Finset (ZMod p) := univ
  have hT_card : #T = p - 1 := by
    rw [card_erase_of_mem (mem_univ (0 : ZMod p)), card_univ, ZMod.card]
  have hinner : ∀ s ∈ E, ∀ t ∈ T, ∀ a ∈ A,
      #(U.filter fun u ↦ t * (a : ZMod p) + u ∈ kssInterval p L s) = L := by
    intro s hs t _ a _
    refine (card_nbij' (fun u ↦ t * (a : ZMod p) + u) (fun w ↦ w - t * (a : ZMod p))
      (fun u hu ↦ ?_) (fun w hw ↦ ?_) (fun u _ ↦ ?_) (fun w _ ↦ ?_)).trans
      (hcardJ s hs)
    · exact (mem_filter.mp hu).2
    · exact mem_filter.mpr ⟨mem_univ _, by simpa only [mem_coe, add_sub_cancel] using hw⟩
    · dsimp only
      ring
    · dsimp only
      ring
  calc
    ∑ tu ∈ T ×ˢ U, ∑ s ∈ E,
        #(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s)
        = ∑ s ∈ E, ∑ tu ∈ T ×ˢ U,
            ∑ a ∈ A, if tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s then 1 else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun s _ ↦ sum_congr rfl fun tu _ ↦ ?_
          rw [card_filter]
    _ = ∑ s ∈ E, ∑ t ∈ T, ∑ a ∈ A,
          ∑ u ∈ U, if t * (a : ZMod p) + u ∈ kssInterval p L s then 1 else 0 := by
        refine sum_congr rfl fun s _ ↦ ?_
        rw [sum_product]
        refine sum_congr rfl fun t _ ↦ sum_comm
    _ = ∑ s ∈ E, ∑ t ∈ T, ∑ a ∈ A, L := by
        refine sum_congr rfl fun s hs ↦ sum_congr rfl fun t ht ↦ sum_congr rfl fun a ha ↦ ?_
        rw [← card_filter]
        exact hinner s hs t ht a ha
    _ = #E * ((p - 1) * (#A * L)) := by
        simp [sum_const, hT_card]
    _ = #A * #E * (p - 1) * L := by ring

private lemma kss_pair_sum {p L : ℕ} [Fact p.Prime] [NeZero p] (A E : Finset ℕ)
    (hA_lt : ∀ a ∈ A, a < p) (hcardJ : ∀ s ∈ E, #(kssInterval p L s) = L) :
    ∑ tu ∈ (univ.erase (0 : ZMod p)) ×ˢ (univ : Finset (ZMod p)),
      ∑ s ∈ E,
        #(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s) *
          (#(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s) - 1) ≤
      #A * (#A - 1) * #E * L ^ 2 := by
  let T : Finset (ZMod p) := univ.erase 0
  let U : Finset (ZMod p) := univ
  let F (s : ℕ) (t u : ZMod p) : Finset ℕ :=
    A.filter fun a : ℕ ↦ t * (a : ZMod p) + u ∈ kssInterval p L s
  have hoff_eq : ∀ s t u, #(F s t u) * (#(F s t u) - 1) =
      #(A.offDiag.filter fun ab ↦
        t * (ab.1 : ZMod p) + u ∈ kssInterval p L s ∧
        t * (ab.2 : ZMod p) + u ∈ kssInterval p L s) := by
    intro s t u
    rw [show #(F s t u) * (#(F s t u) - 1) = #(F s t u).offDiag by
      rw [offDiag_card, mul_tsub, mul_one]]
    congr 1
    ext ⟨a, b⟩
    simp only [F, mem_offDiag, mem_filter]
    tauto
  have hinner : ∀ ab ∈ A.offDiag, ∀ s ∈ E,
      #((T ×ˢ U).filter fun tu ↦
        tu.1 * (ab.1 : ZMod p) + tu.2 ∈ kssInterval p L s ∧
        tu.1 * (ab.2 : ZMod p) + tu.2 ∈ kssInterval p L s) ≤ L ^ 2 := by
    rintro ⟨a, b⟩ hab s hs
    rw [mem_offDiag] at hab
    have ha_lt : a < p := hA_lt a hab.1
    have hb_lt : b < p := hA_lt b hab.2.1
    have hab_zmod : (a : ZMod p) ≠ (b : ZMod p) := by
      intro heq
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
      exact hab.2.2 hval
    let φ : ZMod p × ZMod p → ZMod p × ZMod p :=
      fun tu ↦ (tu.1 * (a : ZMod p) + tu.2, tu.1 * (b : ZMod p) + tu.2)
    have hφ_inj : Function.Injective φ := by
      rintro ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ hφ
      have h1 : t₁ * (a : ZMod p) + u₁ = t₂ * (a : ZMod p) + u₂ := (Prod.mk.inj hφ).1
      have h2 : t₁ * (b : ZMod p) + u₁ = t₂ * (b : ZMod p) + u₂ := (Prod.mk.inj hφ).2
      have hprod : (t₁ - t₂) * ((a : ZMod p) - (b : ZMod p)) = 0 := by
        linear_combination h1 - h2
      have ht : t₁ = t₂ := by
        rcases mul_eq_zero.mp hprod with ht0 | hab0
        · exact sub_eq_zero.mp ht0
        · exact (sub_ne_zero.mpr hab_zmod hab0).elim
      subst ht
      have hu : u₁ = u₂ := by linear_combination h1
      subst hu
      rfl
    have hcard_le :
        #((T ×ˢ U).filter fun tu ↦
          tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s ∧
          tu.1 * (b : ZMod p) + tu.2 ∈ kssInterval p L s) ≤
        #(kssInterval p L s ×ˢ kssInterval p L s) := by
      refine card_le_card_of_injOn φ ?_ hφ_inj.injOn
      intro tu htu
      rw [mem_coe, mem_filter] at htu
      rw [mem_coe, mem_product]
      exact htu.2
    refine hcard_le.trans_eq ?_
    rw [card_product, hcardJ s hs, sq]
  calc
    ∑ tu ∈ T ×ˢ U, ∑ s ∈ E, #(F s tu.1 tu.2) * (#(F s tu.1 tu.2) - 1)
        = ∑ tu ∈ T ×ˢ U, ∑ s ∈ E,
            #(A.offDiag.filter fun ab ↦
              tu.1 * (ab.1 : ZMod p) + tu.2 ∈ kssInterval p L s ∧
              tu.1 * (ab.2 : ZMod p) + tu.2 ∈ kssInterval p L s) := by
          refine sum_congr rfl fun tu _ ↦ sum_congr rfl fun s _ ↦ hoff_eq s tu.1 tu.2
    _ = ∑ s ∈ E, ∑ ab ∈ A.offDiag,
          #((T ×ˢ U).filter fun tu ↦
            tu.1 * (ab.1 : ZMod p) + tu.2 ∈ kssInterval p L s ∧
            tu.1 * (ab.2 : ZMod p) + tu.2 ∈ kssInterval p L s) := by
        rw [sum_comm]
        refine sum_congr rfl fun s _ ↦ ?_
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ s ∈ E, ∑ _ab ∈ A.offDiag, L ^ 2 :=
        sum_le_sum fun s hs ↦ sum_le_sum fun ab hab ↦ hinner ab hab s hs
    _ = #E * (#A * (#A - 1) * L ^ 2) := by
        simp [sum_const, offDiag_card, mul_tsub, mul_one]
    _ = #A * (#A - 1) * #E * L ^ 2 := by ring

private lemma kss_exists_good_affine {n r p L : ℕ} [Fact p.Prime] [NeZero p]
    (A E : Finset ℕ) (hn : 100 ≤ n) (hAn : #A = n) (hEr : #E = r)
    (hA_lt : ∀ a ∈ A, a < p) (hn_lt : n < r ^ 2) (hr_le : r ≤ 2 * Nat.sqrt n)
    (hL_ge : 100 ≤ L) (hML : 16 * r ^ 2 * L ≤ p)
    (hp_lt : p < 16 * r ^ 2 * L + 16 * r ^ 2)
    (hcardJ : ∀ s ∈ E, #(kssInterval p L s) = L) :
    ∃ t ∈ (univ.erase (0 : ZMod p)), ∃ u : ZMod p,
      n ≤ 40 * Nat.sqrt n *
        #(E.filter fun s ↦ ∃ a ∈ A, t * (a : ZMod p) + u ∈ kssInterval p L s) := by
  let T : Finset (ZMod p) := univ.erase 0
  let U : Finset (ZMod p) := univ
  let occ (t u : ZMod p) : Finset ℕ :=
    E.filter fun s ↦ ∃ a ∈ A, t * (a : ZMod p) + u ∈ kssInterval p L s
  let S : ℕ := ∑ tu ∈ T ×ˢ U, #(occ tu.1 tu.2)
  have hS_lower :
      2 * (n * r * (p - 1) * L) ≤ 2 * S + n * (n - 1) * r * L ^ 2 := by
    have hpt : ∀ tu ∈ T ×ˢ U, ∀ s ∈ E,
        2 * #(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s) ≤
          2 * (if s ∈ occ tu.1 tu.2 then 1 else 0) +
          #(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s) *
            (#(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s) - 1) := by
      intro tu _ s hs
      have hiff : 0 < #(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s) ↔
          s ∈ occ tu.1 tu.2 := by
        rw [card_pos]
        dsimp only [occ]
        rw [mem_filter]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨hs, a, mem_filter.mp ha⟩,
          fun ⟨_, a, ha, haz⟩ ↦ ⟨a, mem_filter.mpr ⟨ha, haz⟩⟩⟩
      have hineq := two_mul_le_two_mul_ite_add_mul_pred
        #(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s)
      simp only [hiff] at hineq
      exact hineq
    have hsum_pt :
        2 * ∑ tu ∈ T ×ˢ U, ∑ s ∈ E,
            #(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s) ≤
          2 * S + ∑ tu ∈ T ×ˢ U, ∑ s ∈ E,
            #(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s) *
              (#(A.filter fun a : ℕ ↦
                tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s) - 1) := by
      have hs_occ : ∀ tu : ZMod p × ZMod p,
          (∑ s ∈ E, if s ∈ occ tu.1 tu.2 then 1 else 0) = #(occ tu.1 tu.2) := by
        intro tu
        rw [← card_filter]
        congr 1
        ext s
        simp only [occ, mem_filter]
        tauto
      have h1 := sum_le_sum fun tu htu ↦ sum_le_sum fun s hs ↦ hpt tu htu s hs
      simp only [sum_add_distrib, ← mul_sum, hs_occ] at h1
      exact h1
    have hlin : ∑ tu ∈ T ×ˢ U, ∑ s ∈ E,
        #(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s) =
        n * r * (p - 1) * L := by
      have h := kss_linear_sum A E hcardJ
      rwa [hAn, hEr] at h
    have hpair : ∑ tu ∈ T ×ˢ U, ∑ s ∈ E,
        #(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s) *
          (#(A.filter fun a : ℕ ↦ tu.1 * (a : ZMod p) + tu.2 ∈ kssInterval p L s) - 1) ≤
        n * (n - 1) * r * L ^ 2 := by
      have h := kss_pair_sum A E hA_lt hcardJ
      rwa [hAn, hEr] at h
    linarith
  have hp_ge100 : 100 ≤ p := by
    have hr1 : 1 ≤ r := by nlinarith
    nlinarith
  have hp_sub : 99 * p ≤ 100 * (p - 1) := by omega
  have hML_p : 99 * p ≤ 100 * (16 * r ^ 2 * L) := by nlinarith
  have hlin_bound : 99 * n * p * (p - 1) ≤ 800 * r * (2 * n * r * (p - 1) * L) := by
    calc
      99 * n * p * (p - 1) = n * (p - 1) * (99 * p) := by ring
      _ ≤ n * (p - 1) * (1600 * r ^ 2 * L) := Nat.mul_le_mul_left _ (by linarith)
      _ = 800 * r * (2 * n * r * (p - 1) * L) := by ring
  have hpair_bound : 25344 * r * (n * (n - 1) * r * L ^ 2) ≤ 100 * n * p * (p - 1) := by
    have h256 : 256 * r ^ 4 * L ^ 2 ≤ p ^ 2 := by
      have : (16 * r ^ 2 * L) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hML 2
      linarith
    have hnn1 : n * (n - 1) ≤ n * r ^ 2 := by
      have : n - 1 ≤ r ^ 2 := by omega
      exact Nat.mul_le_mul_left n this
    have h256_n : 256 * r * (n * (n - 1) * r * L ^ 2) ≤ n * p ^ 2 := by
      calc
        256 * r * (n * (n - 1) * r * L ^ 2)
            ≤ 256 * r * (n * r ^ 2 * r * L ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnn1))
        _ = n * (256 * r ^ 4 * L ^ 2) := by ring
        _ ≤ n * p ^ 2 := Nat.mul_le_mul_left n h256
    calc
      25344 * r * (n * (n - 1) * r * L ^ 2) = 99 * (256 * r * (n * (n - 1) * r * L ^ 2)) := by
        ring
      _ ≤ 99 * (n * p ^ 2) := Nat.mul_le_mul_left 99 h256_n
      _ = n * p * (99 * p) := by ring
      _ ≤ n * p * (100 * (p - 1)) := Nat.mul_le_mul_left _ hp_sub
      _ = 100 * n * p * (p - 1) := by ring
  have hS_mul : n * p * (p - 1) ≤ 40 * Nat.sqrt n * S := by
    have h633600 : 75908 * n * p * (p - 1) ≤ 1267200 * r * S := by nlinarith
    have hstep : 63360 * (n * p * (p - 1)) ≤ 63360 * (20 * r * S) := by nlinarith
    have h20r : n * p * (p - 1) ≤ 20 * r * S :=
      Nat.le_of_mul_le_mul_left hstep (by decide)
    calc
      n * p * (p - 1) ≤ 20 * r * S := h20r
      _ ≤ 20 * (2 * Nat.sqrt n) * S :=
          Nat.mul_le_mul_right S (Nat.mul_le_mul_left 20 hr_le)
      _ = 40 * Nat.sqrt n * S := by ring
  have hTU_card : #(T ×ˢ U) = p * (p - 1) := by
    rw [card_product, card_erase_of_mem (mem_univ (0 : ZMod p)), card_univ, ZMod.card]
    ring
  have hTU_ne : (T ×ˢ U).Nonempty := by
    rw [← card_pos, hTU_card]
    exact Nat.mul_pos (by omega) (by omega)
  by_contra! hcontra
  have hlt_sum :
      ∑ tu ∈ T ×ˢ U, 40 * Nat.sqrt n * #(occ tu.1 tu.2) < ∑ _tu ∈ T ×ˢ U, n :=
    sum_lt_sum_of_nonempty hTU_ne fun tu _ ↦ hcontra tu.1 (mem_product.mp ‹_›).1 tu.2
  rw [← mul_sum, sum_const, smul_eq_mul, hTU_card] at hlt_sum
  change 40 * Nat.sqrt n * S < p * (p - 1) * n at hlt_sum
  nlinarith

private lemma kss_extract_sidon {r p L : ℕ}
    (A E : Finset ℕ) (hML : 16 * r ^ 2 * L ≤ p)
    (hE_sub : E ⊆ range (2 * r ^ 2)) (hE_sidon : Set.IsAddSidon (E : Set ℕ))
    (t u : ZMod p) :
    let occ := E.filter fun s ↦ ∃ a ∈ A, t * (a : ZMod p) + u ∈ kssInterval p L s
    ∃ B ⊆ A, Set.IsAddSidon (B : Set ℕ) ∧ #B = #occ := by
  intro occ
  classical
  let fiber (s : ℕ) : Finset ℕ :=
    A.filter fun a : ℕ ↦ t * (a : ZMod p) + u ∈ kssInterval p L s
  let f (s : ℕ) : ℕ := if hs : (fiber s).Nonempty then (fiber s).min' hs else 0
  have hf_mem : ∀ s ∈ occ, f s ∈ A ∧ t * (f s : ZMod p) + u ∈ kssInterval p L s := by
    intro s hs
    have hs_ne : (fiber s).Nonempty := by
      rcases (mem_filter.mp hs).2 with ⟨a, ha, haz⟩
      exact ⟨a, mem_filter.mpr ⟨ha, haz⟩⟩
    have hmin : f s ∈ fiber s := by
      dsimp only [f]
      split_ifs
      exact min'_mem _ _
    exact mem_filter.mp hmin
  have hf_inj : (occ : Set ℕ).InjOn f := by
    intro s₁ hs₁ s₂ hs₂ hfeq
    have hs₁_lt : s₁ < 2 * r ^ 2 := mem_range.mp (hE_sub (mem_filter.mp hs₁).1)
    have hs₂_lt : s₂ < 2 * r ^ 2 := mem_range.mp (hE_sub (mem_filter.mp hs₂).1)
    have hz₁ := (hf_mem s₁ hs₁).2
    have hz₂ := (hf_mem s₂ hs₂).2
    rw [hfeq] at hz₁
    exact eq_of_mem_kssInterval hML hs₁_lt hs₂_lt hz₁ hz₂
  refine ⟨occ.image f, ?_, ?_, ?_⟩
  · intro b hb
    rcases mem_image.mp hb with ⟨s, hs, rfl⟩
    exact (hf_mem s hs).1
  · rw [Set.isAddSidon_iff]
    intro b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄ hsum
    simp only [mem_coe, mem_image] at hb₁ hb₂ hb₃ hb₄
    rcases hb₁ with ⟨s₁, hs₁, rfl⟩
    rcases hb₂ with ⟨s₂, hs₂, rfl⟩
    rcases hb₃ with ⟨s₃, hs₃, rfl⟩
    rcases hb₄ with ⟨s₄, hs₄, rfl⟩
    have hs₁E : s₁ ∈ E := (mem_filter.mp hs₁).1
    have hs₂E : s₂ ∈ E := (mem_filter.mp hs₂).1
    have hs₃E : s₃ ∈ E := (mem_filter.mp hs₃).1
    have hs₄E : s₄ ∈ E := (mem_filter.mp hs₄).1
    have hsum_z :
        (t * (f s₁ : ZMod p) + u) + (t * (f s₂ : ZMod p) + u) =
          (t * (f s₃ : ZMod p) + u) + (t * (f s₄ : ZMod p) + u) := by
      have hcast : ((f s₁ + f s₂ : ℕ) : ZMod p) = ((f s₃ + f s₄ : ℕ) : ZMod p) :=
        congrArg (Nat.cast : ℕ → ZMod p) hsum
      simp only [Nat.cast_add] at hcast
      linear_combination t * hcast
    have hs_eq : s₁ + s₂ = s₃ + s₄ :=
      add_eq_add_of_mem_kssInterval hML
        (mem_range.mp (hE_sub hs₁E)) (mem_range.mp (hE_sub hs₂E))
        (mem_range.mp (hE_sub hs₃E)) (mem_range.mp (hE_sub hs₄E))
        (hf_mem s₁ hs₁).2 (hf_mem s₂ hs₂).2 (hf_mem s₃ hs₃).2 (hf_mem s₄ hs₄).2 hsum_z
    have hE := Set.isAddSidon_iff.mp hE_sidon
    rcases hE hs₁E hs₂E hs₃E hs₄E hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · exact card_image_of_injOn hf_inj

/-- **Komlós–Sulyok–Szemerédi Sidon extraction theorem (explicit constant)**: every finite subset
`A : Finset ℕ` contains an additive Sidon subset `B ⊆ A` with
`(1 / 40 : ℝ) * Real.sqrt #A ≤ #B`. -/
theorem exists_subset_isAddSidon_card_ge (A : Finset ℕ) :
    ∃ B ⊆ A, Set.IsAddSidon (B : Set ℕ) ∧ (1 / 40 : ℝ) * Real.sqrt #A ≤ #B := by
  by_cases hA0 : #A = 0
  · refine ⟨∅, empty_subset _, by simp only [coe_empty, Set.isAddSidon_empty], ?_⟩
    rw [hA0, card_empty, Nat.cast_zero, Real.sqrt_zero, mul_zero]
  · by_cases hA100 : #A < 100
    · obtain ⟨a, ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hA0)
      refine ⟨{a}, singleton_subset_iff.mpr ha,
        by simp only [coe_singleton, Set.isAddSidon_singleton], ?_⟩
      rw [card_singleton, Nat.cast_one]
      have hsqrt : Real.sqrt #A ≤ 10 := by
        calc
          Real.sqrt #A ≤ Real.sqrt 100 := Real.sqrt_le_sqrt (by exact_mod_cast hA100.le)
          _ = Real.sqrt (10 ^ 2) := by norm_num
          _ = 10 := Real.sqrt_sq (by norm_num)
      linarith
    · have hn : 100 ≤ #A := le_of_not_gt hA100
      set n : ℕ := #A
      have hsq_ne : Nat.sqrt n ≠ 0 := by
        have : 10 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
        omega
      obtain ⟨r, hr_prime, hr_gt, hr_le⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt n) hsq_ne
      have hr2 : r ≠ 2 := by
        have : 10 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
        omega
      have hn_lt : n < r ^ 2 := by
        have h1 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
        have h2 : (Nat.sqrt n + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr_gt 2
        omega
      let E : Finset ℕ := erdosParabolaSidon r
      have hEr : #E = r := card_erdosParabolaSidon r
      have hE_sub : E ⊆ range (2 * r ^ 2) := erdosParabolaSidon_subset_range r
      have hE_sidon : Set.IsAddSidon (E : Set ℕ) := by
        have : Fact r.Prime := ⟨hr_prime⟩
        exact isAddSidon_erdosParabolaSidon (p := r) hr2
      let M : ℕ := 16 * r ^ 2
      let K : ℕ := A.sup id + 1
      obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (100 * M * K + 2)
      have : Fact p.Prime := ⟨hp_prime⟩
      have : NeZero p := ⟨hp_prime.ne_zero⟩
      let L : ℕ := p / M
      have hM_pos : 0 < M := by
        dsimp only [M]
        nlinarith
      have hK_pos : 1 ≤ K := by
        dsimp only [K]
        omega
      have hL_ge : 100 ≤ L := by
        have h100M : 100 * M ≤ p := by
          have : 100 * M ≤ 100 * M * K + 2 := by nlinarith
          exact this.trans hp_ge
        exact (Nat.le_div_iff_mul_le hM_pos).mpr h100M
      have hML : 16 * r ^ 2 * L ≤ p := by
        calc
          16 * r ^ 2 * L = L * M := by ring
          _ ≤ p := Nat.div_mul_le_self p M
      have hp_lt : p < 16 * r ^ 2 * L + 16 * r ^ 2 := by
        have hmod : p % M < M := Nat.mod_lt p hM_pos
        have hdiv : L * M + p % M = p := Nat.div_add_mod' p M
        dsimp only [M] at hdiv hmod
        nlinarith
      have hA_lt : ∀ a ∈ A, a < p := by
        intro a ha
        have haK : a < K := Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
        have hKp : K ≤ p := by
          have : K ≤ 100 * M * K + 2 := by nlinarith
          exact this.trans hp_ge
        exact haK.trans_le hKp
      have hcardJ : ∀ s ∈ E, #(kssInterval p L s) = L :=
        fun s hs ↦ card_kssInterval hML (mem_range.mp (hE_sub hs))
      obtain ⟨t, _, u, htu⟩ :=
        kss_exists_good_affine A E hn rfl hEr hA_lt hn_lt hr_le hL_ge hML hp_lt hcardJ
      obtain ⟨B, hBsub, hBSid, hBcard⟩ :=
        kss_extract_sidon A E hML hE_sub hE_sidon t u
      refine ⟨B, hBsub, hBSid, ?_⟩
      have hnat : n ≤ 40 * Nat.sqrt n * #B := by rwa [hBcard]
      have hreal : (n : ℝ) ≤ 40 * (Nat.sqrt n : ℝ) * (#B : ℝ) := by exact_mod_cast hnat
      have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt n))]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' n)
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
      have hprod_le : (Real.sqrt n) ^ 2 ≤ 40 * Real.sqrt n * (#B : ℝ) := by
        calc
          (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
          _ ≤ 40 * (Nat.sqrt n : ℝ) * (#B : ℝ) := hreal
          _ ≤ 40 * Real.sqrt n * (#B : ℝ) := by
              gcongr
      have hdiv : Real.sqrt n ≤ 40 * (#B : ℝ) := by
        nlinarith
      change (1 / 40 : ℝ) * Real.sqrt n ≤ (#B : ℝ)
      linarith

/-- Existential constant formulation of the Komlós–Sulyok–Szemerédi Sidon extraction theorem:
there exists `c > 0` such that every finite set `A : Finset ℕ` has an additive Sidon subset
`B ⊆ A` with `c * Real.sqrt #A ≤ #B`. -/
theorem komlos_sulyok_szemeredi_sidon :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, ∃ B ⊆ A, Set.IsAddSidon (B : Set ℕ) ∧ c * Real.sqrt #A ≤ #B :=
  ⟨1 / 40, by norm_num, exists_subset_isAddSidon_card_ge⟩

end KomlosSulyokSzemeredi

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete evaluation of the shifted Erdős parabola set at `p = 3`:
`(erdosParabolaSidon 3).image (· + 1) = {1, 8, 14}`. -/
theorem erdosParabolaSidon_three_image_succ :
    (erdosParabolaSidon 3).image (· + 1) = ({1, 8, 14} : Finset ℕ) := by
  ext m
  simp only [mem_image, mem_erdosParabolaSidon_iff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨n, ⟨x, hx, rfl⟩, rfl⟩
    interval_cases x <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, ⟨0, by decide, by decide⟩, rfl⟩
    · exact ⟨7, ⟨1, by decide, by decide⟩, rfl⟩
    · exact ⟨13, ⟨2, by decide, by decide⟩, rfl⟩

/-- Non-vacuity witness for `Finset.exists_subset_Icc_isAddSidon_card_ge_of_prime` at `p = 3`,
`n = 18`: `{1, 8, 14} ⊆ Finset.Icc 1 18` is a `3`-element additive Sidon set. -/
theorem exists_subset_Icc_one_eighteen_isAddSidon :
    ({1, 8, 14} : Finset ℕ) ⊆ Finset.Icc 1 18 ∧
      Set.IsAddSidon (({1, 8, 14} : Finset ℕ) : Set ℕ) ∧ #({1, 8, 14} : Finset ℕ) = 3 := by
  decide

/-- Non-tautology witness for `Finset.exists_subset_isAddSidon_card_ge`: `Finset.Icc 1 4` is not
itself an additive Sidon set (`1 + 4 = 2 + 3`), so extracting a proper Sidon subset is
necessary. -/
theorem not_isAddSidon_Icc_one_four :
    ¬ Set.IsAddSidon ((Finset.Icc 1 4 : Finset ℕ) : Set ℕ) := by
  decide

/-- Sharpness witness showing no `4`-element additive Sidon subset fits in `Finset.Icc 1 4`: in
particular, `Finset.exists_subset_isAddSidon_card_ge` cannot be strengthened to linear density
`#B = #A`. -/
theorem not_exists_subset_Icc_one_four_isAddSidon_card_four :
    ¬ ∃ B ⊆ Finset.Icc 1 4, Set.IsAddSidon (B : Set ℕ) ∧ #B = 4 := by
  rintro ⟨B, hBsub, hBSid, hBcard⟩
  have hcard_le : #(Finset.Icc 1 4) ≤ #B := by
    rw [hBcard]
    decide
  have hBeq : B = Finset.Icc 1 4 := eq_of_subset_of_card_le hBsub hcard_le
  rw [hBeq] at hBSid
  exact not_isAddSidon_Icc_one_four hBSid

end Witnesses

end Finset
