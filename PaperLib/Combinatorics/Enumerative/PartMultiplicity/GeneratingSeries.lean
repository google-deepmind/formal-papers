module

public import PaperLib.Combinatorics.Enumerative.PartMultiplicity.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# MacMahon Part-Multiplicity Generating Series and Elementary Symmetric Product Expansion

This module defines MacMahon's formal part-multiplicity generating series
`PaperLib.Nat.Partition.partMultSeries` ($A_k(X)$) and
`PaperLib.Nat.Partition.oddPartMultSeries` ($C_k(X)$), proves their formal strict-chain rational
expansions in `PowerSeries.WithPiTopology`, and proves the universal elementary-symmetric infinite
product expansion for `PaperLib.PowerSeries.elemSymmSeries`.

## Main declarations

- `PaperLib.Nat.Partition.partMultSeries`, `PaperLib.Nat.Partition.oddPartMultSeries`: formal
  generating series for `partMultSum k n` and `oddPartMultSum k n`.
- `PaperLib.Nat.Partition.isUnit_one_sub_X_pow`,
  `PaperLib.Nat.Partition.ringInverse_one_sub_X_pow_sq`,
  `PaperLib.Nat.Partition.coeff_X_pow_mul_ringInverse_one_sub_X_pow_sq`,
  `PaperLib.Nat.Partition.hasSum_partMultSeries`, `PaperLib.Nat.Partition.partMultSeries_eq_tsum`,
  `PaperLib.Nat.Partition.partMultSeries_eq_tsum_mul_inv`,
  `PaperLib.Nat.Partition.hasSum_oddPartMultSeries`,
  `PaperLib.Nat.Partition.oddPartMultSeries_eq_tsum`,
  `PaperLib.Nat.Partition.oddPartMultSeries_eq_tsum_mul_inv`: strict-chain rational expansions over
  commutative rings and fields.
- `PaperLib.PowerSeries.elemSymmSeries`,
  `PaperLib.PowerSeries.coeff_elemSymmSeries_eq_sum_powersetCard`,
  `PaperLib.PowerSeries.X_pow_dvd_elemSymmSeries_sub_sum_powersetCard`,
  `PaperLib.PowerSeries.X_pow_dvd_elemSymmSeries_of_lt`,
  `PaperLib.PowerSeries.map_elemSymmSeries`, `PaperLib.PowerSeries.hasSum_elemSymmSeries`,
  `PaperLib.PowerSeries.elemSymmSeries_eq_tsum`,
  `PaperLib.PowerSeries.coeff_prod_one_add_C_mul_map_eq_sum`,
  `PaperLib.PowerSeries.summable_C_pow_mul_map_elemSymmSeries`,
  `PaperLib.PowerSeries.hasProd_one_add_C_mul_map`,
  `PaperLib.PowerSeries.tprod_one_add_C_mul_map_eq_tsum`,
  `PaperLib.PowerSeries.hasProd_one_add_C_X_mul_map_C`,
  `PaperLib.PowerSeries.tprod_one_add_C_X_mul_map_C_eq_tsum`: elementary-symmetric infinite product
  expansion.
- `PaperLib.Nat.Partition.elemSymmSeries_partMultSeries`,
  `PaperLib.Nat.Partition.elemSymmSeries_oddPartMultSeries`: identification of `A_k(X)` and
  `C_k(X)` as elementary symmetric series.

## References

* Ken Ono, Ajit Singh, *Remarks on MacMahon's q-series*, arXiv:2402.08783 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Nat (Partition)
open Nat.Partition
open PowerSeries (X C coeff constantCoeff)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace PaperLib.Nat.Partition

/-! ### Section 1: MacMahon Formal Generating Series -/

section GeneratingSeries

/-- MacMahon's unfiltered part-multiplicity formal generating series
$A_k(X) = \sum_{n = 0}^{\infty} \mathfrak{m}(k; n)\, X^n \in R\llbracket X \rrbracket$. -/
noncomputable def partMultSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (partMultSum k n : R)

/-- Definitional unfolding of `PaperLib.Nat.Partition.partMultSeries`. -/
theorem partMultSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    partMultSeries R k = PowerSeries.mk fun n ↦ (partMultSum k n : R) := by
  rfl

@[simp, grind =]
theorem coeff_partMultSeries (R : Type*) [Semiring R] (k n : ℕ) :
    (partMultSeries R k).coeff n = (partMultSum k n : R) := by
  exact PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_partMultSeries (R : Type*) [Semiring R] (k : ℕ) :
    (partMultSeries R k).constantCoeff = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_partMultSeries, partMultSum_zero_right]
  split_ifs <;> simp

@[simp, grind =]
theorem partMultSeries_zero (R : Type*) [Semiring R] : partMultSeries R 0 = 1 := by
  ext n
  rw [coeff_partMultSeries, partMultSum_zero_left, PowerSeries.coeff_one]
  split_ifs <;> simp

@[simp]
theorem map_partMultSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (k : ℕ) :
    PowerSeries.map f (partMultSeries R k) = partMultSeries S k := by
  ext n
  simp

/-- Every coefficient of `partMultSeries R k` below the triangular threshold `k * (k + 1) / 2`
vanishes. -/
theorem coeff_partMultSeries_eq_zero_of_lt_tri (R : Type*) [Semiring R] {k n : ℕ}
    (h : n < k * (k + 1) / 2) : (partMultSeries R k).coeff n = 0 := by
  rw [coeff_partMultSeries, partMultSum_eq_zero_of_lt_tri h, Nat.cast_zero]

/-- At the triangular weight `k * (k + 1) / 2`, the coefficient of `partMultSeries R k` is `1`. -/
theorem coeff_partMultSeries_tri (R : Type*) [Semiring R] (k : ℕ) :
    (partMultSeries R k).coeff (k * (k + 1) / 2) = 1 := by
  simp

/-- Factorization of `partMultSeries R k` pulling out its leading monomial power
`X ^ (k * (k + 1) / 2)`. -/
theorem partMultSeries_eq_X_pow_tri_mul (R : Type*) [Semiring R] (k : ℕ) :
    partMultSeries R k =
      X ^ (k * (k + 1) / 2) *
        PowerSeries.mk fun r ↦ (partMultSum k (r + k * (k + 1) / 2) : R) := by
  ext n
  rw [coeff_partMultSeries, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hle]
  · rw [partMultSum_eq_zero_of_lt_tri (Nat.lt_of_not_ge hle), Nat.cast_zero]

/-- At `k = 1`, `partMultSeries R 1` is the formal divisor-sum series
$\sum_{n = 0}^{\infty} \sigma_1(n)\, X^n$. -/
theorem partMultSeries_one (R : Type*) [Semiring R] :
    partMultSeries R 1 = PowerSeries.mk fun n ↦ (ArithmeticFunction.sigma 1 n : R) := by
  ext n
  simp [partMultSum_one]

/-- MacMahon's odd-part multiplicity formal generating series
$C_k(X) = \sum_{n = 0}^{\infty} \mathfrak{m}_{\mathrm{odd}}(k; n)\, X^n$ in
$R\llbracket X \rrbracket$. -/
noncomputable def oddPartMultSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (oddPartMultSum k n : R)

/-- Definitional unfolding of `PaperLib.Nat.Partition.oddPartMultSeries`. -/
theorem oddPartMultSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    oddPartMultSeries R k = PowerSeries.mk fun n ↦ (oddPartMultSum k n : R) := by
  rfl

@[simp, grind =]
theorem coeff_oddPartMultSeries (R : Type*) [Semiring R] (k n : ℕ) :
    (oddPartMultSeries R k).coeff n = (oddPartMultSum k n : R) := by
  exact PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_oddPartMultSeries (R : Type*) [Semiring R] (k : ℕ) :
    (oddPartMultSeries R k).constantCoeff = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_oddPartMultSeries, oddPartMultSum_zero_right]
  split_ifs <;> simp

@[simp, grind =]
theorem oddPartMultSeries_zero (R : Type*) [Semiring R] : oddPartMultSeries R 0 = 1 := by
  ext n
  rw [coeff_oddPartMultSeries, oddPartMultSum_zero_left, PowerSeries.coeff_one]
  split_ifs <;> simp

@[simp]
theorem map_oddPartMultSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (k : ℕ) :
    PowerSeries.map f (oddPartMultSeries R k) = oddPartMultSeries S k := by
  ext n
  simp

/-- Every coefficient of `oddPartMultSeries R k` below the square threshold `k ^ 2` vanishes. -/
theorem coeff_oddPartMultSeries_eq_zero_of_lt_sq (R : Type*) [Semiring R] {k n : ℕ}
    (h : n < k ^ 2) : (oddPartMultSeries R k).coeff n = 0 := by
  rw [coeff_oddPartMultSeries, oddPartMultSum_eq_zero_of_lt_sq h, Nat.cast_zero]

/-- At the square weight `k ^ 2`, the coefficient of `oddPartMultSeries R k` is `1`. -/
theorem coeff_oddPartMultSeries_sq (R : Type*) [Semiring R] (k : ℕ) :
    (oddPartMultSeries R k).coeff (k ^ 2) = 1 := by
  simp

/-- Factorization of `oddPartMultSeries R k` pulling out its leading monomial power
`X ^ (k ^ 2)`. -/
theorem oddPartMultSeries_eq_X_pow_sq_mul (R : Type*) [Semiring R] (k : ℕ) :
    oddPartMultSeries R k =
      X ^ (k ^ 2) * PowerSeries.mk fun r ↦ (oddPartMultSum k (r + k ^ 2) : R) := by
  ext n
  rw [coeff_oddPartMultSeries, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hle]
  · rw [oddPartMultSum_eq_zero_of_lt_sq (Nat.lt_of_not_ge hle), Nat.cast_zero]

/-- At `k = 1`, `oddPartMultSeries R 1` is the formal odd-divisor-quotient series
$\sum_{n = 0}^{\infty} \bigl(\sum_{d \mid n,\, d\text{ odd}} (n / d)\bigr) X^n$. -/
theorem oddPartMultSeries_one (R : Type*) [Semiring R] :
    oddPartMultSeries R 1 =
      PowerSeries.mk fun n ↦ ((∑ d ∈ n.divisors.filter Odd, n / d : ℕ) : R) := by
  ext n
  simp [oddPartMultSum_one]

end GeneratingSeries

/-! ### Section 2: Formal Strict-Chain Rational Expansions -/

section StrictChainRational

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a * (b * Ring.inverse b) := mul_assoc a b _
    _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]

private theorem ringInverse_eq_inv_of_constantCoeff_ne_zero {K : Type*} [Field K] {b : K⟦X⟧}
    (h0 : b.constantCoeff ≠ 0) : Ring.inverse b = b⁻¹ :=
  eq_ringInverse_of_mul_eq_one (PowerSeries.inv_mul_cancel b h0)

/-- For every `s ≥ 1`, `1 - X ^ s` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_X_pow (R : Type*) [CommRing R] {s : ℕ} (hs : 1 ≤ s) :
    IsUnit (1 - (X : R⟦X⟧) ^ s) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by omega), sub_zero]
  exact isUnit_one

private theorem ringInverse_one_sub_X_pow (R : Type*) [CommRing R] {s : ℕ} (hs : 1 ≤ s) :
    Ring.inverse (1 - (X : R⟦X⟧) ^ s) =
      PowerSeries.mk fun n ↦ if s ∣ n then (1 : R) else 0 := by
  refine eq_ringInverse_of_mul_eq_one ?_
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, mul_comm, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [show ¬ s ≤ 0 by omega]
  · simp only [hn0, ↓reduceIte]
    by_cases hsn : s ≤ n
    · simp only [hsn, ↓reduceIte, PowerSeries.coeff_mk]
      have hdvd : s ∣ n ↔ s ∣ n - s :=
        ⟨fun h ↦ Nat.dvd_sub h dvd_rfl, fun h ↦ by
          have hadd := Nat.dvd_add h (dvd_refl s)
          rwa [Nat.sub_add_cancel hsn] at hadd⟩
      by_cases h : s ∣ n
      · simp [h, hdvd.mp h]
      · simp [h, mt hdvd.mpr h]
    · have hndvd : ¬ s ∣ n := fun hd ↦ hsn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd)
      simp [hsn, hndvd]

/-- Explicit power-series expansion of `Ring.inverse (1 - X ^ s) ^ 2` for `s ≥ 1`:
$(1 - X^s)^{-2} = \sum_{c = 0}^{\infty} (c + 1)\, X^{c s}$. -/
theorem ringInverse_one_sub_X_pow_sq (R : Type*) [CommRing R] {s : ℕ} (hs : 1 ≤ s) :
    Ring.inverse (1 - (X : R⟦X⟧) ^ s) ^ 2 =
      PowerSeries.mk fun n ↦ if s ∣ n then ((n / s + 1 : ℕ) : R) else 0 := by
  rw [ringInverse_one_sub_X_pow R hs, sq]
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  by_cases hsn : s ∣ n
  · simp only [hsn, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hsn
    rw [Nat.mul_div_cancel_left q hs]
    simp_rw [PowerSeries.coeff_mk]
    rw [← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ ↦ s ∣ p.1 ∧ s ∣ p.2) fun p _ hne ↦ by
      by_contra hnot
      rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · simp [h1] at hne
      · simp [h2] at hne]
    have hbij :
        (∑ p ∈ (Finset.antidiagonal (s * q)).filter (fun p ↦ s ∣ p.1 ∧ s ∣ p.2),
            (if s ∣ p.1 then (1 : R) else 0) * (if s ∣ p.2 then 1 else 0)) =
          ∑ _j ∈ Finset.range (q + 1), (1 : R) := by
      symm
      refine Finset.sum_nbij' (fun j ↦ (s * j, s * (q - j))) (fun p ↦ p.1 / s) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, dvd_mul_right s j,
          dvd_mul_right s (q - j)⟩
        rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        rw [Finset.mem_range]
        have hle : p.1 ≤ s * q := by omega
        have hdiv : p.1 / s ≤ q := by
          have := Nat.div_le_div_right (c := s) hle
          rwa [Nat.mul_div_cancel_left q hs] at this
        omega
      · intro j _; exact Nat.mul_div_cancel_left j hs
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        have h1 : s * (p.1 / s) = p.1 := Nat.mul_div_cancel' hp.2.1
        have h2 : s * (q - p.1 / s) = p.2 := by
          rw [Nat.mul_sub_left_distrib, h1]
          omega
        exact Prod.ext h1 h2
      · intro j _; simp [dvd_mul_right]
    rw [hbij, Finset.sum_const, Finset.card_range, nsmul_one]
  · simp only [hsn, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases h1 : s ∣ p.1
    · have h2 : ¬ s ∣ p.2 := fun hd2 ↦ hsn (hp ▸ dvd_add h1 hd2)
      simp [h1, h2]
    · simp [h1]

/-- Coefficient extraction for `X ^ s * Ring.inverse (1 - X ^ s) ^ 2` (`s ≥ 1`):
$[X^n]\bigl(X^s (1 - X^s)^{-2}\bigr) = n / s$ when $s \mid n$ and $1 \le n$, and $0$ otherwise. -/
theorem coeff_X_pow_mul_ringInverse_one_sub_X_pow_sq (R : Type*) [CommRing R] {s : ℕ}
    (hs : 1 ≤ s) (n : ℕ) :
    PowerSeries.coeff n ((X : R⟦X⟧) ^ s * Ring.inverse (1 - X ^ s) ^ 2) =
      if s ∣ n ∧ 1 ≤ n then ((n / s : ℕ) : R) else 0 := by
  rw [ringInverse_one_sub_X_pow_sq R hs, PowerSeries.coeff_X_pow_mul']
  split_ifs with hsn hcond hcond
  · rw [PowerSeries.coeff_mk]
    have hdvd : s ∣ n - s := Nat.dvd_sub hcond.1 dvd_rfl
    simp only [hdvd, ↓reduceIte]
    have hdiv : (n - s) / s + 1 = n / s := by
      obtain ⟨m, rfl⟩ := hcond.1
      have hm1 : 1 ≤ m := by
        rcases m with _ | m
        · simp at hsn; omega
        · omega
      rw [show s * m - s = s * (m - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
        Nat.mul_div_cancel_left _ hs, Nat.mul_div_cancel_left _ hs]
      omega
    rw [hdiv]
  · rw [PowerSeries.coeff_mk]
    have hndvd : ¬ s ∣ n - s := fun hd ↦ hcond <| by
      have hadd := Nat.dvd_add hd (dvd_refl s)
      rw [Nat.sub_add_cancel hsn] at hadd
      exact ⟨hadd, hs.trans hsn⟩
    simp [hndvd]
  · exact absurd (Nat.le_of_dvd hcond.2 hcond.1) hsn
  · rfl

private theorem sum_antidiagonal_div_mul_box {k : ℕ} (s₀ : ℕ) (hs₀ : 1 ≤ s₀) (a' : Fin k → ℕ)
    {n B : ℕ} (hnB : n ≤ B) :
    let box := Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 B
    let box1 := Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.Icc 1 B
    (∑ p ∈ Finset.antidiagonal n,
        (if s₀ ∣ p.1 ∧ 1 ≤ p.1 then p.1 / s₀ else 0) *
          ∑ m' ∈ box.filter (fun m' ↦ ∑ j, m' j * a' j = p.2), ∏ j, m' j) =
      ∑ m ∈ box1.filter (fun m ↦ m 0 * s₀ + ∑ j, m j.succ * a' j = n), ∏ i, m i := by
  intro box box1
  have hRHS :
      (∑ m ∈ box1.filter (fun m ↦ m 0 * s₀ + ∑ j, m j.succ * a' j = n), ∏ i, m i) =
        ∑ q ∈ (Finset.Icc 1 B ×ˢ box).filter (fun q ↦ q.1 * s₀ + ∑ j, q.2 j * a' j = n),
          q.1 * ∏ j, q.2 j := by
    refine Finset.sum_nbij' (fun m ↦ (m 0, Fin.tail m)) (fun q ↦ Fin.cons q.1 q.2)
      ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [box1, box, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hm ⊢
      exact ⟨⟨hm.1 0, fun j ↦ hm.1 j.succ⟩, hm.2⟩
    · intro q hq
      simp only [box1, box, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hq ⊢
      refine ⟨fun i ↦ Fin.cases hq.1.1 hq.1.2 i, ?_⟩
      simpa using hq.2
    · intro m _; exact Fin.cons_self_tail m
    · intro q _; exact Prod.ext rfl (funext fun _ ↦ rfl)
    · intro m _; exact Fin.prod_univ_succ m
  rw [hRHS, Finset.sum_filter, Finset.sum_product]
  have hLHS :
      (∑ p ∈ Finset.antidiagonal n,
          (if s₀ ∣ p.1 ∧ 1 ≤ p.1 then p.1 / s₀ else 0) *
            ∑ m' ∈ box.filter (fun m' ↦ ∑ j, m' j * a' j = p.2), ∏ j, m' j) =
        ∑ m₀ ∈ (Finset.Icc 1 B).filter (fun m₀ ↦ m₀ * s₀ ≤ n),
          m₀ * ∑ m' ∈ box.filter (fun m' ↦ ∑ j, m' j * a' j = n - m₀ * s₀), ∏ j, m' j := by
    rw [← Finset.sum_filter_of_ne
      (p := fun p : ℕ × ℕ ↦ s₀ ∣ p.1 ∧ 1 ≤ p.1) fun p _ hne ↦ by
        by_contra hnot; simp [hnot] at hne]
    refine Finset.sum_nbij' (fun p ↦ p.1 / s₀) (fun m₀ ↦ (m₀ * s₀, n - m₀ * s₀)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hd := Nat.div_mul_cancel hp.2.1
      have hpos : 1 ≤ p.1 / s₀ := Nat.div_pos (Nat.le_of_dvd hp.2.2 hp.2.1) hs₀
      have hle : p.1 / s₀ ≤ B := by
        have : p.1 / s₀ ≤ p.1 := Nat.div_le_self p.1 s₀
        omega
      exact ⟨⟨hpos, hle⟩, by omega⟩
    · intro m₀ hm₀
      rw [Finset.mem_filter, Finset.mem_Icc] at hm₀
      exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega),
        dvd_mul_left s₀ m₀, Nat.mul_pos hm₀.1.1 hs₀⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have h1 := Nat.div_mul_cancel hp.2.1
      exact Prod.ext h1 (by omega)
    · intro m₀ _; exact Nat.mul_div_cancel m₀ hs₀
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have h1 := Nat.div_mul_cancel hp.2.1
      simp only [hp.2, and_self, ↓reduceIte, show n - p.1 / s₀ * s₀ = p.2 by omega]
  rw [hLHS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
  split_ifs with hle
  · rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    dsimp only
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · exact mul_zero m₀
  · symm
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    have hne : m₀ * s₀ + ∑ j, m' j * a' j ≠ n := by omega
    simp only [hne, ↓reduceIte]

private theorem coeff_prod_X_pow_mul_ringInverse_sq (R : Type*) [CommRing R] {k : ℕ}
    (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) {n B : ℕ} (hnB : n ≤ B) :
    PowerSeries.coeff n (∏ i : Fin k, ((X : R⟦X⟧) ^ a i * Ring.inverse (1 - X ^ a i) ^ 2)) =
      ((∑ m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 B).filter
          (fun m ↦ ∑ i, m i * a i = n), ∏ i, m i : ℕ) : R) := by
  induction k generalizing n with
  | zero =>
    rw [Fintype.prod_empty, PowerSeries.coeff_one]
    have hbox : (Fintype.piFinset fun _ : Fin 0 ↦ Finset.Icc 1 B) = {Fin.elim0} := by
      ext m
      rw [Finset.mem_singleton, Fintype.mem_piFinset]
      exact ⟨fun _ ↦ Subsingleton.elim m Fin.elim0, fun _ i ↦ i.elim0⟩
    rw [hbox]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [hn0, hn0.symm]
  | succ k ih =>
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul]
    have hcongr :
        (∑ p ∈ Finset.antidiagonal n,
            PowerSeries.coeff p.1 ((X : R⟦X⟧) ^ a 0 * Ring.inverse (1 - X ^ a 0) ^ 2) *
              PowerSeries.coeff p.2
                (∏ j : Fin k, ((X : R⟦X⟧) ^ a j.succ * Ring.inverse (1 - X ^ a j.succ) ^ 2))) =
          ((∑ p ∈ Finset.antidiagonal n,
              (if a 0 ∣ p.1 ∧ 1 ≤ p.1 then p.1 / a 0 else 0) *
                ∑ m' ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 B).filter
                    (fun m' ↦ ∑ j, m' j * a j.succ = p.2),
                  ∏ j, m' j : ℕ) : R) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [coeff_X_pow_mul_ringInverse_one_sub_X_pow_sq R (ha 0) p.1,
        ih (fun j ↦ a j.succ) (fun j ↦ ha j.succ) (by omega : p.2 ≤ B), Nat.cast_mul]
      congr 1
      split_ifs <;> simp
    rw [hcongr, sum_antidiagonal_div_mul_box (a 0) (ha 0) (fun j ↦ a j.succ) hnB]
    congr 2
    ext m
    simp [Fin.sum_univ_succ]

private theorem coeff_prod_X_pow_eq_zero_of_lt (R : Type*) [CommRing R] {k : ℕ}
    (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) {n : ℕ} (i₀ : Fin k) (hlt : n < a i₀) :
    PowerSeries.coeff n (∏ i : Fin k, ((X : R⟦X⟧) ^ a i * Ring.inverse (1 - X ^ a i) ^ 2)) =
      0 := by
  rw [coeff_prod_X_pow_mul_ringInverse_sq R a ha (le_rfl : n ≤ n)]
  suffices h : (∑ m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
      (fun m ↦ ∑ i, m i * a i = n), ∏ i, m i) = 0 by rw [h, Nat.cast_zero]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
  have hge : a i₀ ≤ ∑ i, m i * a i :=
    (Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp (hm.1 i₀)).1).trans
      (Finset.single_le_sum (f := fun i ↦ m i * a i) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i₀))
  omega

/-- **Formal strict-chain rational expansion of `partMultSeries`** in `PowerSeries.WithPiTopology`
over any commutative ring `R` and any topology on `R`:
$A_k(X) = \sum_{0 < s_1 < \dots < s_k} \prod_{i = 1}^k X^{s_i} (1 - X^{s_i})^{-2}$. -/
theorem hasSum_partMultSeries (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ) :
    HasSum
      (fun s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} ↦
        ∏ i, (X : R⟦X⟧) ^ s.val i * Ring.inverse (1 - X ^ s.val i) ^ 2)
      (partMultSeries R k) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  let emb : {s // s ∈ strictChains k n} ↪ {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} :=
    ⟨fun s ↦ ⟨s.val, (mem_strictChains.mp s.property).1, fun i ↦
        ((mem_strictChains.mp s.property).2 i).1⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let S : Finset {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} :=
    (strictChains k n).attach.map emb
  have hzero : ∀ s ∉ S,
      PowerSeries.coeff n (∏ i, (X : R⟦X⟧) ^ s.val i * Ring.inverse (1 - X ^ s.val i) ^ 2) = 0 := by
    intro s hs
    have hnot : s.val ∉ strictChains k n := fun hmem ↦
      hs (Finset.mem_map.mpr ⟨⟨s.val, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
    rw [mem_strictChains, not_and_or] at hnot
    rcases hnot with hm | hbound
    · exact absurd s.property.1 hm
    · push Not at hbound
      obtain ⟨i₀, hi₀⟩ := hbound
      exact coeff_prod_X_pow_eq_zero_of_lt R s.val s.property.2 i₀ (hi₀ (s.property.2 i₀))
  have hsum :
      (∑ s ∈ S, PowerSeries.coeff n
          (∏ i, (X : R⟦X⟧) ^ s.val i * Ring.inverse (1 - X ^ s.val i) ^ 2)) =
        (partMultSeries R k).coeff n := by
    rw [Finset.sum_map]
    change (∑ s ∈ (strictChains k n).attach,
      PowerSeries.coeff n (∏ i, (X : R⟦X⟧) ^ s.val i * Ring.inverse (1 - X ^ s.val i) ^ 2)) = _
    rw [Finset.sum_attach (strictChains k n) (fun s ↦
      PowerSeries.coeff n (∏ i, (X : R⟦X⟧) ^ s i * Ring.inverse (1 - X ^ s i) ^ 2)),
      coeff_partMultSeries, partMultSum_eq_sum_strictChains (le_rfl : n ≤ n), Nat.cast_sum]
    exact Finset.sum_congr rfl fun s hs ↦
      coeff_prod_X_pow_mul_ringInverse_sq R s
        (fun i ↦ ((mem_strictChains.mp hs).2 i).1) le_rfl
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- `tsum` form of the strict-chain rational expansion of `partMultSeries R k` over any Hausdorff
commutative ring `R`. -/
theorem partMultSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (k : ℕ) :
    partMultSeries R k =
      ∑' s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i},
        ∏ i, (X : R⟦X⟧) ^ s.val i * Ring.inverse (1 - X ^ s.val i) ^ 2 :=
  (hasSum_partMultSeries R k).tsum_eq.symm

private theorem prod_inv_eq_inv_prod {K ι : Type*} [Field K] (t : Finset ι) (g : ι → K⟦X⟧) :
    (∏ i ∈ t, (g i)⁻¹) = (∏ i ∈ t, g i)⁻¹ := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ((PowerSeries.inv_eq_iff_mul_eq_one (ψ := (1 : K⟦X⟧)) (by simp)).mpr (one_mul 1)).symm
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, PowerSeries.mul_inv_rev, mul_comm]

/-- Over a Hausdorff field `K`, `partMultSeries K k` as a `tsum` of rational fractions
$X^{\sum_i s_i} \bigl(\prod_i (1 - X^{s_i})^2\bigr)^{-1}$. -/
theorem partMultSeries_eq_tsum_mul_inv (K : Type*) [Field K] [TopologicalSpace K] [T2Space K]
    (k : ℕ) :
    (∑' s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i},
        (X : K⟦X⟧) ^ (∑ i, s.val i) * (∏ i, ((1 : K⟦X⟧) - X ^ s.val i) ^ 2)⁻¹) =
      partMultSeries K k := by
  rw [partMultSeries_eq_tsum K k]
  refine tsum_congr fun s ↦ ?_
  rw [← prod_inv_eq_inv_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h0 : constantCoeff ((1 : K⟦X⟧) - (X : K⟦X⟧) ^ s.val i) ≠ 0 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by have := s.property.2 i; omega), sub_zero]
    exact one_ne_zero
  rw [ringInverse_eq_inv_of_constantCoeff_ne_zero h0, PowerSeries.inv_pow]

/-- **Formal strict-chain rational expansion of `oddPartMultSeries`** in
`PowerSeries.WithPiTopology` over any commutative ring `R` and any topology on `R`:
$C_k(X) = \sum_{0 < s_1 < \dots < s_k} \prod_{i = 1}^k X^{2 s_i - 1} (1 - X^{2 s_i - 1})^{-2}$. -/
theorem hasSum_oddPartMultSeries (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ) :
    HasSum
      (fun s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} ↦
        ∏ i, (X : R⟦X⟧) ^ (2 * s.val i - 1) * Ring.inverse (1 - X ^ (2 * s.val i - 1)) ^ 2)
      (oddPartMultSeries R k) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  let emb : {s // s ∈ strictChains k n} ↪ {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} :=
    ⟨fun s ↦ ⟨s.val, (mem_strictChains.mp s.property).1, fun i ↦
        ((mem_strictChains.mp s.property).2 i).1⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let S : Finset {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} :=
    (strictChains k n).attach.map emb
  have hzero : ∀ s ∉ S, PowerSeries.coeff n
      (∏ i, (X : R⟦X⟧) ^ (2 * s.val i - 1) * Ring.inverse (1 - X ^ (2 * s.val i - 1)) ^ 2) = 0 := by
    intro s hs
    have hnot : s.val ∉ strictChains k n := fun hmem ↦
      hs (Finset.mem_map.mpr ⟨⟨s.val, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
    rw [mem_strictChains, not_and_or] at hnot
    rcases hnot with hm | hbound
    · exact absurd s.property.1 hm
    · push Not at hbound
      obtain ⟨i₀, hi₀⟩ := hbound
      have hgt : n < s.val i₀ := hi₀ (s.property.2 i₀)
      exact coeff_prod_X_pow_eq_zero_of_lt R (fun i ↦ 2 * s.val i - 1)
        (fun i ↦ by have := s.property.2 i; omega) i₀ (by omega)
  have hsum :
      (∑ s ∈ S, PowerSeries.coeff n
          (∏ i, (X : R⟦X⟧) ^ (2 * s.val i - 1) * Ring.inverse (1 - X ^ (2 * s.val i - 1)) ^ 2)) =
        (oddPartMultSeries R k).coeff n := by
    rw [Finset.sum_map]
    change (∑ s ∈ (strictChains k n).attach, PowerSeries.coeff n
      (∏ i, (X : R⟦X⟧) ^ (2 * s.val i - 1) * Ring.inverse (1 - X ^ (2 * s.val i - 1)) ^ 2)) = _
    rw [Finset.sum_attach (strictChains k n) (fun s ↦
      PowerSeries.coeff n
        (∏ i, (X : R⟦X⟧) ^ (2 * s i - 1) * Ring.inverse (1 - X ^ (2 * s i - 1)) ^ 2)),
      coeff_oddPartMultSeries,
      oddPartMultSum_eq_sum_strictChains (N := n) (by omega : n ≤ 2 * n), Nat.cast_sum]
    exact Finset.sum_congr rfl fun s hs ↦
      coeff_prod_X_pow_mul_ringInverse_sq R (fun i ↦ 2 * s i - 1)
        (fun i ↦ by have := ((mem_strictChains.mp hs).2 i).1; omega) (by omega : n ≤ 2 * n)
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- `tsum` form of the strict-chain rational expansion of `oddPartMultSeries R k` over any
Hausdorff commutative ring `R`. -/
theorem oddPartMultSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (k : ℕ) :
    oddPartMultSeries R k =
      ∑' s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i},
        ∏ i, (X : R⟦X⟧) ^ (2 * s.val i - 1) * Ring.inverse (1 - X ^ (2 * s.val i - 1)) ^ 2 :=
  (hasSum_oddPartMultSeries R k).tsum_eq.symm

/-- Over a Hausdorff field `K`, `oddPartMultSeries K k` as a `tsum` of rational fractions
$X^{(\sum_i 2 s_i) - k} \bigl(\prod_i (1 - X^{2 s_i - 1})^2\bigr)^{-1}$. -/
theorem oddPartMultSeries_eq_tsum_mul_inv (K : Type*) [Field K] [TopologicalSpace K] [T2Space K]
    (k : ℕ) :
    (∑' s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i},
        (X : K⟦X⟧) ^ ((∑ i, 2 * s.val i) - k) *
          (∏ i, ((1 : K⟦X⟧) - X ^ (2 * s.val i - 1)) ^ 2)⁻¹) =
      oddPartMultSeries K k := by
  rw [oddPartMultSeries_eq_tsum K k]
  refine tsum_congr fun s ↦ ?_
  have hexp : (∑ i : Fin k, 2 * s.val i) - k = ∑ i : Fin k, (2 * s.val i - 1) := by
    have hadd : (∑ i : Fin k, (2 * s.val i - 1)) + ∑ _i : Fin k, 1 = ∑ i : Fin k, 2 * s.val i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have := s.property.2 i
      omega
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hadd
    omega
  rw [hexp, ← prod_inv_eq_inv_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h0 : constantCoeff ((1 : K⟦X⟧) - (X : K⟦X⟧) ^ (2 * s.val i - 1)) ≠ 0 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by have := s.property.2 i; omega), sub_zero]
    exact one_ne_zero
  rw [ringInverse_eq_inv_of_constantCoeff_ne_zero h0, PowerSeries.inv_pow]

end StrictChainRational

end PaperLib.Nat.Partition

/-! ### Section 3: Elementary-Symmetric Infinite Product Expansion -/

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section ElemSymm

/-- The $k$-th formal elementary symmetric series $e_k(u) = \sum_{|I| = k} \prod_{m \in I} u_m$
attached to a sequence `u : ℕ → R⟦X⟧`, defined coefficientwise via `finsum` (`∑ᶠ`). -/
noncomputable def elemSymmSeries {R : Type*} [CommRing R] (u : ℕ → R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  mk fun n ↦ ∑ᶠ I : {I : Finset ℕ // I.card = k}, coeff n (∏ m ∈ I.val, u m)

/-- Definitional unfolding of `PaperLib.PowerSeries.elemSymmSeries`. -/
theorem elemSymmSeries_def {R : Type*} [CommRing R] (u : ℕ → R⟦X⟧) (k : ℕ) :
    elemSymmSeries u k =
      mk fun n ↦ ∑ᶠ I : {I : Finset ℕ // I.card = k}, coeff n (∏ m ∈ I.val, u m) := by
  rfl

@[simp, grind =]
theorem coeff_elemSymmSeries {R : Type*} [CommRing R] (u : ℕ → R⟦X⟧) (k n : ℕ) :
    coeff n (elemSymmSeries u k) =
      ∑ᶠ I : {I : Finset ℕ // I.card = k}, coeff n (∏ m ∈ I.val, u m) := by
  exact coeff_mk n _

@[simp, grind =]
theorem elemSymmSeries_zero {R : Type*} [CommRing R] (u : ℕ → R⟦X⟧) :
    elemSymmSeries u 0 = 1 := by
  ext n
  rw [coeff_elemSymmSeries, finsum_eq_single _ ⟨∅, rfl⟩]
  · simp
  · intro I hne
    exact absurd (Subtype.ext (Finset.card_eq_zero.mp I.property)) hne

private theorem coeff_prod_eq_zero_of_not_subset_range {R : Type*} [CommRing R] {u : ℕ → R⟦X⟧}
    {n N : ℕ} (hN : ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) {I : Finset ℕ}
    (hI : ¬ I ⊆ Finset.range N) {j : ℕ} (hj : j ≤ n) :
    coeff j (∏ m ∈ I, u m) = 0 := by
  rw [Finset.not_subset] at hI
  obtain ⟨m, hmI, hmN⟩ := hI
  rw [Finset.mem_range, not_lt] at hmN
  have hdvd : (X : R⟦X⟧) ^ (n + 1) ∣ ∏ x ∈ I, u x :=
    (hN m hmN).trans (Finset.dvd_prod_of_mem u hmI)
  exact X_pow_dvd_iff.mp hdvd j (Nat.lt_succ_of_le hj)

/-- Finite-cutoff formula for `coeff j (elemSymmSeries u k)`: if `X ^ (n + 1) ∣ u m` for all
`m ≥ N`, then up to degree `n`, `elemSymmSeries u k` agrees with the sum over
`(Finset.range N).powersetCard k`. -/
theorem coeff_elemSymmSeries_eq_sum_powersetCard {R : Type*} [CommRing R] {u : ℕ → R⟦X⟧}
    {n N : ℕ} (hN : ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) (k : ℕ) {j : ℕ} (hj : j ≤ n) :
    coeff j (elemSymmSeries u k) =
      coeff j (∑ I ∈ (Finset.range N).powersetCard k, ∏ m ∈ I, u m) := by
  rw [coeff_elemSymmSeries, map_sum]
  let emb : {I // I ∈ (Finset.range N).powersetCard k} ↪ {I : Finset ℕ // I.card = k} :=
    ⟨fun I ↦ ⟨I.val, (Finset.mem_powersetCard.mp I.property).2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let S : Finset {I : Finset ℕ // I.card = k} := ((Finset.range N).powersetCard k).attach.map emb
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · rw [Finset.sum_map]
    change (∑ I ∈ ((Finset.range N).powersetCard k).attach, coeff j (∏ m ∈ I.val, u m)) = _
    rw [Finset.sum_attach ((Finset.range N).powersetCard k)
      (fun I ↦ coeff j (∏ m ∈ I, u m))]
  · intro I hsupp
    rw [Function.mem_support] at hsupp
    rw [Finset.mem_coe, Finset.mem_map]
    have hsub : I.val ⊆ Finset.range N := by
      by_contra hnot
      exact hsupp (coeff_prod_eq_zero_of_not_subset_range hN hnot hj)
    exact ⟨⟨I.val, Finset.mem_powersetCard.mpr ⟨hsub, I.property⟩⟩, Finset.mem_attach _ _,
        Subtype.ext rfl⟩

/-- Divisibility cutoff: if `X ^ (n + 1) ∣ u m` for all `m ≥ N`, then `elemSymmSeries u k` is
congruent modulo `X ^ (n + 1)` to the finite sum over `(Finset.range N).powersetCard k`. -/
theorem X_pow_dvd_elemSymmSeries_sub_sum_powersetCard {R : Type*} [CommRing R] {u : ℕ → R⟦X⟧}
    {n N : ℕ} (hN : ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) (k : ℕ) :
    (X : R⟦X⟧) ^ (n + 1) ∣
      elemSymmSeries u k - ∑ I ∈ (Finset.range N).powersetCard k, ∏ m ∈ I, u m := by
  rw [X_pow_dvd_iff]
  intro j hj
  rw [map_sub, coeff_elemSymmSeries_eq_sum_powersetCard hN k (Nat.lt_succ_iff.mp hj), sub_self]

/-- Vanishing modulo `X ^ (n + 1)` for `k > N`: if `X ^ (n + 1) ∣ u m` for all `m ≥ N` and
`N < k`, then `X ^ (n + 1) ∣ elemSymmSeries u k`. -/
theorem X_pow_dvd_elemSymmSeries_of_lt {R : Type*} [CommRing R] {u : ℕ → R⟦X⟧}
    {n N k : ℕ} (hN : ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) (hk : N < k) :
    (X : R⟦X⟧) ^ (n + 1) ∣ elemSymmSeries u k := by
  have h := X_pow_dvd_elemSymmSeries_sub_sum_powersetCard hN k
  have hempty : (Finset.range N).powersetCard k = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp [hk])
  rwa [hempty, Finset.sum_empty, sub_zero] at h

/-- Ring-homomorphism naturality of `elemSymmSeries` when the $X$-adic valuation of `u m` tends to
$+\infty$. -/
theorem map_elemSymmSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {u : ℕ → R⟦X⟧} (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) (k : ℕ) :
    map f (elemSymmSeries u k) = elemSymmSeries (fun m ↦ map f (u m)) k := by
  ext n
  obtain ⟨N, hN⟩ := hu n
  have hNf : ∀ m ≥ N, (X : S⟦X⟧) ^ (n + 1) ∣ map f (u m) := fun m hm ↦ by
    obtain ⟨q, hq⟩ := hN m hm
    exact ⟨map f q, by rw [hq, map_mul, map_pow, map_X]⟩
  rw [coeff_map, coeff_elemSymmSeries_eq_sum_powersetCard hN k le_rfl,
    coeff_elemSymmSeries_eq_sum_powersetCard hNf k le_rfl, ← coeff_map, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun I _ ↦ map_prod (map f) u I

/-- Summability of $\prod_{m \in I} u_m$ over `{I : Finset ℕ // I.card = k}` to
`elemSymmSeries u k` in `PowerSeries.WithPiTopology` for any topology on `R`. -/
theorem hasSum_elemSymmSeries {R : Type*} [CommRing R] [TopologicalSpace R] {u : ℕ → R⟦X⟧}
    (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) (k : ℕ) :
    HasSum (fun I : {I : Finset ℕ // I.card = k} ↦ ∏ m ∈ I.val, u m) (elemSymmSeries u k) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  obtain ⟨N, hN⟩ := hu n
  let emb : {I // I ∈ (Finset.range N).powersetCard k} ↪ {I : Finset ℕ // I.card = k} :=
    ⟨fun I ↦ ⟨I.val, (Finset.mem_powersetCard.mp I.property).2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let S : Finset {I : Finset ℕ // I.card = k} := ((Finset.range N).powersetCard k).attach.map emb
  have hzero : ∀ I ∉ S, coeff n (∏ m ∈ I.val, u m) = 0 := fun I hI ↦ by
    have hnot : ¬ I.val ⊆ Finset.range N := fun hsub ↦ hI <|
      Finset.mem_map.mpr ⟨⟨I.val, Finset.mem_powersetCard.mpr ⟨hsub, I.property⟩⟩,
        Finset.mem_attach _ _, Subtype.ext rfl⟩
    exact coeff_prod_eq_zero_of_not_subset_range hN hnot le_rfl
  have hsum :
      (∑ I ∈ S, coeff n (∏ m ∈ I.val, u m)) = coeff n (elemSymmSeries u k) := by
    rw [Finset.sum_map]
    change (∑ I ∈ ((Finset.range N).powersetCard k).attach, coeff n (∏ m ∈ I.val, u m)) = _
    rw [Finset.sum_attach ((Finset.range N).powersetCard k) (fun I ↦ coeff n (∏ m ∈ I, u m)),
      coeff_elemSymmSeries_eq_sum_powersetCard hN k le_rfl, map_sum]
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- `tsum` representation of `elemSymmSeries u k` over any Hausdorff commutative ring `R`. -/
theorem elemSymmSeries_eq_tsum {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {u : ℕ → R⟦X⟧} (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) (k : ℕ) :
    elemSymmSeries u k = ∑' I : {I : Finset ℕ // I.card = k}, ∏ m ∈ I.val, u m :=
  (hasSum_elemSymmSeries hu k).tsum_eq.symm

private theorem prod_range_one_add_mul_eq_sum_powersetCard {A : Type*} [CommSemiring A]
    (v : ℕ → A) (w : A) (N : ℕ) :
    ∏ m ∈ Finset.range N, (1 + w * v m) =
      ∑ k ∈ Finset.range (N + 1), w ^ k * ∑ I ∈ (Finset.range N).powersetCard k, ∏ m ∈ I, v m := by
  rw [Finset.prod_one_add, Finset.powerset_card_biUnion,
    Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_powersetCard_of_ne hij _ _,
    Finset.card_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hI).2]

/-- Topology-free finite-cutoff specialization of the elementary-symmetric expansion along any
ring homomorphism `f : R →+* S` and weight `w : S`: if `X ^ (n + 1) ∣ u m` for all `m ≥ N`, then
in degree `n` the finite product `∏_{m < N} (1 + C w * map f (u m))` equals
`∑_{k ≤ N} w ^ k * f (coeff n (elemSymmSeries u k))`. -/
theorem coeff_prod_one_add_C_mul_map_eq_sum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (w : S) {u : ℕ → R⟦X⟧} {n N : ℕ} (hN : ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) :
    coeff n (∏ m ∈ Finset.range N, (1 + C w * map f (u m))) =
      ∑ k ∈ Finset.range (N + 1), w ^ k * f (coeff n (elemSymmSeries u k)) := by
  rw [prod_range_one_add_mul_eq_sum_powersetCard (fun m ↦ map f (u m)) (C w) N, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_pow, coeff_C_mul, coeff_elemSymmSeries_eq_sum_powersetCard hN k le_rfl, ← coeff_map,
    map_sum (map f)]
  congr 2
  exact Finset.sum_congr rfl fun I _ ↦ (map_prod (map f) u I).symm

private theorem hasSum_C_pow_mul_map_elemSymmSeries_aux {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace S] (f : R →+* S) (w : S) {u : ℕ → R⟦X⟧}
    (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) :
    HasSum (fun k : ℕ ↦ C (w ^ k) * map f (elemSymmSeries u k))
      (mk fun n ↦ coeff n (∏ m ∈ Finset.range (Classical.choose (hu n)),
        (1 + C w * map f (u m)))) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  set N := Classical.choose (hu n)
  have hN : ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m := Classical.choose_spec (hu n)
  rw [coeff_mk, coeff_prod_one_add_C_mul_map_eq_sum f w hN]
  have hcongr : (fun k : ℕ ↦ coeff n (C (w ^ k) * map f (elemSymmSeries u k))) =
      fun k : ℕ ↦ w ^ k * f (coeff n (elemSymmSeries u k)) := by
    ext k; rw [coeff_C_mul, coeff_map]
  rw [hcongr]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have h0 : coeff n (elemSymmSeries u k) = 0 :=
    X_pow_dvd_iff.mp (X_pow_dvd_elemSymmSeries_of_lt hN (Nat.lt_of_succ_le hk)) n
      (Nat.lt_succ_self n)
  rw [h0, map_zero, mul_zero]

/-- Summability of `k ↦ C (w ^ k) * map f (elemSymmSeries u k)` in `S⟦X⟧` for any topology on `S`
when the $X$-adic valuation of `u m` tends to $+\infty$. -/
theorem summable_C_pow_mul_map_elemSymmSeries {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace S] (f : R →+* S) (w : S) {u : ℕ → R⟦X⟧}
    (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) :
    Summable fun k : ℕ ↦ C (w ^ k) * map f (elemSymmSeries u k) :=
  (hasSum_C_pow_mul_map_elemSymmSeries_aux f w hu).summable

/-- **Elementary-symmetric infinite product theorem** specialized along any ring homomorphism
`f : R →+* S` and parameter `w : S` in `S⟦X⟧`:
$\prod_{m = 0}^{\infty} (1 + w\, f(u_m)) = \sum_{k = 0}^{\infty} w^k\, f(e_k(u))$. -/
theorem hasProd_one_add_C_mul_map {R S : Type*} [CommRing R] [CommRing S] [TopologicalSpace S]
    [T2Space S] (f : R →+* S) (w : S) {u : ℕ → R⟦X⟧}
    (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) :
    HasProd (fun m : ℕ ↦ 1 + C w * map f (u m))
      (∑' k : ℕ, C (w ^ k) * map f (elemSymmSeries u k)) := by
  rw [(hasSum_C_pow_mul_map_elemSymmSeries_aux f w hu).tsum_eq]
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun n ↦ Finset.range (Classical.choose (hu n))) fun n m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  rw [add_sub_cancel_left]
  obtain ⟨q, hq⟩ := Classical.choose_spec (hu n) m hm
  exact ⟨C w * map f q, by rw [hq, map_mul, map_pow, map_X]; ring⟩

/-- `tprod = tsum` form of the elementary-symmetric infinite product theorem in `S⟦X⟧`. -/
theorem tprod_one_add_C_mul_map_eq_tsum {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace S] [T2Space S] (f : R →+* S) (w : S) {u : ℕ → R⟦X⟧}
    (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) :
    (∏' m : ℕ, (1 + C w * map f (u m))) = ∑' k : ℕ, C (w ^ k) * map f (elemSymmSeries u k) :=
  (hasProd_one_add_C_mul_map f w hu).tprod_eq

/-- **Universal elementary-symmetric infinite product expansion** in `(Polynomial R)⟦X⟧`:
$\prod_{m = 0}^{\infty} (1 + W u_m) = \sum_{k = 0}^{\infty} W^k e_k(u)$. -/
theorem hasProd_one_add_C_X_mul_map_C {R : Type*} [CommRing R] [TopologicalSpace (Polynomial R)]
    [T2Space (Polynomial R)] {u : ℕ → R⟦X⟧}
    (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) :
    HasProd (fun m : ℕ ↦ 1 + C (Polynomial.X : Polynomial R) * map Polynomial.C (u m))
      (∑' k : ℕ, C ((Polynomial.X : Polynomial R) ^ k) * map Polynomial.C (elemSymmSeries u k)) :=
  hasProd_one_add_C_mul_map Polynomial.C Polynomial.X hu

/-- `tprod = tsum` form of the universal elementary-symmetric infinite product expansion in
`(Polynomial R)⟦X⟧`. -/
theorem tprod_one_add_C_X_mul_map_C_eq_tsum {R : Type*} [CommRing R]
    [TopologicalSpace (Polynomial R)] [T2Space (Polynomial R)] {u : ℕ → R⟦X⟧}
    (hu : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m) :
    (∏' m : ℕ, (1 + C (Polynomial.X : Polynomial R) * map Polynomial.C (u m))) =
      ∑' k : ℕ, C ((Polynomial.X : Polynomial R) ^ k) * map Polynomial.C (elemSymmSeries u k) :=
  (hasProd_one_add_C_X_mul_map_C hu).tprod_eq

end ElemSymm

end PaperLib.PowerSeries

/-! ### Section 4: Elementary-Symmetric Bridge for `partMultSeries` and `oddPartMultSeries` -/

namespace PaperLib.Nat.Partition

private noncomputable def powersetCardStrictChainEquiv (k : ℕ) :
    {I : Finset ℕ // I.card = k} ≃ {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} where
  toFun I :=
    ⟨fun i ↦ I.val.orderEmbOfFin I.property i + 1,
      fun _ _ hab ↦ Nat.add_lt_add_right ((I.val.orderEmbOfFin I.property).strictMono hab) 1,
      fun _ ↦ Nat.succ_pos _⟩
  invFun s :=
    ⟨Finset.univ.map
        ⟨fun i ↦ s.val i - 1, fun a b h ↦ s.property.1.injective (by
          dsimp only at h; have := s.property.2 a; have := s.property.2 b; omega)⟩,
      by simp⟩
  left_inv I := by
    apply Subtype.ext
    ext m
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Nat.add_sub_cancel]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem I.val I.property i, fun hm ↦ ?_⟩
    have hm' : m ∈ Finset.map (I.val.orderEmbOfFin I.property).toEmbedding Finset.univ := by
      rwa [Finset.map_orderEmbOfFin_univ]
    rcases Finset.mem_map.mp hm' with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  right_inv s := by
    apply Subtype.ext
    let emb : Fin k ↪ ℕ :=
      ⟨fun i ↦ s.val i - 1, fun a b h ↦ s.property.1.injective (by
        dsimp only at h; have := s.property.2 a; have := s.property.2 b; omega)⟩
    let J : Finset ℕ := Finset.univ.map emb
    have hJ : J.card = k := by simp [J]
    have hmem : ∀ i : Fin k, s.val i - 1 ∈ J := fun i ↦
      Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hmono : StrictMono (fun i : Fin k ↦ s.val i - 1) := fun a b hab ↦ by
      have := s.property.1 hab; have := s.property.2 a; have := s.property.2 b; dsimp only; omega
    have huniq := (Finset.orderEmbOfFin_unique hJ hmem hmono).symm
    funext i
    have hi := congrFun huniq i
    change J.orderEmbOfFin hJ i + 1 = s.val i
    rw [hi]
    have := s.property.2 i
    omega

private theorem prod_powersetCard_eq_prod_strictChain {M : Type*} [CommMonoid M] (k : ℕ)
    (g : ℕ → M) (I : {I : Finset ℕ // I.card = k}) :
    ∏ m ∈ I.val, g m = ∏ i : Fin k, g ((powersetCardStrictChainEquiv k I).val i - 1) := by
  let e := I.val.orderEmbOfFin I.property
  calc ∏ m ∈ I.val, g m
      = ∏ m ∈ Finset.map e.toEmbedding Finset.univ, g m := by
          rw [Finset.map_orderEmbOfFin_univ]
    _ = ∏ i : Fin k, g (e i) := Finset.prod_map Finset.univ e.toEmbedding g
    _ = ∏ i : Fin k, g ((powersetCardStrictChainEquiv k I).val i - 1) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          change g (e i) = g (e i + 1 - 1)
          rw [Nat.add_sub_cancel]

/-- The $k$-th elementary symmetric series of $m \mapsto X^{m + 1} (1 - X^{m + 1})^{-2}$ equals
`partMultSeries R k`. -/
theorem elemSymmSeries_partMultSeries (R : Type*) [CommRing R] (k : ℕ) :
    PaperLib.PowerSeries.elemSymmSeries
        (fun m ↦ (X : R⟦X⟧) ^ (m + 1) * Ring.inverse (1 - X ^ (m + 1)) ^ 2) k =
      partMultSeries R k := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  let u : ℕ → R⟦X⟧ := fun m ↦ (X : R⟦X⟧) ^ (m + 1) * Ring.inverse (1 - X ^ (m + 1)) ^ 2
  have hu : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m := fun n ↦
    ⟨n, fun m hm ↦ (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ hm)).trans (dvd_mul_right _ _)⟩
  have h1 := PaperLib.PowerSeries.hasSum_elemSymmSeries hu k
  have h2 := (powersetCardStrictChainEquiv k).hasSum_iff.mpr (hasSum_partMultSeries R k)
  refine h1.unique (h2.congr_fun fun I ↦ ?_)
  rw [prod_powersetCard_eq_prod_strictChain k u I]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hs : 1 ≤ (powersetCardStrictChainEquiv k I).val i :=
    (powersetCardStrictChainEquiv k I).property.2 i
  dsimp only [u]
  rw [Nat.sub_add_cancel hs]

/-- The $k$-th elementary symmetric series of $m \mapsto X^{2 m + 1} (1 - X^{2 m + 1})^{-2}$
equals `oddPartMultSeries R k`. -/
theorem elemSymmSeries_oddPartMultSeries (R : Type*) [CommRing R] (k : ℕ) :
    PaperLib.PowerSeries.elemSymmSeries
        (fun m ↦ (X : R⟦X⟧) ^ (2 * m + 1) * Ring.inverse (1 - X ^ (2 * m + 1)) ^ 2) k =
      oddPartMultSeries R k := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  let u : ℕ → R⟦X⟧ := fun m ↦ (X : R⟦X⟧) ^ (2 * m + 1) * Ring.inverse (1 - X ^ (2 * m + 1)) ^ 2
  have hu : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, (X : R⟦X⟧) ^ (n + 1) ∣ u m := fun n ↦
    ⟨n, fun m hm ↦ (pow_dvd_pow (X : R⟦X⟧) (by omega : n + 1 ≤ 2 * m + 1)).trans
      (dvd_mul_right _ _)⟩
  have h1 := PaperLib.PowerSeries.hasSum_elemSymmSeries hu k
  have h2 := (powersetCardStrictChainEquiv k).hasSum_iff.mpr (hasSum_oddPartMultSeries R k)
  refine h1.unique (h2.congr_fun fun I ↦ ?_)
  rw [prod_powersetCard_eq_prod_strictChain k u I]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hs : 1 ≤ (powersetCardStrictChainEquiv k I).val i :=
    (powersetCardStrictChainEquiv k I).property.2 i
  have hodd : 2 * ((powersetCardStrictChainEquiv k I).val i - 1) + 1 =
      2 * (powersetCardStrictChainEquiv k I).val i - 1 := by omega
  dsimp only [u]
  rw [hodd]

end PaperLib.Nat.Partition
