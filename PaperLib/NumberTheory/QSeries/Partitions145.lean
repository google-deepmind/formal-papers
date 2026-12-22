module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# `(1, 4, 5)` Partitions and Exact Quasi-Polynomial Formula

Combinatorial partition theory and denominator generating series for integer partitions into parts
from `{1, 4, 5}`:

- `Nat.Partition.countParts145`, `Nat.Partition.countParts145_eq_sum`,
  `Nat.Partition.countParts145_pos`: number of partitions of `t` with parts in `{1, 4, 5}`,
  the explicit sum `∑ j ≤ t / 5, ((t - 5 * j) / 4 + 1)`, and positivity `1 ≤ countParts145 t`.
- `Nat.Partition.delta145`, `Nat.Partition.forty_mul_countParts145`: exact period-`20`
  quasi-polynomial formula `40 * α(t) = (t + 5)^2 + δ(t % 20)`.
- `PowerSeries.poly145`, `PowerSeries.inv145Series`, `PowerSeries.inv145Series_mul_poly145`,
  `PowerSeries.isUnit_poly145`: denominator polynomial `(1 - X)(1 - X^4)(1 - X^5)` and its
  generating-series inverse `∑_{t ≥ 0} α(t) X^t`.

## Main declarations

- `Nat.Partition.countParts145`, `Nat.Partition.countParts145_def`,
  `Nat.Partition.countParts145_eq_sum`, `Nat.Partition.countParts145_pos`,
  `Nat.Partition.delta145`, `Nat.Partition.delta145_def`, `Nat.Partition.forty_mul_countParts145`.
- `PowerSeries.poly145`, `PowerSeries.poly145_def`, `PowerSeries.isUnit_poly145`,
  `PowerSeries.poly145_eq_expanded`, `PowerSeries.inv145Series`, `PowerSeries.inv145Series_def`,
  `PowerSeries.inv145Series_mul_poly145`, `PowerSeries.poly145_mul_inv145Series`.

## References

* Manjil P. Saikia, Abhishek Sarma, *On the positivity of truncated pentagonal number series and
  some conjectures of Merca*, arXiv:2609.25739 (2026) (source licensed under CC0 1.0).
-/

public section

open scoped Finset

namespace Nat.Partition

/-- Number of integer partitions of `t` whose parts all lie in `{1, 4, 5}`. -/
noncomputable def countParts145 (t : ℕ) : ℕ :=
  Nat.card {p : t.Partition // ∀ m ∈ p.parts, m = 1 ∨ m = 4 ∨ m = 5}

/-- Definitional unfolding of `Nat.Partition.countParts145`. -/
lemma countParts145_def (t : ℕ) :
    countParts145 t = Nat.card {p : t.Partition // ∀ m ∈ p.parts, m = 1 ∨ m = 4 ∨ m = 5} := by rfl

private def countParts145Sum (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t / 5 + 1), ((t - 5 * j) / 4 + 1)

private def pairs145Finset (t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (t / 5 + 1)).biUnion fun j ↦
    (Finset.range ((t - 5 * j) / 4 + 1)).map
      ⟨fun i ↦ (j, i), fun _ _ h ↦ (Prod.mk.inj h).2⟩

private lemma mem_pairs145Finset {t : ℕ} {ji : ℕ × ℕ} :
    ji ∈ pairs145Finset t ↔ 5 * ji.1 + 4 * ji.2 ≤ t := by
  simp only [pairs145Finset, Finset.mem_biUnion, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, i, hi, hji⟩
    change (j, i) = ji at hji
    subst hji
    omega
  · intro hle
    exact ⟨ji.1, by omega, ji.2, by omega, rfl⟩

private lemma card_pairs145Finset (t : ℕ) : #(pairs145Finset t) = countParts145Sum t := by
  rw [pairs145Finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_map, Finset.card_range]
  · intro j1 _ j2 _ hne
    refine Finset.disjoint_left.mpr fun ⟨a, b⟩ ha hb ↦ ?_
    simp only [Finset.mem_map, Finset.mem_range] at ha hb
    obtain ⟨_, _, h1⟩ := ha
    obtain ⟨_, _, h2⟩ := hb
    exact hne ((Prod.ext_iff.mp (h1.trans h2.symm)).1)

private noncomputable def parts145Equiv (t : ℕ) :
    {p : t.Partition // ∀ m ∈ p.parts, m = 1 ∨ m = 4 ∨ m = 5} ≃ pairs145Finset t where
  toFun p := ⟨(p.val.parts.count 5, p.val.parts.count 4), by
    rw [mem_pairs145Finset]
    let c5 := p.val.parts.count 5
    let c4 := p.val.parts.count 4
    let m : Multiset ℕ := Multiset.replicate c5 5 + Multiset.replicate c4 4
    have hsub : m ≤ p.val.parts := by
      rw [Multiset.le_iff_count]
      intro a
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      rcases eq_or_ne a 5 with rfl | h5
      · simp [c5]
      · rcases eq_or_ne a 4 with rfl | h4
        · simp [c4]
        · simp [h5.symm, h4.symm]
    obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hsub
    have hsum : m.sum ≤ p.val.parts.sum :=
      calc m.sum ≤ m.sum + r.sum := Nat.le_add_right m.sum r.sum
        _ = (m + r).sum := (Multiset.sum_add m r).symm
        _ = p.val.parts.sum := congrArg Multiset.sum hr.symm
    rw [p.val.parts_sum] at hsum
    simpa [m, c5, c4, mul_comm] using hsum⟩
  invFun ji :=
    let j := ji.val.1
    let i := ji.val.2
    have hle : 5 * j + 4 * i ≤ t := mem_pairs145Finset.mp ji.property
    let k := t - (5 * j + 4 * i)
    let l : Multiset ℕ :=
      Multiset.replicate j 5 + Multiset.replicate i 4 + Multiset.replicate k 1
    have hl : l.sum = t := by
      simp [l, k]
      omega
    ⟨Nat.Partition.ofSums t l hl, fun m hm ↦ by
      rw [Nat.Partition.ofSums_parts, Multiset.mem_filter] at hm
      simp only [l, Multiset.mem_add, Multiset.mem_replicate] at hm
      rcases hm.1 with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl⟩
  left_inv := by
    rintro ⟨p, hp⟩
    ext1
    apply Nat.Partition.ext
    rw [Multiset.ext]
    intro a
    rw [Nat.Partition.ofSums_parts]
    by_cases ha0 : a = 0
    · subst ha0
      have h0 : 0 ∉ p.parts := fun h ↦ absurd (p.parts_pos h) (Nat.lt_irrefl 0)
      simp [Multiset.count_eq_zero.mpr h0]
    · rw [Multiset.count_filter]
      simp only [ha0, ne_eq, not_false_eq_true, ↓reduceIte]
      simp only [Multiset.count_add, Multiset.count_replicate]
      rcases eq_or_ne a 5 with rfl | h5
      · simp
      · rcases eq_or_ne a 4 with rfl | h4
        · simp
        · rcases eq_or_ne a 1 with rfl | h1
          · simp only [↓reduceIte]
            have hdecomp : p.parts =
                Multiset.replicate (p.parts.count 5) 5 +
                  Multiset.replicate (p.parts.count 4) 4 +
                  Multiset.replicate (p.parts.count 1) 1 := by
              rw [Multiset.ext]
              intro x
              simp only [Multiset.count_add, Multiset.count_replicate]
              rcases eq_or_ne x 5 with rfl | hx5
              · simp
              · rcases eq_or_ne x 4 with rfl | hx4
                · simp
                · rcases eq_or_ne x 1 with rfl | hx1
                  · simp
                  · rw [ite_eq_right hx5.symm, ite_eq_right hx4.symm,
                      ite_eq_right hx1.symm, add_zero, add_zero]
                    exact Multiset.count_eq_zero.mpr fun hxmem ↦ by
                      rcases hp x hxmem with rfl | rfl | rfl <;> contradiction
            have hsum_split :
                p.parts.sum =
                  5 * p.parts.count 5 + 4 * p.parts.count 4 + 1 * p.parts.count 1 := by
              conv_lhs => rw [hdecomp]
              simp [mul_comm]
            rw [p.parts_sum] at hsum_split
            have hne51 : (5 : ℕ) ≠ 1 := by decide
            have hne41 : (4 : ℕ) ≠ 1 := by decide
            rw [ite_eq_right hne51, ite_eq_right hne41, zero_add, zero_add]
            omega
          · rw [ite_eq_right h5.symm, ite_eq_right h4.symm,
              ite_eq_right h1.symm, add_zero, add_zero]
            exact (Multiset.count_eq_zero.mpr fun hxmem ↦ by
              rcases hp a hxmem with rfl | rfl | rfl <;> contradiction).symm
  right_inv := by
    rintro ⟨⟨j, i⟩, hji⟩
    ext1
    have hle : 5 * j + 4 * i ≤ t := mem_pairs145Finset.mp hji
    let k := t - (5 * j + 4 * i)
    let l : Multiset ℕ :=
      Multiset.replicate j 5 + Multiset.replicate i 4 + Multiset.replicate k 1
    have hl : l.sum = t := by
      simp [l, k]
      omega
    ext <;> dsimp only
    · rw [Nat.Partition.count_ofSums_of_ne_zero hl (by decide)]
      simp [l, Multiset.count_replicate]
    · rw [Nat.Partition.count_ofSums_of_ne_zero hl (by decide)]
      simp [l, Multiset.count_replicate]

/-- Sum formula for `countParts145 t`:
`countParts145 t = ∑ j ∈ Finset.range (t / 5 + 1), ((t - 5 * j) / 4 + 1)`. -/
theorem countParts145_eq_sum (t : ℕ) :
    countParts145 t = ∑ j ∈ Finset.range (t / 5 + 1), ((t - 5 * j) / 4 + 1) := by
  rw [countParts145_def, Nat.card_congr (parts145Equiv t), Nat.card_eq_fintype_card,
    Fintype.card_coe, card_pairs145Finset, countParts145Sum]

/-- Every nonnegative integer admits at least one partition into parts from `{1, 4, 5}`. -/
theorem countParts145_pos (t : ℕ) : 1 ≤ countParts145 t := by
  rw [countParts145_eq_sum, Finset.sum_range_succ']
  omega

/-- Small-value evaluation `countParts145 0 = 1`. -/
@[simp, grind =] lemma countParts145_zero : countParts145 0 = 1 := by
  rw [countParts145_eq_sum]; decide

/-- Small-value evaluation `countParts145 1 = 1`. -/
@[simp, grind =] lemma countParts145_one : countParts145 1 = 1 := by
  rw [countParts145_eq_sum]; decide

/-- Small-value evaluation `countParts145 2 = 1`. -/
@[simp, grind =] lemma countParts145_two : countParts145 2 = 1 := by
  rw [countParts145_eq_sum]; decide

/-- Small-value evaluation `countParts145 3 = 1`. -/
@[simp, grind =] lemma countParts145_three : countParts145 3 = 1 := by
  rw [countParts145_eq_sum]; decide

/-- Small-value evaluation `countParts145 4 = 2`. -/
@[simp, grind =] lemma countParts145_four : countParts145 4 = 2 := by
  rw [countParts145_eq_sum]; decide

/-- Small-value evaluation `countParts145 5 = 3`. -/
@[simp, grind =] lemma countParts145_five : countParts145 5 = 3 := by
  rw [countParts145_eq_sum]; decide

/-- Small-value evaluation `countParts145 6 = 3`. -/
@[simp, grind =] lemma countParts145_six : countParts145 6 = 3 := by
  rw [countParts145_eq_sum]; decide

/-- Periodic correction term `δ(r)` for `r ∈ {0, ..., 19}` in
`40 * α(t) = (t + 5)^2 + δ(t % 20)`. -/
@[expose]
def delta145 (r : ℕ) : ℤ :=
  #[15, 4, -9, -24, -1, 20, -1, -24, -9, 4,
    15, -16, -9, -4, -1, 0, -1, -4, -9, -16].getD r 0

/-- Definitional unfolding of `Nat.Partition.delta145`. -/
lemma delta145_def (r : ℕ) :
    delta145 r = #[15, 4, -9, -24, -1, 20, -1, -24, -9, 4,
      15, -16, -9, -4, -1, 0, -1, -4, -9, -16].getD r 0 := by rfl

private lemma countParts145Sum_add_twenty (t : ℕ) :
    countParts145Sum (t + 20) = countParts145Sum t + t + 15 := by
  have hdiv5 : (t + 20) / 5 = t / 5 + 4 := by omega
  simp only [countParts145Sum, hdiv5]
  have hsplit :
      ∑ j ∈ Finset.range (t / 5 + 1 + 4), ((t + 20 - 5 * j) / 4 + 1) =
        (∑ j ∈ Finset.range (t / 5 + 1), ((t + 20 - 5 * j) / 4 + 1)) +
          ((t + 20 - 5 * (t / 5 + 1)) / 4 + 1 +
            ((t + 20 - 5 * (t / 5 + 2)) / 4 + 1) +
            ((t + 20 - 5 * (t / 5 + 3)) / 4 + 1) +
            ((t + 20 - 5 * (t / 5 + 4)) / 4 + 1)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    omega
  have hmain :
      ∑ j ∈ Finset.range (t / 5 + 1), ((t + 20 - 5 * j) / 4 + 1) =
        (∑ j ∈ Finset.range (t / 5 + 1), ((t - 5 * j) / 4 + 1)) + 5 * (t / 5 + 1) := by
    have hcongr :
        ∑ j ∈ Finset.range (t / 5 + 1), ((t + 20 - 5 * j) / 4 + 1) =
          ∑ j ∈ Finset.range (t / 5 + 1), (((t - 5 * j) / 4 + 1) + 5) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      omega
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  rw [hsplit, hmain]
  omega

/-- Exact quasi-polynomial formula: `40 * countParts145 t = (t + 5)^2 + delta145 (t % 20)`. -/
theorem forty_mul_countParts145 (t : ℕ) :
    40 * (countParts145 t : ℤ) = ((t : ℤ) + 5) ^ 2 + delta145 (t % 20) := by
  rw [countParts145_eq_sum]
  change 40 * (countParts145Sum t : ℤ) = ((t : ℤ) + 5) ^ 2 + delta145 (t % 20)
  have hq : ∀ q (r : Fin 20),
      40 * (countParts145Sum (20 * q + r.val) : ℤ) =
        (((20 * q + r.val : ℕ) : ℤ) + 5) ^ 2 + delta145 r.val := by
    intro q
    induction q with
    | zero =>
      intro r
      simp only [mul_zero, zero_add]
      revert r
      decide
    | succ q ih =>
      intro r
      have hstep : 20 * (q + 1) + r.val = (20 * q + r.val) + 20 := by ring
      rw [hstep, countParts145Sum_add_twenty]
      have ihr := ih r
      push_cast at ihr ⊢
      linarith
  have hmod := hq (t / 20) ⟨t % 20, Nat.mod_lt t (by decide)⟩
  dsimp only at hmod
  have hdiv : 20 * (t / 20) + t % 20 = t := by omega
  rwa [hdiv] at hmod

end Nat.Partition

namespace PowerSeries

open Nat.Partition

/-- The `(1, 4, 5)` denominator polynomial `(1 - X)(1 - X^4)(1 - X^5)` in `R⟦X⟧`. -/
noncomputable def poly145 (R : Type*) [CommRing R] : R⟦X⟧ :=
  (1 - (X : R⟦X⟧)) * (1 - (X : R⟦X⟧) ^ 4) * (1 - (X : R⟦X⟧) ^ 5)

/-- Definitional unfolding of `PowerSeries.poly145`. -/
lemma poly145_def (R : Type*) [CommRing R] :
    poly145 R = (1 - (X : R⟦X⟧)) * (1 - (X : R⟦X⟧) ^ 4) * (1 - (X : R⟦X⟧) ^ 5) := by rfl

@[simp, grind =]
lemma map_poly145 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (poly145 R) = poly145 S := by
  simp [poly145_def]

@[simp, grind =]
lemma constantCoeff_poly145 (R : Type*) [CommRing R] :
    constantCoeff (poly145 R) = 1 := by
  simp [poly145_def]

/-- `poly145 R` is a unit in `R⟦X⟧`. -/
lemma isUnit_poly145 (R : Type*) [CommRing R] : IsUnit (poly145 R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_poly145]
  exact isUnit_one

/-- Expanded polynomial form `1 - X - X^4 + X^6 + X^9 - X^10` of `poly145 R`. -/
lemma poly145_eq_expanded (R : Type*) [CommRing R] :
    poly145 R = 1 - X - X ^ 4 + X ^ 6 + X ^ 9 - X ^ 10 := by
  rw [poly145_def]
  ring

/-- Ordinary generating series `∑_{t ≥ 0} countParts145 t * X^t` of partitions into `{1, 4, 5}`.
-/
noncomputable def inv145Series (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun t ↦ (countParts145 t : R)

/-- Definitional unfolding of `PowerSeries.inv145Series`. -/
lemma inv145Series_def (R : Type*) [Semiring R] :
    inv145Series R = PowerSeries.mk fun t ↦ (countParts145 t : R) := by rfl

@[simp, grind =]
lemma coeff_inv145Series (R : Type*) [Semiring R] (t : ℕ) :
    (inv145Series R).coeff t = (countParts145 t : R) :=
  PowerSeries.coeff_mk t _

@[simp, grind =]
lemma constantCoeff_inv145Series (R : Type*) [Semiring R] :
    constantCoeff (inv145Series R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_inv145Series, countParts145_zero, Nat.cast_one]

@[simp, grind =]
lemma map_inv145Series {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (inv145Series R) = inv145Series S := by
  ext t
  simp

private lemma coeff_mk_one_mul_expand_four (R : Type*) [CommRing R] (m : ℕ) :
    ((PowerSeries.mk 1 : R⟦X⟧) * expand 4 (by decide) (PowerSeries.mk 1 : R⟦X⟧)).coeff m =
      ((m / 4 + 1 : ℕ) : R) := by
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ xy ∈ Finset.antidiagonal m,
      (PowerSeries.mk 1 : R⟦X⟧).coeff xy.1 *
        (expand 4 (by decide) (PowerSeries.mk 1 : R⟦X⟧)).coeff xy.2 =
      if 4 ∣ xy.2 then (1 : R) else 0 := by
    intro xy _
    simp only [coeff_mk, Pi.one_apply, one_mul, coeff_expand]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  congr 1
  have hbij :
      Finset.filter (fun xy : ℕ × ℕ ↦ 4 ∣ xy.2) (Finset.antidiagonal m) =
        (Finset.range (m / 4 + 1)).map
          ⟨fun q ↦ (m - 4 * q, 4 * q), fun q1 q2 h ↦ by
            have h2 := congrArg Prod.snd h
            dsimp only at h2
            omega⟩ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨hab, ⟨q, rfl⟩⟩
      exact ⟨q, by omega,
        by change (m - 4 * q, 4 * q) = (a, 4 * q); exact Prod.ext (by omega) rfl⟩
    · rintro ⟨q, hq, heq⟩
      change (m - 4 * q, 4 * q) = (a, b) at heq
      have h1 : m - 4 * q = a := congrArg Prod.fst heq
      have h2 : 4 * q = b := congrArg Prod.snd heq
      exact ⟨by omega, q, by omega⟩
  rw [hbij, Finset.card_map, Finset.card_range]

/-- Generating-series identity `inv145Series R * poly145 R = 1`. -/
theorem inv145Series_mul_poly145 (R : Type*) [CommRing R] :
    inv145Series R * poly145 R = 1 := by
  let S14 : R⟦X⟧ := (PowerSeries.mk 1 : R⟦X⟧) * expand 4 (by decide) (PowerSeries.mk 1 : R⟦X⟧)
  let S145 : R⟦X⟧ := S14 * expand 5 (by decide) (PowerSeries.mk 1 : R⟦X⟧)
  have hS145_eq : S145 = inv145Series R := by
    ext t
    rw [coeff_inv145Series, countParts145_eq_sum]
    dsimp only [S145]
    rw [PowerSeries.coeff_mul]
    have hterm : ∀ xy ∈ Finset.antidiagonal t,
        S14.coeff xy.1 * (expand 5 (by decide) (PowerSeries.mk 1 : R⟦X⟧)).coeff xy.2 =
          if 5 ∣ xy.2 then ((xy.1 / 4 + 1 : ℕ) : R) else 0 := by
      intro xy _
      rw [coeff_mk_one_mul_expand_four, coeff_expand]
      by_cases h5 : 5 ∣ xy.2
      · simp [h5]
      · simp [h5]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hbij :
        Finset.filter (fun xy : ℕ × ℕ ↦ 5 ∣ xy.2) (Finset.antidiagonal t) =
          (Finset.range (t / 5 + 1)).map
            ⟨fun q ↦ (t - 5 * q, 5 * q), fun q1 q2 h ↦ by
              have h2 := congrArg Prod.snd h
              dsimp only at h2
              omega⟩ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_map, Finset.mem_range]
      constructor
      · rintro ⟨hab, ⟨q, rfl⟩⟩
        exact ⟨q, by omega,
          by change (t - 5 * q, 5 * q) = (a, 5 * q); exact Prod.ext (by omega) rfl⟩
      · rintro ⟨q, hq, heq⟩
        change (t - 5 * q, 5 * q) = (a, b) at heq
        have h1 : t - 5 * q = a := congrArg Prod.fst heq
        have h2 : 5 * q = b := congrArg Prod.snd heq
        exact ⟨by omega, q, by omega⟩
    rw [hbij, Finset.sum_map, Nat.cast_sum]
    rfl
  rw [← hS145_eq, poly145_def]
  have h1 : (PowerSeries.mk 1 : R⟦X⟧) * (1 - (X : R⟦X⟧)) = 1 :=
    mk_one_mul_one_sub_eq_one (S := R)
  have h4 : expand 4 (by decide) (PowerSeries.mk 1 : R⟦X⟧) * (1 - (X : R⟦X⟧) ^ 4) = 1 :=
    expand_mk_one_mul_one_sub_X_pow 4 (by decide)
  have h5 : expand 5 (by decide) (PowerSeries.mk 1 : R⟦X⟧) * (1 - (X : R⟦X⟧) ^ 5) = 1 :=
    expand_mk_one_mul_one_sub_X_pow 5 (by decide)
  calc S145 * ((1 - (X : R⟦X⟧)) * (1 - (X : R⟦X⟧) ^ 4) * (1 - (X : R⟦X⟧) ^ 5))
      = ((PowerSeries.mk 1 : R⟦X⟧) * (1 - (X : R⟦X⟧))) *
          (expand 4 (by decide) (PowerSeries.mk 1 : R⟦X⟧) * (1 - (X : R⟦X⟧) ^ 4)) *
          (expand 5 (by decide) (PowerSeries.mk 1 : R⟦X⟧) * (1 - (X : R⟦X⟧) ^ 5)) := by
        dsimp only [S145, S14]; ring
    _ = 1 := by rw [h1, h4, h5, one_mul, one_mul]

/-- Commuted inverse identity `poly145 R * inv145Series R = 1`. -/
theorem poly145_mul_inv145Series (R : Type*) [CommRing R] :
    poly145 R * inv145Series R = 1 := by
  rw [mul_comm, inv145Series_mul_poly145]

end PowerSeries
