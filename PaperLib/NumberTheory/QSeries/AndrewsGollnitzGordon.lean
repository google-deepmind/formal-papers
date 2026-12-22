module

public import PaperLib.NumberTheory.QSeries.GollnitzGordonBivariate

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Tactic

/-!
# Andrews's Generalized Göllnitz--Gordon Partition Theorem

This module proves Andrews's generalized Göllnitz--Gordon partition theorem (1967) for all
integers `1 ≤ i ≤ k` by bridging the bivariate generating series `PowerSeries.andrewsGGJ R k i`
from `PaperLib.NumberTheory.QSeries.GollnitzGordonBivariate` to both the congruence-restricted
infinite product side and the difference-condition partition side:

1. **Product side (`ggModCond`, `ggVPartitions`, `ggVCount`, `ggVSeries`)**:
   Specializing `PowerSeries.andrewsGGJ R k i` at `x = 1` recovers
   `Nat.Partition.ggVSeries R k i`, the generating series of partitions into parts `j` satisfying
   `ggModCond k i j`, i.e. `j % 4 ≠ 2` and `j ≢ 0, ±(2 i - 1) (mod 4 k)`
   (`PowerSeries.map_eval_one_andrewsGGJ_eq_ggVSeries`).
2. **Difference-condition side (`IsGGPartition`, `ggWPartitions`, `ggWWithLength`, `ggWCount`,
   `ggWSeries`)**:
   Bijective length-preserving recurrences on `ggWWithLength` match the coupled `q`-difference
   recurrences of `andrewsGGJ R k i` (`Nat.Partition.card_ggWWithLength_one`,
   `Nat.Partition.card_ggWWithLength_sub_pred`), identifying the bivariate coefficient `(m, n)` of
   `andrewsGGJ R k i` with `(ggWWithLength k i m n).card` (`PowerSeries.coeff_coeff_andrewsGGJ`)
   and its `x = 1` specialization with `Nat.Partition.ggWSeries R k i`
   (`PowerSeries.map_eval_one_andrewsGGJ_eq_ggWSeries`).
3. **Andrews--Göllnitz--Gordon theorem & witnesses**:
   `PowerSeries.ggVSeries_eq_ggWSeries`, `Nat.Partition.ggVCount_eq_ggWCount`, and concrete
   non-vacuity witnesses (`Nat.Partition.ggModCond_witness`,
   `Nat.Partition.exists_isGGPartition_and_not`, `PowerSeries.andrewsGollnitzGordon_witness`).

## References

* Mohammed L. Nadji, Moussa Ahmia, *$s$-Modular, $s$-congruent and $s$-duplicate partitions*,
  arXiv:2408.13589 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped PowerSeries PowerSeries.WithPiTopology

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem two_mul_tri_agg (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private theorem two_mul_tri_pred_agg (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]
    exact two_mul_tri_agg m

private theorem card_eq_one_zero_agg (s : Finset (Nat.Partition 0)) (h : default ∈ s) :
    s.card = 1 := by
  rw [show s = {default} by ext p; simp [Subsingleton.elim p default, h], Finset.card_singleton]

namespace Nat.Partition

/-! ### Part 1: Congruence-Restricted Product Side (`ggV`) -/

section ProductSide

/-- Congruence condition selecting positive integers `j` with `j % 4 ≠ 2` and
`j ≢ 0, ±(2 i - 1) (mod 4 k)`. -/
def ggModCond (k i j : ℕ) : Prop :=
  0 < j ∧ j % 4 ≠ 2 ∧ ¬ (4 * k ∣ j) ∧ ¬ (j ≡ 2 * i - 1 [MOD 4 * k]) ∧
    ¬ (j + (2 * i - 1) ≡ 0 [MOD 4 * k])

/-- Definitional characterization of `Nat.Partition.ggModCond`. -/
theorem ggModCond_def (k i j : ℕ) :
    ggModCond k i j ↔ 0 < j ∧ j % 4 ≠ 2 ∧ ¬ (4 * k ∣ j) ∧ ¬ (j ≡ 2 * i - 1 [MOD 4 * k]) ∧
      ¬ (j + (2 * i - 1) ≡ 0 [MOD 4 * k]) :=
  Iff.rfl

/-- Equivalence characterization of `Nat.Partition.ggModCond`. -/
@[grind =]
theorem ggModCond_iff (k i j : ℕ) :
    ggModCond k i j ↔ 0 < j ∧ j % 4 ≠ 2 ∧ ¬ (4 * k ∣ j) ∧ ¬ (j ≡ 2 * i - 1 [MOD 4 * k]) ∧
      ¬ (j + (2 * i - 1) ≡ 0 [MOD 4 * k]) :=
  Iff.rfl

/-- Decidability of `Nat.Partition.ggModCond`. -/
instance instDecidableGGModCond (k i j : ℕ) : Decidable (ggModCond k i j) :=
  decidable_of_iff _ (ggModCond_iff k i j).symm

/-- `0` never satisfies `Nat.Partition.ggModCond`. -/
@[simp]
theorem ggModCond_zero (k i : ℕ) : ¬ ggModCond k i 0 := by
  simp [ggModCond_iff]

/-- Finite set of partitions of `n` whose parts satisfy `ggModCond k i`. -/
@[expose] def ggVPartitions (k i n : ℕ) : Finset (Nat.Partition n) :=
  restricted n (ggModCond k i)

/-- Definitional formula for `Nat.Partition.ggVPartitions`. -/
theorem ggVPartitions_def (k i n : ℕ) :
    ggVPartitions k i n = restricted n (ggModCond k i) :=
  rfl

/-- Membership characterization for `Nat.Partition.ggVPartitions`. -/
@[simp, grind =]
theorem mem_ggVPartitions {k i n : ℕ} {p : Nat.Partition n} :
    p ∈ ggVPartitions k i n ↔ ∀ j ∈ p.parts, ggModCond k i j := by
  simp [ggVPartitions_def, restricted]

/-- Number of partitions of `n` into parts satisfying `ggModCond k i`. -/
@[expose] def ggVCount (k i n : ℕ) : ℕ :=
  (ggVPartitions k i n).card

/-- Definitional formula for `Nat.Partition.ggVCount`. -/
theorem ggVCount_def (k i n : ℕ) : ggVCount k i n = (ggVPartitions k i n).card :=
  rfl

/-- Base case `ggVCount k i 0 = 1`. -/
@[simp]
theorem ggVCount_zero (k i : ℕ) : ggVCount k i 0 = 1 := by
  rw [ggVCount_def]
  exact card_eq_one_zero_agg _ (by simp)

/-- Ordinary generating series of `Nat.Partition.ggVCount k i` in `R⟦X⟧`. -/
@[expose] noncomputable def ggVSeries (R : Type*) [Semiring R] (k i : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (ggVCount k i n : R)

/-- Definitional formula for `Nat.Partition.ggVSeries`. -/
theorem ggVSeries_def (R : Type*) [Semiring R] (k i : ℕ) :
    ggVSeries R k i = PowerSeries.mk fun n ↦ (ggVCount k i n : R) :=
  rfl

/-- Coefficient extraction for `Nat.Partition.ggVSeries`. -/
@[simp, grind =]
theorem coeff_ggVSeries (R : Type*) [Semiring R] (k i n : ℕ) :
    (ggVSeries R k i).coeff n = (ggVCount k i n : R) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `Nat.Partition.ggVSeries` is `1`. -/
@[simp]
theorem constantCoeff_ggVSeries (R : Type*) [Semiring R] (k i : ℕ) :
    (ggVSeries R k i).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_ggVSeries, ggVCount_zero, Nat.cast_one]

/-- Ring homomorphisms commute with `Nat.Partition.ggVSeries`. -/
@[simp]
theorem map_ggVSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (k i : ℕ) :
    PowerSeries.map f (ggVSeries R k i) = ggVSeries S k i :=
  PowerSeries.ext fun _ ↦ by simp

end ProductSide

end Nat.Partition

namespace PowerSeries

section ProductSpecialization

private noncomputable def ggGordonProd (R : Type*) [CommRing R] (k i : ℕ) : R⟦X⟧ :=
  mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
    (1 - (X : R⟦X⟧) ^ (4 * k * (m + 1))) *
      (1 - (X : R⟦X⟧) ^ (4 * k * m + (2 * i - 1))) *
      (1 - (X : R⟦X⟧) ^ (4 * k * (m + 1) - (2 * i - 1))))

private theorem hasProd_ggGordonProd (R : Type*) [CommRing R] [TopologicalSpace R]
    {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    HasProd (fun m : ℕ ↦ (1 - (X : R⟦X⟧) ^ (4 * k * (m + 1))) *
      (1 - (X : R⟦X⟧) ^ (4 * k * m + (2 * i - 1))) *
      (1 - (X : R⟦X⟧) ^ (4 * k * (m + 1) - (2 * i - 1)))) (ggGordonProd R k i) := by
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun n m hm ↦ ?_
  have hmn : n ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hm)
  have hkm : m ≤ k * m := Nat.le_mul_of_pos_left m (hi1.trans hik)
  have h4km : 4 * k * m = 4 * (k * m) := by ring
  have he1 : n + 1 ≤ 4 * k * (m + 1) := by rw [Nat.mul_succ]; omega
  have he2 : n + 1 ≤ 4 * k * m + (2 * i - 1) := by omega
  have he3 : n + 1 ≤ 4 * k * (m + 1) - (2 * i - 1) := by rw [Nat.mul_succ]; omega
  set a := (X : R⟦X⟧) ^ (4 * k * (m + 1))
  set b := (X : R⟦X⟧) ^ (4 * k * m + (2 * i - 1))
  set c := (X : R⟦X⟧) ^ (4 * k * (m + 1) - (2 * i - 1))
  rw [show (1 - a) * (1 - b) * (1 - c) - 1 = -(a * ((1 - b) * (1 - c))) - b * (1 - c) - c by ring]
  exact dvd_sub (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow X he1) _))
    (dvd_mul_of_dvd_left (pow_dvd_pow X he2) _)) (pow_dvd_pow X he3)

private theorem ggGordonProd_eq_tsum_jacobiTerm (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ggGordonProd R k i = ∑' r : ℤ, QAnalogue.jacobiTerm
      (-((X : R⟦X⟧) ^ (4 * k - (2 * i - 1)))) (-((X : R⟦X⟧) ^ (2 * i - 1))) r := by
  set a : R⟦X⟧ := -((X : R⟦X⟧) ^ (4 * k - (2 * i - 1)))
  set b : R⟦X⟧ := -((X : R⟦X⟧) ^ (2 * i - 1))
  have ha : constantCoeff a = 0 := by
    dsimp [a]; rw [map_neg, map_pow, constantCoeff_X, zero_pow (by omega), neg_zero]
  have hb : constantCoeff b = 0 := by
    dsimp [b]; rw [map_neg, map_pow, constantCoeff_X, zero_pow (by omega), neg_zero]
  have hp := hasProd_jacobi_triple_product ha hb
  have hab : a * b = (X : R⟦X⟧) ^ (4 * k) := by
    dsimp [a, b]
    rw [neg_mul_neg, ← pow_add, show 4 * k - (2 * i - 1) + (2 * i - 1) = 4 * k by omega]
  have hfac : ∀ m : ℕ,
      (1 - (a * b) ^ (m + 1)) * (1 + a * (a * b) ^ m) * (1 + b * (a * b) ^ m) =
        (1 - (X : R⟦X⟧) ^ (4 * k * (m + 1))) *
          (1 - (X : R⟦X⟧) ^ (4 * k * m + (2 * i - 1))) *
          (1 - (X : R⟦X⟧) ^ (4 * k * (m + 1) - (2 * i - 1))) := fun m ↦ by
    rw [hab, ← pow_mul, ← pow_mul]; dsimp only [a, b]
    rw [neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, ← pow_add, ← pow_add,
      show 4 * k - (2 * i - 1) + 4 * k * m = 4 * k * (m + 1) - (2 * i - 1) by
        rw [Nat.mul_succ]; omega,
      show 2 * i - 1 + 4 * k * m = 4 * k * m + (2 * i - 1) by ring]
    ring
  simp_rw [hfac] at hp; exact (hasProd_ggGordonProd R hi1 hik).unique hp

private theorem map_eval_one_ggQFactor (R : Type*) [CommRing R] (r₁ r₂ : ℕ) :
    map (Polynomial.evalRingHom (1 : R)) (QAnalogue.qPochhammer (-X) (X ^ 2) r₁) *
      map (Polynomial.evalRingHom (1 : R))
        (QAnalogue.qPochhammer (C (Polynomial.X : Polynomial R) * X ^ 2) (X ^ 2) r₂) *
      map (Polynomial.evalRingHom (1 : R))
        (invOfUnit (QAnalogue.qPochhammer (-C (Polynomial.X : Polynomial R) * X) (X ^ 2) r₁) 1) *
      map (Polynomial.evalRingHom (1 : R))
        (invOfUnit (QAnalogue.qPochhammer (X ^ 2 : (Polynomial R)⟦X⟧) (X ^ 2) r₂) 1) = 1 := by
  let ev := Polynomial.evalRingHom (1 : R)
  have hconst : ∀ (a q : (Polynomial R)⟦X⟧) (_ : constantCoeff a = 0) (r : ℕ),
      constantCoeff (QAnalogue.qPochhammer a q r) = 1 := fun a q ha r ↦ by
    induction r with
    | zero => simp [QAnalogue.qPochhammer_zero]
    | succ r ih =>
      rw [QAnalogue.qPochhammer_succ_right, map_mul, ih, one_mul, map_sub, map_one,
        map_mul, ha, zero_mul, sub_zero]
  have h1 := hconst (-C (Polynomial.X : Polynomial R) * X) (X ^ 2)
    (by rw [map_mul, constantCoeff_X, mul_zero]) r₁
  have h2 := hconst (X ^ 2) (X ^ 2)
    (by rw [map_pow, constantCoeff_X, zero_pow (by decide)]) r₂
  have hc1 : map ev (QAnalogue.qPochhammer (-X) (X ^ 2) r₁) =
      map ev (QAnalogue.qPochhammer (-C Polynomial.X * X) (X ^ 2) r₁) := by
    simp only [QAnalogue.map_qPochhammer, map_mul, map_neg, map_C, map_X, map_pow,
      Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one, neg_mul, one_mul, ev]
  have hc2 : map ev (QAnalogue.qPochhammer (C Polynomial.X * X ^ 2) (X ^ 2) r₂) =
      map ev (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) r₂) := by
    simp only [QAnalogue.map_qPochhammer, map_mul, map_C, map_X, map_pow,
      Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one, one_mul, ev]
  have hmul : ∀ (f : (Polynomial R)⟦X⟧) (_ : constantCoeff f = 1),
      map ev f * map ev (invOfUnit f 1) = 1 := fun f hf ↦ by
    rw [← map_mul, mul_invOfUnit f 1 (by simpa using hf), map_one]
  change map ev _ * map ev _ * map ev _ * map ev _ = 1; rw [hc1, hc2]
  linear_combination (map ev (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) r₂) *
      map ev (invOfUnit (QAnalogue.qPochhammer (X ^ 2) (X ^ 2) r₂) 1)) * hmul _ h1 +
    hmul _ h2

private theorem jacobiTerm_gg_pos (R : Type*) [CommRing R] {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (r : ℕ) :
    QAnalogue.jacobiTerm
        (-((X : R⟦X⟧) ^ (4 * k - (2 * i - 1)))) (-((X : R⟦X⟧) ^ (2 * i - 1))) (r : ℤ) =
      (-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * k * r ^ 2 + (2 * k - 2 * i + 1) * r) := by
  rw [QAnalogue.jacobiTerm_neg_neg, Int.natAbs_natCast, QAnalogue.jacobiTerm_natCast,
    ← pow_mul, ← pow_mul, ← pow_add]
  congr 2; rcases r with _ | r
  · simp
  · refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [Nat.mul_add, mul_left_comm 2 (4 * k - (2 * i - 1)), two_mul_tri_agg (r + 1),
      mul_left_comm 2 (2 * i - 1), two_mul_tri_pred_agg (r + 1)]
    zify [show 2 * i ≤ 2 * k by omega, show 2 * i - 1 ≤ 4 * k by omega,
      show 1 ≤ 2 * i by omega]
    simp only [Nat.add_sub_cancel]; ring

private theorem jacobiTerm_gg_negSucc (R : Type*) [CommRing R] {k i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) (r : ℕ) :
    QAnalogue.jacobiTerm
        (-((X : R⟦X⟧) ^ (4 * k - (2 * i - 1)))) (-((X : R⟦X⟧) ^ (2 * i - 1)))
        (Int.negSucc r) =
      (-1 : R⟦X⟧) ^ (r + 1) * (X : R⟦X⟧) ^ ((2 * k * r + (2 * i - 1)) * (r + 1)) := by
  rw [QAnalogue.jacobiTerm_neg_neg, Int.natAbs_negSucc, Nat.succ_eq_add_one,
    QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_mul, ← pow_add]
  congr 2; refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [Nat.mul_add, mul_left_comm 2 (4 * k - (2 * i - 1)), two_mul_tri_agg r,
    mul_left_comm 2 (2 * i - 1), two_mul_tri_agg (r + 1)]
  zify [show 1 ≤ 2 * i by omega, show 2 * i - 1 ≤ 4 * k by omega]; ring

private theorem map_eval_one_andrewsGGA (R : Type*) [CommRing R] {k i : ℕ} (hi1 : 1 ≤ i)
    (hik : i ≤ k) (r : ℕ) :
    map (Polynomial.evalRingHom (1 : R)) (andrewsGGA R k i r) =
      QAnalogue.jacobiTerm
        (-((X : R⟦X⟧) ^ (4 * k - (2 * i - 1)))) (-((X : R⟦X⟧) ^ (2 * i - 1))) (r : ℤ) := by
  rw [andrewsGGA_def, jacobiTerm_gg_pos R hi1 hik r]
  simp only [map_mul, map_pow, map_neg, map_one, map_C, map_X, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, one_pow, mul_one]
  linear_combination
    ((-1 : R⟦X⟧) ^ r * (X : R⟦X⟧) ^ (2 * k * r ^ 2 + (2 * k - 2 * i + 1) * r)) *
      map_eval_one_ggQFactor R r r

private theorem map_eval_one_andrewsGGB_succ (R : Type*) [CommRing R] {k i : ℕ} (hi1 : 1 ≤ i)
    (hik : i ≤ k) (r : ℕ) :
    map (Polynomial.evalRingHom (1 : R)) (andrewsGGB R k i (r + 1)) =
      QAnalogue.jacobiTerm
        (-((X : R⟦X⟧) ^ (4 * k - (2 * i - 1)))) (-((X : R⟦X⟧) ^ (2 * i - 1)))
        (Int.negSucc r) := by
  rw [andrewsGGB_succ, jacobiTerm_gg_negSucc R hi1 hik r]
  simp only [map_mul, map_pow, map_neg, map_one, map_C, map_X, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, one_pow, mul_one]
  linear_combination
    ((-1 : R⟦X⟧) ^ (r + 1) * (X : R⟦X⟧) ^ ((2 * k * r + (2 * i - 1)) * (r + 1))) *
      map_eval_one_ggQFactor R (r + 1) r

private theorem sum_Icc_neg_eq {M : Type*} [AddCommMonoid M] (f : ℤ → M) (n : ℕ) :
    ∑ z ∈ Finset.Icc (-(n : ℤ)) n, f z =
      ∑ r ∈ Finset.range (n + 1), f r + ∑ r ∈ Finset.range n, f (Int.negSucc r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) =
        insert ((n + 1 : ℕ) : ℤ) (insert (Int.negSucc n) (Finset.Icc (-(n : ℤ)) n)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Int.negSucc_eq]; omega
    rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc, Int.negSucc_eq]; omega),
      Finset.sum_insert (by simp [Finset.mem_Icc, Int.negSucc_eq]), ih,
      Finset.sum_range_succ (fun r ↦ f (r : ℤ)) (n + 1),
      Finset.sum_range_succ (fun r ↦ f (Int.negSucc r)) n]
    abel

private theorem map_eval_one_andrewsGGH_eq_ggGordonProd (R : Type*) [CommRing R] {k i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) :
    map (Polynomial.evalRingHom (1 : R)) (andrewsGGH R k i) = ggGordonProd R k i := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  set a : R⟦X⟧ := -((X : R⟦X⟧) ^ (4 * k - (2 * i - 1)))
  set b : R⟦X⟧ := -((X : R⟦X⟧) ^ (2 * i - 1))
  have ha : constantCoeff a = 0 := by
    dsimp only [a]; rw [map_neg, map_pow, constantCoeff_X, zero_pow (by omega), neg_zero]
  have hb : constantCoeff b = 0 := by
    dsimp only [b]; rw [map_neg, map_pow, constantCoeff_X, zero_pow (by omega), neg_zero]
  rw [ggGordonProd_eq_tsum_jacobiTerm R hi1 hik]
  ext n
  rw [coeff_map, coeff_andrewsGGH, ← coeff_map, map_sum, coeff_tsum_jacobiTerm ha hb]
  congr 1
  simp_rw [map_add, map_eval_one_andrewsGGA R hi1 hik]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' (fun r ↦ map _ (andrewsGGB R k i r)),
    andrewsGGB_zero, map_zero, add_zero, sum_Icc_neg_eq]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ map_eval_one_andrewsGGB_succ R hi1 hik m

private noncomputable def ggVProd (R : Type*) [CommRing R] (k i : ℕ) : R⟦X⟧ :=
  mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
    if Nat.Partition.ggModCond k i (m + 1) then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1)

private noncomputable def notTwoModFourProd (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
    if (m + 1) % 4 ≠ 2 then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1)

private theorem hasProd_one_sub_indicator (R : Type*) [CommRing R] [TopologicalSpace R]
    (P : ℕ → Prop) [DecidablePred P] :
    HasProd (fun m : ℕ ↦ if P (m + 1) then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1)
      (mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
        if P (m + 1) then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1)) :=
  WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun _ _ hm ↦ by
    split_ifs
    · rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by rw [Finset.mem_range] at hm; omega))
    · simp

private theorem restricted_series_mul_prod_eq_one (R : Type*) [CommRing R]
    (P : ℕ → Prop) [DecidablePred P] :
    mk (fun n ↦ ((Nat.Partition.restricted n P).card : R)) *
      (mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
        if P (m + 1) then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1)) = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  refine ((Nat.Partition.hasProd_powerSeriesMk_card_restricted R P).mul
    (hasProd_one_sub_indicator R P)).unique (hasProd_one.congr_fun fun m ↦ ?_)
  split_ifs
  · simp_rw [pow_mul]
    have hc : constantCoeff ((X : R⟦X⟧) ^ (m + 1)) = 0 := by
      rw [map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero m)]
    exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hc
  · simp

private theorem hasProd_block_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} (hf : ∀ m : ℕ, (X : R⟦X⟧) ^ (m + 1) ∣ f m - 1) {M : ℕ} (hM : 0 < M) :
    HasProd (fun m : ℕ ↦ ∏ t ∈ Finset.range M, f (M * m + t))
      (mk fun n ↦ coeff n (∏ m ∈ Finset.range n, f m)) := by
  have hdvd_prod : ∀ {n N : ℕ}, n ≤ N → (X : R⟦X⟧) ^ (n + 1) ∣
      (∏ m ∈ Finset.range N, f m) - (∏ m ∈ Finset.range n, f m) := fun {n N} hN ↦ by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.prod_range_succ, show (∏ m ∈ Finset.range k, f m) * f k -
          ∏ m ∈ Finset.range n, f m = ((∏ m ∈ Finset.range k, f m) -
          ∏ m ∈ Finset.range n, f m) * f k + (∏ m ∈ Finset.range n, f m) * (f k - 1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left ih _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow (X : R⟦X⟧) (by omega)).trans (hf k)) _)
  have hblock : ∀ n m : ℕ, n ≤ m → (X : R⟦X⟧) ^ (n + 1) ∣
      (∏ t ∈ Finset.range M, f (M * m + t)) - 1 := fun n m hnm ↦ by
    have haux : ∀ k, (X : R⟦X⟧) ^ (n + 1) ∣ (∏ t ∈ Finset.range k, f (M * m + t)) - 1 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, show (∏ t ∈ Finset.range k, f (M * m + t)) *
            f (M * m + k) - 1 = ((∏ t ∈ Finset.range k, f (M * m + t)) - 1) * f (M * m + k) +
            (f (M * m + k) - 1) by ring]
        have := Nat.le_mul_of_pos_left m hM
        exact dvd_add (dvd_mul_of_dvd_left ih _)
          ((pow_dvd_pow (X : R⟦X⟧) (by omega)).trans (hf (M * m + k)))
    exact haux M
  have hfin := WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun n m hm ↦
    hblock n m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))
  have hmul_prod : ∀ n, (∏ m ∈ Finset.range n, ∏ t ∈ Finset.range M, f (M * m + t)) =
      ∏ j ∈ Finset.range (M * n), f j := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, show M * (n + 1) = M * n + M by ring,
        Finset.prod_range_add]
  convert hfin using 1; ext n; rw [coeff_mk, coeff_mk, hmul_prod n]
  have h0 := X_pow_dvd_iff.mp (hdvd_prod (Nat.le_mul_of_pos_left n hM)) n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at h0; exact h0.symm

private theorem prod_block_ggModCond (R : Type*) [CommRing R] {k i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) (m : ℕ) :
    (∏ t ∈ Finset.range (4 * k),
        if (4 * k * m + t + 1) % 4 ≠ 2 then
          (1 - (X : R⟦X⟧) ^ (4 * k * m + t + 1)) else 1) =
      (∏ t ∈ Finset.range (4 * k),
        if Nat.Partition.ggModCond k i (4 * k * m + t + 1) then
          (1 - (X : R⟦X⟧) ^ (4 * k * m + t + 1)) else 1) *
        ((1 - (X : R⟦X⟧) ^ (4 * k * (m + 1))) *
          (1 - (X : R⟦X⟧) ^ (4 * k * m + (2 * i - 1))) *
          (1 - (X : R⟦X⟧) ^ (4 * k * (m + 1) - (2 * i - 1)))) := by
  set M := 4 * k; have hM : 0 < M := by omega
  simp_rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  rw [← Finset.prod_filter_mul_prod_filter_not
    ((Finset.range M).filter (fun t ↦ (M * m + t + 1) % 4 ≠ 2))
    (fun t ↦ Nat.Partition.ggModCond k i (M * m + t + 1))]
  have hfilt1 : ((Finset.range M).filter (fun t ↦ (M * m + t + 1) % 4 ≠ 2)).filter
      (fun t ↦ Nat.Partition.ggModCond k i (M * m + t + 1)) =
      (Finset.range M).filter (fun t ↦ Nat.Partition.ggModCond k i (M * m + t + 1)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Nat.Partition.ggModCond_iff]; tauto
  have hS : ((Finset.range M).filter (fun t ↦ (M * m + t + 1) % 4 ≠ 2)).filter
      (fun t ↦ ¬ Nat.Partition.ggModCond k i (M * m + t + 1)) =
      {2 * i - 2, M - (2 * i - 1) - 1, M - 1} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      Nat.Partition.ggModCond_iff, Nat.ModEq, Nat.dvd_iff_mod_eq_zero, Nat.zero_mod]
    have hMm : M * m = 4 * (k * m) := by dsimp [M]; ring
    have hmod1 : (M * m + t + 1) % M = (t + 1) % M := by
      rw [show M * m + t + 1 = M * m + (t + 1) by omega, Nat.mul_add_mod]
    have hmod2 : (M * m + t + 1 + (2 * i - 1)) % M = (t + 2 * i) % M := by
      rw [show M * m + t + 1 + (2 * i - 1) = M * m + (t + 2 * i) by omega, Nat.mul_add_mod]
    have hmod4 : (M * m + t + 1) % 4 = (t + 1) % 4 := by
      rw [show M * m + t + 1 = 4 * (k * m) + (t + 1) by omega, Nat.mul_add_mod]
    have hmod2i : (2 * i - 1) % M = 2 * i - 1 := Nat.mod_eq_of_lt (by omega)
    constructor
    · rintro ⟨⟨ht, hmod⟩, hnot⟩
      have hpos : 0 < M * m + t + 1 := Nat.succ_pos _
      rw [hmod1, hmod2, hmod2i] at hnot
      have h0 : (t + 1) % M = 0 ∨ (t + 1) % M = 2 * i - 1 ∨ (t + 2 * i) % M = 0 := by tauto
      rcases h0 with h | h | h
      · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
        rcases q with _ | _ | q'
        · omega
        · exact Or.inr (Or.inr (by omega))
        · exfalso; nlinarith
      · by_cases hlt : t + 1 < M
        · rw [Nat.mod_eq_of_lt hlt] at h; exact Or.inl (by omega)
        · have : t + 1 = M := by omega
          rw [this, Nat.mod_self] at h; omega
      · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
        rcases q with _ | _ | q'
        · omega
        · exact Or.inr (Or.inl (by omega))
        · exfalso
          have h2i : 2 * i ≤ M := by omega
          nlinarith
    · rintro (rfl | rfl | rfl)
      · refine ⟨⟨by omega, by rw [hmod4]; omega⟩, fun h ↦ h.2.2.2.1 ?_⟩
        rw [hmod1, hmod2i, Nat.mod_eq_of_lt (by omega), show 2 * i - 2 + 1 = 2 * i - 1 by omega]
      · refine ⟨⟨by omega, by rw [hmod4, show M - (2 * i - 1) - 1 + 1 =
            4 * k - (2 * i - 1) by omega]; omega⟩, fun h ↦ h.2.2.2.2 ?_⟩
        rw [hmod2, show M - (2 * i - 1) - 1 + 2 * i = M by omega, Nat.mod_self]
      · refine ⟨⟨by omega, by rw [hmod4, show M - 1 + 1 = 4 * k by omega,
            Nat.mul_mod_right]; decide⟩, fun h ↦ h.2.2.1 ?_⟩
        rw [hmod1, show M - 1 + 1 = M by omega, Nat.mod_self]
  rw [hfilt1, hS,
    Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton,
    show M * m + (2 * i - 2) + 1 = M * m + (2 * i - 1) by omega,
    show M * m + (M - (2 * i - 1) - 1) + 1 = M * (m + 1) - (2 * i - 1) by
      rw [Nat.mul_succ]; omega,
    show M * m + (M - 1) + 1 = M * (m + 1) by rw [Nat.mul_succ]; omega]
  ring

private theorem notTwoModFourProd_eq_ggVProd_mul_ggGordonProd (R : Type*) [CommRing R] {k i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) :
    notTwoModFourProd R = ggVProd R k i * ggGordonProd R k i := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hM : 0 < 4 * k := by omega
  have hdvd : ∀ (P : ℕ → Prop) [DecidablePred P] (m : ℕ), (X : R⟦X⟧) ^ (m + 1) ∣
      (if P (m + 1) then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1) - 1 := fun P _ m ↦ by
    split_ifs
    · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow X (le_refl _))
    · simp
  have h1 := hasProd_block_of_X_pow_dvd (R := R) (M := 4 * k) (hdvd (fun a ↦ a % 4 ≠ 2)) hM
  have h2 :=
    hasProd_block_of_X_pow_dvd (R := R) (M := 4 * k) (hdvd (Nat.Partition.ggModCond k i)) hM
  have hmul := h2.mul (hasProd_ggGordonProd R hi1 hik)
  simp_rw [← prod_block_ggModCond R hi1 hik] at hmul
  exact h1.unique hmul

/-- Specializing `PowerSeries.andrewsGGJ R k i` at `x = 1` yields `Nat.Partition.ggVSeries R k i`
for all `1 ≤ i ≤ k`. -/
theorem map_eval_one_andrewsGGJ_eq_ggVSeries (R : Type*) [CommRing R] {k i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) :
    map (Polynomial.evalRingHom (1 : R)) (andrewsGGJ R k i) = Nat.Partition.ggVSeries R k i := by
  have hev : map (Polynomial.evalRingHom (1 : R)) (andrewsGGJ R k i) =
      ggGordonProd R k i * Nat.Partition.notTwoModFourSeries R := by
    rw [andrewsGGJ_def, mul_assoc, map_mul, map_eval_one_andrewsGGH_eq_ggGordonProd R hi1 hik,
      map_eval_one_qPochInfRatio]
  have hggV : Nat.Partition.ggVSeries R k i * ggVProd R k i = 1 :=
    restricted_series_mul_prod_eq_one R (Nat.Partition.ggModCond k i)
  have hnt2 : Nat.Partition.notTwoModFourSeries R * notTwoModFourProd R = 1 := by
    dsimp only [notTwoModFourProd]
    convert restricted_series_mul_prod_eq_one R (fun a ↦ a % 4 ≠ 2) using 2
    ext n; simp [Nat.Partition.notTwoModFourCount_def, Nat.Partition.notTwoModFour_def]
  calc
    map (Polynomial.evalRingHom (1 : R)) (andrewsGGJ R k i)
        = ggGordonProd R k i * Nat.Partition.notTwoModFourSeries R := hev
    _ = (Nat.Partition.ggVSeries R k i * ggVProd R k i) *
          (ggGordonProd R k i * Nat.Partition.notTwoModFourSeries R) := by rw [hggV, one_mul]
    _ = Nat.Partition.ggVSeries R k i *
          (Nat.Partition.notTwoModFourSeries R * notTwoModFourProd R) := by
          rw [notTwoModFourProd_eq_ggVProd_mul_ggGordonProd R hi1 hik]; ring
    _ = Nat.Partition.ggVSeries R k i := by rw [hnt2, mul_one]

end ProductSpecialization

end PowerSeries

namespace Nat.Partition

/-! ### Part 2: Difference-Condition Side (`ggW`) -/

section DifferenceSide

/-- Göllnitz--Gordon difference-condition predicate on partitions of `n`:
odd parts occur at most once, consecutive parts at distance `k - 1` satisfy `p[j] - p[j+k-1] > 2`
when `p[j]` is even and `≥ 2` when `p[j]` is odd, and at most `i - 1` parts are `≤ 2`. -/
def IsGGPartition (k i : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  IsOddDistinctPart p ∧
  (∀ j : ℕ, (hj : j + (k - 1) < (p.parts.sort (· ≥ ·)).length) →
    let l := p.parts.sort (· ≥ ·)
    if Even l[j] then 2 < l[j] - l[j + (k - 1)] else 2 ≤ l[j] - l[j + (k - 1)]) ∧
  (p.parts.filter (· ≤ 2)).card ≤ i - 1

/-- Definitional characterization of `Nat.Partition.IsGGPartition`. -/
theorem isGGPartition_def (k i : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsGGPartition k i p ↔
      IsOddDistinctPart p ∧
      (∀ j : ℕ, (hj : j + (k - 1) < (p.parts.sort (· ≥ ·)).length) →
        let l := p.parts.sort (· ≥ ·)
        if Even l[j] then 2 < l[j] - l[j + (k - 1)] else 2 ≤ l[j] - l[j + (k - 1)]) ∧
      (p.parts.filter (· ≤ 2)).card ≤ i - 1 :=
  Iff.rfl

/-- Equivalence characterization of `Nat.Partition.IsGGPartition`. -/
@[grind =]
theorem isGGPartition_iff (k i : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsGGPartition k i p ↔
      IsOddDistinctPart p ∧
      (∀ j : ℕ, (hj : j + (k - 1) < (p.parts.sort (· ≥ ·)).length) →
        let l := p.parts.sort (· ≥ ·)
        if Even l[j] then 2 < l[j] - l[j + (k - 1)] else 2 ≤ l[j] - l[j + (k - 1)]) ∧
      (p.parts.filter (· ≤ 2)).card ≤ i - 1 :=
  Iff.rfl

/-- Decidability of `Nat.Partition.IsGGPartition`. -/
instance instDecidableIsGGPartition (k i n : ℕ) (p : Nat.Partition n) :
    Decidable (IsGGPartition k i p) :=
  decidable_of_iff
    (IsOddDistinctPart p ∧
      (∀ j : Fin ((p.parts.sort (· ≥ ·)).length - (k - 1)),
        let l := p.parts.sort (· ≥ ·)
        have hj : j.val + (k - 1) < l.length := by dsimp only [l]; have := j.isLt; omega
        if Even l[j.val] then 2 < l[j.val] - l[j.val + (k - 1)]
        else 2 ≤ l[j.val] - l[j.val + (k - 1)]) ∧
      (p.parts.filter (· ≤ 2)).card ≤ i - 1)
    (by
      rw [isGGPartition_iff]
      refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
        ⟨fun h j hj ↦ h ⟨j, by omega⟩, fun h j ↦ h j.val (by have := j.isLt; omega)⟩)

/-- Finite set of partitions of `n` satisfying `IsGGPartition k i`. -/
@[expose] def ggWPartitions (k i n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (IsGGPartition k i)

/-- Definitional formula for `Nat.Partition.ggWPartitions`. -/
theorem ggWPartitions_def (k i n : ℕ) :
    ggWPartitions k i n = Finset.univ.filter (IsGGPartition k i) :=
  rfl

/-- Membership characterization for `Nat.Partition.ggWPartitions`. -/
@[simp, grind =]
theorem mem_ggWPartitions {k i n : ℕ} {p : Nat.Partition n} :
    p ∈ ggWPartitions k i n ↔ IsGGPartition k i p := by
  simp [ggWPartitions_def]

/-- Finite set of Göllnitz--Gordon partitions of `n` having exactly `m` parts. -/
@[expose] def ggWWithLength (k i m n : ℕ) : Finset (Nat.Partition n) :=
  (ggWPartitions k i n).filter (·.parts.card = m)

/-- Definitional formula for `Nat.Partition.ggWWithLength`. -/
theorem ggWWithLength_def (k i m n : ℕ) :
    ggWWithLength k i m n = (ggWPartitions k i n).filter (·.parts.card = m) :=
  rfl

/-- Membership characterization for `Nat.Partition.ggWWithLength`. -/
@[simp, grind =]
theorem mem_ggWWithLength {k i m n : ℕ} {p : Nat.Partition n} :
    p ∈ ggWWithLength k i m n ↔ IsGGPartition k i p ∧ p.parts.card = m := by
  simp [ggWWithLength_def]

/-- Number of partitions of `n` satisfying `IsGGPartition k i`. -/
@[expose] def ggWCount (k i n : ℕ) : ℕ :=
  (ggWPartitions k i n).card

/-- Definitional formula for `Nat.Partition.ggWCount`. -/
theorem ggWCount_def (k i n : ℕ) : ggWCount k i n = (ggWPartitions k i n).card :=
  rfl

/-- Base case `ggWCount k i 0 = 1`. -/
@[simp]
theorem ggWCount_zero (k i : ℕ) : ggWCount k i 0 = 1 := by
  rw [ggWCount_def]
  exact card_eq_one_zero_agg _ (by
    simp only [mem_ggWPartitions, isGGPartition_iff, isOddDistinctPart_iff,
      partition_zero_parts, Multiset.notMem_zero, IsEmpty.forall_iff, implies_true,
      Multiset.sort_zero, List.length_nil, _root_.not_lt_zero, Multiset.filter_zero,
      Multiset.card_zero, Nat.zero_le, and_self])

/-- Ordinary generating series of `Nat.Partition.ggWCount k i` in `R⟦X⟧`. -/
@[expose] noncomputable def ggWSeries (R : Type*) [Semiring R] (k i : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (ggWCount k i n : R)

/-- Definitional formula for `Nat.Partition.ggWSeries`. -/
theorem ggWSeries_def (R : Type*) [Semiring R] (k i : ℕ) :
    ggWSeries R k i = PowerSeries.mk fun n ↦ (ggWCount k i n : R) :=
  rfl

/-- Coefficient extraction for `Nat.Partition.ggWSeries`. -/
@[simp, grind =]
theorem coeff_ggWSeries (R : Type*) [Semiring R] (k i n : ℕ) :
    (ggWSeries R k i).coeff n = (ggWCount k i n : R) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `Nat.Partition.ggWSeries` is `1`. -/
@[simp]
theorem constantCoeff_ggWSeries (R : Type*) [Semiring R] (k i : ℕ) :
    (ggWSeries R k i).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_ggWSeries, ggWCount_zero, Nat.cast_one]

/-- Ring homomorphisms commute with `Nat.Partition.ggWSeries`. -/
@[simp]
theorem map_ggWSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (k i : ℕ) :
    PowerSeries.map f (ggWSeries R k i) = ggWSeries S k i :=
  PowerSeries.ext fun _ ↦ by simp

/-! #### Sorted-List Gap Helpers and Automatic Small-Part Bounds -/

private def IsGGGap (k : ℕ) (l : List ℕ) : Prop :=
  ∀ j : ℕ, (hj : j + (k - 1) < l.length) →
    if Even l[j] then 2 < l[j] - l[j + (k - 1)] else 2 ≤ l[j] - l[j + (k - 1)]

private theorem length_filter_sort (s : Multiset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((s.sort (· ≥ ·)).filter P).length = (s.filter P).card := by
  have h1 : (((s.sort (· ≥ ·)).filter P : List ℕ) : Multiset ℕ) = s.filter P := by
    rw [← Multiset.filter_coe, Multiset.sort_eq]
  simpa using congrArg Multiset.card h1

private theorem count_ge_two_of_getElem_eq {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} {a : α} {i₁ i₂ : ℕ} (h12 : i₁ < i₂) (hi₂ : i₂ < l.length)
    (h1 : l[i₁] = a) (h2 : l[i₂] = a) : 2 ≤ l.count a := by
  have hc1 : 1 ≤ (l.take (i₁ + 1)).count a :=
    List.count_pos_iff.mpr (List.mem_take_iff_getElem.mpr ⟨i₁, by omega, h1⟩)
  have hc2 : 1 ≤ (l.drop (i₁ + 1)).count a :=
    List.count_pos_iff.mpr (List.mem_drop_iff_getElem.mpr ⟨i₂ - (i₁ + 1), by omega, by
      simp only [show i₁ + 1 + (i₂ - (i₁ + 1)) = i₂ by omega, h2]⟩)
  calc
    2 ≤ (l.take (i₁ + 1)).count a + (l.drop (i₁ + 1)).count a := by omega
    _ = l.count a := by rw [← List.count_append, List.take_append_drop]

private theorem getElem_le_of_card_filter_le {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {B m j : ℕ} (hm : m ≤ (l.filter (· ≤ B)).length) (hjm : l.length - m ≤ j)
    (hj : j < l.length) : l[j] ≤ B := by
  by_contra! hgt
  have hnil : (l.take (j + 1)).filter (· ≤ B) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_take_iff_getElem.mp hx
    have hge : l[j] ≤ l[t] := (eq_or_lt_of_le (show t ≤ j by omega)).elim
      (fun h ↦ by subst h; exact le_rfl)
      (fun hlt ↦ List.pairwise_iff_getElem.mp hl t j (by omega) hj hlt)
    rw [← hxt]; simp only [decide_eq_true_eq]; omega
  have hsp := congrArg (fun s ↦ (s.filter (· ≤ B)).length) (List.take_append_drop (j + 1) l)
  rw [List.filter_append, List.length_append, hnil, List.length_nil, zero_add] at hsp
  have hle : ((l.drop (j + 1)).filter (· ≤ B)).length ≤ (l.drop (j + 1)).length :=
    List.length_filter_le _ _
  rw [List.length_drop] at hle; omega

private theorem lt_getElem_of_card_filter_lt {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {B j : ℕ} (hj : j < l.length) (h : (l.filter (· ≤ B)).length < l.length - j) :
    B < l[j] := by
  by_contra! hle
  have hsub : (l.drop j).filter (· ≤ B) = l.drop j := by
    rw [List.filter_eq_self]; intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_drop_iff_getElem.mp hx
    have hge : l[j + t] ≤ l[j] := (Nat.eq_zero_or_pos t).elim
      (fun h ↦ by subst h; exact le_rfl)
      (fun ht0 ↦ List.pairwise_iff_getElem.mp hl j (j + t) hj (by omega) (by omega))
    rw [← hxt]; exact decide_eq_true (hge.trans hle)
  have hsp := congrArg (fun s ↦ (s.filter (· ≤ B)).length) (List.take_append_drop j l)
  rw [List.filter_append, List.length_append, hsub, List.length_drop] at hsp; omega

private theorem isGGGap_contra_le_four {k : ℕ} {l : List ℕ} (hg : IsGGGap k l) {j : ℕ}
    (hjk : j + (k - 1) < l.length) (hle4 : l[j] ≤ 4) (hge2 : 2 ≤ l[j + (k - 1)])
    (hle_jk : l[j + (k - 1)] ≤ l[j]) : False := by
  have hgap := hg j hjk; split_ifs at hgap with hev
  · omega
  · rcases (by omega : l[j] = 2 ∨ l[j] = 3 ∨ l[j] = 4) with h | h | h
    · exact absurd (h ▸ hev) (by decide)
    · omega
    · exact absurd (h ▸ hev) (by decide)

private theorem getElem_add_le_of_sorted {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {j d : ℕ} (hj : j < l.length) (hjd : j + d < l.length) : l[j + d] ≤ l[j] := by
  rcases eq_or_lt_of_le (show j ≤ j + d by omega) with heq | hlt
  · simp [← heq]
  · exact List.pairwise_iff_getElem.mp hl j (j + d) hj hjd hlt

private theorem card_filter_le_two_le_of_isGGGap {k n : ℕ} (hk : 1 ≤ k) {p : Nat.Partition n}
    (hg : IsGGGap k (p.parts.sort (· ≥ ·))) : (p.parts.filter (· ≤ 2)).card ≤ k - 1 := by
  by_contra! hgt; set l := p.parts.sort (· ≥ ·)
  have hcard : k ≤ (l.filter (· ≤ 2)).length := by rw [length_filter_sort]; omega
  let j := l.length - k
  have hklen : k ≤ l.length := hcard.trans (List.length_filter_le _ _)
  have hj : j < l.length := by omega
  have hjk : j + (k - 1) < l.length := by omega
  have hle2 : l[j] ≤ 2 := getElem_le_of_card_filter_le (Multiset.pairwise_sort p.parts (· ≥ ·))
    hcard (le_refl j) hj
  have := p.parts_pos ((Multiset.mem_sort _).mp (List.getElem_mem hj))
  have := p.parts_pos ((Multiset.mem_sort _).mp (List.getElem_mem hjk))
  have hgap := hg j hjk; split_ifs at hgap <;> omega

private theorem card_filter_le_four_le_of_no_one {k n : ℕ} (hk : 1 ≤ k)
    {p : Nat.Partition n} (hg : IsGGGap k (p.parts.sort (· ≥ ·))) (h1 : 1 ∉ p.parts) :
    (p.parts.filter (· ≤ 4)).card ≤ k - 1 := by
  by_contra! hgt; set l := p.parts.sort (· ≥ ·)
  have hcard : k ≤ (l.filter (· ≤ 4)).length := by rw [length_filter_sort]; omega
  let j := l.length - k
  have hklen : k ≤ l.length := hcard.trans (List.length_filter_le _ _)
  have hj : j < l.length := by omega
  have hjk : j + (k - 1) < l.length := by omega
  have hle4 : l[j] ≤ 4 := getElem_le_of_card_filter_le (Multiset.pairwise_sort p.parts (· ≥ ·))
    hcard (le_refl j) hj
  have hge2 : 2 ≤ l[j + (k - 1)] := by
    have hmem : l[j + (k - 1)] ∈ p.parts := (Multiset.mem_sort _).mp (List.getElem_mem hjk)
    have := p.parts_pos hmem; by_contra! hlt
    exact h1 (by rwa [show l[j + (k - 1)] = 1 by omega] at hmem)
  exact isGGGap_contra_le_four hg hjk hle4 hge2
    (getElem_add_le_of_sorted (Multiset.pairwise_sort p.parts (· ≥ ·)) hj hjk)

private theorem card_filter_le_four_le_of_one {k n : ℕ} (hk : 1 ≤ k)
    {p : Nat.Partition n} (ho : IsOddDistinctPart p) (hg : IsGGGap k (p.parts.sort (· ≥ ·))) :
    (p.parts.filter (· ≤ 4)).card ≤ k := by
  by_contra! hgt; set l := p.parts.sort (· ≥ ·)
  have hcard : k + 1 ≤ (l.filter (· ≤ 4)).length := by rw [length_filter_sort]; omega
  let j := l.length - (k + 1)
  have hklen : k + 1 ≤ l.length := hcard.trans (List.length_filter_le _ _)
  have hj : j < l.length := by omega
  have hjk : j + (k - 1) < l.length := by omega
  have hle4 : l[j] ≤ 4 := getElem_le_of_card_filter_le (Multiset.pairwise_sort p.parts (· ≥ ·))
    hcard (le_refl j) hj
  have hge2 : 2 ≤ l[j + (k - 1)] := by
    have hmem : l[j + (k - 1)] ∈ p.parts := (Multiset.mem_sort _).mp (List.getElem_mem hjk)
    have := p.parts_pos hmem; by_contra! hlt
    have hjk1 : l[j + (k - 1)] = 1 := by omega
    have hltlast : j + (k - 1) < l.length - 1 := by omega
    have hlastlt : l.length - 1 < l.length := by omega
    have hlast_le : l[l.length - 1] ≤ l[j + (k - 1)] :=
      List.pairwise_iff_getElem.mp (Multiset.pairwise_sort p.parts (· ≥ ·))
        (j + (k - 1)) (l.length - 1) hjk hlastlt hltlast
    have := p.parts_pos ((Multiset.mem_sort _).mp (List.getElem_mem (l := l) hlastlt))
    have hc1 : 2 ≤ l.count 1 := count_ge_two_of_getElem_eq hltlast hlastlt hjk1 (by omega)
    have hpc1 : 2 ≤ p.parts.count 1 := by rwa [← Multiset.coe_count 1 l, Multiset.sort_eq] at hc1
    have ho1 := ho 1 (by rw [← hjk1]; exact hmem) (by decide)
    omega
  exact isGGGap_contra_le_four hg hjk hle4 hge2
    (getElem_add_le_of_sorted (Multiset.pairwise_sort p.parts (· ≥ ·)) hj hjk)

private theorem filter_gt_two_add_filter_le_two (s : Multiset ℕ) :
    s.filter (2 < ·) + s.filter (· ≤ 2) = s := by
  simpa [Nat.not_lt] using Multiset.filter_add_not (2 < ·) s

private theorem multiset_sum_add_two_mul_card (s : Multiset ℕ) (hs : ∀ x ∈ s, 2 ≤ x) :
    (s.map (· - 2)).sum + 2 * s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have := hs a (Multiset.mem_cons_self a s)
    have := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons]; omega

private theorem multiset_sum_map_add_two (s : Multiset ℕ) :
    (s.map (· + 2)).sum = s.sum + 2 * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons]; omega

private theorem multiset_map_sub_add_two (s : Multiset ℕ) (hs : ∀ x ∈ s, 2 ≤ x) :
    (s.map (· - 2)).map (· + 2) = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.map_cons,
      ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx), show a - 2 + 2 = a by omega]

private theorem multiset_map_add_sub_two (s : Multiset ℕ) : (s.map (· + 2)).map (· - 2) = s := by
  rw [Multiset.map_map]; simp

private theorem multiset_count_map_sub_two (s : Multiset ℕ) (hs : ∀ x ∈ s, 2 ≤ x) (b : ℕ) :
    (s.map (· - 2)).count b = s.count (b + 2) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have := hs a (Multiset.mem_cons_self a s)
    simp only [Multiset.map_cons, Multiset.count_cons,
      ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)]
    by_cases h : a = b + 2
    · subst h; simp
    · simp [show b ≠ a - 2 by omega, show b + 2 ≠ a by omega]

private theorem multiset_filter_le_two_map_sub_two (s : Multiset ℕ) (hs : ∀ x ∈ s, 2 < x) :
    ((s.map (· - 2)).filter (· ≤ 2)).card = (s.filter (· ≤ 4)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have := hs a (Multiset.mem_cons_self a s)
    have := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.filter_cons]
    split_ifs <;> simp_all [Multiset.card_cons]

private theorem multiset_filter_le_two_map_add_two (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    ((s.map (· + 2)).filter (· ≤ 4)).card = (s.filter (· ≤ 2)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have := hs a (Multiset.mem_cons_self a s)
    have := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.filter_cons]
    split_ifs <;> simp_all [Multiset.card_cons]

private theorem multiset_eq_replicate_one_two {t : Multiset ℕ} (ht : ∀ x ∈ t, x = 1 ∨ x = 2) :
    t = Multiset.replicate (t.count 2) 2 + Multiset.replicate (t.count 1) 1 := by
  ext a; simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases ha1 : a = 1
  · subst ha1; simp
  · by_cases ha2 : a = 2
    · subst ha2; simp
    · simp only [Ne.symm ha1, Ne.symm ha2, ↓reduceIte, add_zero]
      exact Multiset.count_eq_zero.mpr fun ha ↦ by rcases ht a ha with rfl | rfl <;> contradiction

private theorem sort_add_of_lt {s₁ s₂ : Multiset ℕ}
    (h1 : ∀ x ∈ s₁, 2 < x) (h2 : ∀ y ∈ s₂, y ≤ 2) :
    (s₁ + s₂).sort (· ≥ ·) = s₁.sort (· ≥ ·) ++ s₂.sort (· ≥ ·) := by
  have hp : (s₁.sort (· ≥ ·) ++ s₂.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    List.pairwise_append.mpr ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _,
      fun x hx y hy ↦ by
        have := h1 x ((Multiset.mem_sort _).mp hx)
        have := h2 y ((Multiset.mem_sort _).mp hy); omega⟩
  rw [← sort_coe_of_pairwise hp, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq]

private theorem sort_map_of_mono (s : Multiset ℕ) {f : ℕ → ℕ} (hf : ∀ a b, b ≤ a → f b ≤ f a) :
    (s.map f).sort (· ≥ ·) = (s.sort (· ≥ ·)).map f := by
  have hp : ((s.sort (· ≥ ·)).map f).Pairwise (· ≥ ·) :=
    List.pairwise_map.mpr ((Multiset.pairwise_sort s (· ≥ ·)).imp fun {a b} h ↦ hf a b h)
  rw [← sort_coe_of_pairwise hp, ← Multiset.map_coe, Multiset.sort_eq]

private theorem sort_replicate_two_add_one (c2 c1 : ℕ) :
    (Multiset.replicate c2 2 + Multiset.replicate c1 1).sort (· ≥ ·) =
      List.replicate c2 2 ++ List.replicate c1 1 := by
  have hp : (List.replicate c2 2 ++ List.replicate c1 1).Pairwise (· ≥ ·) :=
    List.pairwise_append.mpr ⟨List.pairwise_replicate_of_refl, List.pairwise_replicate_of_refl,
      fun x hx y hy ↦ by rw [List.mem_replicate] at hx hy; omega⟩
  rw [← sort_coe_of_pairwise hp, ← Multiset.coe_add, ← Multiset.coe_replicate,
    ← Multiset.coe_replicate]

private theorem isGGGap_prefix {k : ℕ} {l₁ l₂ : List ℕ} (h : IsGGGap k (l₁ ++ l₂)) :
    IsGGGap k l₁ := fun j hj ↦ by
  have hgap := h j (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left (by omega : j < l₁.length), List.getElem_append_left hj] at hgap

private theorem isGGGap_map_sub_two {k : ℕ} {l : List ℕ} (h : IsGGGap k l)
    (hl : ∀ x ∈ l, 2 ≤ x) : IsGGGap k (l.map (· - 2)) := fun j hj ↦ by
  rw [List.length_map] at hj
  have h1 : 2 ≤ l[j] := hl _ (List.getElem_mem (by omega))
  have h2 : 2 ≤ l[j + (k - 1)] := hl _ (List.getElem_mem hj)
  have hgap := h j hj; simp only [List.getElem_map]
  have hev : Even (l[j] - 2) ↔ Even l[j] := by rw [Nat.even_sub h1]; simp
  simpa [hev, show l[j] - 2 - (l[j + (k - 1)] - 2) = l[j] - l[j + (k - 1)] by omega] using hgap

private theorem isGGGap_map_add_two {k : ℕ} {l : List ℕ} (h : IsGGGap k l) :
    IsGGGap k (l.map (· + 2)) := fun j hj ↦ by
  rw [List.length_map] at hj
  have hgap := h j hj
  simp only [List.getElem_map, Nat.even_add, show Even 2 by decide, iff_true]
  simpa [show l[j] + 2 - (l[j + (k - 1)] + 2) = l[j] - l[j + (k - 1)] by omega] using hgap

private theorem isGGGap_append_small {k : ℕ} {l₁ : List ℕ} (hl₁_pw : l₁.Pairwise (· ≥ ·))
    (hl₁_ge : ∀ x ∈ l₁, 3 ≤ x) (hgap₁ : IsGGGap k l₁) {c2 c1 : ℕ} (hc1 : c1 ≤ 1)
    (hc_le : c2 + c1 ≤ k - 1) (hfilt : (l₁.filter (· ≤ 4)).length ≤ k - 1 - c2) :
    IsGGGap k (l₁ ++ (List.replicate c2 2 ++ List.replicate c1 1)) := by
  set l₂ := List.replicate c2 2 ++ List.replicate c1 1
  have hl₂_len : l₂.length = c2 + c1 := by simp [l₂]
  intro j hj; rw [List.length_append, hl₂_len] at hj
  have hj1 : j < l₁.length := by omega
  rw [List.getElem_append_left hj1]
  by_cases hsplit : j + (k - 1) < l₁.length
  · rw [List.getElem_append_left hsplit]; exact hgap₁ j hsplit
  · have hlen2 : l₁.length ≤ j + (k - 1) := Nat.le_of_not_lt hsplit
    set t := j + (k - 1) - l₁.length
    rw [List.getElem_append_right hlen2]
    have hge3 : 3 ≤ l₁[j] := hl₁_ge _ (List.getElem_mem hj1)
    by_cases htc2 : t < c2
    · have hl2t : l₂[t] = 2 := by
        dsimp only [l₂]
        rw [List.getElem_append_left (by simpa using htc2), List.getElem_replicate]
      have hgt4 : 4 < l₁[j] := lt_getElem_of_card_filter_lt hl₁_pw hj1 (by omega)
      rw [hl2t]; split_ifs <;> omega
    · have hl2t : l₂[t] = 1 := by
        dsimp only [l₂]; rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt htc2)]
        have : t = c2 := by omega
        have : c1 = 1 := by omega
        simp_all
      rw [hl2t]; split_ifs with hev
      · have hne3 : l₁[j] ≠ 3 := fun h3 ↦ absurd (h3 ▸ hev) (by decide)
        omega
      · omega

private theorem card_filter_le_four_of_filter_le_two_zero {k n : ℕ} (hk : 1 ≤ k)
    {p : Nat.Partition n} (hg : IsGGGap k (p.parts.sort (· ≥ ·)))
    (hz : p.parts.filter (· ≤ 2) = 0) : (p.parts.filter (· ≤ 4)).card ≤ k - 1 := by
  have hgt2 : ∀ x ∈ p.parts, 2 < x := fun x hx ↦ by
    by_contra! hle
    have hmem : x ∈ p.parts.filter (· ≤ 2) := Multiset.mem_filter.mpr ⟨hx, hle⟩
    rw [hz] at hmem; exact Multiset.notMem_zero x hmem
  let q : Nat.Partition ((p.parts.map (· - 2)).sum) := ⟨p.parts.map (· - 2), fun {y} hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy; have := hgt2 x hx; omega, rfl⟩
  have hgq : IsGGGap k (q.parts.sort (· ≥ ·)) := by
    change IsGGGap k ((p.parts.map (· - 2)).sort (· ≥ ·))
    rw [sort_map_of_mono _ fun _ _ h ↦ by omega]
    exact isGGGap_map_sub_two hg fun x hx ↦ by have := hgt2 x ((Multiset.mem_sort _).mp hx); omega
  have hle : (q.parts.filter (· ≤ 2)).card ≤ k - 1 := card_filter_le_two_le_of_isGGGap hk hgq
  change ((p.parts.map (· - 2)).filter (· ≤ 2)).card ≤ k - 1 at hle
  rwa [multiset_filter_le_two_map_sub_two p.parts hgt2] at hle

private theorem card_ggWWithLength_filter_small_eq
    {k i m n : ℕ} (small : Multiset ℕ) (hsmall_mem : ∀ x ∈ small, x = 1 ∨ x = 2)
    (hsmall_c1 : small.count 1 ≤ 1) (hsmall_card : small.card ≤ i - 1)
    (hsmall_k : small.card ≤ k - 1) {i' : ℕ}
    (hbound_fwd : ∀ p ∈ ggWWithLength k i m n, p.parts.filter (· ≤ 2) = small →
      (p.parts.filter (· ≤ 4)).card - small.card ≤ i' - 1)
    (hi'_le : i' - 1 ≤ k - 1 - small.count 2) :
    ((ggWWithLength k i m n).filter (fun p ↦ p.parts.filter (· ≤ 2) = small)).card =
      if small.card ≤ m ∧ 2 * (m - small.card) + small.sum ≤ n then
        (ggWWithLength k i' (m - small.card) (n - (2 * (m - small.card) + small.sum))).card
      else 0 := by
  have hsmall_le2 : ∀ y ∈ small, y ≤ 2 := fun y hy ↦ by
    rcases hsmall_mem y hy with rfl | rfl <;> omega
  have hsmall_pos : ∀ y ∈ small, 0 < y := fun y hy ↦ by
    rcases hsmall_mem y hy with rfl | rfl <;> omega
  have hsmall_le4 : small.filter (· ≤ 4) = small :=
    Multiset.filter_eq_self.mpr fun y hy ↦ by have := hsmall_le2 y hy; simp; omega
  have hpart_info : ∀ {p : Nat.Partition n}, p ∈ ggWWithLength k i m n →
      p.parts.filter (· ≤ 2) = small →
      small.card ≤ m ∧ 2 * (m - small.card) + small.sum ≤ n ∧
        (p.parts.filter (2 < ·)).card = m - small.card ∧
        ((p.parts.filter (2 < ·)).map (· - 2)).sum =
          n - (2 * (m - small.card) + small.sum) := by
    intro p hp hs; rw [mem_ggWWithLength] at hp
    have hsplit := filter_gt_two_add_filter_le_two p.parts; rw [hs] at hsplit
    have hcard_eq := congrArg Multiset.card hsplit; simp [hp.2] at hcard_eq
    have hsum_eq := congrArg Multiset.sum hsplit; simp [p.parts_sum] at hsum_eq
    have hsub := multiset_sum_add_two_mul_card (p.parts.filter (2 < ·))
      fun x hx ↦ by have := (Multiset.mem_filter.mp hx).2; omega
    exact ⟨by omega, by omega, by omega, by omega⟩
  split_ifs with hcond
  · refine Finset.card_bij
      (fun p hp ↦
        have hp' := Finset.mem_filter.mp hp
        ⟨(p.parts.filter (2 < ·)).map (· - 2),
          fun {y} hy ↦ by
            obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
            have := (Multiset.mem_filter.mp hx).2; omega,
          (hpart_info hp'.1 hp'.2).2.2.2⟩)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
    · have hp' := Finset.mem_filter.mp hp
      have hi := hpart_info hp'.1 hp'.2
      have hgg := (mem_ggWWithLength.mp hp'.1).1
      rw [mem_ggWWithLength, isGGPartition_iff]
      have hbig_gt2 : ∀ x ∈ p.parts.filter (2 < ·), 2 < x := fun x hx ↦
        (Multiset.mem_filter.mp hx).2
      have hparts_eq : p.parts.filter (2 < ·) + small = p.parts := by
        simpa [hp'.2] using filter_gt_two_add_filter_le_two p.parts
      refine ⟨⟨?_, ?_, ?_⟩, by simpa using hi.2.2.1⟩
      · intro b hb hodd
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hb
        have hx2 := hbig_gt2 x hx
        have hxsub : x - 2 + 2 = x := by omega
        have hodd_x : Odd x := by rw [← hxsub, Nat.odd_add]; simpa using hodd
        rw [multiset_count_map_sub_two _ fun y hy ↦ (hbig_gt2 y hy).le, hxsub]
        exact (Multiset.count_le_of_le _ (Multiset.filter_le _ _)).trans
          (hgg.1 x (Multiset.mem_filter.mp hx).1 hodd_x)
      · have hgap_app : IsGGGap k ((p.parts.filter (2 < ·)).sort (· ≥ ·) ++
            small.sort (· ≥ ·)) := by
          rw [← sort_add_of_lt hbig_gt2 hsmall_le2, hparts_eq]; exact hgg.2.1
        change IsGGGap k (((p.parts.filter (2 < ·)).map (· - 2)).sort (· ≥ ·))
        rw [sort_map_of_mono _ fun _ _ h ↦ by omega]
        exact isGGGap_map_sub_two (isGGGap_prefix hgap_app)
          fun x hx ↦ by have := hbig_gt2 x ((Multiset.mem_sort _).mp hx); omega
      · change (((p.parts.filter (2 < ·)).map (· - 2)).filter (· ≤ 2)).card ≤ i' - 1
        rw [multiset_filter_le_two_map_sub_two _ hbig_gt2]
        have hf4 : (p.parts.filter (· ≤ 4)).card =
            ((p.parts.filter (2 < ·)).filter (· ≤ 4)).card + small.card := by
          have := congrArg (fun s ↦ (s.filter (· ≤ 4)).card) hparts_eq
          simpa [Multiset.filter_add, hsmall_le4] using this.symm
        have := hbound_fwd p hp'.1 hp'.2; omega
    · have hp₁' := Finset.mem_filter.mp hp₁; have hp₂' := Finset.mem_filter.mp hp₂
      have hmap : (p₁.parts.filter (2 < ·)).map (· - 2) =
          (p₂.parts.filter (2 < ·)).map (· - 2) := congrArg Nat.Partition.parts heq
      have hbig_eq : p₁.parts.filter (2 < ·) = p₂.parts.filter (2 < ·) := by
        rw [← multiset_map_sub_add_two _ (fun x hx ↦ Nat.le_of_lt (Multiset.mem_filter.mp hx).2),
          ← multiset_map_sub_add_two (p₂.parts.filter (2 < ·))
            (fun x hx ↦ Nat.le_of_lt (Multiset.mem_filter.mp hx).2), hmap]
      ext1; rw [← filter_gt_two_add_filter_le_two p₁.parts,
        ← filter_gt_two_add_filter_le_two p₂.parts, hbig_eq, hp₁'.2, hp₂'.2]
    · rw [mem_ggWWithLength, isGGPartition_iff] at hq
      let p : Nat.Partition n :=
        ⟨q.parts.map (· + 2) + small,
          fun {a} ha ↦ (Multiset.mem_add.mp ha).elim
            (fun hm ↦ by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hm; omega)
            (fun hm ↦ hsmall_pos a hm),
          by rw [Multiset.sum_add, multiset_sum_map_add_two, q.parts_sum, hq.2]; omega⟩
      have hfilt2 : p.parts.filter (· ≤ 2) = small := by
        have hfz : (q.parts.map (· + 2)).filter (· ≤ 2) = 0 :=
          Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ by
            obtain ⟨hm, hle⟩ := Multiset.mem_filter.mp ha
            obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hm; have := q.parts_pos hy; omega
        dsimp only [p]; rw [Multiset.filter_add, hfz, zero_add,
          Multiset.filter_eq_self.mpr fun a ha ↦ by have := hsmall_le2 a ha; simp; omega]
      refine ⟨p, Finset.mem_filter.mpr ⟨mem_ggWWithLength.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩, hfilt2⟩, ?_⟩
      · intro a ha hodd; have := p.parts_pos ha; dsimp only [p] at ha ⊢
        rcases (by omega : a = 1 ∨ a = 2 ∨ 2 < a) with rfl | rfl | ha2
        · have h0 : (q.parts.map (· + 2)).count 1 = 0 := Multiset.count_eq_zero.mpr fun hm ↦ by
            obtain ⟨_, _, hy⟩ := Multiset.mem_map.mp hm; omega
          rw [Multiset.count_add, h0, zero_add]; exact hsmall_c1
        · exact absurd hodd (by decide)
        · have hs0 : small.count a = 0 :=
            Multiset.count_eq_zero.mpr fun hm ↦ by have := hsmall_le2 a hm; omega
          have ha_eq : a = (a - 2) + 2 := by omega
          rw [Multiset.count_add, hs0, add_zero, ha_eq,
            Multiset.count_map_eq_count' (· + 2) q.parts (fun _ _ h ↦ Nat.add_right_cancel h)]
          have haq : a - 2 ∈ q.parts := (Multiset.mem_add.mp ha).elim
            (fun hm ↦ by
              obtain ⟨y, hy, hy'⟩ := Multiset.mem_map.mp hm; rwa [show a - 2 = y by omega])
            (fun hm ↦ by exfalso; have := hsmall_le2 a hm; omega)
          exact hq.1.1 (a - 2) haq (by
            have : Odd ((a - 2) + 2) := by rwa [← ha_eq]
            simpa [Nat.odd_add] using this)
      · have hsm_eq := multiset_eq_replicate_one_two hsmall_mem
        have hsm_card : small.card = small.count 2 + small.count 1 := by
          simpa [Multiset.card_add, Multiset.card_replicate] using congrArg Multiset.card hsm_eq
        have hgt2 : ∀ x ∈ q.parts.map (· + 2), 2 < x := fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx; have := q.parts_pos hy; omega
        have hsort_sm : small.sort (· ≥ ·) =
            List.replicate (small.count 2) 2 ++ List.replicate (small.count 1) 1 := by
          rw [← sort_replicate_two_add_one, ← hsm_eq]
        change IsGGGap k ((q.parts.map (· + 2) + small).sort (· ≥ ·))
        rw [sort_add_of_lt hgt2 hsmall_le2, sort_map_of_mono _ fun _ _ h ↦ by omega, hsort_sm]
        refine isGGGap_append_small
          (List.pairwise_map.mpr ((Multiset.pairwise_sort _ _).imp fun {a b} h ↦ by omega))
          (fun x hx ↦ by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            have := q.parts_pos ((Multiset.mem_sort _).mp hy); omega)
          (isGGGap_map_add_two hq.1.2.1) hsmall_c1 (by omega) ?_
        rw [← sort_map_of_mono _ fun _ _ h ↦ by omega, length_filter_sort,
          multiset_filter_le_two_map_add_two q.parts (fun _ hx ↦ q.parts_pos hx)]
        exact hq.1.2.2.trans hi'_le
      · rw [hfilt2]; exact hsmall_card
      · dsimp only [p]; rw [Multiset.card_add, Multiset.card_map, hq.2]; omega
      · ext1; dsimp only [p]
        have h1 : (q.parts.map (· + 2)).filter (2 < ·) = q.parts.map (· + 2) :=
          Multiset.filter_eq_self.mpr fun a ha ↦ by
            obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ha; have := q.parts_pos hy; simp; omega
        have h2 : small.filter (2 < ·) = 0 :=
          Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ by
            obtain ⟨hm, hlt⟩ := Multiset.mem_filter.mp ha; have := hsmall_le2 a hm; omega
        rw [Multiset.filter_add, h1, h2, add_zero, multiset_map_add_sub_two]
  · exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      have hp' := Finset.mem_filter.mp hp
      have hi := hpart_info hp'.1 hp'.2
      hcond ⟨hi.1, hi.2.1⟩)

private theorem card_ggWWithLength_congr {k i m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) :
    (ggWWithLength k i m₁ n₁).card = (ggWWithLength k i m₂ n₂).card := by
  subst hm hn; rfl

/-- Boundary recurrence for `Nat.Partition.ggWWithLength` at `i = 1`: subtracting `2` from every
part gives a bijection with `ggWWithLength k k m (n - 2 * m)` whenever `2 * m ≤ n`. -/
theorem card_ggWWithLength_one {k : ℕ} (hk : 1 ≤ k) (m n : ℕ) :
    (ggWWithLength k 1 m n).card =
      if 2 * m ≤ n then (ggWWithLength k k m (n - 2 * m)).card else 0 := by
  have hfilt : (ggWWithLength k 1 m n).filter (fun p ↦ p.parts.filter (· ≤ 2) = 0) =
      ggWWithLength k 1 m n := Finset.filter_eq_self.mpr fun p hp ↦ by
    have hle := (mem_ggWWithLength.mp hp).1.2.2
    rw [Nat.sub_self, Nat.le_zero, Multiset.card_eq_zero] at hle; exact hle
  rw [← hfilt, card_ggWWithLength_filter_small_eq (i' := k) 0 (fun _ hx ↦ by simp at hx)
    (by simp) (by simp) (by simp)
    (fun p hp hz ↦ by
      simpa using card_filter_le_four_of_filter_le_two_zero hk (mem_ggWWithLength.mp hp).1.2.1 hz)
    (by simp)]
  simp

/-- Coupled recurrence for `Nat.Partition.ggWWithLength` when `2 ≤ i ≤ k`: splitting off
partitions having `i - 1` parts `≤ 2` according to whether `1 ∈ p.parts`. -/
theorem card_ggWWithLength_sub_pred {k i : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k) (m n : ℕ) :
    (ggWWithLength k i m n).card =
      (ggWWithLength k (i - 1) m n).card +
        (if i - 1 ≤ m ∧ 2 * m ≤ n then
          (ggWWithLength k (k - i + 1) (m - (i - 1)) (n - 2 * m)).card else 0) +
        (if i - 1 ≤ m ∧ 2 * m - 1 ≤ n then
          (ggWWithLength k (k - i + 2) (m - (i - 1)) (n - (2 * m - 1))).card else 0) := by
  have hsub : ggWWithLength k (i - 1) m n ⊆ ggWWithLength k i m n := fun p hp ↦ by
    rw [mem_ggWWithLength, isGGPartition_iff] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.1, hp.1.2.2.trans (by omega)⟩, hp.2⟩
  set S := (ggWWithLength k i m n).filter (fun p ↦ (p.parts.filter (· ≤ 2)).card = i - 1)
  have hsplit1 : (ggWWithLength k i m n).card = (ggWWithLength k (i - 1) m n).card + S.card := by
    have hu := Finset.card_sdiff_add_card_eq_card hsub
    have hsdiff : ggWWithLength k i m n \ ggWWithLength k (i - 1) m n = S := by
      ext p
      simp only [S, Finset.mem_sdiff, Finset.mem_filter, mem_ggWWithLength, isGGPartition_iff]
      exact ⟨fun ⟨⟨⟨ho, hg, hc⟩, hm⟩, hnot⟩ ↦
          ⟨⟨⟨ho, hg, hc⟩, hm⟩, by by_contra! hne; exact hnot ⟨⟨ho, hg, by omega⟩, hm⟩⟩,
        fun ⟨⟨⟨ho, hg, hc⟩, hm⟩, heq⟩ ↦ ⟨⟨⟨ho, hg, hc⟩, hm⟩, fun ⟨⟨_, _, hle⟩, _⟩ ↦ by omega⟩⟩
    rw [hsdiff] at hu; omega
  have hsplit2 : S.card =
      (S.filter (fun p ↦ 1 ∉ p.parts)).card + (S.filter (fun p ↦ 1 ∈ p.parts)).card := by
    simpa [add_comm] using
      (Finset.card_filter_add_card_filter_not (s := S) (p := fun p ↦ 1 ∈ p.parts)).symm
  have hno1 : S.filter (fun p ↦ 1 ∉ p.parts) = (ggWWithLength k i m n).filter
      (fun p ↦ p.parts.filter (· ≤ 2) = Multiset.replicate (i - 1) 2) := by
    ext p; simp only [S, Finset.mem_filter, mem_ggWWithLength]
    refine ⟨fun ⟨⟨hp, hc⟩, h1⟩ ↦ ⟨hp, Multiset.eq_replicate.mpr ⟨hc, fun x hx ↦ ?_⟩⟩,
      fun ⟨hp, hrep⟩ ↦ ⟨⟨hp, by rw [hrep, Multiset.card_replicate]⟩, fun h1 ↦ ?_⟩⟩
    · obtain ⟨hxp, _⟩ := Multiset.mem_filter.mp hx; have := p.parts_pos hxp
      rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl <;> [exact absurd hxp h1; rfl]
    · have hm : 1 ∈ p.parts.filter (· ≤ 2) := Multiset.mem_filter.mpr ⟨h1, by decide⟩
      rw [hrep, Multiset.mem_replicate] at hm; omega
  have hyes1 : S.filter (fun p ↦ 1 ∈ p.parts) = (ggWWithLength k i m n).filter
      (fun p ↦ p.parts.filter (· ≤ 2) = Multiset.replicate (i - 2) 2 + {1}) := by
    ext p; simp only [S, Finset.mem_filter, mem_ggWWithLength]
    constructor
    · rintro ⟨⟨hp, hc⟩, h1⟩; refine ⟨hp, ?_⟩
      have heq := multiset_eq_replicate_one_two (t := p.parts.filter (· ≤ 2)) fun x hx ↦ by
        have := p.parts_pos (Multiset.mem_filter.mp hx).1
        have := (Multiset.mem_filter.mp hx).2; omega
      have hc1 : (p.parts.filter (· ≤ 2)).count 1 = 1 := by
        rw [Multiset.count_filter, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 1 ≤ 2) h)]
        have := Multiset.count_pos.mpr h1; have := hp.1.1 1 h1 (by decide); omega
      have hc2 : (p.parts.filter (· ≤ 2)).count 2 = i - 2 := by
        have := congrArg Multiset.card heq
        simp only [hc, Multiset.card_add, Multiset.card_replicate, hc1] at this; omega
      simpa [hc1, hc2] using heq
    · rintro ⟨hp, hrep⟩
      refine ⟨⟨hp, by rw [hrep, Multiset.card_add, Multiset.card_replicate,
        Multiset.card_singleton]; omega⟩, ?_⟩
      exact (Multiset.mem_filter.mp (by rw [hrep]; simp : 1 ∈ p.parts.filter (· ≤ 2))).1
  have hterm1 : (S.filter (fun p ↦ 1 ∉ p.parts)).card =
      if i - 1 ≤ m ∧ 2 * m ≤ n then
        (ggWWithLength k (k - i + 1) (m - (i - 1)) (n - 2 * m)).card else 0 := by
    rw [hno1, card_ggWWithLength_filter_small_eq (i' := k - i + 1) (Multiset.replicate (i - 1) 2)
      (fun x hx ↦ Or.inr (Multiset.mem_replicate.mp hx).2)
      (by rw [Multiset.count_replicate]; split_ifs <;> omega) (by simp) (by simp; omega)
      (fun p hp hs ↦ by
        have h1 : 1 ∉ p.parts := fun h1m ↦ by
          have hm : 1 ∈ p.parts.filter (· ≤ 2) := Multiset.mem_filter.mpr ⟨h1m, by decide⟩
          rw [hs, Multiset.mem_replicate] at hm; omega
        have hb := card_filter_le_four_le_of_no_one (by omega) (mem_ggWWithLength.mp hp).1.2.1 h1
        rw [Multiset.card_replicate]; omega)
      (by simp only [Multiset.count_replicate_self]; omega)]
    have hc : (Multiset.replicate (i - 1) 2).card = i - 1 := Multiset.card_replicate _ _
    have hs : (Multiset.replicate (i - 1) 2).sum = (i - 1) * 2 := by simp
    simp only [hc, hs]
    split_ifs <;> [exact card_ggWWithLength_congr rfl (by rw [hc, hs]; omega);
      (exfalso; omega); (exfalso; omega); rfl]
  have hterm2 : (S.filter (fun p ↦ 1 ∈ p.parts)).card =
      if i - 1 ≤ m ∧ 2 * m - 1 ≤ n then
        (ggWWithLength k (k - i + 2) (m - (i - 1)) (n - (2 * m - 1))).card else 0 := by
    rw [hyes1, card_ggWWithLength_filter_small_eq (i' := k - i + 2)
      (Multiset.replicate (i - 2) 2 + {1})
      (fun x hx ↦ (Multiset.mem_add.mp hx).elim
        (fun h2 ↦ Or.inr (Multiset.mem_replicate.mp h2).2)
        (fun h1 ↦ Or.inl (Multiset.mem_singleton.mp h1)))
      (by rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton]
          split_ifs <;> omega)
      (by simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]; omega)
      (by simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]; omega)
      (fun p hp _ ↦ by
        have hg := (mem_ggWWithLength.mp hp).1
        have hb := card_filter_le_four_le_of_one (by omega) hg.1 hg.2.1
        simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]; omega)
      (by rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_singleton]
          simp; omega)]
    have hc : (Multiset.replicate (i - 2) 2 + {1} : Multiset ℕ).card = i - 1 := by simp; omega
    have hs : (Multiset.replicate (i - 2) 2 + {1} : Multiset ℕ).sum = 2 * i - 3 := by simp; omega
    simp only [hc, hs]
    split_ifs <;> [exact card_ggWWithLength_congr rfl (by rw [hc, hs]; omega);
      (exfalso; omega); (exfalso; omega); rfl]
  omega

end DifferenceSide

end Nat.Partition

namespace PowerSeries

section BivariateCorrespondence

private theorem coeff_coeff_C_X_pow_mul_X_pow_shiftXQ2 (R : Type*) [CommRing R] (a b m n : ℕ)
    (f : (Polynomial R)⟦X⟧) :
    (coeff n (C (Polynomial.X : Polynomial R) ^ a * (X : (Polynomial R)⟦X⟧) ^ b *
        shiftXQ2 R f)).coeff m =
      if b ≤ n ∧ a ≤ m ∧ 2 * (m - a) ≤ n - b then
        (coeff (n - b - 2 * (m - a)) f).coeff (m - a)
      else 0 := by
  rw [← map_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hb : b ≤ n
  · by_cases ha : a ≤ m
    · simp only [hb, ha, true_and, ↓reduceIte, Polynomial.coeff_X_pow_mul', coeff_coeff_shiftXQ2]
    · simp [hb, ha, Polynomial.coeff_X_pow_mul']
  · simp [hb]

/-- Exact bivariate coefficient identity matching `PowerSeries.andrewsGGJ R k i` at `x^m q^n`
with `(Nat.Partition.ggWWithLength k i m n).card` for all `1 ≤ i ≤ k`. -/
theorem coeff_coeff_andrewsGGJ (R : Type*) [CommRing R] {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (m n : ℕ) :
    (coeff n (andrewsGGJ R k i)).coeff m =
      ((Nat.Partition.ggWWithLength k i m n).card : R) := by
  induction n using Nat.strong_induction_on generalizing i m with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_eq_constantCoeff, constantCoeff_andrewsGGJ, Polynomial.coeff_one]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [↓reduceIte]
        have hdef : (default : Nat.Partition 0) ∈ Nat.Partition.ggWWithLength k i 0 0 := by
          simp [Nat.Partition.mem_ggWWithLength, Nat.Partition.isGGPartition_iff,
            Nat.Partition.isOddDistinctPart_iff]
        rw [card_eq_one_zero_agg _ hdef, Nat.cast_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
        have hempty : Nat.Partition.ggWWithLength k i m 0 = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
            have h0 := (Nat.Partition.mem_ggWWithLength.mp hp).2
            rw [Subsingleton.elim p default, Nat.Partition.partition_zero_parts,
              Multiset.card_zero] at h0; omega
        rw [hempty, Finset.card_empty, Nat.cast_zero]
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · have h0 : coeff n (map (Polynomial.evalRingHom (0 : R)) (andrewsGGJ R k i)) =
            (coeff n (andrewsGGJ R k i)).coeff 0 := by
          rw [coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_zero_eq_eval_zero]
        rw [← h0, map_eval_zero_andrewsGGJ R hi1 hik, coeff_one,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne')]
        have hempty : Nat.Partition.ggWWithLength k i 0 n = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
            have hcard := (Nat.Partition.mem_ggWWithLength.mp hp).2
            rw [Multiset.card_eq_zero] at hcard
            have hsum := p.parts_sum; rw [hcard, Multiset.sum_zero] at hsum; omega
        rw [hempty, Finset.card_empty, Nat.cast_zero]
      · induction i, hi1 using Nat.le_induction with
        | base =>
          have hk : 1 ≤ k := hik
          rw [andrewsGGJ_one_eq R hk, coeff_coeff_shiftXQ2,
            Nat.Partition.card_ggWWithLength_one hk]
          split_ifs with h2m
          · exact ih (n - 2 * m) (by omega) hk (le_refl k) m
          · simp
        | succ i hi1' ihi =>
          have hi2 : 2 ≤ i + 1 := by omega
          have hsub := andrewsGGJ_sub_pred R hi2 hik
          rw [show (i + 1) - 1 = i from rfl] at hsub
          have hdecomp : andrewsGGJ R k (i + 1) =
              andrewsGGJ R k i + (andrewsGGJ R k (i + 1) - andrewsGGJ R k i) := by ring
          rw [hdecomp, map_add, Polynomial.coeff_add, ihi (by omega), hsub, map_add,
            Polynomial.coeff_add, coeff_coeff_C_X_pow_mul_X_pow_shiftXQ2,
            coeff_coeff_C_X_pow_mul_X_pow_shiftXQ2,
            Nat.Partition.card_ggWWithLength_sub_pred hi2 hik m n, Nat.cast_add, Nat.cast_add,
            show (i + 1) - 1 = i from rfl]
          have hc1 : (2 * (i + 1) - 2 ≤ n ∧ i ≤ m ∧ 2 * (m - i) ≤ n - (2 * (i + 1) - 2)) ↔
              (i ≤ m ∧ 2 * m ≤ n) := by omega
          have hc2 : (2 * (i + 1) - 3 ≤ n ∧ i ≤ m ∧ 2 * (m - i) ≤ n - (2 * (i + 1) - 3)) ↔
              (i ≤ m ∧ 2 * m - 1 ≤ n) := by omega
          simp only [hc1, hc2]
          split_ifs with h1 h2
          · rw [show n - (2 * (i + 1) - 2) - 2 * (m - i) = n - 2 * m by omega,
              show n - (2 * (i + 1) - 3) - 2 * (m - i) = n - (2 * m - 1) by omega,
              ih (n - 2 * m) (by omega) (by omega) (by omega) (m - i),
              ih (n - (2 * m - 1)) (by omega) (by omega) (by omega) (m - i)]; ring
          · rw [show n - (2 * (i + 1) - 2) - 2 * (m - i) = n - 2 * m by omega,
              ih (n - 2 * m) (by omega) (by omega) (by omega) (m - i)]; simp
          · rw [show n - (2 * (i + 1) - 3) - 2 * (m - i) = n - (2 * m - 1) by omega,
              ih (n - (2 * m - 1)) (by omega) (by omega) (by omega) (m - i)]; simp
          · simp

/-- Specializing `PowerSeries.andrewsGGJ R k i` at `x = 1` yields `Nat.Partition.ggWSeries R k i`
for all `1 ≤ i ≤ k`. -/
theorem map_eval_one_andrewsGGJ_eq_ggWSeries (R : Type*) [CommRing R] {k i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) :
    map (Polynomial.evalRingHom (1 : R)) (andrewsGGJ R k i) =
      Nat.Partition.ggWSeries R k i := by
  ext n
  rw [coeff_map, Polynomial.coe_evalRingHom, Nat.Partition.coeff_ggWSeries,
    Nat.Partition.ggWCount_def]
  have hdeg : (coeff n (andrewsGGJ R k i)).natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_coeff_andrewsGGJ R hi1 hik m n]
    have hempty : Nat.Partition.ggWWithLength k i m n = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        have hc := (Nat.Partition.mem_ggWWithLength.mp hp).2
        have := Nat.Partition.card_parts_le p; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  simp_rw [one_pow, mul_one, coeff_coeff_andrewsGGJ R hi1 hik _ n, ← Nat.cast_sum]
  congr 1; symm
  refine Finset.card_eq_sum_card_fiberwise (f := fun p : Nat.Partition n ↦ p.parts.card)
    (s := Nat.Partition.ggWPartitions k i n) (t := Finset.range (n + 1)) fun p _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.Partition.card_parts_le p))

end BivariateCorrespondence

/-! ### Part 3: Andrews--Göllnitz--Gordon Partition Theorem and Witnesses -/

section MainTheorems

/-- **Andrews's generalized Göllnitz--Gordon theorem (generating-series form)** over any
commutative ring `R` and all `1 ≤ i ≤ k`: the congruence-restricted series `ggVSeries R k i`
equals the difference-condition series `ggWSeries R k i`. -/
theorem ggVSeries_eq_ggWSeries (R : Type*) [CommRing R] {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    Nat.Partition.ggVSeries R k i = Nat.Partition.ggWSeries R k i :=
  (map_eval_one_andrewsGGJ_eq_ggVSeries R hi1 hik).symm.trans
    (map_eval_one_andrewsGGJ_eq_ggWSeries R hi1 hik)

end MainTheorems

end PowerSeries

namespace Nat.Partition

/-- **Andrews's generalized Göllnitz--Gordon partition theorem**: for all `1 ≤ i ≤ k` and `n`,
the number of partitions of `n` into parts `j ≢ 2 (mod 4)` and `j ≢ 0, ±(2i-1) (mod 4k)` equals
the number of partitions of `n` with odd parts distinct, `p_j - p_{j+k-1} ≥ 2` (and `> 2` when
`p_j` is even), and at most `i - 1` parts `≤ 2`. -/
theorem ggVCount_eq_ggWCount {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (n : ℕ) :
    ggVCount k i n = ggWCount k i n := by
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.ggVSeries_eq_ggWSeries ℤ hi1 hik)
  simp only [coeff_ggVSeries, coeff_ggWSeries] at h
  exact Nat.cast_injective h

/-! #### Non-Vacuity Witnesses -/

/-- Positive and negative congruence witnesses for `Nat.Partition.ggModCond 2 2`. -/
theorem ggModCond_witness :
    ggModCond 2 2 1 ∧ ggModCond 2 2 4 ∧ ¬ ggModCond 2 2 2 ∧ ¬ ggModCond 2 2 3 := by
  decide

/-- Positive and negative witnesses for `Nat.Partition.IsGGPartition 2 2` on partitions of `4`. -/
theorem exists_isGGPartition_and_not :
    (∃ p : Nat.Partition 4, IsGGPartition 2 2 p) ∧
      (∃ q : Nat.Partition 4, ¬ IsGGPartition 2 2 q) := by
  let p : Nat.Partition 4 := ⟨{4}, by simp, by simp⟩
  let q : Nat.Partition 4 := ⟨Multiset.replicate 2 2, by simp, by simp⟩
  refine ⟨⟨p, ?_⟩, ⟨q, ?_⟩⟩
  · rw [isGGPartition_iff, isOddDistinctPart_iff]
    refine ⟨fun a ha _ ↦ by
        change a ∈ ({4} : Multiset ℕ) at ha; rw [Multiset.mem_singleton] at ha; subst ha; decide,
      fun j hj ↦ by
        have hlen : (p.parts.sort (· ≥ ·)).length = 1 := by simp [p]
        exact absurd hj (by omega),
      by dsimp [p]; decide⟩
  · intro hq; rw [isGGPartition_iff] at hq
    have hc : (q.parts.filter (· ≤ 2)).card = 2 := by dsimp [q]; decide
    have := hq.2.2; omega

end Nat.Partition

namespace PowerSeries

private theorem partition_eq_singleton_of_mem {n k : ℕ} {p : Nat.Partition n} (hk : k ∈ p.parts)
    (hsum : n = k) : p.parts = {k} := by
  subst n
  have hle : ({k} : Multiset ℕ) ≤ p.parts := Multiset.singleton_le.mpr hk
  have hz : p.parts - {k} = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ by
    have := p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
    have := Multiset.le_sum_of_mem ha
    have := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
    rw [Multiset.sum_add, Multiset.sum_singleton, p.parts_sum] at this; omega
  simpa [hz] using (Multiset.sub_add_cancel hle).symm

private theorem ggVCount_2_2_4 : Nat.Partition.ggVCount 2 2 4 = 2 := by
  let p1 : Nat.Partition 4 := ⟨{4}, by simp, by simp⟩
  let p2 : Nat.Partition 4 := ⟨Multiset.replicate 4 1, by simp, by simp⟩
  have hp1 : p1 ∈ Nat.Partition.ggVPartitions 2 2 4 := Nat.Partition.mem_ggVPartitions.mpr
    fun j hj ↦ by dsimp only [p1] at hj; rw [Multiset.mem_singleton] at hj; subst hj; decide
  have hp2 : p2 ∈ Nat.Partition.ggVPartitions 2 2 4 := Nat.Partition.mem_ggVPartitions.mpr
    fun j hj ↦ by dsimp only [p2] at hj; rw [(Multiset.mem_replicate.mp hj).2]; decide
  have hne : p1 ≠ p2 := fun h ↦ by
    have := congrArg (fun x : Nat.Partition 4 ↦ x.parts.card) h; simp [p1, p2] at this
  have hset : Nat.Partition.ggVPartitions 2 2 4 = {p1, p2} := by
    ext p; simp only [Nat.Partition.mem_ggVPartitions, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim (fun r ↦ r ▸ Nat.Partition.mem_ggVPartitions.mp hp1)
      (fun r ↦ r ▸ Nat.Partition.mem_ggVPartitions.mp hp2)⟩
    have hmem14 : ∀ a ∈ p.parts, a = 1 ∨ a = 4 := fun a ha ↦ by
      have hle : a ≤ 4 := by simpa [p.parts_sum] using Multiset.le_sum_of_mem ha
      have hmod := hp a ha
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with
          rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hmod (by decide) | exact Or.inl rfl | exact Or.inr rfl
    by_cases h4 : 4 ∈ p.parts
    · left; ext1; exact partition_eq_singleton_of_mem h4 rfl
    · right; ext1
      have hrep := Multiset.eq_replicate_of_mem fun a ha ↦
        (hmem14 a ha).resolve_right fun h ↦ h4 (h ▸ ha)
      have hcard : p.parts.card = 4 := by
        have := congrArg Multiset.sum hrep; simp [p.parts_sum] at this; exact this.symm
      simpa [hcard, p2] using hrep
  rw [Nat.Partition.ggVCount_def, hset, Finset.card_pair hne]

private theorem ggVCount_2_1_3 : Nat.Partition.ggVCount 2 1 3 = 1 := by
  let p1 : Nat.Partition 3 := ⟨{3}, by simp, by simp⟩
  have hp1 : p1 ∈ Nat.Partition.ggVPartitions 2 1 3 := Nat.Partition.mem_ggVPartitions.mpr
    fun j hj ↦ by dsimp only [p1] at hj; rw [Multiset.mem_singleton] at hj; subst hj; decide
  have hset : Nat.Partition.ggVPartitions 2 1 3 = {p1} := by
    ext p; simp only [Nat.Partition.mem_ggVPartitions, Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun r ↦ r ▸ Nat.Partition.mem_ggVPartitions.mp hp1⟩
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (s := p.parts) fun hz ↦ by
      have := p.parts_sum; simp [hz] at this
    have hle : a ≤ 3 := by simpa [p.parts_sum] using Multiset.le_sum_of_mem ha
    have hmod := hp a ha
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
      first | exact absurd hmod (by decide) | (ext1; exact partition_eq_singleton_of_mem ha rfl)
  rw [Nat.Partition.ggVCount_def, hset, Finset.card_singleton]

/-- Concrete witness for the Göllnitz--Gordon (`k = 2, i = 2`) and second Göllnitz--Gordon
(`k = 2, i = 1`) identities at `n = 4` (`2 = 2`) and `n = 3` (`1 = 1`). -/
theorem andrewsGollnitzGordon_witness :
    Nat.Partition.ggVCount 2 2 4 = 2 ∧ Nat.Partition.ggWCount 2 2 4 = 2 ∧
      Nat.Partition.ggVCount 2 1 3 = 1 ∧ Nat.Partition.ggWCount 2 1 3 = 1 :=
  ⟨ggVCount_2_2_4,
    (Nat.Partition.ggVCount_eq_ggWCount (k := 2) (i := 2) (by decide) (by decide) 4).symm.trans
      ggVCount_2_2_4,
    ggVCount_2_1_3,
    (Nat.Partition.ggVCount_eq_ggWCount (k := 2) (i := 1) (by decide) (by decide) 3).symm.trans
      ggVCount_2_1_3⟩

end PowerSeries

end
