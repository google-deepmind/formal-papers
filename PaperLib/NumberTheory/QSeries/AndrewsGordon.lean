module

public import PaperLib.Analysis.QCalculus.BaileyLattice
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.Analysis.QCalculus.ClassicalBaileyPairs
import PaperLib.Analysis.QCalculus.QGauss

/-!
# The Andrews--Gordon Identities

Analytic and formal Andrews--Gordon $q$-series identities over arbitrary complete normed fields and
commutative rings (Andrews's 1966 bivariate series $H_{r, i}(x, q)$ and $J_{r, i}(x, q)$ are in
the companion module `PaperLib.NumberTheory.QSeries.AndrewsBivariate`):

1. **Modulus-filtered Gordon product and distinct-part partitions (`PowerSeries`)**:
   `GordonModCond`, `gordonProduct`, Jacobi triple product and bilateral expansions, the
   `r = 1, i = 1` pentagonal specialization, and
   `coeff_gordonProduct_eq_sum_distinctModPartitions` over `distinctModPartitions`.
2. **Analytic Andrews--Gordon identity (`QSeries`)**: `summable_andrewsGordon`,
   `tsum_andrewsGordon` over complete normed fields (`‖q‖ < 1`, `2 ≤ r`, `1 ≤ i ≤ r`).
3. **Formal `PowerSeries` Andrews--Gordon identity (`PowerSeries`)**: `andrewsGordonSum`,
   `andrewsGordonSum_mul_pentagonalSeries`, `andrewsGordonSum_eq_gordonProduct_mul_partitionSeries`.
4. **Non-vacuity witnesses**: `gordonModCond_witness`, `gordonProduct_two_two_low_coeffs`,
   `gordonProduct_three_three_low_coeffs`, and `QSeries.tsum_andrewsGordon_half_witness`.

## Main declarations

* `PowerSeries.GordonModCond`, `PowerSeries.gordonProduct`, `PowerSeries.distinctModPartitions`,
  `PowerSeries.gordonProduct_one_one`, `PowerSeries.gordonProduct_eq_tprod_triple`,
  `PowerSeries.gordonProduct_eq_tsum_bilateral`,
  `PowerSeries.coeff_gordonProduct_eq_sum_distinctModPartitions`.
* `QSeries.summable_andrewsGordon`, `QSeries.tsum_andrewsGordon`, `PowerSeries.andrewsGordonSum`,
  `PowerSeries.andrewsGordonSum_mul_pentagonalSeries`,
  `PowerSeries.andrewsGordonSum_eq_gordonProduct_mul_partitionSeries`.
* `PowerSeries.gordonModCond_witness`, `PowerSeries.gordonProduct_two_two_low_coeffs`,
  `PowerSeries.gordonProduct_three_three_low_coeffs`, `QSeries.tsum_andrewsGordon_half_witness`.

## References

* Pooneh Afsharijoo, Hussein Mourtada, *Neighborly partitions, hypergraphs and Gordon's
  identities*, arXiv:2309.13334 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped PowerSeries.WithPiTopology

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m; · rfl
  rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri m

private lemma le_tri (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  have h := two_mul_tri n; rcases n with _ | m; · simp
  nlinarith

private lemma neg_one_pow_natAbs_eq_zpow {K : Type*} [DivisionRing K] (k : ℤ) :
    (-1 : K) ^ k.natAbs = (-1 : K) ^ k := by
  cases k with
  | ofNat _ => simp
  | negSucc _ =>
    rw [Int.natAbs_negSucc, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast,
      ← inv_pow, inv_neg, inv_one]

namespace PowerSeries

/-! ### Part 1: Modulus-Filtered Gordon Product and Distinct-Part Partitions -/

section GordonModCond

/-- Congruence condition selecting positive integers $j \equiv 0, \pm i \pmod{2 r + 1}$. -/
def GordonModCond (r i j : ℕ) : Prop :=
  0 < j ∧ ((2 * r + 1 ∣ j) ∨ j ≡ i [MOD 2 * r + 1] ∨ j + i ≡ 0 [MOD 2 * r + 1])

/-- Decidability of `PowerSeries.GordonModCond`. -/
instance instDecidableGordonModCond (r i j : ℕ) : Decidable (GordonModCond r i j) := by
  unfold GordonModCond; infer_instance

/-- Definitional characterization of `PowerSeries.GordonModCond`. -/
@[grind =] theorem gordonModCond_iff (r i j : ℕ) : GordonModCond r i j ↔
    0 < j ∧ ((2 * r + 1 ∣ j) ∨ j ≡ i [MOD 2 * r + 1] ∨ j + i ≡ 0 [MOD 2 * r + 1]) := Iff.rfl

/-- `0` never satisfies `PowerSeries.GordonModCond`. -/
@[simp] theorem gordonModCond_zero (r i : ℕ) : ¬ GordonModCond r i 0 := by simp [GordonModCond]

/-- For `r = 1, i = 1`, `GordonModCond 1 1 j` holds if and only if `0 < j`. -/
@[simp, grind =] theorem gordonModCond_one_one (j : ℕ) : GordonModCond 1 1 j ↔ 0 < j := by
  simp only [GordonModCond, Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
  exact ⟨And.left, fun hj ↦ ⟨hj, by have := Nat.mod_lt j (by decide : 0 < 3); omega⟩⟩

/-- Nonnegativity of $(2 r + 1) k (k + 1) / 2 - i k$ for $1 \le i \le r$ and $k \in \mathbb{Z}$. -/
theorem gordonExp_nonneg {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) (k : ℤ) :
    0 ≤ (2 * (r : ℤ) + 1) * k * (k + 1) / 2 - (i : ℤ) * k := by
  obtain ⟨m, hm⟩ := (Int.even_mul_succ_self k).two_dvd
  rw [show (2 * (r : ℤ) + 1) * k * (k + 1) / 2 = (2 * (r : ℤ) + 1) * m by
    rw [show (2 * (r : ℤ) + 1) * k * (k + 1) = 2 * ((2 * (r : ℤ) + 1) * m) by
      linear_combination (2 * (r : ℤ) + 1) * hm, Int.mul_ediv_cancel_left _ (by norm_num)]]
  have hirz : (i : ℤ) ≤ r := by exact_mod_cast hir
  have hi1z : (1 : ℤ) ≤ i := by exact_mod_cast hi1
  rcases le_or_gt 0 k with hk | hk
  · have : k ≤ m := by rcases eq_or_lt_of_le hk with rfl | h <;> nlinarith
    nlinarith
  · have : 0 ≤ m := by nlinarith
    nlinarith

private lemma gordonExp_ofNat (r i n : ℕ) :
    (2 * (r : ℤ) + 1) * (n : ℤ) * ((n : ℤ) + 1) / 2 - (i : ℤ) * n =
      (((2 * r + 1) * (n * (n + 1) / 2) : ℕ) : ℤ) - (i : ℤ) * n := by
  obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self n).two_dvd
  have hmz : (n : ℤ) * ((n : ℤ) + 1) = 2 * (m : ℤ) := by exact_mod_cast hm
  rw [show n * (n + 1) / 2 = m by omega,
    show (2 * (r : ℤ) + 1) * (n : ℤ) * ((n : ℤ) + 1) = 2 * ((2 * (r : ℤ) + 1) * m) by
      linear_combination (2 * (r : ℤ) + 1) * hmz,
    Int.mul_ediv_cancel_left _ (by norm_num)]; push_cast; ring

private lemma gordonExp_negSucc (r i n : ℕ) :
    (2 * (r : ℤ) + 1) * Int.negSucc n * (Int.negSucc n + 1) / 2 - (i : ℤ) * Int.negSucc n =
      (((2 * r + 1) * (n * (n + 1) / 2) + i * (n + 1) : ℕ) : ℤ) := by
  obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self n).two_dvd
  have hmz : (n : ℤ) * ((n : ℤ) + 1) = 2 * (m : ℤ) := by exact_mod_cast hm
  rw [show n * (n + 1) / 2 = m by omega,
    show (2 * (r : ℤ) + 1) * Int.negSucc n * (Int.negSucc n + 1) = 2 * ((2 * (r : ℤ) + 1) * m) by
      rw [Int.negSucc_eq]; linear_combination (2 * (r : ℤ) + 1) * hmz,
    Int.mul_ediv_cancel_left _ (by norm_num), Int.negSucc_eq]; push_cast; ring

/-- For `1 ≤ i ≤ r`, the bilateral Gordon exponents are pairwise distinct on `ℤ`. -/
theorem gordonExp_toNat_injective {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    Function.Injective fun k : ℤ ↦ ((2 * (r : ℤ) + 1) * k * (k + 1) / 2 - (i : ℤ) * k).toNat := by
  intro k₁ k₂ h
  have heq : (2 * (r : ℤ) + 1) * k₁ * (k₁ + 1) / 2 - (i : ℤ) * k₁ =
      (2 * (r : ℤ) + 1) * k₂ * (k₂ + 1) / 2 - (i : ℤ) * k₂ := by
    have := congrArg (Nat.cast (R := ℤ)) h
    rwa [Int.toNat_of_nonneg (gordonExp_nonneg hi1 hir k₁),
      Int.toNat_of_nonneg (gordonExp_nonneg hi1 hir k₂)] at this
  obtain ⟨m₁, hm₁⟩ := (Int.even_mul_succ_self k₁).two_dvd
  obtain ⟨m₂, hm₂⟩ := (Int.even_mul_succ_self k₂).two_dvd
  have hd : ∀ (k m : ℤ), k * (k + 1) = 2 * m →
      (2 * (r : ℤ) + 1) * k * (k + 1) / 2 = (2 * (r : ℤ) + 1) * m := fun k m hm ↦ by
    rw [show (2 * (r : ℤ) + 1) * k * (k + 1) = 2 * ((2 * (r : ℤ) + 1) * m) by
      linear_combination (2 * (r : ℤ) + 1) * hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hd k₁ m₁ hm₁, hd k₂ m₂ hm₂] at heq
  rcases mul_eq_zero.mp (show (k₁ - k₂) * ((2 * (r : ℤ) + 1) * (k₁ + k₂ + 1) - 2 * i) = 0 by
    linear_combination 2 * heq + (2 * (r : ℤ) + 1) * hm₁ - (2 * (r : ℤ) + 1) * hm₂) with hs | hf
  · exact sub_eq_zero.mp hs
  · exfalso
    have h1 : (2 * (i : ℤ)) % (2 * (r : ℤ) + 1) = 2 * i := Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (2 * (i : ℤ)) % (2 * (r : ℤ) + 1) = 0 :=
      Int.emod_eq_zero_of_dvd ⟨k₁ + k₂ + 1, by linarith⟩
    omega

end GordonModCond

section GordonProduct

/-- Modulus-filtered infinite Gordon product $\prod_{C_{r,i}(j)} (1 - X^j)$ in `R⟦X⟧`. -/
noncomputable def gordonProduct (R : Type*) [CommRing R] (r i : ℕ) : R⟦X⟧ := mk fun n ↦ coeff n
  (∏ m ∈ Finset.range n, if GordonModCond r i (m + 1) then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1)

/-- Definitional formula for `PowerSeries.gordonProduct`. -/
theorem gordonProduct_def (R : Type*) [CommRing R] (r i : ℕ) : gordonProduct R r i = mk fun n ↦
    coeff n (∏ m ∈ Finset.range n,
      if GordonModCond r i (m + 1) then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1) := rfl

/-- Coefficient extraction for `PowerSeries.gordonProduct`. -/
theorem coeff_gordonProduct (R : Type*) [CommRing R] (r i n : ℕ) : coeff n (gordonProduct R r i) =
    coeff n (∏ m ∈ Finset.range n,
      if GordonModCond r i (m + 1) then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1) := coeff_mk n _

/-- The constant coefficient of `gordonProduct R r i` is `1`. -/
@[simp, grind =] theorem constantCoeff_gordonProduct (R : Type*) [CommRing R] (r i : ℕ) :
    constantCoeff (gordonProduct R r i) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_gordonProduct]; simp

/-- `gordonProduct R r i` is a unit in `R⟦X⟧`. -/
theorem isUnit_gordonProduct (R : Type*) [CommRing R] (r i : ℕ) :
    IsUnit (gordonProduct R r i) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_gordonProduct]; exact isUnit_one

/-- Ring homomorphisms commute with `PowerSeries.gordonProduct`. -/
@[simp] theorem map_gordonProduct {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r i : ℕ) : map φ (gordonProduct R r i) = gordonProduct S r i := by
  ext n; rw [coeff_map, coeff_gordonProduct, coeff_gordonProduct, ← coeff_map, map_prod]
  congr 1; refine Finset.prod_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp

/-- Convergence of the modulus-filtered infinite product defining `PowerSeries.gordonProduct`. -/
theorem hasProd_gordonProduct (R : Type*) [CommRing R] [TopologicalSpace R] (r i : ℕ) :
    HasProd (fun m : ℕ ↦ if GordonModCond r i (m + 1) then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1)
      (gordonProduct R r i) :=
  WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun _ _ hm ↦ by
    split_ifs
    · rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by rw [Finset.mem_range] at hm; omega))
    · simp

/-- Multipliability of the factors of `PowerSeries.gordonProduct`. -/
theorem multipliable_gordonProduct (R : Type*) [CommRing R] [TopologicalSpace R] (r i : ℕ) :
    Multipliable fun m : ℕ ↦
      if GordonModCond r i (m + 1) then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1 :=
  (hasProd_gordonProduct R r i).multipliable

/-- `tprod` representation of `PowerSeries.gordonProduct` over a Hausdorff ring. -/
theorem gordonProduct_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (r i : ℕ) : gordonProduct R r i =
      ∏' m : ℕ, if GordonModCond r i (m + 1) then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1 :=
  (hasProd_gordonProduct R r i).tprod_eq.symm

/-- For `r = 1, i = 1`, `gordonProduct R 1 1` coincides with `PowerSeries.pentagonalSeries R`. -/
@[simp] theorem gordonProduct_one_one (R : Type*) [CommRing R] :
    gordonProduct R 1 1 = pentagonalSeries R := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have h1 := hasProd_gordonProduct R 1 1
  rw [show (fun m : ℕ ↦ if GordonModCond 1 1 (m + 1) then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1) =
    fun m : ℕ ↦ 1 - (X : R⟦X⟧) ^ (m + 1) from
      funext fun m ↦ by simp only [gordonModCond_one_one, Nat.succ_pos, ↓reduceIte]] at h1
  exact h1.unique (WithPiTopology.hasProd_one_sub_X_pow R)

private lemma prod_block_gordonModCond (R : Type*) [CommRing R] {r i : ℕ}
    (hi1 : 1 ≤ i) (hir : i ≤ r) (m : ℕ) :
    (∏ t ∈ Finset.range (2 * r + 1), if GordonModCond r i ((2 * r + 1) * m + t + 1)
      then (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * m + t + 1)) else 1) =
      (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1))) * (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * m + i)) *
      (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1) - i)) := by
  set M := 2 * r + 1; have hMm : M * (m + 1) = M * m + M := by ring
  have hS : (Finset.range M).filter (fun t ↦ GordonModCond r i (M * m + t + 1)) =
      {i - 1, M - i - 1, M - 1} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      GordonModCond, Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨ht, _, h⟩
      rw [show (M * m + t + 1) % M = (t + 1) % M by
            rw [show M * m + t + 1 = M * m + (t + 1) by omega, Nat.mul_add_mod],
          show (M * m + t + 1 + i) % M = (t + 1 + i) % M by
            rw [show M * m + t + 1 + i = M * m + (t + 1 + i) by omega, Nat.mul_add_mod]] at h
      rcases h with h0 | h1 | h2
      · by_cases hlt : t + 1 < M; · rw [Nat.mod_eq_of_lt hlt] at h0; omega
        omega
      · rw [Nat.mod_eq_of_lt (by omega : i < M)] at h1
        by_cases hlt : t + 1 < M; · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        omega
      · rw [Nat.zero_mod] at h2; obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h2
        rcases q with _ | _ | q'
        · omega
        · omega
        · exfalso; have : 2 * M ≤ M * (q' + 2) := by nlinarith
          have : M * (q' + 2) = t + 1 + i := hq.symm; omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, by omega, Or.inr (Or.inl (by
          rw [show M * m + (i - 1) + 1 = M * m + i by omega, Nat.mul_add_mod]))⟩
      · exact ⟨by omega, by omega, Or.inr (Or.inr (by
          rw [show M * m + (M - i - 1) + 1 + i = M * (m + 1) by omega,
            Nat.mul_mod_right, Nat.zero_mod]))⟩
      · exact ⟨by omega, by omega, Or.inl (by
          rw [show M * m + (M - 1) + 1 = M * (m + 1) by omega, Nat.mul_mod_right])⟩
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hS, Finset.prod_insert (by simp; omega),
    Finset.prod_insert (by simp; omega), Finset.prod_singleton,
    show M * m + (i - 1) + 1 = M * m + i by omega,
    show M * m + (M - i - 1) + 1 = M * (m + 1) - i by omega,
    show M * m + (M - 1) + 1 = M * (m + 1) by omega]; ring

private lemma jacobiTerm_gordon (R : Type*) [CommRing R] {r i : ℕ} (hir : i ≤ r) (k : ℤ) :
    QAnalogue.jacobiTerm (-((X : R⟦X⟧) ^ (2 * r + 1 - i))) (-((X : R⟦X⟧) ^ i)) k =
      (-1 : R⟦X⟧) ^ k.natAbs *
        (X : R⟦X⟧) ^ (((2 * (r : ℤ) + 1) * k * (k + 1) / 2 - (i : ℤ) * k).toNat) := by
  rw [QAnalogue.jacobiTerm_neg_neg]; congr 1
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add,
      gordonExp_ofNat]; congr 1
    have htri := two_mul_tri n; have hpred := two_mul_tri_pred n
    have hle : i * n ≤ (2 * r + 1) * (n * (n + 1) / 2) := Nat.mul_le_mul (by omega) (le_tri n)
    have hnat : (2 * r + 1 - i) * (n * (n + 1) / 2) + i * (n * (n - 1) / 2) =
        (2 * r + 1) * (n * (n + 1) / 2) - i * n := by
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      have hsub1 : (2 * r + 1 - i) * (n * (n + 1)) + i * (n * (n - 1)) + 2 * (i * n) =
          (2 * r + 1) * (n * (n + 1)) := by
        zify [show i ≤ 2 * r + 1 by omega]
        cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
      rw [Nat.mul_add 2, Nat.mul_sub_left_distrib 2,
        show 2 * ((2 * r + 1 - i) * (n * (n + 1) / 2)) = (2 * r + 1 - i) * (n * (n + 1)) by
          rw [mul_left_comm, htri],
        show 2 * (i * (n * (n - 1) / 2)) = i * (n * (n - 1)) by rw [mul_left_comm, hpred],
        show 2 * ((2 * r + 1) * (n * (n + 1) / 2)) = (2 * r + 1) * (n * (n + 1)) by
          rw [mul_left_comm, htri]]; omega
    rw [show (((2 * r + 1) * (n * (n + 1) / 2) : ℕ) : ℤ) - (i : ℤ) * n =
      (((2 * r + 1) * (n * (n + 1) / 2) - i * n : ℕ) : ℤ) by rw [Nat.cast_sub hle]; push_cast; ring,
      Int.toNat_natCast, hnat]
  | negSucc n =>
    simp only [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add, gordonExp_negSucc,
      Int.toNat_natCast]; congr 1
    have htri := two_mul_tri n; have htri1 := two_mul_tri (n + 1)
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [Nat.mul_add 2, Nat.mul_add 2,
      show 2 * ((2 * r + 1 - i) * (n * (n + 1) / 2)) = (2 * r + 1 - i) * (n * (n + 1)) by
        rw [mul_left_comm, htri],
      show 2 * (i * ((n + 1) * (n + 2) / 2)) = i * ((n + 1) * (n + 2)) by
        rw [mul_left_comm, show n + 2 = n + 1 + 1 from rfl, htri1],
      show 2 * ((2 * r + 1) * (n * (n + 1) / 2)) = (2 * r + 1) * (n * (n + 1)) by
        rw [mul_left_comm, htri]]
    zify [show i ≤ 2 * r + 1 by omega]; ring

private lemma hasProd_gordon_triple (R : Type*) [CommRing R] [TopologicalSpace R]
    {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    HasProd (fun m : ℕ ↦ (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1))) *
      (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * m + i)) *
      (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1) - i))) (gordonProduct R r i) := by
  have hprod_mul : ∀ N : ℕ, (∏ j ∈ Finset.range ((2 * r + 1) * N),
      if GordonModCond r i (j + 1) then (1 - (X : R⟦X⟧) ^ (j + 1)) else 1) =
    ∏ m ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1))) *
      (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * m + i)) *
      (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1) - i)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ]
      conv_lhs => rw [show (2 * r + 1) * (N + 1) = (2 * r + 1) * N + (2 * r + 1) by ring]
      rw [Finset.prod_range_add, ih, prod_block_gordonModCond R hi1 hir N]
  have hfin := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun m : ℕ ↦ (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1))) *
      (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * m + i)) * (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1) - i)))
    Finset.range fun n m hm ↦ by
      have hmn : n ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hm)
      have hMm : (2 * r + 1) * (m + 1) = (2 * r + 1) * m + (2 * r + 1) := by ring
      have h3e : n + 1 ≤ (2 * r + 1) * (m + 1) - i := by
        have := Nat.le_mul_of_pos_left m (by omega : 0 < 2 * r + 1); omega
      set a := (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1)); set b := (X : R⟦X⟧) ^ ((2 * r + 1) * m + i)
      set c := (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1) - i)
      rw [show (1 - a) * (1 - b) * (1 - c) - 1 = -(a * ((1 - b) * (1 - c))) - b * (1 - c) - c by
        ring]
      exact dvd_sub (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _))
        (dvd_mul_of_dvd_left (pow_dvd_pow X (by nlinarith)) _)) (pow_dvd_pow X h3e)
  convert hfin using 1; ext n; rw [coeff_gordonProduct, coeff_mk, ← hprod_mul n]
  exact (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (by nlinarith : n ≤ (2 * r + 1) * n)) fun j hj ↦ by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
      split_ifs
      · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow X (by omega))
      · simp).symm

/-- Three-factor infinite product representation of `PowerSeries.gordonProduct` for `1 ≤ i ≤ r`. -/
theorem gordonProduct_eq_tprod_triple (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) : gordonProduct R r i =
      ∏' m : ℕ, (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1))) *
        (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * m + i)) *
        (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1) - i)) :=
  (hasProd_gordon_triple R hi1 hir).tprod_eq.symm

/-- Bilateral series expansion of `PowerSeries.gordonProduct` for `1 ≤ i ≤ r`. -/
theorem gordonProduct_eq_tsum_bilateral (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) : gordonProduct R r i = ∑' k : ℤ, (-1 : R⟦X⟧) ^ k.natAbs *
      (X : R⟦X⟧) ^ (((2 * (r : ℤ) + 1) * k * (k + 1) / 2 - (i : ℤ) * k).toNat) := by
  have ha : constantCoeff (-((X : R⟦X⟧) ^ (2 * r + 1 - i))) = 0 := by
    rw [map_neg, map_pow, constantCoeff_X, zero_pow (by omega), neg_zero]
  have hb : constantCoeff (-((X : R⟦X⟧) ^ i)) = 0 := by
    rw [map_neg, map_pow, constantCoeff_X, zero_pow (by omega), neg_zero]
  have hp := hasProd_jacobi_triple_product ha hb
  have hfac : ∀ m : ℕ, (1 - (-((X : R⟦X⟧) ^ (2 * r + 1 - i)) * -((X : R⟦X⟧) ^ i)) ^ (m + 1)) *
        (1 + -((X : R⟦X⟧) ^ (2 * r + 1 - i)) *
          (-((X : R⟦X⟧) ^ (2 * r + 1 - i)) * -((X : R⟦X⟧) ^ i)) ^ m) *
        (1 + -((X : R⟦X⟧) ^ i) * (-((X : R⟦X⟧) ^ (2 * r + 1 - i)) * -((X : R⟦X⟧) ^ i)) ^ m) =
      (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1))) * (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * m + i)) *
      (1 - (X : R⟦X⟧) ^ ((2 * r + 1) * (m + 1) - i)) := fun m ↦ by
    have hab : (-((X : R⟦X⟧) ^ (2 * r + 1 - i)) * -((X : R⟦X⟧) ^ i)) =
        (X : R⟦X⟧) ^ (2 * r + 1) := by
      rw [neg_mul_neg, ← pow_add, show 2 * r + 1 - i + i = 2 * r + 1 by omega]
    have hm1 : (2 * r + 1) * (m + 1) = (2 * r + 1) * m + (2 * r + 1) := by ring
    rw [hab, ← pow_mul, ← pow_mul, neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg,
      ← pow_add, ← pow_add, show 2 * r + 1 - i + (2 * r + 1) * m = (2 * r + 1) * (m + 1) - i by
        omega, show i + (2 * r + 1) * m = (2 * r + 1) * m + i by omega]; ring
  simp_rw [hfac] at hp; rw [(hasProd_gordon_triple R hi1 hir).unique hp]
  exact tsum_congr fun k ↦ jacobiTerm_gordon R hir k

private lemma summable_gordon_bilateral (R : Type*) [CommRing R] [TopologicalSpace R]
    {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) : Summable fun j : ℤ ↦ (-1 : R⟦X⟧) ^ j.natAbs *
      (X : R⟦X⟧) ^ (((2 * (r : ℤ) + 1) * j * (j + 1) / 2 - (i : ℤ) * j).toNat) :=
  (summable_jacobiTerm
    (by rw [map_neg, map_pow, constantCoeff_X, zero_pow (by omega), neg_zero] :
      constantCoeff (-((X : R⟦X⟧) ^ (2 * r + 1 - i))) = 0)
    (by rw [map_neg, map_pow, constantCoeff_X, zero_pow (by omega), neg_zero])).congr
    fun j ↦ jacobiTerm_gordon R hir j

/-- Exact coefficient of `gordonProduct R r i` at a Gordon bilateral exponent for `1 ≤ i ≤ r`. -/
theorem coeff_gordonProduct_gordonExp (R : Type*) [CommRing R] {r i : ℕ} (hi1 : 1 ≤ i)
    (hir : i ≤ r) (k : ℤ) :
    coeff (((2 * (r : ℤ) + 1) * k * (k + 1) / 2 - (i : ℤ) * k).toNat) (gordonProduct R r i) =
      (-1 : R) ^ k.natAbs := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  rw [gordonProduct_eq_tsum_bilateral R hi1 hir,
    (summable_gordon_bilateral R hi1 hir).map_tsum _ (WithPiTopology.continuous_coeff R _),
    tsum_eq_single k]
  · rw [show (-1 : R⟦X⟧) ^ k.natAbs = C ((-1 : R) ^ k.natAbs) by simp, coeff_C_mul_X_pow]; simp
  · intro j hjk
    have hne : ((2 * (r : ℤ) + 1) * j * (j + 1) / 2 - (i : ℤ) * j).toNat ≠
        ((2 * (r : ℤ) + 1) * k * (k + 1) / 2 - (i : ℤ) * k).toNat :=
      fun heq ↦ hjk (gordonExp_toNat_injective hi1 hir heq)
    rw [show (-1 : R⟦X⟧) ^ j.natAbs = C ((-1 : R) ^ j.natAbs) by simp, coeff_C_mul_X_pow]
    simp [hne.symm]

/-- Vanishing of coefficients of `gordonProduct R r i` outside the Gordon bilateral exponents. -/
theorem coeff_gordonProduct_eq_zero (R : Type*) [CommRing R] {r i n : ℕ} (hi1 : 1 ≤ i)
    (hir : i ≤ r) (hn : ∀ k : ℤ, ((2 * (r : ℤ) + 1) * k * (k + 1) / 2 - (i : ℤ) * k).toNat ≠ n) :
    coeff n (gordonProduct R r i) = 0 := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  rw [gordonProduct_eq_tsum_bilateral R hi1 hir,
    (summable_gordon_bilateral R hi1 hir).map_tsum _ (WithPiTopology.continuous_coeff R _)]
  have h0 : ∀ j : ℤ, coeff n ((-1 : R⟦X⟧) ^ j.natAbs *
      (X : R⟦X⟧) ^ (((2 * (r : ℤ) + 1) * j * (j + 1) / 2 - (i : ℤ) * j).toNat)) = 0 := fun j ↦ by
    rw [show (-1 : R⟦X⟧) ^ j.natAbs = C ((-1 : R) ^ j.natAbs) by simp, coeff_C_mul_X_pow]
    simp [(hn j).symm]
  simp_rw [h0, tsum_zero]

end GordonProduct

section DistinctModPartitions

/-- Finset of partitions of `n` into distinct parts all satisfying `GordonModCond r i`. -/
def distinctModPartitions (r i n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p : Nat.Partition n ↦ p.parts.Nodup ∧ ∀ m ∈ p.parts, GordonModCond r i m

/-- Definitional formula for `PowerSeries.distinctModPartitions`. -/
theorem distinctModPartitions_def (r i n : ℕ) : distinctModPartitions r i n =
    Finset.univ.filter fun p : Nat.Partition n ↦
      p.parts.Nodup ∧ ∀ m ∈ p.parts, GordonModCond r i m := rfl

/-- Membership characterization for `PowerSeries.distinctModPartitions`. -/
@[simp, grind =] theorem mem_distinctModPartitions {r i n : ℕ} {p : Nat.Partition n} :
    p ∈ distinctModPartitions r i n ↔ p.parts.Nodup ∧ ∀ m ∈ p.parts, GordonModCond r i m := by
  simp [distinctModPartitions_def]

/-- Combinatorial expansion of `PowerSeries.gordonProduct` over `distinctModPartitions`. -/
theorem coeff_gordonProduct_eq_sum_distinctModPartitions (R : Type*) [CommRing R] (r i n : ℕ) :
    coeff n (gordonProduct R r i) = ∑ p ∈ distinctModPartitions r i n, (-1 : R) ^ p.parts.card := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  let f : ℕ → ℕ → R := fun m c ↦ if GordonModCond r i m ∧ c = 1 then (-1 : R) else 0
  have hgen : Nat.Partition.genFun f = gordonProduct R r i := by
    have h1 := Nat.Partition.hasProd_genFun f
    rw [show (fun m : ℕ ↦ (1 : R⟦X⟧) + ∑' j : ℕ, f (m + 1) (j + 1) • X ^ ((m + 1) * (j + 1))) =
      fun m : ℕ ↦ if GordonModCond r i (m + 1) then (1 - (X : R⟦X⟧) ^ (m + 1)) else 1 from
        funext fun m ↦ by
          rw [tsum_eq_single 0 (fun j hj ↦ by simp [f, hj])]; dsimp only [f]
          by_cases h : GordonModCond r i (m + 1)
          · simp [h, sub_eq_add_neg]
          · simp [h]] at h1
    exact h1.unique (hasProd_gordonProduct R r i)
  rw [← hgen, Nat.Partition.coeff_genFun, distinctModPartitions_def,
    ← Finset.sum_filter_of_ne (p := fun p : Nat.Partition n ↦
      p.parts.Nodup ∧ ∀ m ∈ p.parts, GordonModCond r i m)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finsupp.prod, Multiset.toFinsupp_support, ← Multiset.toFinset_card_of_nodup hp.1,
      ← Finset.prod_const]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    rw [Multiset.mem_toFinset] at hm
    have hcnt : p.parts.toFinsupp m = 1 := by
      rw [Multiset.toFinsupp_apply]
      exact Nat.le_antisymm (Multiset.nodup_iff_count_le_one.mp hp.1 m)
        (Multiset.one_le_count_iff_mem.mpr hm)
    simp only [f, hcnt, hp.2 m hm, and_self, ↓reduceIte]
  · intro p _ hne; by_contra hnot; apply hne; rw [Finsupp.prod, Multiset.toFinsupp_support]
    have hex : ∃ m ∈ p.parts.toFinset, ¬ (GordonModCond r i m ∧ p.parts.toFinsupp m = 1) := by
      by_contra hall; push Not at hall; apply hnot
      refine ⟨Multiset.nodup_iff_count_le_one.mpr fun m ↦ ?_, fun m hm ↦
        (hall m (Multiset.mem_toFinset.mpr hm)).1⟩
      by_cases hmem : m ∈ p.parts
      · have h1 := (hall m (Multiset.mem_toFinset.mpr hmem)).2
        rw [Multiset.toFinsupp_apply] at h1; omega
      · rw [Multiset.count_eq_zero.mpr hmem]; omega
    obtain ⟨m, hm, hbad⟩ := hex; exact Finset.prod_eq_zero hm (by simp only [f, hbad, ↓reduceIte])

end DistinctModPartitions

end PowerSeries

namespace QSeries

/-! ### Part 2: Analytic Andrews--Gordon Identity -/

section AnalyticAndrewsGordon

open TauCeti (qPochhammer qPochhammerInf qPochhammerInf_ne_zero_of_norm_lt_one)
open QCalculus (suffixSum)

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma slater_hα_summable {r i : ℕ} {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖QCalculus.slaterPentagonalAlpha q n‖ *
      (‖q‖ ^ ((r - 1) * n) * ‖q‖ ^ ((r - 1) * n ^ 2 - (i - 1) * n)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 / ‖1 - q‖))
  rw [QCalculus.slaterPentagonalAlpha_def, norm_div, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, norm_pow]
  have hnum : ‖1 - q ^ (2 * n + 1)‖ ≤ 2 := (norm_sub_le (1 : 𝕜) _).trans (by
    rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * n + 1)])
  have hpow : ‖q‖ ^ (n * (3 * n + 1) / 2) * (‖q‖ ^ ((r - 1) * n) *
      ‖q‖ ^ ((r - 1) * n ^ 2 - (i - 1) * n)) ≤ ‖q‖ ^ n := by
    rw [← pow_add, ← pow_add]; refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
    have : n ≤ n * (3 * n + 1) / 2 := (le_tri n).trans (Nat.div_le_div_right (by nlinarith))
    omega
  calc _ = (‖1 - q ^ (2 * n + 1)‖ / ‖1 - q‖) * (‖q‖ ^ (n * (3 * n + 1) / 2) *
          (‖q‖ ^ ((r - 1) * n) * ‖q‖ ^ ((r - 1) * n ^ 2 - (i - 1) * n))) := by ring
    _ ≤ (2 / ‖1 - q‖) * ‖q‖ ^ n := by gcongr

private lemma ag_lattice_term_eq {r i : ℕ} (hr : 2 ≤ r) (q : 𝕜) (d : Fin (r - 1) → ℕ) :
    q ^ ((∑ m : Fin (r - 1), suffixSum d m ^ 2) -
        ∑ m ∈ Finset.univ.filter (fun m : Fin (r - 1) ↦ m.val < i - 1), suffixSum d m) *
      q ^ (∑ m : Fin (r - 1), suffixSum d m) /
      (∏ m : Fin (r - 1 - 1), qPochhammer q q (d ⟨m.val, by omega⟩)) *
      QCalculus.slaterPentagonalBeta q (d ⟨r - 1 - 1, by omega⟩) =
    q ^ ((∑ m : Fin (r - 1), suffixSum d m ^ 2) +
        ∑ m ∈ Finset.univ.filter (fun m : Fin (r - 1) ↦ i - 1 ≤ m.val), suffixSum d m) /
      ∏ m : Fin (r - 1), qPochhammer q q (d m) := by
  have hsplit : (∑ m : Fin (r - 1), suffixSum d m) =
      (∑ m ∈ Finset.univ.filter (fun m : Fin (r - 1) ↦ m.val < i - 1), suffixSum d m) +
      ∑ m ∈ Finset.univ.filter (fun m : Fin (r - 1) ↦ i - 1 ≤ m.val), suffixSum d m :=
    ((Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m : Fin (r - 1) ↦ m.val < i - 1) (suffixSum d)).symm).trans
      (congrArg _ (Finset.sum_congr (by ext m; simp [not_lt]) fun _ _ ↦ rfl))
  have hle : (∑ m ∈ Finset.univ.filter (fun m : Fin (r - 1) ↦ m.val < i - 1), suffixSum d m) ≤
      ∑ m : Fin (r - 1), suffixSum d m ^ 2 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans
      (Finset.sum_le_sum fun _ _ ↦ by nlinarith)
  have hprod : (∏ m : Fin (r - 1), qPochhammer q q (d m)) =
      (∏ m : Fin (r - 1 - 1), qPochhammer q q (d ⟨m.val, by omega⟩)) *
      qPochhammer q q (d ⟨r - 1 - 1, by omega⟩) := by
    let last : Fin (r - 1) := ⟨r - 1 - 1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last), mul_comm]; congr 1; symm
    refine Finset.prod_nbij (fun m : Fin (r - 1 - 1) ↦ (⟨m.val, by omega⟩ : Fin (r - 1)))
      (fun m _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun m hm ↦ ⟨⟨m.val, by have hne := (Finset.mem_erase.mp (Finset.mem_coe.mp hm)).1
                              have : m.val ≠ r - 1 - 1 := fun h ↦ hne (Fin.ext h); omega⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← pow_add, show (∑ m : Fin (r - 1), suffixSum d m ^ 2) -
      (∑ m ∈ Finset.univ.filter (fun m : Fin (r - 1) ↦ m.val < i - 1), suffixSum d m) +
      (∑ m : Fin (r - 1), suffixSum d m) = (∑ m : Fin (r - 1), suffixSum d m ^ 2) +
      ∑ m ∈ Finset.univ.filter (fun m : Fin (r - 1) ↦ i - 1 ≤ m.val), suffixSum d m by omega,
    hprod, QCalculus.slaterPentagonalBeta_def, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

variable [CompleteSpace 𝕜]

/-- Summability of the analytic Andrews--Gordon `(r - 1)`-fold series for `‖q‖ < 1`, `2 ≤ r`, and
`i ≤ r`. -/
theorem summable_andrewsGordon {r i : ℕ} (hr : 2 ≤ r) (hir : i ≤ r) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun d : Fin (r - 1) → ℕ ↦
      q ^ ((∑ m : Fin (r - 1), suffixSum d m ^ 2) +
          ∑ m ∈ Finset.univ.filter (fun m : Fin (r - 1) ↦ i - 1 ≤ m.val), suffixSum d m) /
        ∏ m : Fin (r - 1), qPochhammer q q (d m) :=
  (QCalculus.summable_bailey_lattice (k := r - 1) (j := i - 1) (by omega) (by omega)
    (QCalculus.isBaileyPair_slaterPentagonal (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq))
    hq (qPochhammerInf_ne_zero_of_norm_lt_one hq hq) (slater_hα_summable hq)).congr
    fun d ↦ ag_lattice_term_eq hr q d

private lemma tsum_ag_bilateral_eq_qPochhammerInf {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ ((2 * r + 1) * (n * (n + 1) / 2) - i * n) *
        (1 - q ^ ((2 * n + 1) * i))) =
      qPochhammerInf (q ^ (2 * r + 1)) (q ^ (2 * r + 1)) *
        qPochhammerInf (q ^ i) (q ^ (2 * r + 1)) *
        qPochhammerInf (q ^ (2 * r + 1 - i)) (q ^ (2 * r + 1)) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [tsum_eq_single 0]
    · simp [show i ≠ 0 by omega, show 2 * r + 1 - i ≠ 0 by omega]
    · intro n hn
      have hpos : 0 < (2 * r + 1) * (n * (n + 1) / 2) - i * n := by
        have := Nat.mul_lt_mul_of_lt_of_le' (by omega : i < 2 * r + 1) (le_tri n)
          (Nat.pos_of_ne_zero hn); omega
      rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · have hqM : ‖q ^ (2 * r + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hqi : q ^ i ≠ 0 := pow_ne_zero i hq0
    have hjtp := QCalculus.tsum_jacobi_triple_product hqM hqi
    rw [show q ^ (2 * r + 1) / q ^ i = q ^ (2 * r + 1 - i) by
      rw [div_eq_iff hqi, ← pow_add, show 2 * r + 1 - i + i = 2 * r + 1 by omega]] at hjtp
    rw [← hjtp]
    let g : ℤ → 𝕜 := fun k ↦ (-1 : 𝕜) ^ k * (q ^ (2 * r + 1)) ^ (k * (k - 1) / 2) * (q ^ i) ^ k
    have hg_sum : Summable g := (QCalculus.hasSum_jacobi_triple_product hqM hqi).summable
    have hneg : Summable fun k : ℤ ↦ g (-k) := (Equiv.neg ℤ).summable_iff.mpr hg_sum
    have hp : Summable fun n : ℕ ↦ g (-(n : ℤ)) := hneg.comp_injective Nat.cast_injective
    have hn : Summable fun n : ℕ ↦ g ((n : ℤ) + 1) := hg_sum.comp_injective fun _ _ h ↦ by omega
    rw [← (Equiv.neg ℤ).tsum_eq g]; simp only [Equiv.neg_apply]
    rw [(hp.hasSum.of_nat_of_neg_add_one (f := fun k : ℤ ↦ g (-k))
        (by simpa [neg_neg] using hn.hasSum)).tsum_eq, ← hp.tsum_add hn]
    refine tsum_congr fun n ↦ ?_
    have hle : i * n ≤ (2 * r + 1) * (n * (n + 1) / 2) := Nat.mul_le_mul (by omega) (le_tri n)
    have hg_pos : g (-(n : ℤ)) = (-1 : 𝕜) ^ n * q ^ ((2 * r + 1) * (n * (n + 1) / 2) - i * n) := by
      dsimp only [g]
      have hdiv1 : (-(n : ℤ)) * (-(n : ℤ) - 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
        rw [show (-(n : ℤ)) * (-(n : ℤ) - 1) = ((n * (n + 1) : ℕ) : ℤ) by push_cast; ring]
        norm_cast
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one, hdiv1, zpow_natCast, ← pow_mul,
        zpow_neg, zpow_natCast, ← pow_mul, mul_assoc]; congr 1
      conv_lhs => rw [show (2 * r + 1) * (n * (n + 1) / 2) =
        ((2 * r + 1) * (n * (n + 1) / 2) - i * n) + i * n by omega]
      rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0), mul_one]
    have hg_neg : g ((n : ℤ) + 1) = -((-1 : 𝕜) ^ n *
        q ^ ((2 * r + 1) * (n * (n + 1) / 2) - i * n) * q ^ ((2 * n + 1) * i)) := by
      dsimp only [g]
      have hdiv2 : ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
        rw [show ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) = ((n * (n + 1) : ℕ) : ℤ) by push_cast; ring]
        norm_cast
      rw [hdiv2, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        zpow_natCast, zpow_natCast, pow_succ, ← pow_mul, ← pow_mul, mul_assoc ((-1 : 𝕜) ^ n * -1),
        ← pow_add, show (2 * r + 1) * (n * (n + 1) / 2) + i * (n + 1) =
          ((2 * r + 1) * (n * (n + 1) / 2) - i * n) + (2 * n + 1) * i by zify [hle]; ring,
        pow_add]; ring
    rw [hg_pos, hg_neg]; ring

/-- **Analytic Andrews--Gordon identity** over any complete normed field `𝕜` (`‖q‖ < 1`, `2 ≤ r`,
`1 ≤ i ≤ r`). -/
theorem tsum_andrewsGordon {r i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' d : Fin (r - 1) → ℕ, q ^ ((∑ m : Fin (r - 1), suffixSum d m ^ 2) +
          ∑ m ∈ Finset.univ.filter (fun m : Fin (r - 1) ↦ i - 1 ≤ m.val), suffixSum d m) /
        ∏ m : Fin (r - 1), qPochhammer q q (d m)) =
      (qPochhammerInf q q)⁻¹ * (qPochhammerInf (q ^ (2 * r + 1)) (q ^ (2 * r + 1)) *
        qPochhammerInf (q ^ i) (q ^ (2 * r + 1)) *
        qPochhammerInf (q ^ (2 * r + 1 - i)) (q ^ (2 * r + 1))) := by
  have hlat := QCalculus.tsum_bailey_lattice (k := r - 1) (j := i - 1) (by omega) (by omega)
    (QCalculus.isBaileyPair_slaterPentagonal (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq))
    hq (qPochhammerInf_ne_zero_of_norm_lt_one hq hq) (slater_hα_summable hq)
  rw [← tsum_congr (fun d ↦ ag_lattice_term_eq hr q d), hlat]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hq; exact lt_irrefl 1 hq
  have hterm : ∀ n : ℕ, q ^ ((r - 1) * n) * q ^ ((r - 1) * n ^ 2 - (i - 1) * n) *
        ((1 - q ^ (i - 1 + 1) * q ^ (2 * n * (i - 1 + 1))) / (1 - q * q ^ (2 * n))) *
        QCalculus.slaterPentagonalAlpha q n =
      (1 - q)⁻¹ * ((-1 : 𝕜) ^ n * q ^ ((2 * r + 1) * (n * (n + 1) / 2) - i * n) *
        (1 - q ^ ((2 * n + 1) * i))) := fun n ↦ by
    rw [QCalculus.slaterPentagonalAlpha_def]
    have h1q2n : 1 - q ^ (2 * n + 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hn : ‖q ^ (2 * n + 1)‖ = 1 := by rw [← h, norm_one]
      rw [norm_pow] at hn; exact (pow_lt_one₀ (norm_nonneg q) hq (by omega)).ne hn
    have hexp : (r - 1) * n + ((r - 1) * n ^ 2 - (i - 1) * n) + n * (3 * n + 1) / 2 =
        (2 * r + 1) * (n * (n + 1) / 2) - i * n := by
      have htri1 := two_mul_tri n
      have htri2 : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := Nat.mul_div_cancel' (by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (3 * (m + m) + 1), by ring⟩
        · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩)
      have hle1 : (i - 1) * n ≤ (r - 1) * n ^ 2 := Nat.mul_le_mul (by omega) (by nlinarith)
      have hle2 : i * n ≤ (2 * r + 1) * (n * (n + 1) / 2) := Nat.mul_le_mul (by omega) (le_tri n)
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib,
        mul_left_comm 2 (2 * r + 1), htri1, htri2]
      have h1 : 2 * ((i - 1) * n) ≤ 2 * ((r - 1) * n ^ 2) := Nat.mul_le_mul_left 2 hle1
      have h2 : 2 * (i * n) ≤ (2 * r + 1) * (n * (n + 1)) := by
        have := Nat.mul_le_mul_left 2 hle2; rwa [mul_left_comm 2 (2 * r + 1), htri1] at this
      zify [h1, h2, show 1 ≤ r by omega, show 1 ≤ i by omega]; ring
    rw [show q * q ^ (2 * n) = q ^ (2 * n + 1) by rw [← pow_succ'], show i - 1 + 1 = i by omega,
      show q ^ i * q ^ (2 * n * i) = q ^ ((2 * n + 1) * i) by rw [← pow_add]; congr 1; ring,
      ← show q ^ ((r - 1) * n) * q ^ ((r - 1) * n ^ 2 - (i - 1) * n) * q ^ (n * (3 * n + 1) / 2) =
        q ^ ((2 * r + 1) * (n * (n + 1) / 2) - i * n) by rw [← pow_add, ← pow_add, hexp]]
    field_simp [h1q, h1q2n]
  rw [tsum_congr hterm, tsum_mul_left, ← mul_assoc, ← mul_inv,
    mul_comm (qPochhammerInf _ _), ← TauCeti.qPochhammerInf_eq_mul_shift hq q,
    tsum_ag_bilateral_eq_qPochhammerInf hi1 hir hq]

end AnalyticAndrewsGordon

end QSeries

namespace PowerSeries

/-! ### Part 3: Formal `PowerSeries` Andrews--Gordon Identity -/

section FormalAndrewsGordon

/-- Quadratic--linear exponent of a tuple `d : Fin (r - 1) → ℕ` in the Andrews--Gordon multisum. -/
def andrewsGordonExp (r i : ℕ) (d : Fin (r - 1) → ℕ) : ℕ :=
  (∑ m : Fin (r - 1), QCalculus.suffixSum d m ^ 2) +
    ∑ m ∈ Finset.univ.filter (fun m : Fin (r - 1) ↦ i - 1 ≤ m.val), QCalculus.suffixSum d m

/-- Definitional formula for `PowerSeries.andrewsGordonExp`. -/
theorem andrewsGordonExp_def (r i : ℕ) (d : Fin (r - 1) → ℕ) : andrewsGordonExp r i d =
    (∑ m : Fin (r - 1), QCalculus.suffixSum d m ^ 2) +
      ∑ m ∈ Finset.univ.filter (fun m : Fin (r - 1) ↦ i - 1 ≤ m.val), QCalculus.suffixSum d m :=
  rfl

private lemma le_andrewsGordonExp (r i : ℕ) (d : Fin (r - 1) → ℕ) (m : Fin (r - 1)) :
    d m ≤ andrewsGordonExp r i d := by
  have h1 : d m ≤ QCalculus.suffixSum d m :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ici.mpr le_rfl)
  have h2 : QCalculus.suffixSum d m ≤ QCalculus.suffixSum d m ^ 2 := by nlinarith
  have h3 : QCalculus.suffixSum d m ^ 2 ≤ ∑ s : Fin (r - 1), QCalculus.suffixSum d s ^ 2 :=
    Finset.single_le_sum (f := fun s : Fin (r - 1) ↦ QCalculus.suffixSum d s ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
  rw [andrewsGordonExp_def]; omega

private lemma constantCoeff_qPochhammer_X (R : Type*) [CommRing R] (k : ℕ) :
    constantCoeff (QAnalogue.qPochhammer (X : R⟦X⟧) X k) = 1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp

/-- Single summand $X^{Q_{r,i}(d)} \prod_{m} (X; X)_{d_m}^{-1}$ in `R⟦X⟧`. -/
noncomputable def andrewsGordonTerm (R : Type*) [CommRing R] (r i : ℕ) (d : Fin (r - 1) → ℕ) :
    R⟦X⟧ := X ^ andrewsGordonExp r i d *
  ∏ m : Fin (r - 1), invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (d m)) 1

/-- Definitional formula for `PowerSeries.andrewsGordonTerm`. -/
theorem andrewsGordonTerm_def (R : Type*) [CommRing R] (r i : ℕ) (d : Fin (r - 1) → ℕ) :
    andrewsGordonTerm R r i d = X ^ andrewsGordonExp r i d *
      ∏ m : Fin (r - 1), invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) X (d m)) 1 := rfl

/-- Formal `(r - 1)`-fold Andrews--Gordon power series in `R⟦X⟧` over any commutative ring `R`. -/
noncomputable def andrewsGordonSum (R : Type*) [CommRing R] (r i : ℕ) : R⟦X⟧ := mk fun n ↦ coeff n
  (∑ d ∈ Fintype.piFinset (fun _ : Fin (r - 1) ↦ Finset.range (n + 1)), andrewsGordonTerm R r i d)

/-- Definitional formula for `PowerSeries.andrewsGordonSum`. -/
theorem andrewsGordonSum_def (R : Type*) [CommRing R] (r i : ℕ) : andrewsGordonSum R r i =
    mk fun n ↦ coeff n (∑ d ∈ Fintype.piFinset (fun _ : Fin (r - 1) ↦ Finset.range (n + 1)),
      andrewsGordonTerm R r i d) := rfl

/-- Coefficient extraction for `PowerSeries.andrewsGordonSum`. -/
@[simp, grind =] theorem coeff_andrewsGordonSum (R : Type*) [CommRing R] (r i n : ℕ) :
    coeff n (andrewsGordonSum R r i) = coeff n
      (∑ d ∈ Fintype.piFinset (fun _ : Fin (r - 1) ↦ Finset.range (n + 1)),
        andrewsGordonTerm R r i d) := coeff_mk n _

/-- The constant coefficient of `andrewsGordonSum R r i` is `1`. -/
@[simp, grind =] theorem constantCoeff_andrewsGordonSum (R : Type*) [CommRing R] (r i : ℕ) :
    constantCoeff (andrewsGordonSum R r i) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_andrewsGordonSum]
  have hpi : Fintype.piFinset (fun _ : Fin (r - 1) ↦ Finset.range 1) = {(0 : Fin (r - 1) → ℕ)} := by
    ext d; simp only [Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton, funext_iff,
      Pi.zero_apply]
    exact ⟨fun h m ↦ Nat.lt_one_iff.mp (h m), fun h m ↦ by rw [h m]; decide⟩
  rw [hpi, Finset.sum_singleton, andrewsGordonTerm_def,
    show andrewsGordonExp r i 0 = 0 by simp [andrewsGordonExp_def, QCalculus.suffixSum_def],
    pow_zero, one_mul, coeff_zero_eq_constantCoeff, map_prod]
  exact Finset.prod_eq_one fun _ _ ↦ by simp

private lemma map_invOfUnit_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {f : R⟦X⟧} (hf : constantCoeff f = 1) : map φ (invOfUnit f 1) = invOfUnit (map φ f) 1 := by
  have h2 : constantCoeff (map φ f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hf, map_one]
  exact (isUnit_iff_constantCoeff.mpr (h2 ▸ isUnit_one)).mul_left_cancel
    (by rw [← map_mul, mul_invOfUnit f 1 hf, map_one, mul_invOfUnit _ 1 h2])

/-- Ring homomorphisms commute with `PowerSeries.andrewsGordonSum`. -/
@[simp] theorem map_andrewsGordonSum {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r i : ℕ) : map φ (andrewsGordonSum R r i) = andrewsGordonSum S r i := by
  ext n; rw [coeff_map, coeff_andrewsGordonSum, coeff_andrewsGordonSum, ← coeff_map, map_sum]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [andrewsGordonTerm_def, andrewsGordonTerm_def, map_mul, map_pow, map_X, map_prod]
  congr 1; exact Finset.prod_congr rfl fun m _ ↦ by
    rw [map_invOfUnit_one φ (constantCoeff_qPochhammer_X R (d m)), QAnalogue.map_qPochhammer, map_X]

private lemma coeff_andrewsGordonTerm_eq_zero_of_notMem (R : Type*) [CommRing R] (r i n : ℕ)
    {d : Fin (r - 1) → ℕ}
    (hd : d ∉ Fintype.piFinset (fun _ : Fin (r - 1) ↦ Finset.range (n + 1))) :
    coeff n (andrewsGordonTerm R r i d) = 0 := by
  simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hd; obtain ⟨m, hm⟩ := hd
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left
    (pow_dvd_pow X (hm.trans (le_andrewsGordonExp r i d m))) _) n (Nat.lt_succ_self n)

/-- Coefficientwise convergence of the formal Andrews--Gordon multisum. -/
theorem hasSum_andrewsGordonSum (R : Type*) [CommRing R] [TopologicalSpace R] (r i : ℕ) :
    HasSum (andrewsGordonTerm R r i) (andrewsGordonSum R r i) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_andrewsGordonSum, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun d hd ↦ coeff_andrewsGordonTerm_eq_zero_of_notMem R r i n hd

/-- `tsum` representation of `PowerSeries.andrewsGordonSum` over a Hausdorff ring. -/
theorem andrewsGordonSum_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (r i : ℕ) : andrewsGordonSum R r i = ∑' d : Fin (r - 1) → ℕ, andrewsGordonTerm R r i d :=
  (hasSum_andrewsGordonSum R r i).tsum_eq.symm

private noncomputable abbrev zEval (f : ℤ⟦X⟧) (q : ℝ) (n : ℕ) : ℝ := ((coeff n f : ℤ) : ℝ) * q ^ n

private lemma zEval_mul (f g : ℤ⟦X⟧) (q : ℝ) (n : ℕ) :
    zEval (f * g) q n = ∑ p ∈ Finset.antidiagonal n, zEval f q p.1 * zEval g q p.2 := by
  dsimp only [zEval]; rw [coeff_mul, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp; rw [Int.cast_mul, ← hp, pow_add]; ring

private lemma mul_nonneg_and_hasSum {f g : ℤ⟦X⟧} {q a b : ℝ} (hq0 : 0 ≤ q)
    (hf1 : ∀ n, 0 ≤ coeff n f) (hf2 : HasSum (zEval f q) a)
    (hg1 : ∀ n, 0 ≤ coeff n g) (hg2 : HasSum (zEval g q) b) :
    (∀ n, 0 ≤ coeff n (f * g)) ∧ HasSum (zEval (f * g) q) (a * b) := by
  have hn1 : Summable fun n ↦ ‖zEval f q n‖ := hf2.summable.congr fun n ↦
    (Real.norm_of_nonneg (mul_nonneg (by exact_mod_cast hf1 n) (pow_nonneg hq0 n))).symm
  have hn2 : Summable fun n ↦ ‖zEval g q n‖ := hg2.summable.congr fun n ↦
    (Real.norm_of_nonneg (mul_nonneg (by exact_mod_cast hg1 n) (pow_nonneg hq0 n))).symm
  refine ⟨fun n ↦ by
      rw [coeff_mul]; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf1 p.1) (hg1 p.2), ?_⟩
  have hs := ((summable_norm_sum_mul_antidiagonal_of_summable_norm hn1 hn2).of_norm.congr
    fun n ↦ (zEval_mul f g q n).symm).hasSum
  have heq : (∑' n, zEval (f * g) q n) = a * b := by
    rw [tsum_congr (zEval_mul f g q), ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      hn1 hn2, hf2.tsum_eq, hg2.tsum_eq]
  rwa [heq] at hs

private lemma one_nonneg_hasSum (q : ℝ) :
    (∀ n, 0 ≤ coeff n (1 : ℤ⟦X⟧)) ∧ HasSum (zEval 1 q) 1 := by
  refine ⟨fun n ↦ by rw [coeff_one]; split_ifs <;> norm_num, ?_⟩
  convert hasSum_single (0 : ℕ) (f := zEval 1 q)
    (fun n hn ↦ by dsimp only [zEval]; rw [coeff_one]; simp [hn]) using 1
  dsimp only [zEval]; rw [coeff_one]; norm_num

private lemma invOfUnit_one_sub_X_pow_nonneg_hasSum (k : ℕ) (hk : 0 < k) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∀ n, 0 ≤ coeff n (invOfUnit (1 - (X : ℤ⟦X⟧) ^ k) 1)) ∧
    HasSum (zEval (invOfUnit (1 - (X : ℤ⟦X⟧) ^ k) 1) q) (1 - q ^ k)⁻¹ := by
  have hcc : constantCoeff (1 - (X : ℤ⟦X⟧) ^ k) = 1 := by simp [zero_pow hk.ne']
  let g : ℤ⟦X⟧ := mk fun n ↦ if k ∣ n then 1 else 0
  have hmul : (1 - (X : ℤ⟦X⟧) ^ k) * g = 1 := by
    ext n; rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]; simp only [g, coeff_mk]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [not_le.mpr hk]
    · simp only [hn.ne', ↓reduceIte]; by_cases hkn : k ≤ n
      · have hiff : k ∣ n ↔ k ∣ n - k := ⟨fun ⟨t, ht⟩ ↦ ⟨t - 1, by
            have ht1 : 1 ≤ t := by nlinarith
            have : k * (t - 1) + k = k * t := by zify [ht1]; ring
            omega⟩, fun ⟨t, ht⟩ ↦ ⟨t + 1, by
            have : k * (t + 1) = k * t + k := by ring
            omega⟩⟩
        by_cases hd : k ∣ n
        · simp [hkn, hd, hiff.mp hd]
        · simp [hkn, hd, mt hiff.mpr hd]
      · have hnd : ¬ k ∣ n := fun hd ↦ hkn (Nat.le_of_dvd hn hd)
        simp [hkn, hnd]
  rw [(isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel
    ((mul_invOfUnit _ 1 hcc).trans hmul.symm)]
  refine ⟨fun n ↦ by simp only [g, coeff_mk]; split_ifs <;> norm_num, ?_⟩
  have hgeom := hasSum_geometric_of_lt_one (pow_nonneg hq0 k) (pow_lt_one₀ hq0 hq1 hk.ne')
  have hinj : Function.Injective (k * ·) := fun a b h ↦ Nat.mul_left_cancel hk h
  refine (hinj.hasSum_iff fun n hn ↦ ?_).mp (hgeom.congr_fun fun m ↦ by simp [zEval, g, pow_mul])
  have hnd : ¬ k ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
  simp only [zEval, g, coeff_mk, hnd, ↓reduceIte, Int.cast_zero, zero_mul]

private lemma invOfUnit_qPochhammer_nonneg_hasSum (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∀ n, 0 ≤ coeff n (invOfUnit (QAnalogue.qPochhammer (X : ℤ⟦X⟧) X k) 1)) ∧
    HasSum (zEval (invOfUnit (QAnalogue.qPochhammer (X : ℤ⟦X⟧) X k) 1) q)
      (TauCeti.qPochhammer q q k)⁻¹ := by
  induction k with
  | zero =>
    rw [show invOfUnit (QAnalogue.qPochhammer (X : ℤ⟦X⟧) X 0) 1 = 1 by
      simpa using mul_invOfUnit (QAnalogue.qPochhammer (X : ℤ⟦X⟧) X 0) 1
        (constantCoeff_qPochhammer_X ℤ 0), TauCeti.qPochhammer_zero, inv_one]
    exact one_nonneg_hasSum q
  | succ k ih =>
    have hinv : invOfUnit (QAnalogue.qPochhammer (X : ℤ⟦X⟧) X (k + 1)) 1 =
        invOfUnit (QAnalogue.qPochhammer (X : ℤ⟦X⟧) X k) 1 *
          invOfUnit (1 - (X : ℤ⟦X⟧) ^ (k + 1)) 1 := by
      refine (isUnit_iff_constantCoeff.mpr
        (constantCoeff_qPochhammer_X ℤ (k + 1) ▸ isUnit_one)).mul_left_cancel ?_
      rw [mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X ℤ (k + 1)),
        QAnalogue.qPochhammer_succ_right, ← pow_succ']
      calc (1 : ℤ⟦X⟧) = (QAnalogue.qPochhammer (X : ℤ⟦X⟧) X k *
              invOfUnit (QAnalogue.qPochhammer (X : ℤ⟦X⟧) X k) 1) *
            ((1 - X ^ (k + 1)) * invOfUnit (1 - (X : ℤ⟦X⟧) ^ (k + 1)) 1) := by
              rw [mul_invOfUnit _ 1 (constantCoeff_qPochhammer_X ℤ k),
                mul_invOfUnit _ 1 (by simp), one_mul]
        _ = _ := by ring
    obtain ⟨h1, hs1⟩ := ih
    obtain ⟨h2, hs2⟩ := invOfUnit_one_sub_X_pow_nonneg_hasSum (k + 1) (Nat.succ_pos k) hq0 hq1
    rw [hinv, TauCeti.qPochhammer_succ, ← pow_succ', mul_inv]
    exact mul_nonneg_and_hasSum hq0 h1 hs1 h2 hs2

private lemma prod_invOfUnit_qPochhammer_nonneg_hasSum :
    ∀ {k : ℕ} (d : Fin k → ℕ) {q : ℝ}, 0 ≤ q → q < 1 →
      (∀ n, 0 ≤ coeff n (∏ m : Fin k, invOfUnit (QAnalogue.qPochhammer (X : ℤ⟦X⟧) X (d m)) 1)) ∧
      HasSum (zEval (∏ m : Fin k, invOfUnit (QAnalogue.qPochhammer (X : ℤ⟦X⟧) X (d m)) 1) q)
        (∏ m : Fin k, (TauCeti.qPochhammer q q (d m))⁻¹)
  | 0, _, q, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact one_nonneg_hasSum q
  | k + 1, d, q, hq0, hq1 => by
    obtain ⟨h1, hs1⟩ := invOfUnit_qPochhammer_nonneg_hasSum (d 0) hq0 hq1
    obtain ⟨h2, hs2⟩ := prod_invOfUnit_qPochhammer_nonneg_hasSum (Fin.tail d) hq0 hq1
    simp_rw [Fin.prod_univ_succ]; exact mul_nonneg_and_hasSum hq0 h1 hs1 h2 hs2

private lemma eq_zero_of_tsum_pow_eq_zero {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable fun n : ℕ ↦ ‖c n‖ * r ^ n)
    (hzero : ∀ q : ℝ, 0 < q → q < r → (∑' n : ℕ, c n * q ^ n) = 0) : ∀ n, c n = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne; have hpos : 0 < ‖c n‖ := norm_pos_iff.mpr hne
    have htail : Summable fun m : ℕ ↦ ‖c (n + 1 + m)‖ * (r / 2) ^ m := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        ((hsum.comp_injective (fun _ _ h ↦ by dsimp at h; omega :
          Function.Injective (fun m ↦ n + 1 + m))).mul_left (r ^ (n + 1))⁻¹)
      have hpow : (r / 2) ^ m ≤ r ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      calc _ ≤ ‖c (n + 1 + m)‖ * r ^ m := by gcongr
        _ = (r ^ (n + 1))⁻¹ * (‖c (n + 1 + m)‖ * r ^ (n + 1 + m)) := by
            rw [show r ^ (n + 1 + m) = r ^ (n + 1) * r ^ m by rw [pow_add],
              mul_left_comm (‖c (n + 1 + m)‖), ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
    set B : ℝ := ∑' m : ℕ, ‖c (n + 1 + m)‖ * (r / 2) ^ m
    have hB0 : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
    set q : ℝ := min (r / 2) (‖c n‖ / (2 * (B + 1)))
    have hq0 : 0 < q := lt_min (by positivity) (by positivity)
    have hqr2 : q ≤ r / 2 := min_le_left _ _; have hqr : q < r := lt_of_le_of_lt hqr2 (by linarith)
    have hbd : ∀ {a : ℕ → ℝ} {t : ℝ}, q ≤ t → (Summable fun m ↦ ‖a m‖ * t ^ m) →
        Summable (fun m ↦ ‖a m * q ^ m‖) := fun {a t} hqt hs ↦
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
        rw [norm_mul, norm_pow, Real.norm_of_nonneg hq0.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hqt m) (norm_nonneg _)) hs
    have hq_norm := hbd hqr.le hsum; have hq_tail := hbd hqr2 htail; have hz := hzero q hq0 hqr
    rw [← hq_norm.of_norm.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ,
      Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul], zero_add,
      show (∑' m : ℕ, c (m + (n + 1)) * q ^ (m + (n + 1))) =
        q ^ n * (q * ∑' m : ℕ, c (n + 1 + m) * q ^ m) by
          rw [← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun m ↦ by
            rw [show m + (n + 1) = n + 1 + m by omega, pow_add, pow_succ]; ring,
      show c n * q ^ n + q ^ n * (q * ∑' m : ℕ, c (n + 1 + m) * q ^ m) =
        q ^ n * (c n + q * ∑' m : ℕ, c (n + 1 + m) * q ^ m) by ring] at hz
    have hcn_eq : c n = -(q * ∑' m : ℕ, c (n + 1 + m) * q ^ m) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero n hq0.ne'))
    have hleB : ‖∑' m : ℕ, c (n + 1 + m) * q ^ m‖ ≤ B :=
      (norm_tsum_le_tsum_norm hq_tail).trans (hq_tail.tsum_le_tsum (fun m ↦ by
        rw [norm_mul, norm_pow, Real.norm_of_nonneg hq0.le]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hqr2 m) (norm_nonneg _)) htail)
    have hcn_le : ‖c n‖ ≤ q * B := by
      rw [hcn_eq, norm_neg, norm_mul, Real.norm_of_nonneg hq0.le]
      exact mul_le_mul_of_nonneg_left hleB hq0.le
    have hlt : q * B < ‖c n‖ := (mul_le_mul_of_nonneg_right (min_le_right _ _) hB0).trans_lt
      (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)
    linarith

private lemma eval_pm_one_series {f : ℤ⟦X⟧} {e : ℤ → ℕ} (he : Function.Injective e)
    (hc : ∀ k, ‖((coeff (e k) f : ℤ) : ℝ)‖ ≤ 1) (h0 : ∀ n, n ∉ Set.range e → coeff n f = 0)
    {q : ℝ} (hq : ‖q‖ < 1) :
    Summable (fun n ↦ ‖zEval f q n‖) ∧ (∑' n, zEval f q n) = ∑' k, zEval f q (e k) := by
  have hnorm : Summable fun n ↦ ‖zEval f q n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [zEval, norm_mul, norm_pow]; refine mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) n) ?_
      by_cases hn : n ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hn; exact hc k
      · rw [h0 n hn, Int.cast_zero, norm_zero]; exact zero_le_one)
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
  exact ⟨hnorm, ((he.hasSum_iff fun n hn ↦ by rw [zEval, h0 n hn, Int.cast_zero, zero_mul]).mpr
    hnorm.of_norm.hasSum).tsum_eq.symm⟩

private lemma andrewsGordonSum_mul_pentagonalSeries_int {r i : ℕ}
    (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    andrewsGordonSum ℤ r i * pentagonalSeries ℤ = gordonProduct ℤ r i := by
  set LHS := andrewsGordonSum ℤ r i * pentagonalSeries ℤ; set RHS := gordonProduct ℤ r i
  have heval_ag : ∀ q : ℝ, 0 < q → q < 1 → Summable (fun n ↦ ‖zEval (andrewsGordonSum ℤ r i) q n‖) ∧
      (∑' n, zEval (andrewsGordonSum ℤ r i) q n) =
        ∑' d : Fin (r - 1) → ℕ, q ^ andrewsGordonExp r i d /
          ∏ m : Fin (r - 1), TauCeti.qPochhammer q q (d m) := by
    intro q hq0 hq1; have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    let F : (Fin (r - 1) → ℕ) × ℕ → ℝ := fun p ↦ zEval (andrewsGordonTerm ℤ r i p.1) q p.2
    have htp : ∀ d : Fin (r - 1) → ℕ, (∀ n, 0 ≤ coeff n (andrewsGordonTerm ℤ r i d)) ∧
        HasSum (fun n ↦ F (d, n))
          (q ^ andrewsGordonExp r i d / ∏ m : Fin (r - 1), TauCeti.qPochhammer q q (d m)) := by
      intro d; obtain ⟨hnn, hhas⟩ := prod_invOfUnit_qPochhammer_nonneg_hasSum d hq0.le hq1
      refine ⟨fun n ↦ by
        rw [andrewsGordonTerm_def, coeff_X_pow_mul']; split_ifs; exacts [hnn _, le_rfl], ?_⟩
      have hhas' : HasSum (fun m ↦ F (d, andrewsGordonExp r i d + m))
          (q ^ andrewsGordonExp r i d / ∏ m : Fin (r - 1), TauCeti.qPochhammer q q (d m)) := by
        rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
        refine (hhas.mul_left (q ^ andrewsGordonExp r i d)).congr_fun fun m ↦ ?_
        dsimp only [F, zEval]; rw [andrewsGordonTerm_def, coeff_X_pow_mul',
          ite_eq_left_iff.mpr (fun h ↦ (h (Nat.le_add_right _ _)).elim),
          Nat.add_sub_cancel_left, pow_add]; ring
      refine ((add_right_injective (andrewsGordonExp r i d)).hasSum_iff fun n hn ↦ ?_).mp hhas'
      have hlt : ¬ andrewsGordonExp r i d ≤ n := fun hge ↦
        hn ⟨n - andrewsGordonExp r i d, Nat.add_sub_of_le hge⟩
      dsimp only [F, zEval]; rw [andrewsGordonTerm_def, coeff_X_pow_mul']; simp [hlt]
    have hF_nn : 0 ≤ F := fun ⟨d, n⟩ ↦
      mul_nonneg (by exact_mod_cast (htp d).1 n) (pow_nonneg hq0.le n)
    have hF_sum : Summable F := (summable_prod_of_nonneg hF_nn).mpr
      ⟨fun d ↦ (htp d).2.summable,
        (QSeries.summable_andrewsGordon hr hir hq).congr fun d ↦ ((htp d).2.tsum_eq).symm⟩
    have hcomm := Summable.tsum_comm' hF_sum (fun d ↦ (htp d).2.summable)
      (fun n ↦ hF_sum.comp_injective fun _ _ h ↦ by simpa using congrArg Prod.fst h)
    have hinner : ∀ n, (∑' d : Fin (r - 1) → ℕ, F (d, n)) = zEval (andrewsGordonSum ℤ r i) q n :=
      fun n ↦ by
        rw [tsum_eq_sum (s := Fintype.piFinset (fun _ : Fin (r - 1) ↦ Finset.range (n + 1)))]
        · dsimp only [F, zEval]; rw [coeff_andrewsGordonSum, map_sum, Int.cast_sum, Finset.sum_mul]
        · intro d hd; dsimp only [F, zEval]
          rw [coeff_andrewsGordonTerm_eq_zero_of_notMem ℤ r i n hd, Int.cast_zero, zero_mul]
    have hsum_n : Summable (zEval (andrewsGordonSum ℤ r i) q) :=
      ((summable_prod_of_nonneg (f := fun p : ℕ × (Fin (r - 1) → ℕ) ↦ F (p.2, p.1))
        (fun p ↦ hF_nn (p.2, p.1))).mp
        ((Equiv.prodComm _ _).summable_iff.mpr hF_sum)).2.congr hinner
    exact ⟨hsum_n.congr fun n ↦ by
        rw [← hinner n, Real.norm_of_nonneg (tsum_nonneg fun d ↦ hF_nn (d, n))],
      (tsum_congr fun n ↦ (hinner n).symm).trans
        (hcomm.trans (tsum_congr fun d ↦ (htp d).2.tsum_eq))⟩
  have heval_pent : ∀ q : ℝ, 0 < q → q < 1 → Summable (fun n ↦ ‖zEval (pentagonalSeries ℤ) q n‖) ∧
      (∑' n, zEval (pentagonalSeries ℤ) q n) = TauCeti.qPochhammerInf q q := by
    intro q hq0 hq1; have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    obtain ⟨hn, hts⟩ := eval_pm_one_series pentagonal_injective
      (fun k ↦ by rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow,
        Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow])
      (fun n hn ↦ coeff_pentagonalSeries_eq_zero ℤ hn) hq
    exact ⟨hn, hts.trans ((tsum_congr fun k ↦ by
      rw [zEval, coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow, Int.cast_neg,
        Int.cast_one, neg_one_pow_natAbs_eq_zpow, ← zpow_natCast q, ← natCast_pentagonal k]).trans
      (QCalculus.tsum_pentagonal_eq_qPochhammerInf hq))⟩
  have heval_gordon : ∀ q : ℝ, 0 < q → q < 1 → Summable (fun n ↦ ‖zEval RHS q n‖) ∧
      (∑' n, zEval RHS q n) = TauCeti.qPochhammerInf (q ^ (2 * r + 1)) (q ^ (2 * r + 1)) *
        TauCeti.qPochhammerInf (q ^ i) (q ^ (2 * r + 1)) *
        TauCeti.qPochhammerInf (q ^ (2 * r + 1 - i)) (q ^ (2 * r + 1)) := by
    intro q hq0 hq1; have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    obtain ⟨hn, hts⟩ := eval_pm_one_series (gordonExp_toNat_injective hi1 hir)
      (fun k ↦ by rw [coeff_gordonProduct_gordonExp ℤ hi1 hir k, Int.cast_pow, Int.cast_neg,
        Int.cast_one, norm_pow, norm_neg, norm_one, one_pow])
      (fun n hn ↦ coeff_gordonProduct_eq_zero ℤ hi1 hir fun k hk ↦ hn ⟨k, hk⟩) hq
    refine ⟨hn, hts.trans ?_⟩
    have hqM : ‖q ^ (2 * r + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hqi : q ^ i ≠ 0 := pow_ne_zero i hq0.ne'
    have hjtp := QCalculus.tsum_jacobi_triple_product hqM hqi
    rw [show q ^ (2 * r + 1) / q ^ i = q ^ (2 * r + 1 - i) by
      rw [div_eq_iff hqi, ← pow_add, show 2 * r + 1 - i + i = 2 * r + 1 by omega]] at hjtp
    rw [← hjtp, ← (Equiv.neg ℤ).tsum_eq]; simp only [Equiv.neg_apply]
    refine tsum_congr fun k ↦ ?_
    rw [zEval, coeff_gordonProduct_gordonExp ℤ hi1 hir (-k), Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.natAbs_neg, neg_one_pow_natAbs_eq_zpow, mul_assoc ((-1 : ℝ) ^ k)]; congr 1
    have hexp : (((2 * (r : ℤ) + 1) * (-k) * (-k + 1) / 2 - (i : ℤ) * (-k)).toNat : ℤ) =
        ((2 * r + 1 : ℕ) : ℤ) * (k * (k - 1) / 2) + (i : ℤ) * k := by
      rw [Int.toNat_of_nonneg (gordonExp_nonneg hi1 hir (-k))]
      obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd
      rw [show k * (k - 1) / 2 = m by rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)],
        show (2 * (r : ℤ) + 1) * (-k) * (-k + 1) / 2 = (2 * (r : ℤ) + 1) * m by
          rw [show (2 * (r : ℤ) + 1) * (-k) * (-k + 1) = 2 * ((2 * (r : ℤ) + 1) * m) by
            linear_combination (2 * (r : ℤ) + 1) * hm, Int.mul_ediv_cancel_left _ (by norm_num)]]
      push_cast; ring
    rw [← zpow_natCast q, hexp, zpow_add₀ hq0.ne', zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  have hLHS_eval : ∀ q : ℝ, 0 < q → q < 1 →
      Summable (fun n ↦ ‖zEval LHS q n‖) ∧ (∑' n, zEval LHS q n) = ∑' n, zEval RHS q n := by
    intro q hq0 hq1; have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    obtain ⟨hn1, hs1⟩ := heval_ag q hq0 hq1; obtain ⟨hn2, hs2⟩ := heval_pent q hq0 hq1
    obtain ⟨_, hs3⟩ := heval_gordon q hq0 hq1
    refine ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hn1 hn2).congr
        fun n ↦ by rw [zEval_mul], ?_⟩
    rw [tsum_congr (zEval_mul _ _ q), ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      hn1 hn2, hs1, hs2, hs3]; simp_rw [andrewsGordonExp_def]
    rw [QSeries.tsum_andrewsGordon hr hi1 hir hq, mul_right_comm,
      inv_mul_cancel₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq), one_mul]
  have hdiff_sum : Summable fun n ↦ ‖((coeff n LHS - coeff n RHS : ℤ) : ℝ)‖ * (1 / 2 : ℝ) ^ n := by
    obtain ⟨h1, _⟩ := hLHS_eval (1 / 2) (by norm_num) (by norm_num)
    obtain ⟨h2, _⟩ := heval_gordon (1 / 2) (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (h1.add h2)
    simp only [zEval, Int.cast_sub, norm_mul, norm_pow,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
  have hdiff_zero : ∀ q : ℝ, 0 < q → q < 1 / 2 →
      (∑' n, ((coeff n LHS - coeff n RHS : ℤ) : ℝ) * q ^ n) = 0 := by
    intro q hq0 hq2; obtain ⟨h1, heq⟩ := hLHS_eval q hq0 (by linarith)
    obtain ⟨h2, _⟩ := heval_gordon q hq0 (by linarith)
    rw [show (fun n ↦ ((coeff n LHS - coeff n RHS : ℤ) : ℝ) * q ^ n) =
        fun n ↦ zEval LHS q n - zEval RHS q n from funext fun n ↦ by dsimp [zEval]; push_cast; ring,
      h1.of_norm.tsum_sub h2.of_norm, sub_eq_zero.mpr heq]
  have hall := eq_zero_of_tsum_pow_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hdiff_sum hdiff_zero
  ext n; exact sub_eq_zero.mp (Int.cast_eq_zero.mp (hall n))

/-- **Formal Andrews--Gordon identity (product form)** over any commutative ring `R`. -/
theorem andrewsGordonSum_mul_pentagonalSeries (R : Type*) [CommRing R] {r i : ℕ}
    (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    andrewsGordonSum R r i * pentagonalSeries R = gordonProduct R r i := by
  have h := congrArg (map (Int.castRingHom R))
    (andrewsGordonSum_mul_pentagonalSeries_int hr hi1 hir)
  have hpent : map (Int.castRingHom R) (pentagonalSeries ℤ) = pentagonalSeries R := by
    ext n; rw [coeff_map]
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn
      rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
    · rw [coeff_pentagonalSeries_eq_zero ℤ hn, coeff_pentagonalSeries_eq_zero R hn, map_zero]
  rwa [map_mul, map_andrewsGordonSum, hpent, map_gordonProduct] at h

/-- **Formal Andrews--Gordon identity (partition-series form)** over any commutative ring `R`. -/
theorem andrewsGordonSum_eq_gordonProduct_mul_partitionSeries (R : Type*) [CommRing R] {r i : ℕ}
    (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    andrewsGordonSum R r i = gordonProduct R r i * Nat.Partition.partitionSeries R := by
  rw [← andrewsGordonSum_mul_pentagonalSeries R hr hi1 hir, mul_assoc,
    Nat.Partition.pentagonalSeries_mul_partitionSeries, mul_one]

end FormalAndrewsGordon

/-! ### Part 4: Non-Vacuity Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `PowerSeries.GordonModCond` modulo `5`. -/
theorem gordonModCond_witness : GordonModCond 2 2 2 ∧ ¬ GordonModCond 2 2 1 := by decide

private lemma coeff_gordonProduct_zero_of_small {r i n : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r)
    (hn : ∀ k ∈ Finset.Icc (-2 : ℤ) 2,
      ((2 * (r : ℤ) + 1) * k * (k + 1) / 2 - (i : ℤ) * k).toNat ≠ n)
    (hbd : n < 3 * (2 * r + 1) - 2 * i ∧ n < (2 * r + 1) + 2 * i) :
    coeff n (gordonProduct ℤ r i) = 0 := by
  refine coeff_gordonProduct_eq_zero ℤ hi1 hir fun k hk ↦ ?_
  by_cases hmem : k ∈ Finset.Icc (-2 : ℤ) 2
  · exact hn k hmem hk
  · rw [Finset.mem_Icc] at hmem
    have heq : (2 * (r : ℤ) + 1) * k * (k + 1) / 2 - (i : ℤ) * k = n := by
      have := congrArg (Nat.cast (R := ℤ)) hk
      rwa [Int.toNat_of_nonneg (gordonExp_nonneg hi1 hir k)] at this
    obtain ⟨m, hm⟩ := (Int.even_mul_succ_self k).two_dvd
    rw [show (2 * (r : ℤ) + 1) * k * (k + 1) / 2 = (2 * (r : ℤ) + 1) * m by
      rw [show (2 * (r : ℤ) + 1) * k * (k + 1) = 2 * ((2 * (r : ℤ) + 1) * m) by
        linear_combination (2 * (r : ℤ) + 1) * hm, Int.mul_ediv_cancel_left _ (by norm_num)]] at heq
    have hirz : (i : ℤ) ≤ r := by exact_mod_cast hir
    have hi1z : (1 : ℤ) ≤ i := by exact_mod_cast hi1
    have hbd1 : (n : ℤ) < 3 * (2 * (r : ℤ) + 1) - 2 * i := by omega
    have hbd2 : (n : ℤ) < (2 * (r : ℤ) + 1) + 2 * i := by omega
    rcases lt_or_ge k (-2) with hk1 | hk2
    · have : 3 ≤ m := by nlinarith
      nlinarith
    · have hk3 : 3 ≤ k := by omega
      have : 2 * k ≤ m := by nlinarith
      nlinarith

/-- Concrete low coefficients of `PowerSeries.gordonProduct ℤ 2 2` at degrees `0, 1, 2, 3, 5, 7`. -/
theorem gordonProduct_two_two_low_coeffs :
    coeff 0 (gordonProduct ℤ 2 2) = 1 ∧ coeff 1 (gordonProduct ℤ 2 2) = 0 ∧
    coeff 2 (gordonProduct ℤ 2 2) = -1 ∧ coeff 3 (gordonProduct ℤ 2 2) = -1 ∧
    coeff 5 (gordonProduct ℤ 2 2) = 0 ∧ coeff 7 (gordonProduct ℤ 2 2) = 0 := by
  have h2 := coeff_gordonProduct_gordonExp ℤ (r := 2) (i := 2) (by omega) (by omega) (-1)
  have h3 := coeff_gordonProduct_gordonExp ℤ (r := 2) (i := 2) (by omega) (by omega) 1
  rw [show ((2 * ((2 : ℕ) : ℤ) + 1) * (-1) * (-1 + 1) / 2 - ((2 : ℕ) : ℤ) * (-1)).toNat = 2 by
    decide] at h2
  rw [show ((2 * ((2 : ℕ) : ℤ) + 1) * 1 * (1 + 1) / 2 - ((2 : ℕ) : ℤ) * 1).toNat = 3 by decide]
    at h3
  norm_num at h2 h3
  exact ⟨by rw [coeff_zero_eq_constantCoeff, constantCoeff_gordonProduct],
    coeff_gordonProduct_zero_of_small (by omega) (by omega) (by decide) (by omega), h2, h3,
    coeff_gordonProduct_zero_of_small (by omega) (by omega) (by decide) (by omega),
    coeff_gordonProduct_zero_of_small (by omega) (by omega) (by decide) (by omega)⟩

/-- Concrete low coefficients of `PowerSeries.gordonProduct ℤ 3 3` at degrees `0, 1, 2, 3, 5, 7`. -/
theorem gordonProduct_three_three_low_coeffs :
    coeff 0 (gordonProduct ℤ 3 3) = 1 ∧ coeff 1 (gordonProduct ℤ 3 3) = 0 ∧
    coeff 2 (gordonProduct ℤ 3 3) = 0 ∧ coeff 3 (gordonProduct ℤ 3 3) = -1 ∧
    coeff 5 (gordonProduct ℤ 3 3) = 0 ∧ coeff 7 (gordonProduct ℤ 3 3) = 0 := by
  have h3 := coeff_gordonProduct_gordonExp ℤ (r := 3) (i := 3) (by omega) (by omega) (-1)
  rw [show ((2 * ((3 : ℕ) : ℤ) + 1) * (-1) * (-1 + 1) / 2 - ((3 : ℕ) : ℤ) * (-1)).toNat = 3 by
    decide] at h3
  norm_num at h3
  exact ⟨by rw [coeff_zero_eq_constantCoeff, constantCoeff_gordonProduct],
    coeff_gordonProduct_zero_of_small (by omega) (by omega) (by decide) (by omega),
    coeff_gordonProduct_zero_of_small (by omega) (by omega) (by decide) (by omega), h3,
    coeff_gordonProduct_zero_of_small (by omega) (by omega) (by decide) (by omega),
    coeff_gordonProduct_zero_of_small (by omega) (by omega) (by decide) (by omega)⟩
end Witnesses
end PowerSeries

namespace QSeries
/-- Non-vacuity witness for `QSeries.tsum_andrewsGordon` at `r = 2`, `i = 2`, `q = 1 / 2`. -/
theorem tsum_andrewsGordon_half_witness :
    (∑' d : Fin 1 → ℕ, (1 / 2 : ℝ) ^ ((∑ m : Fin 1, QCalculus.suffixSum d m ^ 2) +
        ∑ m ∈ Finset.univ.filter (fun m : Fin 1 ↦ 1 ≤ m.val), QCalculus.suffixSum d m) /
      ∏ m : Fin 1, TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) (d m)) =
    (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2))⁻¹ *
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 5) ((1 / 2 : ℝ) ^ 5) *
        TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 5) *
        TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 3) ((1 / 2 : ℝ) ^ 5)) ∧
    (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2))⁻¹ *
      (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 5) ((1 / 2 : ℝ) ^ 5) *
        TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 5) *
        TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 3) ((1 / 2 : ℝ) ^ 5)) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hq5 : ‖(1 / 2 : ℝ) ^ 5‖ < 1 := by norm_num
  refine ⟨tsum_andrewsGordon (r := 2) (i := 2) (by omega) (by omega) (by omega) hq,
    mul_ne_zero (inv_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))
      (mul_ne_zero (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5)
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (by norm_num)))
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (by norm_num)))⟩
end QSeries
