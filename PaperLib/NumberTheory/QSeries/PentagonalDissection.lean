module

public import PaperLib.Combinatorics.Enumerative.ColoredPartitionCongruence

/-!
# Higher-Modulus Pentagonal Dissections and Congruences for $p_{-3}(n)$ Modulo 5 and 7

This module establishes the Saikia--Boruah higher-modulus congruences for the $3$-colored
partition function `Combinatorics.weightedPartitionCount (fun _ ↦ 3)` modulo $5$ and modulo $7$
via elementary finite-sum involutions and bijections on $\mathbb{Z}^2$ paired with formal
power-series dissection:

1. **Mod-$5$ dissection of $E_{\mathbb{Z}}(X)^2$ and $p_{-3}(25 N + 22) \equiv 0 \pmod{5}$**:
   Using sign-reversing involutions on $\{(k, m) \in \mathbb{Z}^2 \mid \omega(k) + \omega(m) =
   5 N + 2\}$ in coordinates $X = 6k - 1$, $Y = 6m - 1$, we prove
   `PowerSeries.dissect_five_two_pentagonalSeries_sq`:
   `dissect 5 2 (pentagonalSeries ℤ ^ 2) = -expand 5 _ (pentagonalSeries ℤ ^ 2)`.
   Reducing modulo $5$ and applying `dissect 5 4` together with
   `Nat.Partition.dissect_five_four_partitionSeries_zmod5` yields
   `Combinatorics.weightedPartitionCount_const_three_twenty_five_mul_add_twenty_two_mod_five`.
2. **Mod-$7$ dissection of $E_{\mathbb{Z}/7\mathbb{Z}}(X)^4$ and
   $p_{-3}(49 N + 7 M + 1) \equiv 0 \pmod{7}$**:
   Writing $2 E(X)^4 = 2 E(X) J(X)$ as a bilateral sum over $\omega(k) + m(m + 1)/2$ and
   partitioning solutions at $7 N + 1$ via the two lattice lifts $T_{\pm 1}$ on
   $(X, Y) = (6k - 1, 2m + 1)$, we prove `PowerSeries.dissect_seven_one_pentagonalSeries_pow_four`:
   `dissect 7 1 (pentagonalSeries (ZMod 7) ^ 4) = 3 • pentagonalSeries (ZMod 7) ^ 4`.
   Hence `dissect 7 1 (weightedPartitionSeries (ZMod 7) (fun _ ↦ 3)) = 3 • jacobiCubeSeries
   (ZMod 7)`, whose $(7, M)$-dissections vanish for $M \in \{2, 4, 5, 6\}$, giving
   `Combinatorics.weightedPartitionCount_const_three_mod_seven`.

## Main declarations

- `PowerSeries.dissect_five_two_pentagonalSeries_sq`,
  `PowerSeries.dissect_five_two_pentagonalSeries_sq_ring`,
  `PowerSeries.dissect_seven_one_pentagonalSeries_pow_four`,
  `PowerSeries.dissect_seven_one_pentagonalSeries_pow_four_ring`,
  `PowerSeries.dissect_seven_jacobiCubeSeries_of_mem`,
  `PowerSeries.dissect_seven_jacobiCubeSeries_of_mem_ring`:
  mod-$5$ and mod-$7$ dissection identities for powers of `PowerSeries.pentagonalSeries` and
  `PowerSeries.jacobiCubeSeries`.
- `PowerSeries.dissect_five_two_weightedPartitionSeries_three_mod_five`,
  `PowerSeries.dissect_twenty_five_twenty_two_weightedPartitionSeries_three_mod_five`,
  `Combinatorics.weightedPartitionCount_const_three_twenty_five_mul_add_twenty_two_mod_five`:
  the $(5, 2)$-dissection of `weightedPartitionSeries (ZMod 5) (fun _ ↦ 3)`, $(25, 22)$-vanishing,
  and `p_{-3}(25 * N + 22) ≡ 0 [MOD 5]`.
- `PowerSeries.dissect_seven_one_weightedPartitionSeries_three_mod_seven`,
  `PowerSeries.dissect_forty_nine_weightedPartitionSeries_three_mod_seven_of_mem`,
  `Combinatorics.weightedPartitionCount_const_three_mod_seven_of_mem`,
  `Combinatorics.weightedPartitionCount_const_three_mod_seven_of_eq`,
  `Combinatorics.weightedPartitionCount_const_three_mod_seven`,
  `Combinatorics.weightedPartitionCount_const_three_sharpness`:
  the $(7, 1)$-dissection of `weightedPartitionSeries (ZMod 7) (fun _ ↦ 3)`, congruences
  `p_{-3}(49 * N + 7 * M + 1) ≡ 0 [MOD 7]` for `M ∈ {2, 4, 5, 6}`, and residue-class sharpness.

## References

* James A. Sellers, Roberto Tauraso, *Arithmetic properties of MacMahon-type sums of divisors*,
  arXiv:2411.11404 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

/-! ### Part 1: Elementary Lattice Involutions for `dissect 5 2 (pentagonalSeries ℤ ^ 2)` -/

section CommonHelpers

private lemma map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma map_jacobiCubeSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (jacobiCubeSeries R) = jacobiCubeSeries S := by
  ext n; rw [coeff_map, coeff_jacobiCubeSeries, coeff_jacobiCubeSeries]
  dsimp only; split_ifs <;> simp [map_ofNat]

private lemma negOnePow_eq_neg_of_sub_odd {a b : ℤ} (h : (b - a) % 2 = 1) :
    (Int.negOnePow b : ℤ) = -(Int.negOnePow a : ℤ) := by
  set t := (b - a - 1) / 2
  have hb : b = a + (2 * t + 1) := by omega
  have h1 : (Int.negOnePow (2 * t + 1) : ℤ) = -1 := by
    rw [Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_one, one_mul, Units.val_neg,
      Units.val_one]
  rw [hb, Int.negOnePow_add, Units.val_mul, h1]
  ring

private lemma negOnePow_natCast_int (k : ℕ) : (Int.negOnePow (k : ℤ) : ℤ) = (-1 : ℤ) ^ k := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · rw [Nat.cast_mul, Nat.cast_ofNat, Int.negOnePow_two_mul, Units.val_one, pow_mul]; norm_num
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Int.negOnePow_add,
      Int.negOnePow_two_mul, Int.negOnePow_one, Units.val_mul, Units.val_one, Units.val_neg,
      pow_add, pow_mul]
    norm_num

private lemma sum_eq_zero_of_sign_involution {α : Type*} (s : Finset α)
    (f : α → ℤ) (g : α → α) (hg_mem : ∀ x ∈ s, g x ∈ s)
    (hg_inv : ∀ x ∈ s, g (g x) = x) (hg_sign : ∀ x ∈ s, f (g x) = -f x) :
    ∑ x ∈ s, f x = 0 := by
  have h1 : ∑ x ∈ s, f x = ∑ x ∈ s, f (g x) :=
    (Finset.sum_nbij' g g hg_mem hg_mem hg_inv hg_inv fun _ _ ↦ rfl).symm
  have h2 : ∑ x ∈ s, f (g x) = -∑ x ∈ s, f x := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hg_sign
  linarith

private lemma twenty_four_mul_pentagonal_add_one (k : ℤ) :
    24 * (pentagonal k : ℤ) + 1 = (6 * k - 1) ^ 2 := by
  have h := two_mul_natCast_pentagonal k
  rw [show (6 * k - 1) ^ 2 = 12 * (k * (3 * k - 1)) + 1 by ring, ← h]; ring

end CommonHelpers

section DissectFiveTwo

private def pentPairs (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
    fun p ↦ pentagonal p.1 + pentagonal p.2 = n

private lemma mem_pentPairs_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ pentPairs n ↔ pentagonal p.1 + pentagonal p.2 = n := by
  simp only [pentPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨And.right, fun h ↦
    ⟨⟨neg_le_and_le_of_pentagonal_le (by omega), neg_le_and_le_of_pentagonal_le (by omega)⟩, h⟩⟩

private lemma coeff_pentagonalSeries_sq (n : ℕ) :
    coeff n (pentagonalSeries ℤ ^ 2) =
      ∑ p ∈ pentPairs n, (Int.negOnePow (p.1 + p.2) : ℤ) := by
  rw [sq, coeff_mul]; symm
  refine Finset.sum_of_injOn (fun p : ℤ × ℤ ↦ (pentagonal p.1, pentagonal p.2))
    (fun _ _ _ _ h ↦ Prod.ext (pentagonal_injective (Prod.mk.inj h).1)
      (pentagonal_injective (Prod.mk.inj h).2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, mem_pentPairs_iff] at hp
    exact Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr hp)
  · intro x hx hnot
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : x.1 ∈ Set.range pentagonal
    · obtain ⟨k, hk⟩ := h1
      by_cases h2 : x.2 ∈ Set.range pentagonal
      · obtain ⟨m, hm⟩ := h2
        exact absurd ⟨(k, m), mem_pentPairs_iff.mpr (by dsimp; rw [hk, hm]; exact hx),
          Prod.ext hk hm⟩ hnot
      · rw [coeff_pentagonalSeries_eq_zero ℤ h2, mul_zero]
    · rw [coeff_pentagonalSeries_eq_zero ℤ h1, zero_mul]
  · intro p _
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, Int.cast_id,
      Int.cast_id, Int.negOnePow_add, Units.val_mul]

private lemma pent_sum_eq_iff_sq_sum (k m : ℤ) (n : ℕ) :
    pentagonal k + pentagonal m = n ↔
      (6 * k - 1) ^ 2 + (6 * m - 1) ^ 2 = 24 * (n : ℤ) + 2 := by
  have hk := twenty_four_mul_pentagonal_add_one k
  have hm := twenty_four_mul_pentagonal_add_one m
  have hcast : ((pentagonal k + pentagonal m : ℕ) : ℤ) =
      (pentagonal k : ℤ) + (pentagonal m : ℤ) := Nat.cast_add _ _
  constructor <;> intro h <;> omega

private lemma pent_sum_eq_of_sq_eq {k₁ m₁ k₂ m₂ : ℤ}
    (h : (6 * k₁ - 1) ^ 2 + (6 * m₁ - 1) ^ 2 = (6 * k₂ - 1) ^ 2 + (6 * m₂ - 1) ^ 2) :
    pentagonal k₁ + pentagonal m₁ = pentagonal k₂ + pentagonal m₂ :=
  (pent_sum_eq_iff_sq_sum k₁ m₁ _).mpr <| by
    have h2 := (pent_sum_eq_iff_sq_sum k₂ m₂ (pentagonal k₂ + pentagonal m₂)).mp rfl
    linarith

private abbrev pentCondA (p : ℤ × ℤ) : Prop := (5 : ℤ) ∣ 3 * (6 * p.1 - 1) - 4 * (6 * p.2 - 1)

private abbrev pentCondB (p : ℤ × ℤ) : Prop := (5 : ℤ) ∣ 3 * (6 * p.1 - 1) + 4 * (6 * p.2 - 1)

private def pentInvA (p : ℤ × ℤ) : ℤ × ℤ :=
  ((3 * p.1 - 4 * p.2 + 1) / 5, (-4 * p.1 - 3 * p.2 + 2) / 5)

private def pentInvB (p : ℤ × ℤ) : ℤ × ℤ :=
  ((-3 * p.1 - 4 * p.2 + 2) / 5, (-4 * p.1 + 3 * p.2 + 1) / 5)

private def pentLiftB (q : ℤ × ℤ) : ℤ × ℤ := (3 * q.1 + 4 * q.2 - 1, 4 * q.1 - 3 * q.2)

private def pentDropB (p : ℤ × ℤ) : ℤ × ℤ := ((1 - (pentInvB p).1) / 5, (1 - (pentInvB p).2) / 5)

private lemma pentCondA_iff (p : ℤ × ℤ) : pentCondA p ↔ (5 : ℤ) ∣ 3 * p.1 - 4 * p.2 + 1 := by
  simp only [pentCondA, Int.dvd_iff_emod_eq_zero]; omega

private lemma pentCondB_iff (p : ℤ × ℤ) : pentCondB p ↔ (5 : ℤ) ∣ -3 * p.1 - 4 * p.2 + 2 := by
  simp only [pentCondB, Int.dvd_iff_emod_eq_zero]; omega

private lemma pentInvA_mul_five {p : ℤ × ℤ} (h : pentCondA p) :
    5 * (pentInvA p).1 = 3 * p.1 - 4 * p.2 + 1 ∧
      5 * (pentInvA p).2 = -4 * p.1 - 3 * p.2 + 2 := by
  have hd1 : (5 : ℤ) ∣ 3 * p.1 - 4 * p.2 + 1 := (pentCondA_iff p).mp h
  have hd2 : (5 : ℤ) ∣ -4 * p.1 - 3 * p.2 + 2 := by
    rw [Int.dvd_iff_emod_eq_zero] at hd1 ⊢; omega
  exact ⟨Int.mul_ediv_cancel' hd1, Int.mul_ediv_cancel' hd2⟩

private lemma pentInvA_props {p : ℤ × ℤ} (h : pentCondA p) :
    pentagonal (pentInvA p).1 + pentagonal (pentInvA p).2 = pentagonal p.1 + pentagonal p.2 ∧
      pentCondA (pentInvA p) ∧ pentInvA (pentInvA p) = p ∧
      (Int.negOnePow ((pentInvA p).1 + (pentInvA p).2) : ℤ) = -(Int.negOnePow (p.1 + p.2) : ℤ) := by
  obtain ⟨h1, h2⟩ := pentInvA_mul_five h
  have hX : 5 * (6 * (pentInvA p).1 - 1) = 3 * (6 * p.1 - 1) - 4 * (6 * p.2 - 1) := by linarith
  have hY : 5 * (6 * (pentInvA p).2 - 1) = -4 * (6 * p.1 - 1) - 3 * (6 * p.2 - 1) := by linarith
  have hsq : 25 * ((6 * (pentInvA p).1 - 1) ^ 2 + (6 * (pentInvA p).2 - 1) ^ 2) =
      25 * ((6 * p.1 - 1) ^ 2 + (6 * p.2 - 1) ^ 2) := by
    rw [show 25 * ((6 * (pentInvA p).1 - 1) ^ 2 + (6 * (pentInvA p).2 - 1) ^ 2) =
      (5 * (6 * (pentInvA p).1 - 1)) ^ 2 + (5 * (6 * (pentInvA p).2 - 1)) ^ 2 by ring, hX, hY]
    ring
  have hcond : pentCondA (pentInvA p) := (pentCondA_iff _).mpr ⟨p.1, by linarith⟩
  obtain ⟨h1', h2'⟩ := pentInvA_mul_five hcond
  have hodd : ((pentInvA p).1 + (pentInvA p).2 - (p.1 + p.2)) % 2 = 1 := by
    have h5d : 5 * ((pentInvA p).1 + (pentInvA p).2 - (p.1 + p.2)) =
        2 * (-3 * p.1 - 6 * p.2 + 1) + 1 := by linarith
    omega
  exact ⟨pent_sum_eq_of_sq_eq (by linarith), hcond, Prod.ext (by omega) (by omega),
    negOnePow_eq_neg_of_sub_odd hodd⟩

private lemma pentInvB_mul_five {p : ℤ × ℤ} (h : pentCondB p) :
    5 * (pentInvB p).1 = -3 * p.1 - 4 * p.2 + 2 ∧
      5 * (pentInvB p).2 = -4 * p.1 + 3 * p.2 + 1 := by
  have hd1 : (5 : ℤ) ∣ -3 * p.1 - 4 * p.2 + 2 := (pentCondB_iff p).mp h
  have hd2 : (5 : ℤ) ∣ -4 * p.1 + 3 * p.2 + 1 := by
    rw [Int.dvd_iff_emod_eq_zero] at hd1 ⊢; omega
  exact ⟨Int.mul_ediv_cancel' hd1, Int.mul_ediv_cancel' hd2⟩

private lemma pentInvB_props {p : ℤ × ℤ} (h : pentCondB p) :
    pentagonal (pentInvB p).1 + pentagonal (pentInvB p).2 = pentagonal p.1 + pentagonal p.2 ∧
      pentCondB (pentInvB p) ∧ pentInvB (pentInvB p) = p ∧
      (Int.negOnePow ((pentInvB p).1 + (pentInvB p).2) : ℤ) = -(Int.negOnePow (p.1 + p.2) : ℤ) := by
  obtain ⟨h1, h2⟩ := pentInvB_mul_five h
  have hX : 5 * (6 * (pentInvB p).1 - 1) = -3 * (6 * p.1 - 1) - 4 * (6 * p.2 - 1) := by linarith
  have hY : 5 * (6 * (pentInvB p).2 - 1) = -4 * (6 * p.1 - 1) + 3 * (6 * p.2 - 1) := by linarith
  have hsq : 25 * ((6 * (pentInvB p).1 - 1) ^ 2 + (6 * (pentInvB p).2 - 1) ^ 2) =
      25 * ((6 * p.1 - 1) ^ 2 + (6 * p.2 - 1) ^ 2) := by
    rw [show 25 * ((6 * (pentInvB p).1 - 1) ^ 2 + (6 * (pentInvB p).2 - 1) ^ 2) =
      (5 * (6 * (pentInvB p).1 - 1)) ^ 2 + (5 * (6 * (pentInvB p).2 - 1)) ^ 2 by ring, hX, hY]
    ring
  have hcond : pentCondB (pentInvB p) := (pentCondB_iff _).mpr ⟨p.1, by linarith⟩
  obtain ⟨h1', h2'⟩ := pentInvB_mul_five hcond
  have hodd : ((pentInvB p).1 + (pentInvB p).2 - (p.1 + p.2)) % 2 = 1 := by
    have h5d : 5 * ((pentInvB p).1 + (pentInvB p).2 - (p.1 + p.2)) =
        2 * (-6 * p.1 - 3 * p.2 + 1) + 1 := by linarith
    omega
  exact ⟨pent_sum_eq_of_sq_eq (by linarith), hcond, Prod.ext (by omega) (by omega),
    negOnePow_eq_neg_of_sub_odd hodd⟩

private lemma pentCondB_of_mem_five_mul_add_two {N : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ pentPairs (5 * N + 2)) (hnA : ¬pentCondA p) : pentCondB p := by
  rw [mem_pentPairs_iff, pent_sum_eq_iff_sq_sum] at hp
  push_cast at hp
  set X := 6 * p.1 - 1
  set Y := 6 * p.2 - 1
  have h5 : (5 : ℤ) ∣ X ^ 2 + Y ^ 2 := ⟨24 * (N : ℤ) + 10, by linarith⟩
  have hmul : (5 : ℤ) ∣ (3 * X - 4 * Y) * (3 * X + 4 * Y) := by
    rw [show (3 * X - 4 * Y) * (3 * X + 4 * Y) = 9 * (X ^ 2 + Y ^ 2) - 25 * Y ^ 2 by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h5 9) ⟨5 * Y ^ 2, by ring⟩
  have hp5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  exact (hp5.dvd_or_dvd hmul).resolve_left hnA

private lemma pentLiftB_props (q : ℤ × ℤ) :
    pentagonal (pentLiftB q).1 + pentagonal (pentLiftB q).2 =
      25 * (pentagonal q.1 + pentagonal q.2) + 2 ∧
      (pentCondA (pentLiftB q) ↔ pentCondB q) ∧
      pentInvB (pentLiftB q) = (1 - 5 * q.1, 1 - 5 * q.2) ∧
      pentDropB (pentLiftB q) = q ∧ pentCondA (pentInvB (pentLiftB q)) ∧
      (Int.negOnePow ((pentLiftB q).1 + (pentLiftB q).2) : ℤ) =
        -(Int.negOnePow (q.1 + q.2) : ℤ) := by
  have hX : 6 * (pentLiftB q).1 - 1 = 3 * (6 * q.1 - 1) + 4 * (6 * q.2 - 1) := by
    dsimp [pentLiftB]; ring
  have hY : 6 * (pentLiftB q).2 - 1 = 4 * (6 * q.1 - 1) - 3 * (6 * q.2 - 1) := by
    dsimp [pentLiftB]; ring
  have hsq : (6 * (pentLiftB q).1 - 1) ^ 2 + (6 * (pentLiftB q).2 - 1) ^ 2 =
      25 * ((6 * q.1 - 1) ^ 2 + (6 * q.2 - 1) ^ 2) := by rw [hX, hY]; ring
  have hq := (pent_sum_eq_iff_sq_sum q.1 q.2 (pentagonal q.1 + pentagonal q.2)).mp rfl
  push_cast at hq
  have hpent : pentagonal (pentLiftB q).1 + pentagonal (pentLiftB q).2 =
      25 * (pentagonal q.1 + pentagonal q.2) + 2 :=
    (pent_sum_eq_iff_sq_sum _ _ _).mpr <| by push_cast; linarith
  have hiff : pentCondA (pentLiftB q) ↔ pentCondB q := by
    simp only [pentLiftB, Int.dvd_iff_emod_eq_zero]; omega
  have hinvB : pentInvB (pentLiftB q) = (1 - 5 * q.1, 1 - 5 * q.2) := by
    dsimp [pentInvB, pentLiftB]
    refine Prod.ext ?_ ?_
    · rw [show -3 * (3 * q.1 + 4 * q.2 - 1) - 4 * (4 * q.1 - 3 * q.2) + 2 =
          5 * (1 - 5 * q.1) by ring]; omega
    · rw [show -4 * (3 * q.1 + 4 * q.2 - 1) + 3 * (4 * q.1 - 3 * q.2) + 1 =
          5 * (1 - 5 * q.2) by ring]; omega
  have hdrop : pentDropB (pentLiftB q) = q := by
    dsimp [pentDropB]; rw [hinvB]; exact Prod.ext (by omega) (by omega)
  have hcondA' : pentCondA (pentInvB (pentLiftB q)) := by
    rw [hinvB, pentCondA_iff]; exact ⟨-3 * q.1 + 4 * q.2, by ring⟩
  have hodd : ((pentLiftB q).1 + (pentLiftB q).2 - (q.1 + q.2)) % 2 = 1 := by
    dsimp [pentLiftB]; omega
  exact ⟨hpent, hiff, hinvB, hdrop, hcondA', negOnePow_eq_neg_of_sub_odd hodd⟩

private lemma pentLiftB_dropB_eq {p : ℤ × ℤ} (hB : pentCondB p) (hA' : pentCondA (pentInvB p)) :
    pentLiftB (pentDropB p) = p := by
  obtain ⟨_, hcondB', hinv, _⟩ := pentInvB_props hB
  have hdA' := (pentCondA_iff (pentInvB p)).mp hA'
  have hdB' := (pentCondB_iff (pentInvB p)).mp hcondB'
  have h51 : (5 : ℤ) ∣ 1 - (pentInvB p).1 := by
    rw [Int.dvd_iff_emod_eq_zero] at hdA' hdB' ⊢; omega
  have h52 : (5 : ℤ) ∣ 1 - (pentInvB p).2 := by
    rw [Int.dvd_iff_emod_eq_zero] at hdA' hdB' ⊢; omega
  have hq1 : 1 - 5 * (pentDropB p).1 = (pentInvB p).1 := by
    dsimp [pentDropB]; linarith [Int.mul_ediv_cancel' h51]
  have hq2 : 1 - 5 * (pentDropB p).2 = (pentInvB p).2 := by
    dsimp [pentDropB]; linarith [Int.mul_ediv_cancel' h52]
  have hinv_eq : pentInvB (pentLiftB (pentDropB p)) = pentInvB p := by
    rw [(pentLiftB_props (pentDropB p)).2.2.1, hq1, hq2]
  have hB_lift : pentCondB (pentLiftB (pentDropB p)) := by
    rw [pentCondB_iff]; refine ⟨-5 * (pentDropB p).1 + 1, ?_⟩; dsimp [pentLiftB]; ring
  have h2 := (pentInvB_props hB_lift).2.2.1
  rw [hinv_eq, hinv] at h2
  exact h2.symm

private lemma sum_pentPairs_five_mul_add_two_eq (N : ℕ) :
    ∑ p ∈ pentPairs (5 * N + 2), (Int.negOnePow (p.1 + p.2) : ℤ) =
      ∑ p ∈ (pentPairs (5 * N + 2)).filter
          (fun p ↦ ¬pentCondA p ∧ pentCondA (pentInvB p)),
        (Int.negOnePow (p.1 + p.2) : ℤ) := by
  set S := pentPairs (5 * N + 2)
  let f : ℤ × ℤ → ℤ := fun p ↦ (Int.negOnePow (p.1 + p.2) : ℤ)
  rw [← Finset.sum_filter_add_sum_filter_not S pentCondA]
  have hA : ∑ p ∈ S.filter pentCondA, f p = 0 := by
    refine sum_eq_zero_of_sign_involution _ f pentInvA ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, mem_pentPairs_iff] at hp ⊢
      obtain ⟨hp1, hp2, _, _⟩ := pentInvA_props hp.2
      exact ⟨by omega, hp2⟩
    · intro p hp; exact (pentInvA_props (Finset.mem_filter.mp hp).2).2.2.1
    · intro p hp; exact (pentInvA_props (Finset.mem_filter.mp hp).2).2.2.2
  rw [hA, zero_add]
  have hsplit : (∑ p ∈ S.filter (fun p ↦ ¬pentCondA p), f p) =
      (∑ p ∈ (S.filter (fun p ↦ ¬pentCondA p)).filter (fun p ↦ pentCondA (pentInvB p)), f p) +
        (∑ p ∈ (S.filter (fun p ↦ ¬pentCondA p)).filter (fun p ↦ ¬pentCondA (pentInvB p)), f p) :=
    (Finset.sum_filter_add_sum_filter_not _ _ f).symm
  have hB1 : ∑ p ∈ (S.filter (fun p ↦ ¬pentCondA p)).filter
      (fun p ↦ ¬pentCondA (pentInvB p)), f p = 0 := by
    refine sum_eq_zero_of_sign_involution _ f pentInvB ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      have hB : pentCondB p := pentCondB_of_mem_five_mul_add_two hp.1.1 hp.1.2
      obtain ⟨hpent, _, hinv, _⟩ := pentInvB_props hB
      refine ⟨⟨mem_pentPairs_iff.mpr ?_, hp.2⟩, ?_⟩
      · have := mem_pentPairs_iff.mp hp.1.1; omega
      · rw [hinv]; exact hp.1.2
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact (pentInvB_props (pentCondB_of_mem_five_mul_add_two hp.1.1 hp.1.2)).2.2.1
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact (pentInvB_props (pentCondB_of_mem_five_mul_add_two hp.1.1 hp.1.2)).2.2.2
  rw [hsplit, hB1, add_zero, Finset.filter_filter]

/-- **Mod-5 square pentagonal dissection**: over `ℤ`,
`dissect 5 2 (pentagonalSeries ℤ ^ 2) = - expand 5 (NeZero.ne 5) (pentagonalSeries ℤ ^ 2)`. -/
theorem dissect_five_two_pentagonalSeries_sq :
    dissect 5 2 (pentagonalSeries ℤ ^ 2) =
      -expand 5 (NeZero.ne 5) (pentagonalSeries ℤ ^ 2) := by
  ext N
  rw [coeff_dissect, map_neg, coeff_pentagonalSeries_sq, sum_pentPairs_five_mul_add_two_eq]
  let f : ℤ × ℤ → ℤ := fun p ↦ (Int.negOnePow (p.1 + p.2) : ℤ)
  by_cases h5 : 5 ∣ N
  · obtain ⟨M, rfl⟩ := h5
    rw [coeff_expand_mul, coeff_pentagonalSeries_sq]
    have hsplitM : ∑ q ∈ pentPairs M, f q =
        (∑ q ∈ (pentPairs M).filter pentCondB, f q) +
          ∑ q ∈ (pentPairs M).filter (fun q ↦ ¬pentCondB q), f q :=
      (Finset.sum_filter_add_sum_filter_not _ _ f).symm
    have hB0 : ∑ q ∈ (pentPairs M).filter pentCondB, f q = 0 := by
      refine sum_eq_zero_of_sign_involution _ f pentInvB ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter, mem_pentPairs_iff] at hq ⊢
        obtain ⟨hpent, hcond, _, _⟩ := pentInvB_props hq.2
        exact ⟨by omega, hcond⟩
      · intro q hq; exact (pentInvB_props (Finset.mem_filter.mp hq).2).2.2.1
      · intro q hq; exact (pentInvB_props (Finset.mem_filter.mp hq).2).2.2.2
    rw [hsplitM, hB0, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' pentDropB pentLiftB ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, mem_pentPairs_iff] at hp
      have hB : pentCondB p := pentCondB_of_mem_five_mul_add_two (mem_pentPairs_iff.mpr hp.1) hp.2.1
      have heq := pentLiftB_dropB_eq hB hp.2.2
      obtain ⟨hpent, hiff, _, _, _, _⟩ := pentLiftB_props (pentDropB p)
      rw [heq] at hpent hiff
      rw [Finset.mem_filter, mem_pentPairs_iff]
      exact ⟨by omega, fun hBq ↦ hp.2.1 (hiff.mpr hBq)⟩
    · intro q hq
      rw [Finset.mem_filter, mem_pentPairs_iff] at hq
      obtain ⟨hpent, hiff, _, _, hcondA', _⟩ := pentLiftB_props q
      rw [Finset.mem_filter, mem_pentPairs_iff]
      exact ⟨by omega, fun hAp ↦ hq.2 (hiff.mp hAp), hcondA'⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact pentLiftB_dropB_eq (pentCondB_of_mem_five_mul_add_two hp.1 hp.2.1) hp.2.2
    · intro q _; exact (pentLiftB_props q).2.2.2.1
    · intro p hp
      rw [Finset.mem_filter] at hp
      have heq := pentLiftB_dropB_eq (pentCondB_of_mem_five_mul_add_two hp.1 hp.2.1) hp.2.2
      have hsign := (pentLiftB_props (pentDropB p)).2.2.2.2.2
      rwa [heq] at hsign
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5, neg_zero]
    have hempty : (pentPairs (5 * N + 2)).filter
        (fun p ↦ ¬pentCondA p ∧ pentCondA (pentInvB p)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp ⟨hnA, hA'⟩
      have heq := pentLiftB_dropB_eq (pentCondB_of_mem_five_mul_add_two hp hnA) hA'
      have hpent := (pentLiftB_props (pentDropB p)).1
      rw [heq, mem_pentPairs_iff.mp hp] at hpent
      exact h5 ⟨(pentagonal (pentDropB p).1 + pentagonal (pentDropB p).2 : ℕ), by omega⟩
    rw [hempty, Finset.sum_empty]

/-- **Mod-5 square pentagonal dissection over any commutative ring**: for every commutative ring
`R`, `dissect 5 2 (pentagonalSeries R ^ 2) = - expand 5 (NeZero.ne 5) (pentagonalSeries R ^ 2)`.
-/
theorem dissect_five_two_pentagonalSeries_sq_ring (R : Type*) [CommRing R] :
    dissect 5 2 (pentagonalSeries R ^ 2) =
      -expand 5 (NeZero.ne 5) (pentagonalSeries R ^ 2) := by
  have h := congrArg (map (Int.castRingHom R)) dissect_five_two_pentagonalSeries_sq
  rwa [← dissect_map, map_neg, map_expand, map_pow, map_pentagonalSeries] at h

end DissectFiveTwo

/-! ### Part 2: Mod-7 Dissection of `pentagonalSeries (ZMod 7) ^ 4` -/

section DissectSevenOne

private def intTri (m : ℤ) : ℕ := (m * (m + 1) / 2).toNat

private lemma two_mul_natCast_intTri (m : ℤ) : 2 * (intTri m : ℤ) = m * (m + 1) := by
  have hnonneg : 0 ≤ m * (m + 1) := by rcases le_or_gt 0 m with hm | hm <;> nlinarith
  have hdvd : (2 : ℤ) ∣ m * (m + 1) := by
    rcases Int.even_or_odd' m with ⟨r, rfl | rfl⟩
    · exact ⟨r * (2 * r + 1), by ring⟩
    · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
  rw [intTri, Int.toNat_of_nonneg (Int.ediv_nonneg hnonneg (by decide)), Int.mul_ediv_cancel' hdvd]

private lemma intTri_natCast (k : ℕ) : intTri (k : ℤ) = k * (k + 1) / 2 := by
  have h1 := two_mul_natCast_intTri k
  have h2z : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  omega

private lemma intTri_neg_sub_one (m : ℤ) : intTri (-m - 1) = intTri m := by
  have h1 := two_mul_natCast_intTri (-m - 1)
  have h2 := two_mul_natCast_intTri m
  have heq : (-m - 1) * ((-m - 1) + 1) = m * (m + 1) := by ring
  omega

private lemma intTri_le_bounds {m : ℤ} {n : ℕ} (h : intTri m ≤ n) :
    -(n + 1 : ℤ) ≤ m ∧ m ≤ n := by
  have h2 := two_mul_natCast_intTri m
  constructor <;> by_contra! hlt <;> nlinarith

private lemma intTri_eq_iff (m : ℤ) (k : ℕ) :
    intTri m = k * (k + 1) / 2 ↔ m = (k : ℤ) ∨ m = -(k : ℤ) - 1 := by
  have h1 := two_mul_natCast_intTri m
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  constructor
  · intro hm
    have hmul : (m - (k : ℤ)) * (m + (k : ℤ) + 1) = 0 := by
      have hcast : ((k * (k + 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by push_cast; ring
      have hzm : (intTri m : ℤ) = ((k * (k + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hm
      linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · left; omega
    · right; omega
  · rintro (rfl | rfl)
    · exact intTri_natCast k
    · rw [intTri_neg_sub_one, intTri_natCast]

private lemma sqrt_eight_mul_tri_add_one (r : ℕ) :
    (Nat.sqrt (8 * (r * (r + 1) / 2) + 1) - 1) / 2 = r := by
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
  have hsq : 8 * (r * (r + 1) / 2) + 1 = (2 * r + 1) * (2 * r + 1) := by linarith
  rw [hsq, Nat.sqrt_eq]; omega

private lemma two_mul_coeff_jacobiCubeSeries (b : ℕ) :
    2 * coeff b (jacobiCubeSeries ℤ) =
      ∑ m ∈ (Finset.Icc (-(b + 1 : ℤ)) (b + 1)).filter (fun m ↦ intTri m = b),
        (Int.negOnePow m : ℤ) * (2 * m + 1) := by
  rw [coeff_jacobiCubeSeries]; dsimp only
  set k := (Nat.sqrt (8 * b + 1) - 1) / 2
  split_ifs with hk
  · have hfilt : (Finset.Icc (-(b + 1 : ℤ)) (b + 1)).filter (fun m ↦ intTri m = b) =
        {(k : ℤ), -(k : ℤ) - 1} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hm⟩; rw [← hk] at hm; exact (intTri_eq_iff m k).mp hm
      · rintro (rfl | rfl)
        · have hb := intTri_le_bounds (by rw [intTri_natCast, hk] : intTri (k : ℤ) ≤ b)
          exact ⟨⟨hb.1, by omega⟩, by rw [intTri_natCast, hk]⟩
        · have hb := intTri_le_bounds
            (by rw [intTri_neg_sub_one, intTri_natCast, hk] : intTri (-(k : ℤ) - 1) ≤ b)
          exact ⟨⟨hb.1, by omega⟩, by rw [intTri_neg_sub_one, intTri_natCast, hk]⟩
    rw [hfilt, Finset.sum_pair (by omega : (k : ℤ) ≠ -(k : ℤ) - 1)]
    have hneg : (Int.negOnePow (-(k : ℤ) - 1) : ℤ) * (2 * (-(k : ℤ) - 1) + 1) =
        (Int.negOnePow (k : ℤ) : ℤ) * (2 * (k : ℤ) + 1) := by
      have hp : (Int.negOnePow (-(k : ℤ) - 1) : ℤ) = -(Int.negOnePow (k : ℤ) : ℤ) := by
        rw [show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring, Int.negOnePow_neg, Int.negOnePow_add,
          Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one]
        ring
      rw [hp]; ring
    rw [hneg, negOnePow_natCast_int]; ring
  · have hfilt : (Finset.Icc (-(b + 1 : ℤ)) (b + 1)).filter (fun m ↦ intTri m = b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m _ hm
      rcases le_or_gt 0 m with hm0 | hm0
      · have hk' : m.toNat * (m.toNat + 1) / 2 = b := by
          rw [← intTri_natCast, Int.toNat_of_nonneg hm0, hm]
        have hsqrt : k = m.toNat := by dsimp [k]; rw [← hk', sqrt_eight_mul_tri_add_one]
        exact hk (by rw [hsqrt, hk'])
      · set r := (-m - 1).toNat
        have hr : m = -(r : ℤ) - 1 := by omega
        have hk' : r * (r + 1) / 2 = b := by
          rw [← intTri_natCast, ← intTri_neg_sub_one, ← hr, hm]
        have hsqrt : k = r := by dsimp [k]; rw [← hk', sqrt_eight_mul_tri_add_one]
        exact hk (by rw [hsqrt, hk'])
    rw [hfilt, Finset.sum_empty, mul_zero]

private def pentTriPairs (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n + 1 : ℤ)) (n + 1) ×ˢ Finset.Icc (-(n + 1 : ℤ)) (n + 1)).filter
    fun p ↦ pentagonal p.1 + intTri p.2 = n

private lemma mem_pentTriPairs_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ pentTriPairs n ↔ pentagonal p.1 + intTri p.2 = n := by
  simp only [pentTriPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨And.right, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · have hb := neg_le_and_le_of_pentagonal_le (by omega : pentagonal p.1 ≤ n); omega
  · have hb := intTri_le_bounds (by omega : intTri p.2 ≤ n); omega

private lemma two_mul_coeff_pentagonalSeries_mul_jacobiCubeSeries (n : ℕ) :
    2 * coeff n (pentagonalSeries ℤ * jacobiCubeSeries ℤ) =
      ∑ p ∈ pentTriPairs n, (Int.negOnePow (p.1 + p.2) : ℤ) * (2 * p.2 + 1) := by
  rw [coeff_mul, Finset.mul_sum]; symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ ↦ (pentagonal p.1, intTri p.2))
    (t := Finset.antidiagonal n)
    (fun p hp ↦ Finset.mem_antidiagonal.mpr (mem_pentTriPairs_iff.mp hp))]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  by_cases ha : a ∈ Set.range pentagonal
  · obtain ⟨k, hk⟩ := ha
    have hfib : (pentTriPairs n).filter (fun p ↦ (pentagonal p.1, intTri p.2) = (a, b)) =
        Finset.image (fun m : ℤ ↦ (k, m))
          ((Finset.Icc (-(b + 1 : ℤ)) (b + 1)).filter (fun m ↦ intTri m = b)) := by
      ext ⟨k', m'⟩
      simp only [Finset.mem_filter, mem_pentTriPairs_iff, Prod.mk.injEq, Finset.mem_image,
        Finset.mem_Icc]
      constructor
      · rintro ⟨_, hk', hm'⟩
        have hkeq : k' = k := pentagonal_injective (hk'.trans hk.symm)
        have hbd := intTri_le_bounds (by omega : intTri m' ≤ b)
        exact ⟨m', ⟨⟨hbd.1, by omega⟩, hm'⟩, hkeq.symm, rfl⟩
      · rintro ⟨m, ⟨_, hm⟩, hk_eq, hm_eq⟩
        subst hk_eq; subst hm_eq
        exact ⟨by omega, hk, hm⟩
    rw [hfib, Finset.sum_image (fun x _ y _ h ↦ (Prod.mk.inj h).2), ← hk,
      coeff_pentagonalSeries_pentagonal, Int.cast_id]
    have hsum : (∑ m ∈ (Finset.Icc (-(b + 1 : ℤ)) (b + 1)).filter (fun m ↦ intTri m = b),
        (Int.negOnePow (k + m) : ℤ) * (2 * m + 1)) =
        (Int.negOnePow k : ℤ) *
          ∑ m ∈ (Finset.Icc (-(b + 1 : ℤ)) (b + 1)).filter (fun m ↦ intTri m = b),
            (Int.negOnePow m : ℤ) * (2 * m + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Int.negOnePow_add, Units.val_mul]; ring
    rw [hsum, ← two_mul_coeff_jacobiCubeSeries]; ring
  · have hfib : (pentTriPairs n).filter (fun p ↦ (pentagonal p.1, intTri p.2) = (a, b)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      exact ha ⟨p.1, (Prod.mk.inj hp).1⟩
    rw [hfib, Finset.sum_empty, coeff_pentagonalSeries_eq_zero ℤ ha, zero_mul, mul_zero]

private lemma twenty_four_mul_intTri_add_three (m : ℤ) :
    24 * (intTri m : ℤ) + 3 = 3 * (2 * m + 1) ^ 2 := by
  have h := two_mul_natCast_intTri m
  rw [show 3 * (2 * m + 1) ^ 2 = 12 * (m * (m + 1)) + 3 by ring, ← h]; ring

private lemma pent_tri_sum_eq_iff_sq (k m : ℤ) (n : ℕ) :
    pentagonal k + intTri m = n ↔
      (6 * k - 1) ^ 2 + 3 * (2 * m + 1) ^ 2 = 24 * (n : ℤ) + 4 := by
  have hk := twenty_four_mul_pentagonal_add_one k
  have hm := twenty_four_mul_intTri_add_three m
  have hcast : ((pentagonal k + intTri m : ℕ) : ℤ) =
      (pentagonal k : ℤ) + (intTri m : ℤ) := Nat.cast_add _ _
  constructor <;> intro h <;> omega

private def sevenMapPos (q : ℤ × ℤ) : ℤ × ℤ := (-2 * q.1 - q.2, -3 * q.1 + 2 * q.2 + 1)

private def sevenMapNeg (q : ℤ × ℤ) : ℤ × ℤ := (-2 * q.1 + q.2 + 1, 3 * q.1 + 2 * q.2)

private def sevenInvPos (p : ℤ × ℤ) : ℤ × ℤ :=
  ((-2 * p.1 - p.2 + 1) / 7, (-3 * p.1 + 2 * p.2 - 2) / 7)

private def sevenInvNeg (p : ℤ × ℤ) : ℤ × ℤ :=
  ((-2 * p.1 + p.2 + 2) / 7, (3 * p.1 + 2 * p.2 - 3) / 7)

private abbrev sevenCondPos (p : ℤ × ℤ) : Prop := (7 : ℤ) ∣ (6 * p.1 - 1) - 2 * (2 * p.2 + 1)

private abbrev sevenCondNeg (p : ℤ × ℤ) : Prop := (7 : ℤ) ∣ (6 * p.1 - 1) + 2 * (2 * p.2 + 1)

private lemma sevenMapPos_props (q : ℤ × ℤ) :
    pentagonal (sevenMapPos q).1 + intTri (sevenMapPos q).2 =
      7 * (pentagonal q.1 + intTri q.2) + 1 ∧
      sevenCondPos (sevenMapPos q) ∧ sevenInvPos (sevenMapPos q) = q ∧
      (Int.negOnePow ((sevenMapPos q).1 + (sevenMapPos q).2) : ℤ) =
        -(Int.negOnePow (q.1 + q.2) : ℤ) ∧
      (2 * (sevenMapPos q).2 + 1 : ℤ) = -(6 * q.1 - 1) + 2 * (2 * q.2 + 1) := by
  have hX : 6 * (sevenMapPos q).1 - 1 = -2 * (6 * q.1 - 1) - 3 * (2 * q.2 + 1) := by
    dsimp [sevenMapPos]; ring
  have hY : 2 * (sevenMapPos q).2 + 1 = -(6 * q.1 - 1) + 2 * (2 * q.2 + 1) := by
    dsimp [sevenMapPos]; ring
  have hsq : (6 * (sevenMapPos q).1 - 1) ^ 2 + 3 * (2 * (sevenMapPos q).2 + 1) ^ 2 =
      7 * ((6 * q.1 - 1) ^ 2 + 3 * (2 * q.2 + 1) ^ 2) := by rw [hX, hY]; ring
  have hq := (pent_tri_sum_eq_iff_sq q.1 q.2 (pentagonal q.1 + intTri q.2)).mp rfl
  push_cast at hq
  have hpent : pentagonal (sevenMapPos q).1 + intTri (sevenMapPos q).2 =
      7 * (pentagonal q.1 + intTri q.2) + 1 :=
    (pent_tri_sum_eq_iff_sq _ _ _).mpr <| by push_cast; linarith
  have hcond : sevenCondPos (sevenMapPos q) := ⟨-(2 * q.2 + 1), by rw [hX, hY]; ring⟩
  have hinv : sevenInvPos (sevenMapPos q) = q := by
    dsimp [sevenInvPos, sevenMapPos]
    refine Prod.ext ?_ ?_
    · rw [show -2 * (-2 * q.1 - q.2) - (-3 * q.1 + 2 * q.2 + 1) + 1 = 7 * q.1 by ring]; omega
    · rw [show -3 * (-2 * q.1 - q.2) + 2 * (-3 * q.1 + 2 * q.2 + 1) - 2 = 7 * q.2 by ring]; omega
  have hodd : ((sevenMapPos q).1 + (sevenMapPos q).2 - (q.1 + q.2)) % 2 = 1 := by
    dsimp [sevenMapPos]; omega
  exact ⟨hpent, hcond, hinv, negOnePow_eq_neg_of_sub_odd hodd, hY⟩

private lemma sevenMapNeg_props (q : ℤ × ℤ) :
    pentagonal (sevenMapNeg q).1 + intTri (sevenMapNeg q).2 =
      7 * (pentagonal q.1 + intTri q.2) + 1 ∧
      sevenCondNeg (sevenMapNeg q) ∧ sevenInvNeg (sevenMapNeg q) = q ∧
      (Int.negOnePow ((sevenMapNeg q).1 + (sevenMapNeg q).2) : ℤ) =
        -(Int.negOnePow (q.1 + q.2) : ℤ) ∧
      (2 * (sevenMapNeg q).2 + 1 : ℤ) = (6 * q.1 - 1) + 2 * (2 * q.2 + 1) := by
  have hX : 6 * (sevenMapNeg q).1 - 1 = -2 * (6 * q.1 - 1) + 3 * (2 * q.2 + 1) := by
    dsimp [sevenMapNeg]; ring
  have hY : 2 * (sevenMapNeg q).2 + 1 = (6 * q.1 - 1) + 2 * (2 * q.2 + 1) := by
    dsimp [sevenMapNeg]; ring
  have hsq : (6 * (sevenMapNeg q).1 - 1) ^ 2 + 3 * (2 * (sevenMapNeg q).2 + 1) ^ 2 =
      7 * ((6 * q.1 - 1) ^ 2 + 3 * (2 * q.2 + 1) ^ 2) := by rw [hX, hY]; ring
  have hq := (pent_tri_sum_eq_iff_sq q.1 q.2 (pentagonal q.1 + intTri q.2)).mp rfl
  push_cast at hq
  have hpent : pentagonal (sevenMapNeg q).1 + intTri (sevenMapNeg q).2 =
      7 * (pentagonal q.1 + intTri q.2) + 1 :=
    (pent_tri_sum_eq_iff_sq _ _ _).mpr <| by push_cast; linarith
  have hcond : sevenCondNeg (sevenMapNeg q) := ⟨2 * q.2 + 1, by rw [hX, hY]; ring⟩
  have hinv : sevenInvNeg (sevenMapNeg q) = q := by
    dsimp [sevenInvNeg, sevenMapNeg]
    refine Prod.ext ?_ ?_
    · rw [show -2 * (-2 * q.1 + q.2 + 1) + (3 * q.1 + 2 * q.2) + 2 = 7 * q.1 by ring]; omega
    · rw [show 3 * (-2 * q.1 + q.2 + 1) + 2 * (3 * q.1 + 2 * q.2) - 3 = 7 * q.2 by ring]; omega
  have hodd : ((sevenMapNeg q).1 + (sevenMapNeg q).2 - (q.1 + q.2)) % 2 = 1 := by
    dsimp [sevenMapNeg]; omega
  exact ⟨hpent, hcond, hinv, negOnePow_eq_neg_of_sub_odd hodd, hY⟩

private lemma sevenMapPos_invPos {p : ℤ × ℤ} (h : sevenCondPos p) :
    sevenMapPos (sevenInvPos p) = p := by
  have h7 : (7 : ℤ) ∣ 6 * p.1 - 4 * p.2 - 3 := by convert h using 1; ring
  have hd1 : (7 : ℤ) ∣ -2 * p.1 - p.2 + 1 := by
    rw [Int.dvd_iff_emod_eq_zero] at h7 ⊢; omega
  have hd2 : (7 : ℤ) ∣ -3 * p.1 + 2 * p.2 - 2 := by
    rw [Int.dvd_iff_emod_eq_zero] at h7 ⊢; omega
  have h1 := Int.mul_ediv_cancel' hd1
  have h2 := Int.mul_ediv_cancel' hd2
  dsimp [sevenMapPos, sevenInvPos] at h1 h2 ⊢
  exact Prod.ext (by omega) (by omega)

private lemma sevenMapNeg_invNeg {p : ℤ × ℤ} (h : sevenCondNeg p) :
    sevenMapNeg (sevenInvNeg p) = p := by
  have h7 : (7 : ℤ) ∣ 6 * p.1 + 4 * p.2 + 1 := by convert h using 1; ring
  have hd1 : (7 : ℤ) ∣ -2 * p.1 + p.2 + 2 := by
    rw [Int.dvd_iff_emod_eq_zero] at h7 ⊢; omega
  have hd2 : (7 : ℤ) ∣ 3 * p.1 + 2 * p.2 - 3 := by
    rw [Int.dvd_iff_emod_eq_zero] at h7 ⊢; omega
  have h1 := Int.mul_ediv_cancel' hd1
  have h2 := Int.mul_ediv_cancel' hd2
  dsimp [sevenMapNeg, sevenInvNeg] at h1 h2 ⊢
  exact Prod.ext (by omega) (by omega)

private lemma sevenCond_of_mem_seven_mul_add_one {N : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ pentTriPairs (7 * N + 1)) (hnPos : ¬sevenCondPos p) : sevenCondNeg p := by
  rw [mem_pentTriPairs_iff, pent_tri_sum_eq_iff_sq] at hp
  push_cast at hp
  set X := 6 * p.1 - 1
  set Y := 2 * p.2 + 1
  have h7 : (7 : ℤ) ∣ X ^ 2 + 3 * Y ^ 2 := ⟨24 * (N : ℤ) + 4, by linarith⟩
  have hmul : (7 : ℤ) ∣ (X - 2 * Y) * (X + 2 * Y) := by
    rw [show (X - 2 * Y) * (X + 2 * Y) = (X ^ 2 + 3 * Y ^ 2) - 7 * Y ^ 2 by ring]
    exact dvd_sub h7 ⟨Y ^ 2, by ring⟩
  have hp7 : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  exact (hp7.dvd_or_dvd hmul).resolve_left hnPos

private lemma not_sevenCondNeg_of_pos {p : ℤ × ℤ} (hnd : ¬(7 : ℤ) ∣ 2 * p.2 + 1)
    (hpos : sevenCondPos p) : ¬sevenCondNeg p := by
  intro hneg; apply hnd; simp only [Int.dvd_iff_emod_eq_zero] at hpos hneg ⊢; omega

private def term7 (p : ℤ × ℤ) : ZMod 7 :=
  ((Int.negOnePow (p.1 + p.2) * (2 * p.2 + 1) : ℤ) : ZMod 7)

private lemma term7_eq_zero_of_dvd {p : ℤ × ℤ} (h : (7 : ℤ) ∣ 2 * p.2 + 1) : term7 p = 0 := by
  rw [term7, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_mul_of_dvd_right h _

private lemma term7_map_add (q : ℤ × ℤ) :
    term7 (sevenMapPos q) + term7 (sevenMapNeg q) = (3 : ZMod 7) * term7 q := by
  obtain ⟨_, _, _, hsignP, hYP⟩ := sevenMapPos_props q
  obtain ⟨_, _, _, hsignN, hYN⟩ := sevenMapNeg_props q
  simp only [term7, hsignP, hsignN, hYP, hYN]; push_cast
  have h43 : (-4 : ZMod 7) = 3 := by decide
  rw [show -(Int.negOnePow (q.1 + q.2) : ZMod 7) *
        (-(6 * (q.1 : ZMod 7) - 1) + 2 * (2 * q.2 + 1)) +
      -(Int.negOnePow (q.1 + q.2) : ZMod 7) *
        ((6 * (q.1 : ZMod 7) - 1) + 2 * (2 * q.2 + 1)) =
      (-4 : ZMod 7) * ((Int.negOnePow (q.1 + q.2) : ZMod 7) * (2 * (q.2 : ZMod 7) + 1)) by ring,
    h43]

private lemma sum_pentTriPairs_filter_not_dvd (N : ℕ) (f : ℤ × ℤ → ℤ × ℤ) :
    ∑ q ∈ pentTriPairs N, term7 (f q) =
      ∑ q ∈ (pentTriPairs N).filter (fun q ↦ ¬(7 : ℤ) ∣ 2 * (f q).2 + 1), term7 (f q) := by
  rw [← Finset.sum_filter_add_sum_filter_not (pentTriPairs N)
    (fun q ↦ ¬(7 : ℤ) ∣ 2 * (f q).2 + 1)]
  have hzero : ∑ q ∈ (pentTriPairs N).filter
      (fun q ↦ ¬¬(7 : ℤ) ∣ 2 * (f q).2 + 1), term7 (f q) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ term7_eq_zero_of_dvd ?_
    have hq' := (Finset.mem_filter.mp hq).2; push Not at hq'; exact hq'
  rw [hzero, add_zero]

/-- Over `ZMod 7`, the `(7, 1)`-dissection of `pentagonalSeries (ZMod 7) ^ 4` satisfies
`dissect 7 1 (pentagonalSeries (ZMod 7) ^ 4) = 3 • pentagonalSeries (ZMod 7) ^ 4`. -/
theorem dissect_seven_one_pentagonalSeries_pow_four :
    dissect 7 1 (pentagonalSeries (ZMod 7) ^ 4) = 3 • pentagonalSeries (ZMod 7) ^ 4 := by
  have hpow4 : pentagonalSeries (ZMod 7) ^ 4 =
      pentagonalSeries (ZMod 7) * jacobiCubeSeries (ZMod 7) := by
    rw [show pentagonalSeries (ZMod 7) ^ 4 =
        pentagonalSeries (ZMod 7) * pentagonalSeries (ZMod 7) ^ 3 by ring,
      pentagonalSeries_cube_eq_jacobiCubeSeries]
  ext N
  rw [coeff_dissect, map_nsmul, hpow4, ← map_pentagonalSeries (Int.castRingHom (ZMod 7)),
    ← map_jacobiCubeSeries (Int.castRingHom (ZMod 7)), ← map_mul, coeff_map, coeff_map]
  suffices h2 : (2 : ZMod 7) * ((Int.castRingHom (ZMod 7))
        (coeff (7 * N + 1) (pentagonalSeries ℤ * jacobiCubeSeries ℤ))) =
      (2 : ZMod 7) * (3 • ((Int.castRingHom (ZMod 7))
        (coeff N (pentagonalSeries ℤ * jacobiCubeSeries ℤ)))) by
    have h4 : (4 : ZMod 7) * 2 = 1 := by decide
    have hmul := congrArg ((4 : ZMod 7) * ·) h2
    simpa only [← mul_assoc, h4, one_mul] using hmul
  have hL : (2 : ZMod 7) * ((Int.castRingHom (ZMod 7))
        (coeff (7 * N + 1) (pentagonalSeries ℤ * jacobiCubeSeries ℤ))) =
      ∑ p ∈ pentTriPairs (7 * N + 1), term7 p := by
    rw [← map_ofNat (Int.castRingHom (ZMod 7)) 2, ← map_mul,
      two_mul_coeff_pentagonalSeries_mul_jacobiCubeSeries]
    simp only [eq_intCast, map_sum, term7]
  have hR : (2 : ZMod 7) * (3 • ((Int.castRingHom (ZMod 7))
        (coeff N (pentagonalSeries ℤ * jacobiCubeSeries ℤ)))) =
      (3 : ZMod 7) * ∑ q ∈ pentTriPairs N, term7 q := by
    rw [nsmul_eq_mul, Nat.cast_ofNat, mul_left_comm, ← map_ofNat (Int.castRingHom (ZMod 7)) 2,
      ← map_mul, two_mul_coeff_pentagonalSeries_mul_jacobiCubeSeries]
    simp only [eq_intCast, map_sum, term7]
  rw [hL, hR, ← Finset.sum_filter_add_sum_filter_not (pentTriPairs (7 * N + 1))
    (fun p ↦ (7 : ℤ) ∣ 2 * p.2 + 1)]
  have h0 : ∑ p ∈ (pentTriPairs (7 * N + 1)).filter (fun p ↦ (7 : ℤ) ∣ 2 * p.2 + 1),
      term7 p = 0 :=
    Finset.sum_eq_zero fun p hp ↦ term7_eq_zero_of_dvd (Finset.mem_filter.mp hp).2
  rw [h0, zero_add, ← Finset.sum_filter_add_sum_filter_not
    ((pentTriPairs (7 * N + 1)).filter (fun p ↦ ¬(7 : ℤ) ∣ 2 * p.2 + 1)) sevenCondPos]
  have hPos : ∑ p ∈ ((pentTriPairs (7 * N + 1)).filter
        (fun p ↦ ¬(7 : ℤ) ∣ 2 * p.2 + 1)).filter sevenCondPos, term7 p =
      ∑ q ∈ pentTriPairs N, term7 (sevenMapPos q) := by
    rw [sum_pentTriPairs_filter_not_dvd N sevenMapPos]
    refine Finset.sum_nbij' sevenInvPos sevenMapPos ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, mem_pentTriPairs_iff] at hp ⊢
      have heq := sevenMapPos_invPos hp.2
      have hpent := (sevenMapPos_props (sevenInvPos p)).1
      rw [heq, hp.1.1] at hpent
      exact ⟨by omega, by rw [heq]; exact hp.1.2⟩
    · intro q hq
      simp only [Finset.mem_filter, mem_pentTriPairs_iff] at hq ⊢
      obtain ⟨hpent, hcond, _, _, _⟩ := sevenMapPos_props q
      exact ⟨⟨by omega, hq.2⟩, hcond⟩
    · intro p hp; exact sevenMapPos_invPos (Finset.mem_filter.mp hp).2
    · intro q _; exact (sevenMapPos_props q).2.2.1
    · intro p hp; rw [sevenMapPos_invPos (Finset.mem_filter.mp hp).2]
  have hNeg : ∑ p ∈ ((pentTriPairs (7 * N + 1)).filter
        (fun p ↦ ¬(7 : ℤ) ∣ 2 * p.2 + 1)).filter (fun p ↦ ¬sevenCondPos p), term7 p =
      ∑ q ∈ pentTriPairs N, term7 (sevenMapNeg q) := by
    rw [sum_pentTriPairs_filter_not_dvd N sevenMapNeg]
    refine Finset.sum_nbij' sevenInvNeg sevenMapNeg ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, mem_pentTriPairs_iff] at hp ⊢
      have hC := sevenCond_of_mem_seven_mul_add_one (mem_pentTriPairs_iff.mpr hp.1.1) hp.2
      have heq := sevenMapNeg_invNeg hC
      have hpent := (sevenMapNeg_props (sevenInvNeg p)).1
      rw [heq, hp.1.1] at hpent
      exact ⟨by omega, by rw [heq]; exact hp.1.2⟩
    · intro q hq
      simp only [Finset.mem_filter, mem_pentTriPairs_iff] at hq ⊢
      obtain ⟨hpent, hcond, _, _, _⟩ := sevenMapNeg_props q
      exact ⟨⟨by omega, hq.2⟩, fun hpos ↦ not_sevenCondNeg_of_pos hq.2 hpos hcond⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact sevenMapNeg_invNeg (sevenCond_of_mem_seven_mul_add_one hp.1.1 hp.2)
    · intro q _; exact (sevenMapNeg_props q).2.2.1
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rw [sevenMapNeg_invNeg (sevenCond_of_mem_seven_mul_add_one hp.1.1 hp.2)]
  rw [hPos, hNeg, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ term7_map_add q

/-- **Mod-7 fourth-power pentagonal dissection over any characteristic-7 commutative ring**: for
every commutative ring `R` of characteristic `7`,
`dissect 7 1 (pentagonalSeries R ^ 4) = 3 • pentagonalSeries R ^ 4`. -/
theorem dissect_seven_one_pentagonalSeries_pow_four_ring (R : Type*) [CommRing R] [CharP R 7] :
    dissect 7 1 (pentagonalSeries R ^ 4) = 3 • pentagonalSeries R ^ 4 := by
  have h := congrArg (map (ZMod.castHom (dvd_refl 7) R))
    dissect_seven_one_pentagonalSeries_pow_four
  rwa [← dissect_map, map_nsmul, map_pow, map_pentagonalSeries] at h

/-- For `M ∈ ({2, 4, 5, 6} : Finset ℕ)`, the `(7, M)`-dissection of
`PowerSeries.jacobiCubeSeries (ZMod 7)` vanishes identically. -/
theorem dissect_seven_jacobiCubeSeries_of_mem {M : ℕ}
    (hM : M ∈ ({2, 4, 5, 6} : Finset ℕ)) :
    dissect 7 M (jacobiCubeSeries (ZMod 7)) = 0 := by
  have hsq : ∀ (x : ZMod 7) {M : ℕ}, M ∈ ({2, 4, 5, 6} : Finset ℕ) →
      x ^ 2 = (8 * (M : ZMod 7) + 1) → x = 0 := by decide
  ext N
  rw [coeff_dissect, map_zero]
  by_cases htri : ∃ m : ℕ, m * (m + 1) / 2 = 7 * N + M
  · obtain ⟨m, hm⟩ := htri
    have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    have hsq_nat : (2 * m + 1) ^ 2 = 7 * (8 * N) + (8 * M + 1) := by linarith
    have hcast := congrArg (Nat.cast : ℕ → ZMod 7) hsq_nat
    push_cast at hcast
    have h7 : (7 : ZMod 7) = 0 := rfl
    rw [h7, zero_mul, zero_add] at hcast
    have hx : (2 * (m : ZMod 7) + 1) = 0 := hsq (2 * (m : ZMod 7) + 1) hM hcast
    rw [← hm, coeff_jacobiCubeSeries_tri, hx, mul_zero]
  · push Not at htri
    exact coeff_jacobiCubeSeries_eq_zero (ZMod 7) htri

/-- For `M ∈ ({2, 4, 5, 6} : Finset ℕ)` and any commutative ring `R` of characteristic `7`, the
`(7, M)`-dissection of `PowerSeries.jacobiCubeSeries R` vanishes identically. -/
theorem dissect_seven_jacobiCubeSeries_of_mem_ring (R : Type*) [CommRing R] [CharP R 7] {M : ℕ}
    (hM : M ∈ ({2, 4, 5, 6} : Finset ℕ)) :
    dissect 7 M (jacobiCubeSeries R) = 0 := by
  have h := congrArg (map (ZMod.castHom (dvd_refl 7) R))
    (dissect_seven_jacobiCubeSeries_of_mem hM)
  rwa [← dissect_map, map_zero, map_jacobiCubeSeries] at h

end DissectSevenOne

/-! ### Part 3: Saikia--Boruah Mod-5 and Mod-7 Dissections for $p_{-3}(n)$ -/

/-- Over `ZMod 5`, the `(5, 2)`-dissection of `weightedPartitionSeries (ZMod 5) (fun _ ↦ 3)`
satisfies
`dissect 5 2 (weightedPartitionSeries (ZMod 5) (fun _ ↦ 3)) =
-(Nat.Partition.partitionSeries (ZMod 5) * expand 5 _ (pentagonalSeries (ZMod 5) ^ 2))`. -/
theorem dissect_five_two_weightedPartitionSeries_three_mod_five :
    dissect 5 2 (weightedPartitionSeries (ZMod 5) (fun _ ↦ 3)) =
      -(Nat.Partition.partitionSeries (ZMod 5) *
        expand 5 (NeZero.ne 5) (pentagonalSeries (ZMod 5) ^ 2)) := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hrec := weightedPartitionSeries_const_mul_pentagonalSeries_pow 3 (ZMod 5)
  have hmul :
      weightedPartitionSeries (ZMod 5) (fun _ ↦ 3) *
          expand 5 (NeZero.ne 5) (pentagonalSeries (ZMod 5)) =
        pentagonalSeries (ZMod 5) ^ 2 := by
    rw [← pentagonalSeries_pow_prime_eq_expand 5,
      show pentagonalSeries (ZMod 5) ^ 5 =
        pentagonalSeries (ZMod 5) ^ 3 * pentagonalSeries (ZMod 5) ^ 2
        by ring,
      ← mul_assoc, hrec, one_mul]
  have hdis := congrArg (dissect 5 2) hmul
  rw [dissect_mul_expand (NeZero.ne 5) (by decide),
    dissect_five_two_pentagonalSeries_sq_ring (ZMod 5)] at hdis
  have hres := congrArg (· * Nat.Partition.partitionSeries (ZMod 5)) hdis
  rw [mul_assoc, Nat.Partition.pentagonalSeries_mul_partitionSeries, mul_one,
    neg_mul, mul_comm (expand _ _ _)] at hres
  exact hres

/-- The `(25, 22)`-dissection of `weightedPartitionSeries (ZMod 5) (fun _ ↦ 3)` vanishes
identically. -/
theorem dissect_twenty_five_twenty_two_weightedPartitionSeries_three_mod_five :
    dissect 25 22 (weightedPartitionSeries (ZMod 5) (fun _ ↦ 3)) = 0 := by
  have hdis : dissect 5 4
      (dissect 5 2 (weightedPartitionSeries (ZMod 5) (fun _ ↦ 3))) = 0 := by
    rw [dissect_five_two_weightedPartitionSeries_three_mod_five, dissect_neg,
      dissect_mul_expand (NeZero.ne 5) (by decide),
      Nat.Partition.dissect_five_four_partitionSeries_zmod5, zero_mul, neg_zero]
  ext N
  rw [coeff_dissect, map_zero]
  have hN := congrArg (coeff N) hdis
  rw [coeff_dissect, coeff_dissect, map_zero] at hN
  rwa [show 5 * (5 * N + 4) + 2 = 25 * N + 22 by ring] at hN

/-- Over `ZMod 7`, the `(7, 1)`-dissection of `weightedPartitionSeries (ZMod 7) (fun _ ↦ 3)`
equals `3 • jacobiCubeSeries (ZMod 7)`. -/
theorem dissect_seven_one_weightedPartitionSeries_three_mod_seven :
    dissect 7 1 (weightedPartitionSeries (ZMod 7) (fun _ ↦ 3)) =
      3 • jacobiCubeSeries (ZMod 7) := by
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hrec := weightedPartitionSeries_const_mul_pentagonalSeries_pow 3 (ZMod 7)
  have hmul :
      weightedPartitionSeries (ZMod 7) (fun _ ↦ 3) *
          expand 7 (NeZero.ne 7) (pentagonalSeries (ZMod 7)) =
        pentagonalSeries (ZMod 7) ^ 4 := by
    rw [← pentagonalSeries_pow_prime_eq_expand 7,
      show pentagonalSeries (ZMod 7) ^ 7 =
        pentagonalSeries (ZMod 7) ^ 3 * pentagonalSeries (ZMod 7) ^ 4
        by ring,
      ← mul_assoc, hrec, one_mul]
  have hdis := congrArg (dissect 7 1) hmul
  rw [dissect_mul_expand (NeZero.ne 7) (by decide),
    dissect_seven_one_pentagonalSeries_pow_four] at hdis
  have hres := congrArg (· * Nat.Partition.partitionSeries (ZMod 7)) hdis
  rw [mul_assoc, Nat.Partition.pentagonalSeries_mul_partitionSeries, mul_one,
    smul_mul_assoc,
    show pentagonalSeries (ZMod 7) ^ 4 * Nat.Partition.partitionSeries (ZMod 7) =
      pentagonalSeries (ZMod 7) ^ 3 *
        (pentagonalSeries (ZMod 7) * Nat.Partition.partitionSeries (ZMod 7)) by ring,
    Nat.Partition.pentagonalSeries_mul_partitionSeries, mul_one,
    pentagonalSeries_cube_eq_jacobiCubeSeries] at hres
  exact hres

/-- For `M ∈ ({2, 4, 5, 6} : Finset ℕ)`, the `(49, 7 * M + 1)`-dissection of
`weightedPartitionSeries (ZMod 7) (fun _ ↦ 3)` vanishes identically. -/
theorem dissect_forty_nine_weightedPartitionSeries_three_mod_seven_of_mem {M : ℕ}
    (hM : M ∈ ({2, 4, 5, 6} : Finset ℕ)) :
    dissect 49 (7 * M + 1) (weightedPartitionSeries (ZMod 7) (fun _ ↦ 3)) = 0 := by
  have hdis : dissect 7 M
      (dissect 7 1 (weightedPartitionSeries (ZMod 7) (fun _ ↦ 3))) = 0 := by
    rw [dissect_seven_one_weightedPartitionSeries_three_mod_seven,
      ← Nat.cast_smul_eq_nsmul (ZMod 7), dissect_smul, dissect_seven_jacobiCubeSeries_of_mem hM,
      smul_zero]
  ext N
  rw [coeff_dissect, map_zero]
  have hN := congrArg (coeff N) hdis
  rw [coeff_dissect, coeff_dissect, map_zero] at hN
  rwa [show 7 * (7 * N + M) + 1 = 49 * N + (7 * M + 1) by ring] at hN

end PowerSeries

namespace Combinatorics

/-- **Saikia--Boruah mod-5 congruence for `p_{-3}(n)`**: for every `N : ℕ`,
`weightedPartitionCount (fun _ ↦ 3) (25 * N + 22) ≡ 0 [MOD 5]`. -/
theorem weightedPartitionCount_const_three_twenty_five_mul_add_twenty_two_mod_five (N : ℕ) :
    weightedPartitionCount (fun _ ↦ 3) (25 * N + 22) ≡ 0 [MOD 5] := by
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff,
    ← PowerSeries.coeff_weightedPartitionSeries (ZMod 5) (fun _ ↦ 3),
    ← PowerSeries.coeff_dissect 25 22,
    PowerSeries.dissect_twenty_five_twenty_two_weightedPartitionSeries_three_mod_five, map_zero]

/-- **Saikia--Boruah mod-7 congruences for `p_{-3}(n)`** (`Finset` form): for every `N : ℕ` and
`M ∈ ({2, 4, 5, 6} : Finset ℕ)`,
`weightedPartitionCount (fun _ ↦ 3) (49 * N + 7 * M + 1) ≡ 0 [MOD 7]`. -/
theorem weightedPartitionCount_const_three_mod_seven_of_mem (N : ℕ) {M : ℕ}
    (hM : M ∈ ({2, 4, 5, 6} : Finset ℕ)) :
    weightedPartitionCount (fun _ ↦ 3) (49 * N + 7 * M + 1) ≡ 0 [MOD 7] := by
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff,
    ← PowerSeries.coeff_weightedPartitionSeries (ZMod 7) (fun _ ↦ 3),
    show 49 * N + 7 * M + 1 = 49 * N + (7 * M + 1) by ring,
    ← PowerSeries.coeff_dissect 49 (7 * M + 1),
    PowerSeries.dissect_forty_nine_weightedPartitionSeries_three_mod_seven_of_mem hM, map_zero]

/-- **Saikia--Boruah mod-7 congruences for `p_{-3}(n)`** (explicit residue disjunction form):
for every `N : ℕ` and `M = 2 ∨ M = 4 ∨ M = 5 ∨ M = 6`,
`weightedPartitionCount (fun _ ↦ 3) (49 * N + 7 * M + 1) ≡ 0 [MOD 7]`. -/
theorem weightedPartitionCount_const_three_mod_seven_of_eq (N : ℕ) {M : ℕ}
    (hM : M = 2 ∨ M = 4 ∨ M = 5 ∨ M = 6) :
    weightedPartitionCount (fun _ ↦ 3) (49 * N + 7 * M + 1) ≡ 0 [MOD 7] :=
  weightedPartitionCount_const_three_mod_seven_of_mem N (by simp [hM])

/-- **Saikia--Boruah mod-7 congruences for `p_{-3}(n)`** (4-part form): for every `N : ℕ`,
`p_{-3}(49 * N + 15)`, `p_{-3}(49 * N + 29)`, `p_{-3}(49 * N + 36)`, and
`p_{-3}(49 * N + 43)` are all divisible by `7`. -/
theorem weightedPartitionCount_const_three_mod_seven (N : ℕ) :
    weightedPartitionCount (fun _ ↦ 3) (49 * N + 15) ≡ 0 [MOD 7] ∧
      weightedPartitionCount (fun _ ↦ 3) (49 * N + 29) ≡ 0 [MOD 7] ∧
      weightedPartitionCount (fun _ ↦ 3) (49 * N + 36) ≡ 0 [MOD 7] ∧
      weightedPartitionCount (fun _ ↦ 3) (49 * N + 43) ≡ 0 [MOD 7] :=
  ⟨by simpa using weightedPartitionCount_const_three_mod_seven_of_mem N (M := 2) (by decide),
    by simpa using weightedPartitionCount_const_three_mod_seven_of_mem N (M := 4) (by decide),
    by simpa using weightedPartitionCount_const_three_mod_seven_of_mem N (M := 5) (by decide),
    by simpa using weightedPartitionCount_const_three_mod_seven_of_mem N (M := 6) (by decide)⟩

/-- Residue-class sharpness: `p_{-3}(2) = 9` is not divisible by `5` and `p_{-3}(1) = 3` is not
divisible by `7`, showing that the ambient `(5, 2)`- and `(7, 1)`-dissections are nontrivial. -/
theorem weightedPartitionCount_const_three_sharpness :
    ¬weightedPartitionCount (fun _ ↦ 3) 2 ≡ 0 [MOD 5] ∧
      ¬weightedPartitionCount (fun _ ↦ 3) 1 ≡ 0 [MOD 7] := by
  rw [weightedPartitionCount_const_three_two, weightedPartitionCount_const_three_one]
  decide

end Combinatorics
