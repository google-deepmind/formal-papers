module

public import PaperLib.Combinatorics.Additive.SubproductStabilizer

import PaperLib.Combinatorics.Additive.RestrictedSumset.Basic
import PaperLib.Combinatorics.Additive.RestrictedSumset.PrimeField

/-!
# Károlyi's Theorem on Restricted Sumsets in Finite Abelian Groups

This module proves **Károlyi's theorem** on the minimum cardinality of the restricted `2`-fold
sumset `A.val.subsumSet 2` of a nonempty subset `A` in any nontrivial finite additive commutative
group `G` (`1 < Fintype.card G`):
`min ((Fintype.card G).minFac : ℤ) (2 * (#A : ℤ) - 3) ≤ (#(A.val.subsumSet 2) : ℤ)`.

The proof proceeds by strong induction on `n = Fintype.card G`:
1. **Prime-order base case**: when `(Fintype.card G).Prime`, `(Fintype.card G).minFac =
   Fintype.card G` and the Dias da Silva–Hamidoune theorem at `k = 2`
   (`AddCommGroup.card_subsumSet_ge_of_prime_card`) yields the bound directly.
2. **Composite-order step**: choosing an additive subgroup `H : AddSubgroup G` of prime index
   `p := (Fintype.card G).minFac` (`AddCommGroup.exists_addSubgroup_index_eq_minFac`) gives
   `1 < Fintype.card H < Fintype.card G` and `p ≤ (Fintype.card H).minFac`. Decomposing `A` into
   its `m := #(A.image (QuotientAddGroup.mk' H))` occupied `H`-cosets in nonincreasing order of
   fiber size `s 0 ≥ s 1 ≥ … ≥ s (m - 1) ≥ 1` (`Finset.exists_sorted_coset_decomp`) and lifting
   restricted and unrestricted fiber sumsets across distinct cosets
   (`Finset.coset_subsumSet_subset`) splits into `m = 1` (induction in `H`), `m = 2` (`p = 2` vs
   odd prime `p ≥ 3`), and `m ≥ 3` (finite-group Cauchy–Davenport on `H`, Dias da Silva–Hamidoune
   on `G ⧸ H`, and discrete Abel summation via `Finset.mul_sum_le_sum_mul_of_prefix_le`).
3. **Sharpness examples**: explicit examples in `ZMod 2 × ZMod 2` and `ZMod 5 × ZMod 5`
   demonstrating that both branches `(Fintype.card G).minFac` and `2 * #A - 3` of Károlyi's
   minimum are attained and strictly smaller than the competing branch on composite-order
   finite abelian groups.

## Main declarations

- `Finset.card_subsumSet_two_ge_min_minFac`: Károlyi's theorem (`ℤ`-valued) for any nonempty
  `A : Finset G` in a finite additive commutative group `G` with `1 < Fintype.card G`.
- `Finset.card_subsumSet_two_ge_min_minFac_of_le`: `ℕ`-valued corollary of Károlyi's theorem when
  `2 ≤ #A`.
- `Finset.exists_subsumSet_two_lt_linear_zmod2_prod`: witness `A = Finset.univ` in
  `ZMod 2 × ZMod 2` with `#(A.val.subsumSet 2) = 3 < 5 = 2 * #A - 3`, showing the `minFac` cap
  cannot be dropped even when `(Fintype.card G).minFac = 2`.
- `Finset.exists_subsumSet_two_eq_minFac_zmod5_prod`: sharpness witness in `ZMod 5 × ZMod 5`
  attaining `#(A.val.subsumSet 2) = (Fintype.card (ZMod 5 × ZMod 5)).minFac = 5 < 7 = 2 * #A - 3`.
- `Finset.exists_subsumSet_two_eq_linear_zmod5_prod`: sharpness witness in `ZMod 5 × ZMod 5`
  attaining `#(A.val.subsumSet 2) = 2 * #A - 3 = 3 < 5 = (Fintype.card (ZMod 5 × ZMod 5)).minFac`.

## References

* Shanshan Du, Hao Pan, *The restricted sumsets in finite abelian groups*, arXiv:2403.03549
  (2024) (source licensed under CC0 1.0).
-/

public section

open scoped Finset Pointwise

namespace Finset

/-! ### Helper lemmas for coset lifting and discrete Abel weights -/

private lemma subsumSet_two_pair_lift {G : Type*} [AddCommGroup G] [DecidableEq G]
    {H : AddSubgroup G} {A : Finset G} {m : ℕ} {a : Fin m → G} {A_sub : Fin m → Finset H}
    (hinj : Function.Injective (fun r ↦ QuotientAddGroup.mk' H (a r)))
    (hsub : ∀ r, a r +ᵥ (A_sub r).map (Function.Embedding.subtype _) ⊆ A)
    (hs_pos : ∀ r, 1 ≤ #(A_sub r)) {i j : Fin m} (hij : i ≠ j) :
    ∃ T : Finset G,
      T ⊆ A.val.subsumSet 2 ∧
      (∀ x ∈ T,
        QuotientAddGroup.mk' H x =
          QuotientAddGroup.mk' H (a i) + QuotientAddGroup.mk' H (a j)) ∧
      #T = #(A_sub i + A_sub j) := by
  classical
  let l : Fin m → ℕ := fun r ↦ if r = i then 1 else if r = j then 1 else 0
  have hl_le : ∀ r, l r ≤ #(A_sub r) := by
    intro r
    dsimp only [l]
    split_ifs
    · exact hs_pos r
    · exact hs_pos r
    · exact Nat.zero_le _
  have hl_sum : ∑ r : Fin m, l r = 2 := by
    have hsplit : ∀ r : Fin m, l r = (if r = i then 1 else 0) + (if r = j then 1 else 0) := by
      intro r
      dsimp only [l]
      by_cases hri : r = i
      · subst hri
        simp [hij]
      · simp [hri]
    calc
      ∑ r : Fin m, l r = ∑ r : Fin m, ((if r = i then 1 else 0) + (if r = j then 1 else 0)) :=
        sum_congr rfl fun r _ ↦ hsplit r
      _ = (∑ r : Fin m, if r = i then 1 else 0) + ∑ r : Fin m, if r = j then 1 else 0 :=
        sum_add_distrib
      _ = 1 + 1 := by simp
      _ = 2 := rfl
  have hcos := coset_subsumSet_subset (A := A) hinj hsub hl_le hl_sum
  dsimp only at hcos
  rcases hcos with ⟨hT_sub, hT_proj, hT_card, -⟩
  set U := ∑ r : Fin m, (A_sub r).val.subsumSet (l r)
  set b := ∑ r : Fin m, l r • a r
  have hU_eq : U = A_sub i + A_sub j := by
    have hexcl : ∀ r ∈ (univ.erase j).erase i, (A_sub r).val.subsumSet (l r) = 0 := by
      intro r hr
      have hri : r ≠ i := (mem_erase.mp hr).1
      have hrj : r ≠ j := (mem_erase.mp (mem_erase.mp hr).2).1
      have hlr : l r = 0 := by simp [l, hri, hrj]
      rw [hlr, Multiset.subsumSet_zero]
      rfl
    have hij_mem : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
    have hsum1 : U = (A_sub i).val.subsumSet (l i) +
        ∑ r ∈ univ.erase i, (A_sub r).val.subsumSet (l r) :=
      (add_sum_erase univ (fun r ↦ (A_sub r).val.subsumSet (l r)) (mem_univ i)).symm
    have hsum2 : ∑ r ∈ univ.erase i, (A_sub r).val.subsumSet (l r) =
        (A_sub j).val.subsumSet (l j) +
          ∑ r ∈ (univ.erase i).erase j, (A_sub r).val.subsumSet (l r) :=
      (add_sum_erase (univ.erase i) (fun r ↦ (A_sub r).val.subsumSet (l r)) hij_mem).symm
    have herase_comm : (univ.erase i).erase j = (univ.erase j).erase i := by
      ext r
      simp [and_comm]
    have hzero_rest : ∑ r ∈ (univ.erase i).erase j, (A_sub r).val.subsumSet (l r) = 0 := by
      rw [herase_comm]
      exact sum_eq_zero hexcl
    have hli : l i = 1 := by simp [l]
    have hlj : l j = 1 := by simp [l, hij.symm]
    rw [hsum1, hsum2, hzero_rest, add_zero, hli, hlj, Multiset.subsumSet_one,
      Multiset.subsumSet_one, val_toFinset, val_toFinset]
  have hproj_sum : ∑ r : Fin m, l r • QuotientAddGroup.mk' H (a r) =
      QuotientAddGroup.mk' H (a i) + QuotientAddGroup.mk' H (a j) := by
    have hsplit : ∀ r : Fin m,
        l r • QuotientAddGroup.mk' H (a r) =
          (if r = i then QuotientAddGroup.mk' H (a i) else 0) +
          (if r = j then QuotientAddGroup.mk' H (a j) else 0) := by
      intro r
      dsimp only [l]
      by_cases hri : r = i
      · subst hri
        simp [hij]
      · by_cases hrj : r = j
        · subst hrj
          simp [hri]
        · simp [hri, hrj]
    calc
      ∑ r : Fin m, l r • QuotientAddGroup.mk' H (a r)
          = ∑ r : Fin m, ((if r = i then QuotientAddGroup.mk' H (a i) else 0) +
              (if r = j then QuotientAddGroup.mk' H (a j) else 0)) :=
        sum_congr rfl fun r _ ↦ hsplit r
      _ = (∑ r : Fin m, if r = i then QuotientAddGroup.mk' H (a i) else 0) +
            ∑ r : Fin m, if r = j then QuotientAddGroup.mk' H (a j) else 0 :=
        sum_add_distrib
      _ = QuotientAddGroup.mk' H (a i) + QuotientAddGroup.mk' H (a j) := by simp
  refine ⟨b +ᵥ U.map (Function.Embedding.subtype _), hT_sub, ?_, ?_⟩
  · intro x hx
    exact (hT_proj x hx).trans hproj_sum
  · rw [hT_card, hU_eq]

private lemma subsumSet_two_diag_lift {G : Type*} [AddCommGroup G] [DecidableEq G]
    {H : AddSubgroup G} {A : Finset G} {m : ℕ} {a : Fin m → G} {A_sub : Fin m → Finset H}
    (hinj : Function.Injective (fun r ↦ QuotientAddGroup.mk' H (a r)))
    (hsub : ∀ r, a r +ᵥ (A_sub r).map (Function.Embedding.subtype _) ⊆ A) (i : Fin m) :
    ∃ T : Finset G,
      T ⊆ A.val.subsumSet 2 ∧
      (∀ x ∈ T, QuotientAddGroup.mk' H x = 2 • QuotientAddGroup.mk' H (a i)) ∧
      #T = #((A_sub i).val.subsumSet 2) := by
  classical
  rcases lt_or_ge #(A_sub i) 2 with hlt2 | hge2
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    rw [Multiset.subsumSet_eq_empty_of_card_lt hlt2]
    simp
  · let l : Fin m → ℕ := fun r ↦ if r = i then 2 else 0
    have hl_le : ∀ r, l r ≤ #(A_sub r) := by
      intro r
      dsimp only [l]
      split_ifs with hri
      · exact hri ▸ hge2
      · exact Nat.zero_le _
    have hl_sum : ∑ r : Fin m, l r = 2 := by
      simp [l]
    have hcos := coset_subsumSet_subset (A := A) hinj hsub hl_le hl_sum
    dsimp only at hcos
    rcases hcos with ⟨hT_sub, hT_proj, hT_card, -⟩
    set U := ∑ r : Fin m, (A_sub r).val.subsumSet (l r)
    set b := ∑ r : Fin m, l r • a r
    have hU_eq : U = (A_sub i).val.subsumSet 2 := by
      have hsum1 : U = (A_sub i).val.subsumSet (l i) +
          ∑ r ∈ univ.erase i, (A_sub r).val.subsumSet (l r) :=
        (add_sum_erase univ (fun r ↦ (A_sub r).val.subsumSet (l r)) (mem_univ i)).symm
      have hzero : ∑ r ∈ univ.erase i, (A_sub r).val.subsumSet (l r) = 0 := by
        refine sum_eq_zero fun r hr ↦ ?_
        have hri : r ≠ i := (mem_erase.mp hr).1
        have hlr : l r = 0 := by simp [l, hri]
        rw [hlr, Multiset.subsumSet_zero]
        rfl
      have hli : l i = 2 := by simp [l]
      rw [hsum1, hzero, add_zero, hli]
    have hproj_sum : ∑ r : Fin m, l r • QuotientAddGroup.mk' H (a r) =
        2 • QuotientAddGroup.mk' H (a i) := by
      have hsplit : ∀ r : Fin m,
          l r • QuotientAddGroup.mk' H (a r) =
            if r = i then 2 • QuotientAddGroup.mk' H (a i) else 0 := by
        intro r
        dsimp only [l]
        split_ifs with hri
        · subst hri
          rfl
        · simp
      calc
        ∑ r : Fin m, l r • QuotientAddGroup.mk' H (a r)
            = ∑ r : Fin m, if r = i then 2 • QuotientAddGroup.mk' H (a i) else 0 :=
          sum_congr rfl fun r _ ↦ hsplit r
        _ = 2 • QuotientAddGroup.mk' H (a i) := by simp
    refine ⟨b +ᵥ U.map (Function.Embedding.subtype _), hT_sub, ?_, ?_⟩
    · intro x hx
      exact (hT_proj x hx).trans hproj_sum
    · rw [hT_card, hU_eq]

private lemma card_fiber_ge_of_subset_proj {G Q : Type*} [DecidableEq Q]
    {B T : Finset G} (π : G → Q) {q : Q} (hTB : T ⊆ B) (hproj : ∀ x ∈ T, π x = q) :
    #T ≤ #{x ∈ B | π x = q} :=
  card_le_card fun x hx ↦ mem_filter.mpr ⟨hTB hx, hproj x hx⟩

private lemma two_nsmul_eq_iff_of_odd_card {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (hodd : ¬ 2 ∣ Fintype.card Q) {x y : Q} :
    2 • x = 2 • y ↔ x = y := by
  constructor
  · intro h
    have hsub : 2 • (x - y) = 0 := by
      rw [nsmul_sub, h, sub_self]
    have hdvd2 : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero hsub
    have hdvdQ : addOrderOf (x - y) ∣ Fintype.card Q := addOrderOf_dvd_card
    have hcop : Nat.Coprime 2 (Fintype.card Q) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have hdvd1 : addOrderOf (x - y) ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hdvd2 hdvdQ
    have hord1 : addOrderOf (x - y) = 1 := Nat.dvd_one.mp hdvd1
    have hzero : x - y = 0 := by
      rw [← one_nsmul (x - y), ← hord1, addOrderOf_nsmul_eq_zero]
    exact sub_eq_zero.mp hzero
  · rintro rfl
    rfl

private def karolyiWeight (m i : ℕ) : ℕ :=
  if i = 0 then m - 1 else if i < m - 2 then 1 else if i < m then m - 1 else 0

private lemma sum_range_m_sub_two_karolyiWeight {m : ℕ} (hm : 3 ≤ m) :
    ∑ i ∈ range (m - 2), karolyiWeight m i = 2 * m - 4 := by
  have h0_mem : 0 ∈ range (m - 2) := mem_range.mpr (by omega)
  rw [← add_sum_erase (range (m - 2)) (karolyiWeight m) h0_mem]
  have hc0 : karolyiWeight m 0 = m - 1 := by simp [karolyiWeight]
  have hrest : ∑ i ∈ (range (m - 2)).erase 0, karolyiWeight m i = m - 3 := by
    have hcongr : ∑ i ∈ (range (m - 2)).erase 0, karolyiWeight m i =
        ∑ _i ∈ (range (m - 2)).erase 0, 1 := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (mem_erase.mp hi).1
      have hi_lt : i < m - 2 := mem_range.mp (mem_erase.mp hi).2
      simp [karolyiWeight, hi0, hi_lt]
    rw [hcongr, sum_const, card_erase_of_mem h0_mem, card_range, smul_eq_mul, mul_one]
    omega
  rw [hc0, hrest]
  omega

private lemma karolyiWeight_m_sub_two {m : ℕ} (hm : 3 ≤ m) :
    karolyiWeight m (m - 2) = m - 1 := by
  have h1 : m - 2 ≠ 0 := by omega
  have h3 : m - 2 < m := by omega
  simp [karolyiWeight, h1, h3]

private lemma karolyiWeight_m_sub_one {m : ℕ} (hm : 3 ≤ m) :
    karolyiWeight m (m - 1) = m - 1 := by
  have h1 : m - 1 ≠ 0 := by omega
  have h2 : ¬ m - 1 < m - 2 := by omega
  have h3 : m - 1 < m := by omega
  simp [karolyiWeight, h1, h2, h3]

private lemma karolyi_abel_prefix {m : ℕ} (hm : 3 ≤ m) :
    ∀ r < m, 2 * (r + 1) ≤ ∑ i ∈ range (r + 1), karolyiWeight m i := by
  intro r hr
  rcases lt_or_ge r (m - 2) with hr_lt | hr_ge
  · have herase : range (r + 1) = insert 0 (Ico 1 (r + 1)) := by
      ext i
      simp only [mem_range, mem_insert, mem_Ico]
      omega
    have h0_notMem : 0 ∉ Ico 1 (r + 1) := by simp
    rw [herase, sum_insert h0_notMem]
    have hc0 : karolyiWeight m 0 = m - 1 := by simp [karolyiWeight]
    have hrest : ∑ i ∈ Ico 1 (r + 1), karolyiWeight m i = r := by
      have hcongr : ∑ i ∈ Ico 1 (r + 1), karolyiWeight m i = ∑ _i ∈ Ico 1 (r + 1), 1 := by
        refine sum_congr rfl fun i hi ↦ ?_
        have hi_mem := mem_Ico.mp hi
        have hi0 : i ≠ 0 := by omega
        have hi_lt : i < m - 2 := by omega
        simp [karolyiWeight, hi0, hi_lt]
      rw [hcongr, sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      omega
    rw [hc0, hrest]
    omega
  · rcases eq_or_lt_of_le hr_ge with rfl | hr_gt
    · rw [sum_range_succ, sum_range_m_sub_two_karolyiWeight hm, karolyiWeight_m_sub_two hm]
      omega
    · have hrm1 : r = m - 1 := by omega
      subst hrm1
      have hm2_eq : m - 1 = (m - 2) + 1 := by omega
      rw [sum_range_succ, karolyiWeight_m_sub_one hm, hm2_eq, sum_range_succ,
        sum_range_m_sub_two_karolyiWeight hm, karolyiWeight_m_sub_two hm]
      omega

private lemma karolyi_weighted_sum_identity {m : ℕ} (hm : 3 ≤ m) (x : ℕ → ℕ) :
    (2 * m - 3) + ∑ r ∈ range m, karolyiWeight m r * x r =
      ((m - 1) * (x 0 + 1) + ∑ r ∈ Ico 1 m, x r) +
        (m - 2) * (x (m - 2) + x (m - 1) + 1) := by
  have hr1 : range m = insert (m - 1) (range (m - 1)) := by
    ext r
    simp only [mem_range, mem_insert]
    omega
  have hr2 : range (m - 1) = insert (m - 2) (range (m - 2)) := by
    ext r
    simp only [mem_range, mem_insert]
    omega
  have hr3 : range (m - 2) = insert 0 (Ico 1 (m - 2)) := by
    ext r
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  have hn1 : m - 1 ∉ range (m - 1) := by simp
  have hn2 : m - 2 ∉ range (m - 2) := by simp
  have hn3 : 0 ∉ Ico 1 (m - 2) := by simp
  have hcx : ∑ r ∈ range m, karolyiWeight m r * x r =
      (m - 1) * x 0 + (∑ r ∈ Ico 1 (m - 2), x r) +
        (m - 1) * x (m - 2) + (m - 1) * x (m - 1) := by
    rw [hr1, sum_insert hn1, hr2, sum_insert hn2, hr3, sum_insert hn3]
    have hc0 : karolyiWeight m 0 = m - 1 := by simp [karolyiWeight]
    have hcmid : ∑ r ∈ Ico 1 (m - 2), karolyiWeight m r * x r = ∑ r ∈ Ico 1 (m - 2), x r := by
      refine sum_congr rfl fun r hr ↦ ?_
      have hr_mem := mem_Ico.mp hr
      have hr_ne0 : r ≠ 0 := by omega
      have hr_lt : r < m - 2 := hr_mem.2
      simp [karolyiWeight, hr_ne0, hr_lt]
    rw [hc0, karolyiWeight_m_sub_two hm, karolyiWeight_m_sub_one hm, hcmid]
    omega
  have hIco : ∑ r ∈ Ico 1 m, x r =
      (∑ r ∈ Ico 1 (m - 2), x r) + x (m - 2) + x (m - 1) := by
    have hi1 : Ico 1 m = insert (m - 1) (Ico 1 (m - 1)) := by
      ext r
      simp only [mem_Ico, mem_insert]
      omega
    have hi2 : Ico 1 (m - 1) = insert (m - 2) (Ico 1 (m - 2)) := by
      ext r
      simp only [mem_Ico, mem_insert]
      omega
    have hin1 : m - 1 ∉ Ico 1 (m - 1) := by simp
    have hin2 : m - 2 ∉ Ico 1 (m - 2) := by simp
    rw [hi1, sum_insert hin1, hi2, sum_insert hin2]
    omega
  rw [hcx, hIco]
  set S := ∑ r ∈ Ico 1 (m - 2), x r
  have hm1_split : m - 1 = (m - 2) + 1 := by omega
  have h2m3 : 2 * m - 3 = (m - 1) + (m - 2) := by omega
  rw [h2m3, hm1_split]
  ring

private lemma karolyi_case_m_eq_two {G : Type*} [AddCommGroup G] [DecidableEq G]
    {H : AddSubgroup G} [Fintype (G ⧸ H)] {A : Finset G} {p m : ℕ}
    (hp : p.Prime) (hQ_card : Fintype.card (G ⧸ H) = p) (hm2 : m = 2)
    {a : Fin m → G} {A_sub : Fin m → Finset H}
    (hinj : Function.Injective (fun i ↦ QuotientAddGroup.mk' H (a i)))
    (hanti : ∀ i j, i ≤ j → #(A_sub j) ≤ #(A_sub i))
    (hsum_s : ∑ i, #(A_sub i) = #A)
    (hsub_A : ∀ i, a i +ᵥ (A_sub i).map (Function.Embedding.subtype _) ⊆ A)
    (hs_pos : ∀ i : Fin m, 1 ≤ #(A_sub i))
    (hsubH_ih : ∀ i : Fin m,
      min (p : ℤ) (2 * (#(A_sub i) : ℤ) - 3) ≤ (#((A_sub i).val.subsumSet 2) : ℤ))
    (haddH_cd : ∀ i j : Fin m, min p (#(A_sub i) + #(A_sub j) - 1) ≤ #(A_sub i + A_sub j)) :
    min (p : ℤ) (2 * (#A : ℤ) - 3) ≤ (#(A.val.subsumSet 2) : ℤ) := by
  classical
  let π := QuotientAddGroup.mk' H
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01_ne : i0 ≠ i1 := by
    intro h
    have hv : (0 : ℕ) = 1 := congr_arg Fin.val h
    omega
  have hs01_ge : #(A_sub i1) ≤ #(A_sub i0) := hanti i0 i1 (by change 0 ≤ 1; omega)
  have hsum2 : #(A_sub i0) + #(A_sub i1) = #A := by
    rw [← hsum_s]
    have huniv : (univ : Finset (Fin m)) = {i0, i1} := by
      ext j
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      rcases j with ⟨jv, hjv⟩
      have hjv2 : jv = 0 ∨ jv = 1 := by omega
      rcases hjv2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [huniv, sum_pair hi01_ne]
  obtain ⟨T01, hT01_sub, hT01_proj, hT01_card⟩ :=
    subsumSet_two_pair_lift hinj hsub_A hs_pos hi01_ne
  rcases eq_or_lt_of_le hp.two_le with hp2 | hp_gt2
  · -- Subcase 2a: `p = 2`.
    have hp2' : p = 2 := hp2.symm
    have hT01_ge : min 2 (#A - 1) ≤ #(A.val.subsumSet 2) := by
      calc
        min 2 (#A - 1) = min p (#(A_sub i0) + #(A_sub i1) - 1) := by rw [hp2', hsum2]
        _ ≤ #(A_sub i0 + A_sub i1) := haddH_cd i0 i1
        _ = #T01 := hT01_card.symm
        _ ≤ #(A.val.subsumSet 2) := card_le_card hT01_sub
    have hs0_pos : 1 ≤ #(A_sub i0) := hs_pos i0
    have hs1_pos : 1 ≤ #(A_sub i1) := hs_pos i1
    rw [hp2']
    omega
  · -- Subcase 2b: `p ≥ 3`.
    have hp_ge3 : 3 ≤ p := Nat.succ_le_of_lt hp_gt2
    have hp_odd : ¬ 2 ∣ Fintype.card (G ⧸ H) := by
      rw [hQ_card]
      intro hdvd
      rcases (Nat.dvd_prime hp).mp hdvd with h21 | h2p <;> omega
    obtain ⟨T0, hT0_sub, hT0_proj, hT0_card⟩ := subsumSet_two_diag_lift hinj hsub_A i0
    obtain ⟨T1, hT1_sub, hT1_proj, hT1_card⟩ := subsumSet_two_diag_lift hinj hsub_A i1
    set q0 : G ⧸ H := π (a i0)
    set q1 : G ⧸ H := π (a i1)
    have hq01_ne : q0 ≠ q1 := fun h ↦ hi01_ne (hinj h)
    have hc0_ne_c01 : 2 • q0 ≠ q0 + q1 := by
      intro h
      rw [two_nsmul] at h
      exact hq01_ne (add_left_cancel h)
    have hc1_ne_c01 : 2 • q1 ≠ q0 + q1 := by
      intro h
      rw [two_nsmul, add_comm q0 q1] at h
      exact hq01_ne (add_left_cancel h).symm
    have hc0_ne_c1 : 2 • q0 ≠ 2 • q1 :=
      fun h ↦ hq01_ne ((two_nsmul_eq_iff_of_odd_card hp_odd).mp h)
    have hdisj_0_01 : Disjoint T0 T01 :=
      disjoint_left.mpr fun x hx0 hx01 ↦ hc0_ne_c01 ((hT0_proj x hx0).symm.trans (hT01_proj x hx01))
    have hdisj_0_1 : Disjoint T0 T1 :=
      disjoint_left.mpr fun x hx0 hx1 ↦ hc0_ne_c1 ((hT0_proj x hx0).symm.trans (hT1_proj x hx1))
    have hdisj_01_1 : Disjoint T01 T1 :=
      disjoint_left.mpr fun x hx01 hx1 ↦
        hc1_ne_c01 ((hT1_proj x hx1).symm.trans (hT01_proj x hx01))
    have hunion_sub : (T0 ∪ T01) ∪ T1 ⊆ A.val.subsumSet 2 :=
      union_subset (union_subset hT0_sub hT01_sub) hT1_sub
    have hdisj_u : Disjoint (T0 ∪ T01) T1 := disjoint_union_left.mpr ⟨hdisj_0_1, hdisj_01_1⟩
    have hsum_three : #((A_sub i0).val.subsumSet 2) + #(A_sub i0 + A_sub i1) +
        #((A_sub i1).val.subsumSet 2) ≤ #(A.val.subsumSet 2) := by
      calc
        #((A_sub i0).val.subsumSet 2) + #(A_sub i0 + A_sub i1) + #((A_sub i1).val.subsumSet 2)
            = #T0 + #T01 + #T1 := by rw [hT0_card, hT01_card, hT1_card]
        _ = #(T0 ∪ T01) + #T1 := by rw [card_union_of_disjoint hdisj_0_01]
        _ = #((T0 ∪ T01) ∪ T1) := (card_union_of_disjoint hdisj_u).symm
        _ ≤ #(A.val.subsumSet 2) := card_le_card hunion_sub
    have hih0 := hsubH_ih i0
    have hih1 := hsubH_ih i1
    have hcd01 := haddH_cd i0 i1
    have hs0_pos : 1 ≤ #(A_sub i0) := hs_pos i0
    have hs1_pos : 1 ≤ #(A_sub i1) := hs_pos i1
    omega

private lemma karolyi_abel_lower_bound {m cardA : ℕ} (hm_ge3 : 3 ≤ m)
    {s : Fin m → ℕ} (hs_pos : ∀ i, 1 ≤ s i) (hanti : ∀ i j, i ≤ j → s j ≤ s i)
    (hsum_s : ∑ i : Fin m, s i = cardA) :
    let i0 : Fin m := ⟨0, by omega⟩
    let im2 : Fin m := ⟨m - 2, by omega⟩
    let im1 : Fin m := ⟨m - 1, by omega⟩
    2 * cardA - 3 ≤
      (∑ j ∈ univ.erase i0, (s i0 + s j - 1)) + (m - 2) * (s im2 + s im1 - 1) := by
  intro i0 im2 im1
  let J₁ : Finset (Fin m) := univ.erase i0
  let x : ℕ → ℕ := fun r ↦ if hr : r < m then s ⟨r, hr⟩ - 1 else 0
  have hx_val : ∀ i : Fin m, x i.val = s i - 1 := fun i ↦ by
    simp only [x, i.isLt, ↓reduceDIte, Fin.eta]
  have hx_anti : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < m → x r₂ ≤ x r₁ := by
    intro r₁ r₂ hr12 hr2
    have hr1 : r₁ < m := lt_of_le_of_lt hr12 hr2
    simp only [x, hr1, hr2, ↓reduceDIte]
    exact Nat.sub_le_sub_right (hanti ⟨r₁, hr1⟩ ⟨r₂, hr2⟩ hr12) 1
  have habel : 2 * ∑ r ∈ range m, x r ≤ ∑ r ∈ range m, karolyiWeight m r * x r :=
    mul_sum_le_sum_mul_of_prefix_le hx_anti (karolyi_abel_prefix hm_ge3)
  have hsum_x : ∑ r ∈ range m, x r = cardA - m := by
    have h1 : ∑ r ∈ range m, x r = ∑ i : Fin m, (s i - 1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ ↦ hx_val i
    have h2 : ∑ i : Fin m, (s i - 1) + m = cardA := by
      calc
        ∑ i : Fin m, (s i - 1) + m
            = ∑ i : Fin m, (s i - 1) + ∑ _i : Fin m, 1 := by simp
        _ = ∑ i : Fin m, (s i - 1 + 1) := sum_add_distrib.symm
        _ = ∑ i : Fin m, s i := sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hs_pos i)
        _ = cardA := hsum_s
    omega
  have hJ₁_eq : ∑ j ∈ J₁, (s i0 + s j - 1) =
      (m - 1) * (x 0 + 1) + ∑ r ∈ Ico 1 m, x r := by
    have hterm : ∀ j : Fin m, s i0 + s j - 1 = (x 0 + 1) + x j.val := by
      intro j
      have hs0 : s i0 = x 0 + 1 := by
        have h := hx_val i0
        have hp0 := hs_pos i0
        change x 0 = s i0 - 1 at h
        omega
      have hsj : s j = x j.val + 1 := by
        have h := hx_val j
        have hpj := hs_pos j
        omega
      omega
    have hsum_J₁_x : ∑ j ∈ J₁, x j.val = ∑ r ∈ Ico 1 m, x r := by
      have htot : x 0 + ∑ j ∈ J₁, x j.val = ∑ i : Fin m, x i.val :=
        add_sum_erase univ (fun i : Fin m ↦ x i.val) (mem_univ i0)
      have htot2 : ∑ i : Fin m, x i.val = ∑ r ∈ range m, x r := Fin.sum_univ_eq_sum_range x m
      have hsplit_r : range m = insert 0 (Ico 1 m) := by
        ext r
        simp only [mem_range, mem_insert, mem_Ico]
        omega
      have h0_not : 0 ∉ Ico 1 m := by simp
      rw [hsplit_r, sum_insert h0_not] at htot2
      omega
    calc
      ∑ j ∈ J₁, (s i0 + s j - 1)
          = ∑ j ∈ J₁, ((x 0 + 1) + x j.val) := sum_congr rfl fun j _ ↦ hterm j
      _ = (∑ _j ∈ J₁, (x 0 + 1)) + ∑ j ∈ J₁, x j.val := sum_add_distrib
      _ = (m - 1) * (x 0 + 1) + ∑ r ∈ Ico 1 m, x r := by
        rw [sum_const, card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin,
          smul_eq_mul, hsum_J₁_x]
  have htail : s im2 + s im1 - 1 = x (m - 2) + x (m - 1) + 1 := by
    have h1 := hx_val im2
    have h2 := hx_val im1
    have hp1 := hs_pos im2
    have hp2 := hs_pos im1
    change x (m - 2) = s im2 - 1 at h1
    change x (m - 1) = s im1 - 1 at h2
    omega
  have hsum_cx : (2 * m - 3) + ∑ r ∈ range m, karolyiWeight m r * x r =
      (∑ j ∈ J₁, (s i0 + s j - 1)) + (m - 2) * (s im2 + s im1 - 1) := by
    rw [hJ₁_eq, htail, karolyi_weighted_sum_identity hm_ge3 x]
  have hA_ge_m : m ≤ cardA := by
    calc
      m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, s i := sum_le_sum fun i _ ↦ hs_pos i
      _ = cardA := hsum_s
  have h1 : 2 * cardA - 3 ≤ (2 * m - 3) + 2 * (cardA - m) := by omega
  have h2 : (2 * m - 3) + 2 * (cardA - m) ≤
      (2 * m - 3) + ∑ r ∈ range m, karolyiWeight m r * x r := by
    rw [← hsum_x]
    exact Nat.add_le_add_left habel (2 * m - 3)
  exact (h1.trans h2).trans_eq hsum_cx

private lemma exists_pos_lt_eq_of_mem_subsumSet_two_sdiff {Q_grp : Type*} [AddCommGroup Q_grp]
    [DecidableEq Q_grp] {m : ℕ} (hm_ge3 : 3 ≤ m) {q : Fin m → Q_grp} {y : Q_grp}
    (hy : y ∈ (univ.image q).val.subsumSet 2 \
      (univ.erase ⟨0, by omega⟩).image (fun j ↦ q ⟨0, by omega⟩ + q j)) :
    ∃ i j : Fin m, 0 < i.val ∧ i < j ∧ q i + q j = y := by
  let i0 : Fin m := ⟨0, by omega⟩
  obtain ⟨f, hf_inj, hf_mem, hf_sum⟩ :=
    mem_subsumSet_val_iff_exists_inj.mp (mem_sdiff.mp hy).1
  rw [Fin.sum_univ_two] at hf_sum
  obtain ⟨u, -, hu⟩ := mem_image.mp (hf_mem 0)
  obtain ⟨v, -, hv⟩ := mem_image.mp (hf_mem 1)
  have huv_ne : u ≠ v := fun h ↦ Fin.zero_ne_one (hf_inj (by rw [← hu, ← hv, h]))
  have hpair_ord : ∃ i j : Fin m, i < j ∧ q i + q j = y := by
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact ⟨u, v, huv, by rw [hu, hv, hf_sum]⟩
    · exact absurd rfl huv_ne
    · exact ⟨v, u, hvu, by rw [hv, hu, add_comm, hf_sum]⟩
  obtain ⟨i, j, hij, hij_sum⟩ := hpair_ord
  have hi_ne0 : i ≠ i0 := by
    rintro rfl
    exact (mem_sdiff.mp hy).2
      (mem_image.mpr ⟨j, mem_erase.mpr ⟨hij.ne', mem_univ j⟩, hij_sum⟩)
  have hi_pos : 0 < i.val := by
    have hv : i.val ≠ 0 := fun h ↦ hi_ne0 (Fin.ext h)
    omega
  exact ⟨i, j, hi_pos, hij, hij_sum⟩

private lemma karolyi_case_m_ge_three {G : Type*} [AddCommGroup G] [DecidableEq G]
    {H : AddSubgroup G} [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] {A : Finset G}
    (hA : A.Nonempty) {p : ℕ} (hp : p.Prime) (hQ_card : Fintype.card (G ⧸ H) = p)
    (hm_ge3 : 3 ≤ #(A.image (QuotientAddGroup.mk' H)))
    {a : Fin #(A.image (QuotientAddGroup.mk' H)) → G}
    {A_sub : Fin #(A.image (QuotientAddGroup.mk' H)) → Finset H}
    (ha_mem : ∀ i, a i ∈ A)
    (hinj : Function.Injective (fun i ↦ QuotientAddGroup.mk' H (a i)))
    (hanti : ∀ i j, i ≤ j → #(A_sub j) ≤ #(A_sub i))
    (hsum_s : ∑ i, #(A_sub i) = #A)
    (hsub_A : ∀ i, a i +ᵥ (A_sub i).map (Function.Embedding.subtype _) ⊆ A)
    (hs_pos : ∀ i, 1 ≤ #(A_sub i))
    (haddH_cd : ∀ i j, min p (#(A_sub i) + #(A_sub j) - 1) ≤ #(A_sub i + A_sub j)) :
    min (p : ℤ) (2 * (#A : ℤ) - 3) ≤ (#(A.val.subsumSet 2) : ℤ) := by
  let π := QuotientAddGroup.mk' H
  let Q := A.image π
  let m := #Q
  have hm_ge3' : 3 ≤ m := hm_ge3
  have hQ_prime : (Fintype.card (G ⧸ H)).Prime := hQ_card ▸ hp
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01_ne : i0 ≠ i1 := by
    intro h
    have hv : (0 : ℕ) = 1 := congr_arg Fin.val h
    omega
  by_cases hs01_big : p ≤ #(A_sub i0) + #(A_sub i1) - 1
  · obtain ⟨T01, hT01_sub, -, hT01_card⟩ := subsumSet_two_pair_lift hinj hsub_A hs_pos hi01_ne
    have hp_le_B : p ≤ #(A.val.subsumSet 2) := by
      calc
        p = min p (#(A_sub i0) + #(A_sub i1) - 1) := (Nat.min_eq_left hs01_big).symm
        _ ≤ #(A_sub i0 + A_sub i1) := haddH_cd i0 i1
        _ = #T01 := hT01_card.symm
        _ ≤ #(A.val.subsumSet 2) := card_le_card hT01_sub
    exact (min_le_left _ _).trans (by exact_mod_cast hp_le_B)
  by_cases hm_big : p ≤ 2 * m - 3
  · have hQ_dsh := AddCommGroup.card_subsumSet_ge_of_prime_card hQ_prime (hA.image π) 2
    rw [hQ_card] at hQ_dsh
    have hm_big_int : (p : ℤ) ≤ ((2 : ℕ) : ℤ) * (m : ℤ) - ((2 : ℕ) : ℤ) ^ 2 + 1 := by omega
    have hp_le_Qsub : (p : ℤ) ≤ (#(Q.val.subsumSet 2) : ℤ) :=
      (min_eq_left hm_big_int) ▸ hQ_dsh
    have hQsub_le_B : #(Q.val.subsumSet 2) ≤ #(A.val.subsumSet 2) :=
      card_subsumSet_val_image_le π A 2
    exact (min_le_left _ _).trans (hp_le_Qsub.trans (by exact_mod_cast hQsub_le_B))
  push Not at hs01_big hm_big
  set B : Finset G := A.val.subsumSet 2
  set q : Fin m → G ⧸ H := fun i ↦ π (a i)
  have hQ_eq : Q = univ.image q := by
    symm
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, -, rfl⟩ := mem_image.mp hy
      exact mem_image_of_mem π (ha_mem i)
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hpair_fiber : ∀ {i j : Fin m}, i < j →
      #(A_sub i) + #(A_sub j) - 1 ≤ #{x ∈ B | π x = q i + q j} := by
    intro i j hij
    have hi0 : i0 ≤ i := by change 0 ≤ i.val; omega
    have hj1 : i1 ≤ j := by
      change 1 ≤ j.val
      have hij_val : i.val < j.val := hij
      omega
    have hsi_le : #(A_sub i) ≤ #(A_sub i0) := hanti i0 i hi0
    have hsj_le : #(A_sub j) ≤ #(A_sub i1) := hanti i1 j hj1
    have hsum_lt_p : #(A_sub i) + #(A_sub j) - 1 < p := by omega
    obtain ⟨Tij, hTij_sub, hTij_proj, hTij_card⟩ :=
      subsumSet_two_pair_lift hinj hsub_A hs_pos hij.ne
    have hcd_ij : #(A_sub i) + #(A_sub j) - 1 ≤ #(A_sub i + A_sub j) :=
      (Nat.min_eq_right hsum_lt_p.le) ▸ haddH_cd i j
    exact hcd_ij.trans (hTij_card ▸ card_fiber_ge_of_subset_proj π hTij_sub hTij_proj)
  let J₁ : Finset (Fin m) := univ.erase i0
  let R₁ : Finset (G ⧸ H) := J₁.image (fun j ↦ q i0 + q j)
  have hR₁_sub_Q2 : R₁ ⊆ Q.val.subsumSet 2 := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    have hj_ne : i0 ≠ j := (mem_erase.mp hj).1.symm
    have hqj_ne : q i0 ≠ q j := fun h ↦ hj_ne (hinj h)
    rw [subsumSet_val_eq_powersetCard_image, mem_image]
    refine ⟨{q i0, q j}, mem_powersetCard.mpr ⟨?_, card_pair hqj_ne⟩, sum_pair hqj_ne⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz'
    · exact mem_image_of_mem π (ha_mem i0)
    · rw [mem_singleton.mp hz']
      exact mem_image_of_mem π (ha_mem j)
  have hR₁_inj : Function.Injective (fun j : Fin m ↦ q i0 + q j) :=
    fun j₁ j₂ h ↦ hinj (add_left_cancel h)
  have hR₁_card : #R₁ = m - 1 := by
    rw [card_image_of_injective _ hR₁_inj, card_erase_of_mem (mem_univ i0),
      card_univ, Fintype.card_fin]
  let R₂ : Finset (G ⧸ H) := Q.val.subsumSet 2 \ R₁
  have hQ2_ge : 2 * m - 3 ≤ #(Q.val.subsumSet 2) := by
    have hQ_dsh := AddCommGroup.card_subsumSet_ge_of_prime_card hQ_prime (hA.image π) 2
    rw [hQ_card] at hQ_dsh
    have hmin_eq : min (p : ℤ) (((2 : ℕ) : ℤ) * (m : ℤ) - ((2 : ℕ) : ℤ) ^ 2 + 1) =
        ((2 * m - 3 : ℕ) : ℤ) := by
      have hlt_int : ((2 : ℕ) : ℤ) * (m : ℤ) - ((2 : ℕ) : ℤ) ^ 2 + 1 < (p : ℤ) := by omega
      rw [min_eq_right hlt_int.le]
      omega
    exact Int.ofNat_le.mp (hmin_eq ▸ hQ_dsh)
  have hR₂_card_ge : m - 2 ≤ #R₂ := by
    have hcard_union : #R₁ + #R₂ = #(Q.val.subsumSet 2) := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset hR₁_sub_Q2]
    omega
  let im2 : Fin m := ⟨m - 2, by omega⟩
  let im1 : Fin m := ⟨m - 1, by omega⟩
  have hR₂_fiber : ∀ y ∈ R₂, #(A_sub im2) + #(A_sub im1) - 1 ≤ #{x ∈ B | π x = y} := by
    intro y hy
    have hy' : y ∈ (univ.image q).val.subsumSet 2 \ R₁ := by rwa [← hQ_eq]
    obtain ⟨i, j, hi_pos, hij, hij_sum⟩ :=
      exists_pos_lt_eq_of_mem_subsumSet_two_sdiff hm_ge3 hy'
    have hj_lt_m : j.val < m := j.isLt
    have hi_le_m2 : i ≤ im2 := by
      change i.val ≤ m - 2
      have hij_val : i.val < j.val := hij
      omega
    have hj_le_m1 : j ≤ im1 := by change j.val ≤ m - 1; omega
    have hsi_ge : #(A_sub im2) ≤ #(A_sub i) := hanti i im2 hi_le_m2
    have hsj_ge : #(A_sub im1) ≤ #(A_sub j) := hanti j im1 hj_le_m1
    have hfib_ij := hpair_fiber hij
    rw [hij_sum] at hfib_ij
    omega
  have hQ2_sub_Bπ : Q.val.subsumSet 2 ⊆ B.image π := by
    have hmap : Q.val.subsumSet 2 ⊆ (A.val.map π).subsumSet 2 :=
      Multiset.subsumSet_mono (by simpa [Q, image_val] using Multiset.dedup_le (A.val.map π))
    intro y hy
    have hy' : y ∈ (A.val.map π).subsumSet 2 := hmap hy
    rwa [Multiset.subsumSet_map] at hy'
  have hB_card_ge_sum :
      (∑ y ∈ R₁, #{x ∈ B | π x = y}) + (∑ y ∈ R₂, #{x ∈ B | π x = y}) ≤ #B := by
    calc
      (∑ y ∈ R₁, #{x ∈ B | π x = y}) + (∑ y ∈ R₂, #{x ∈ B | π x = y})
          = ∑ y ∈ R₁ ∪ R₂, #{x ∈ B | π x = y} := (sum_union disjoint_sdiff_self_right).symm
      _ = ∑ y ∈ Q.val.subsumSet 2, #{x ∈ B | π x = y} := by
        rw [union_sdiff_of_subset hR₁_sub_Q2]
      _ ≤ ∑ y ∈ B.image π, #{x ∈ B | π x = y} :=
        sum_le_sum_of_subset_of_nonneg hQ2_sub_Bπ fun _ _ _ ↦ Nat.zero_le _
      _ = #B := (card_eq_sum_card_image π B).symm
  have hsum_R₁_ge :
      ∑ j ∈ J₁, (#(A_sub i0) + #(A_sub j) - 1) ≤ ∑ y ∈ R₁, #{x ∈ B | π x = y} := by
    rw [sum_image fun j₁ _ j₂ _ h ↦ hR₁_inj h]
    refine sum_le_sum fun j hj ↦ ?_
    have hj_ne0 : j ≠ i0 := (mem_erase.mp hj).1
    have hj_gt0 : i0 < j := by
      change 0 < j.val
      have hv : j.val ≠ 0 := fun h ↦ hj_ne0 (Fin.ext h)
      omega
    exact hpair_fiber hj_gt0
  have hsum_R₂_ge :
      (m - 2) * (#(A_sub im2) + #(A_sub im1) - 1) ≤ ∑ y ∈ R₂, #{x ∈ B | π x = y} := by
    calc
      (m - 2) * (#(A_sub im2) + #(A_sub im1) - 1)
          ≤ #R₂ * (#(A_sub im2) + #(A_sub im1) - 1) := Nat.mul_le_mul_right _ hR₂_card_ge
      _ = ∑ _y ∈ R₂, (#(A_sub im2) + #(A_sub im1) - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ R₂, #{x ∈ B | π x = y} := sum_le_sum hR₂_fiber
  have hB_ge_linear : 2 * #A - 3 ≤ #B :=
    (karolyi_abel_lower_bound hm_ge3 hs_pos hanti hsum_s).trans
      ((Nat.add_le_add hsum_R₁_ge hsum_R₂_ge).trans hB_card_ge_sum)
  have hA_ge3 : 3 ≤ #A := by
    calc
      3 ≤ m := hm_ge3
      _ = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, #(A_sub i) := sum_le_sum fun i _ ↦ hs_pos i
      _ = #A := hsum_s
  omega

private lemma karolyi_strong_ind (n : ℕ) :
    ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G],
      Fintype.card G = n → 1 < n → ∀ {A : Finset G}, A.Nonempty →
        min ((Fintype.card G).minFac : ℤ) (2 * (#A : ℤ) - 3) ≤ (#(A.val.subsumSet 2) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ hcard hn A hA
    classical
    have hG : 1 < Fintype.card G := hcard ▸ hn
    by_cases hpG : (Fintype.card G).Prime
    · -- Base case: `|G|` is prime.
      have hminFac : (Fintype.card G).minFac = Fintype.card G := hpG.minFac_eq
      have hdsh := AddCommGroup.card_subsumSet_ge_of_prime_card hpG hA 2
      have hlin : ((2 : ℕ) : ℤ) * (#A : ℤ) - ((2 : ℕ) : ℤ) ^ 2 + 1 = 2 * (#A : ℤ) - 3 := by ring
      rw [hminFac]
      rwa [hlin] at hdsh
    · -- Inductive step: `|G|` is composite.
      set p := (Fintype.card G).minFac
      have hp : p.Prime := Nat.minFac_prime hG.ne'
      obtain ⟨H, hH_idx⟩ := AddCommGroup.exists_addSubgroup_index_eq_minFac hG
      have hH_gt1 : 1 < Fintype.card H :=
        AddCommGroup.one_lt_card_of_index_eq_minFac hG hpG hH_idx
      have hH_lt : Fintype.card H < n :=
        hcard ▸ AddCommGroup.card_lt_of_index_eq_minFac hG hH_idx
      have hp_le_H : p ≤ (Fintype.card H).minFac :=
        AddCommGroup.minFac_le_minFac_of_index_eq_minFac hG hpG hH_idx
      have hQ_card : Fintype.card (G ⧸ H) = p := by
        rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card, hH_idx]
      obtain ⟨a, A_sub, ha_mem, hinj, hzero_mem, hanti, hsum_s, hsub_A, -⟩ :=
        exists_sorted_coset_decomp H A
      let π := QuotientAddGroup.mk' H
      let m := #(A.image π)
      have hm_pos : 1 ≤ m := (hA.image π).card_pos
      have hs_pos : ∀ i : Fin m, 1 ≤ #(A_sub i) := fun i ↦ card_pos.mpr ⟨0, hzero_mem i⟩
      have hsubH_ih : ∀ i : Fin m,
          min (p : ℤ) (2 * (#(A_sub i) : ℤ) - 3) ≤ (#((A_sub i).val.subsumSet 2) : ℤ) := by
        intro i
        have hih_i := ih (Fintype.card H) hH_lt rfl hH_gt1 ⟨0, hzero_mem i⟩
        have hmin_le : min (p : ℤ) (2 * (#(A_sub i) : ℤ) - 3) ≤
            min ((Fintype.card H).minFac : ℤ) (2 * (#(A_sub i) : ℤ) - 3) :=
          min_le_min_right _ (by exact_mod_cast hp_le_H)
        exact hmin_le.trans hih_i
      have haddH_cd : ∀ i j : Fin m,
          min p (#(A_sub i) + #(A_sub j) - 1) ≤ #(A_sub i + A_sub j) := by
        intro i j
        have hcd := card_add_ge_min_minFac hH_gt1 ⟨0, hzero_mem i⟩ ⟨0, hzero_mem j⟩
        exact (min_le_min_right _ hp_le_H).trans hcd
      rcases eq_or_lt_of_le hm_pos with hm1 | hm_gt1
      · -- Case 1: `m = 1`.
        let i0 : Fin m := ⟨0, by omega⟩
        have hs0_eq : #(A_sub i0) = #A := by
          rw [← hsum_s]
          have huniv : (univ : Finset (Fin m)) = {i0} := by
            ext j
            simp only [mem_univ, mem_singleton, true_iff]
            ext
            change j.val = 0
            omega
          rw [huniv, sum_singleton]
        obtain ⟨T0, hT0_sub, -, hT0_card⟩ := subsumSet_two_diag_lift hinj hsub_A i0
        have hle_B : #((A_sub i0).val.subsumSet 2) ≤ #(A.val.subsumSet 2) :=
          hT0_card ▸ card_le_card hT0_sub
        have hih0 := hsubH_ih i0
        rw [hs0_eq] at hih0
        exact hih0.trans (by exact_mod_cast hle_B)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_gt1) with hm2 | hm_gt2
        · -- Case 2: `m = 2`.
          exact karolyi_case_m_eq_two hp hQ_card hm2.symm hinj hanti hsum_s hsub_A hs_pos
            hsubH_ih haddH_cd
        · -- Case 3: `m ≥ 3`.
          exact karolyi_case_m_ge_three hA hp hQ_card (Nat.succ_le_of_lt hm_gt2) ha_mem hinj
            hanti hsum_s hsub_A hs_pos haddH_cd

/-! ### Károlyi's theorem -/

/-- **Károlyi's theorem**: for any nonempty subset `A : Finset G` of a finite additive commutative
group `G` with `1 < Fintype.card G`, the restricted `2`-fold sumset `A.val.subsumSet 2` satisfies
`min ((Fintype.card G).minFac : ℤ) (2 * (#A : ℤ) - 3) ≤ (#(A.val.subsumSet 2) : ℤ)`. -/
theorem card_subsumSet_two_ge_min_minFac {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : 1 < Fintype.card G) {A : Finset G} (hA : A.Nonempty) :
    min ((Fintype.card G).minFac : ℤ) (2 * (#A : ℤ) - 3) ≤ (#(A.val.subsumSet 2) : ℤ) :=
  karolyi_strong_ind (Fintype.card G) rfl hG hA

/-- Natural-number formulation of **Károlyi's theorem**: for any subset `A : Finset G` with
`2 ≤ #A` in a finite additive commutative group `G` with `1 < Fintype.card G`,
`min (Fintype.card G).minFac (2 * #A - 3) ≤ #(A.val.subsumSet 2)`. -/
theorem card_subsumSet_two_ge_min_minFac_of_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hG : 1 < Fintype.card G) {A : Finset G} (hA : 2 ≤ #A) :
    min (Fintype.card G).minFac (2 * #A - 3) ≤ #(A.val.subsumSet 2) := by
  have hne : A.Nonempty := card_pos.mp (by omega)
  have h := card_subsumSet_two_ge_min_minFac hG hne
  have h3 : 3 ≤ 2 * #A := by omega
  have hcast : ((min (Fintype.card G).minFac (2 * #A - 3) : ℕ) : ℤ) =
      min ((Fintype.card G).minFac : ℤ) (2 * (#A : ℤ) - 3) := by
    rw [Nat.cast_min, Nat.cast_sub h3, Nat.cast_mul]
    rfl
  exact Int.ofNat_le.mp (hcast.trans_le h)

/-! ### Sharpness examples -/

private lemma pair_mem_subsumSet_two {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {x y : G} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    x + y ∈ A.val.subsumSet 2 := by
  rw [subsumSet_val_eq_powersetCard_image, mem_image]
  refine ⟨{x, y}, mem_powersetCard.mpr ⟨?_, card_pair hne⟩, sum_pair hne⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | hz'
  · exact hx
  · exact mem_singleton.mp hz' ▸ hy

/-- Example in `ZMod 2 × ZMod 2` demonstrating that the `(Fintype.card G).minFac` cap in
`Finset.card_subsumSet_two_ge_min_minFac` cannot be omitted even when `p(G) = 2`: taking
`A = Finset.univ` (`#A = 4`) gives `A.val.subsumSet 2 = Finset.univ.erase (0, 0)` of cardinality
`3 < 5 = 2 * #A - 3`. -/
theorem exists_subsumSet_two_lt_linear_zmod2_prod :
    1 < Fintype.card (ZMod 2 × ZMod 2) ∧ ¬ (Fintype.card (ZMod 2 × ZMod 2)).Prime ∧
      ∃ A : Finset (ZMod 2 × ZMod 2), 2 ≤ #A ∧
        #(A.val.subsumSet 2) = 3 ∧
        #(A.val.subsumSet 2) < 2 * #A - 3 := by
  have hcard : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  let A : Finset (ZMod 2 × ZMod 2) := univ
  have hsub : A.val.subsumSet 2 = univ.erase (0, 0) := by
    ext g
    constructor
    · intro hg
      obtain ⟨a, ha_inj, -, rfl⟩ := mem_subsumSet_val_iff_exists_inj.mp hg
      rw [Fin.sum_univ_two, mem_erase]
      refine ⟨?_, mem_univ _⟩
      intro hzero
      apply Fin.zero_ne_one (ha_inj ?_)
      have hself : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
      calc
        a 0 = a 0 + (a 1 + a 1) := by rw [hself (a 1), add_zero]
        _ = (a 0 + a 1) + a 1 := (add_assoc _ _ _).symm
        _ = (0, 0) + a 1 := by rw [hzero]
        _ = a 1 := zero_add (a 1)
    · intro hg
      have hne0 : (0 : ZMod 2 × ZMod 2) ≠ g := (mem_erase.mp hg).1.symm
      have hpair := pair_mem_subsumSet_two (A := A) (x := (0 : ZMod 2 × ZMod 2)) (y := g)
        (mem_univ _) (mem_univ _) hne0
      rwa [zero_add] at hpair
  refine ⟨by rw [hcard]; decide, by rw [hcard]; decide, A, by decide, ?_, ?_⟩
  · rw [hsub]; decide
  · rw [hsub]; decide

private lemma minFac_twenty_five : (25 : ℕ).minFac = 5 := by
  have hp25 : (25 : ℕ).minFac.Prime := Nat.minFac_prime (by decide)
  have hdvd25 : (25 : ℕ).minFac ∣ 5 * 5 := Nat.minFac_dvd 25
  rcases hp25.dvd_mul.mp hdvd25 with h5 | h5
  · exact (Nat.dvd_prime Nat.prime_five).mp h5 |>.resolve_left hp25.ne_one
  · exact (Nat.dvd_prime Nat.prime_five).mp h5 |>.resolve_left hp25.ne_one

/-- Sharpness witness in `ZMod 5 × ZMod 5` for the `minFac` branch of Károlyi's theorem: the
order-`5` subgroup `A = {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)}` in the non-cyclic group
`ZMod 5 × ZMod 5` (`|G| = 25`, `minFac = 5`) satisfies
`#(A.val.subsumSet 2) = (Fintype.card (ZMod 5 × ZMod 5)).minFac = 5 < 7 = 2 * #A - 3`. -/
theorem exists_subsumSet_two_eq_minFac_zmod5_prod :
    1 < Fintype.card (ZMod 5 × ZMod 5) ∧ ¬ (Fintype.card (ZMod 5 × ZMod 5)).Prime ∧
      ∃ A : Finset (ZMod 5 × ZMod 5), 2 ≤ #A ∧
        #(A.val.subsumSet 2) = (Fintype.card (ZMod 5 × ZMod 5)).minFac ∧
        #(A.val.subsumSet 2) < 2 * #A - 3 := by
  have hcard : Fintype.card (ZMod 5 × ZMod 5) = 25 := by decide
  let A : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)}
  have hsub : A.val.subsumSet 2 = A := by
    ext g
    constructor
    · intro hg
      obtain ⟨a, _, ha_mem, rfl⟩ := mem_subsumSet_val_iff_exists_inj.mp hg
      rw [Fin.sum_univ_two]
      have h0 : a 0 ∈ A := ha_mem 0
      have h1 : a 1 ∈ A := ha_mem 1
      simp only [A, mem_insert, mem_singleton] at h0 h1
      rcases h0 with h0 | h0 | h0 | h0 | h0 <;>
        rcases h1 with h1 | h1 | h1 | h1 | h1 <;>
        rw [h0, h1] <;> decide
    · intro hg
      simp only [A, mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact pair_mem_subsumSet_two (A := A) (x := (1, 0)) (y := (4, 0))
          (by decide) (by decide) (by decide)
      · exact pair_mem_subsumSet_two (A := A) (x := (0, 0)) (y := (1, 0))
          (by decide) (by decide) (by decide)
      · exact pair_mem_subsumSet_two (A := A) (x := (0, 0)) (y := (2, 0))
          (by decide) (by decide) (by decide)
      · exact pair_mem_subsumSet_two (A := A) (x := (0, 0)) (y := (3, 0))
          (by decide) (by decide) (by decide)
      · exact pair_mem_subsumSet_two (A := A) (x := (0, 0)) (y := (4, 0))
          (by decide) (by decide) (by decide)
  refine ⟨by rw [hcard]; decide, by rw [hcard]; decide, A, by decide, ?_, ?_⟩
  · rw [hsub, hcard, minFac_twenty_five]; decide
  · rw [hsub]; decide

/-- Sharpness witness in `ZMod 5 × ZMod 5` (`|G| = 25` composite, `minFac = 5`) for the linear
`2 * #A - 3` branch of Károlyi's theorem: the `3`-element progression
`A = {(0, 0), (1, 0), (2, 0)}` satisfies
`#(A.val.subsumSet 2) = 2 * #A - 3 = 3 < 5 = (Fintype.card (ZMod 5 × ZMod 5)).minFac`. -/
theorem exists_subsumSet_two_eq_linear_zmod5_prod :
    1 < Fintype.card (ZMod 5 × ZMod 5) ∧ ¬ (Fintype.card (ZMod 5 × ZMod 5)).Prime ∧
      ∃ A : Finset (ZMod 5 × ZMod 5), 3 ≤ #A ∧
        #(A.val.subsumSet 2) = 2 * #A - 3 ∧
        #(A.val.subsumSet 2) < (Fintype.card (ZMod 5 × ZMod 5)).minFac := by
  have hcard : Fintype.card (ZMod 5 × ZMod 5) = 25 := by decide
  let A : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 0), (2, 0)}
  have hsub : A.val.subsumSet 2 = ({(1, 0), (2, 0), (3, 0)} : Finset (ZMod 5 × ZMod 5)) := by
    ext g
    constructor
    · intro hg
      obtain ⟨a, ha_inj, ha_mem, rfl⟩ := mem_subsumSet_val_iff_exists_inj.mp hg
      rw [Fin.sum_univ_two]
      have h0 : a 0 ∈ A := ha_mem 0
      have h1 : a 1 ∈ A := ha_mem 1
      have hne : a 0 ≠ a 1 := fun h ↦ Fin.zero_ne_one (ha_inj h)
      simp only [A, mem_insert, mem_singleton] at h0 h1
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
        rw [h0, h1] at hne ⊢ <;> first | exact absurd rfl hne | decide
    · intro hg
      simp only [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact pair_mem_subsumSet_two (A := A) (x := (0, 0)) (y := (1, 0))
          (by decide) (by decide) (by decide)
      · exact pair_mem_subsumSet_two (A := A) (x := (0, 0)) (y := (2, 0))
          (by decide) (by decide) (by decide)
      · exact pair_mem_subsumSet_two (A := A) (x := (1, 0)) (y := (2, 0))
          (by decide) (by decide) (by decide)
  refine ⟨by rw [hcard]; decide, by rw [hcard]; decide, A, by decide, ?_, ?_⟩
  · rw [hsub]; decide
  · rw [hsub, hcard, minFac_twenty_five]; decide

end Finset
