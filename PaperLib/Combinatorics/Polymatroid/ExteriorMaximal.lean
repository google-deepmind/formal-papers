module

public import PaperLib.Combinatorics.Polymatroid.Monotonicity
public import Mathlib.RingTheory.Binomial

/-!
# Exterior Polynomial Maximal Bounds and Fault-Tolerant Full-Rank Characterizations

This module establishes the explicit generalized-binomial coefficient formulas for the Kálmán
exterior polynomial on uniform top-rank polymatroids, together with the universal coefficientwise
upper bound and $k$-fault-tolerant full-rank equality characterization for nonnegative integer base
polymatroids:

* **Uniform top-rank exterior polynomial**: for `uniformTop E d hd` (`0 ≤ d`),
  `(uniformTop E d hd).exteriorPoly.coeff i = Ring.choose (d + i - 1) i` for `i < E.card` and `0`
  for `E.card ≤ i` (`E.Nonempty`), yielding explicit polynomial expansion, stars-and-bars base
  count, full-ground-rank signed polymatroid formulas (`2 ≤ P.E.card → 0 ≤ P.rk P.E`), and dual
  interior polynomial formulas when all proper subsets have rank `0`.
* **Nonnegative base polymatroids (`BasePolymatroid.IsNonneg`)**: equivalence with `Monotone P.rk`
  and `∀ t ∈ P.E, 0 ≤ P.minCoord t`, closure under deletion, contraction, minors, projected slices,
  and nonnegative translation, inclusion in `uniformTop`, and universal upper bound
  `P.exteriorPoly.coeff i ≤ Ring.choose (P.rk P.E + i - 1) i`.
* **Fault-tolerant full-rank characterizations & `k ≤ P.E.card` sharpness**: for `P.IsNonneg`,
  `∀ i ≤ k, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i` holds iff
  `∀ J ⊆ P.E, J.card ≤ k → P.rk (P.E \ J) = P.rk P.E` (and for `k ≤ P.E.card`, iff
  `∀ J ⊆ P.E, J.card = k → P.rk (P.E \ J) = P.rk P.E`), whereas for `P.E.card < k` and
  `1 ≤ P.rk P.E` the exact-size condition holds vacuously while degree-`P.E.card` equality fails.

* **Redundant non-loop positivity & sharpness**: for `P.IsNonneg`, if `J ⊆ P.E` satisfies
  `P.rk (P.E \ J) = P.rk P.E` and `∀ e ∈ J, 1 ≤ P.rk {e}`, then `0 < P.exteriorPoly.coeff i` for
  all `i ≤ J.card` (`IsNonneg.coeff_exteriorPoly_pos_of_rk_sdiff_eq`,
  `IsNonneg.coeff_exteriorPoly_pos_of_rk_eq`); unconditionally on signed polymatroids,
  `0 < P.exteriorPoly.coeff 1 ↔ ∃ e ∈ P.E, P.rk P.E < P.rk (P.E \ {e}) + P.rk {e}`
  (`coeff_one_exteriorPoly_pos_iff`), together with `2`-element and `3`-element sharpness and
  converse-failure witnesses.

## Main declarations

* `BasePolymatroid.isBase_uniformTop_iff`, `BasePolymatroid.coeff_uniformTop_exteriorPoly_of_lt`,
  `BasePolymatroid.coeff_uniformTop_exteriorPoly`, `BasePolymatroid.uniformTop_exteriorPoly`,
  `BasePolymatroid.card_uniformTop_basesFinset`,
  `BasePolymatroid.rk_ground_nonneg_of_rk_eq_ground`,
  `BasePolymatroid.eq_uniformTop_of_rk_eq_ground`,
  `BasePolymatroid.coeff_exteriorPoly_of_rk_eq_ground`,
  `BasePolymatroid.coeff_interiorPoly_of_rk_ssubset_eq_zero`.
* `BasePolymatroid.IsNonneg`, `BasePolymatroid.isNonneg_iff_monotone_rk`,
  `BasePolymatroid.isNonneg_iff_minCoord_nonneg`,
  `BasePolymatroid.IsNonneg.basesFinset_subset_uniformTop`,
  `BasePolymatroid.IsNonneg.coeff_exteriorPoly_le_choose`,
  `BasePolymatroid.exists_isNonneg_and_not_isNonneg`.
* `BasePolymatroid.IsNonneg.forall_coeff_exteriorPoly_eq_choose_iff`,
  `BasePolymatroid.IsNonneg.forall_coeff_exteriorPoly_eq_choose_iff_of_card_le`,
  `BasePolymatroid.IsNonneg.forall_coeff_exteriorPoly_eq_choose_iff_of_le`,
  `BasePolymatroid.IsNonneg.forall_coeff_exteriorPoly_eq_choose_iff_of_card_eq`.
* `BasePolymatroid.IsNonneg.coeff_exteriorPoly_pos_of_rk_eq`,
  `BasePolymatroid.IsNonneg.sub_card_le_natDegree_exteriorPoly_of_rk_eq`,
  `BasePolymatroid.IsNonneg.coeff_exteriorPoly_pos_of_rk_sdiff_eq`,
  `BasePolymatroid.IsNonneg.card_le_natDegree_exteriorPoly_of_rk_sdiff_eq`,
  `BasePolymatroid.coeff_one_exteriorPoly_pos_iff`,
  `BasePolymatroid.exists_isNonneg_redundant_pos_sharpness`,
  `BasePolymatroid.exists_fin3_isNonneg_coeff_two_pos_not_rk_sdiff_eq`.
* `BasePolymatroid.coeff_exteriorPoly_card_lt_choose_of_rk_pos`,
  `BasePolymatroid.vacuous_sdiff_and_not_forall_coeff_exteriorPoly_eq_choose`,
  `BasePolymatroid.exists_isNonneg_card_one_vacuous_two_and_coeff_one_ne_choose`,
  `BasePolymatroid.exists_isNonneg_card_two_vacuous_three_and_coeff_two_ne_choose`,
  `BasePolymatroid.exists_isNonneg_coeff_one_eq_choose_and_lt_choose`.
* `Polymatroid.toBasePolymatroid_isNonneg`,
  `Polymatroid.coeff_exteriorPoly_toBasePolymatroid_of_rk_eq_r`,
  `Polymatroid.coeff_exteriorPoly_toBasePolymatroid_le_choose`,
  `Polymatroid.forall_coeff_exteriorPoly_toBasePolymatroid_eq_choose_iff_of_le`,
  `Polymatroid.forall_coeff_exteriorPoly_toBasePolymatroid_eq_choose_iff`,
  `Polymatroid.coeff_exteriorPoly_toBasePolymatroid_pos_of_rk_sdiff_eq`.

## References

* Xiaxia Guan, Xian'an Jin, Tamás Kálmán, *A deletion-contraction formula and monotonicity
  properties for the polymatroid Tutte polynomial*, arXiv:2309.13639 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace BasePolymatroid

/-! ### Private Generalized-Binomial Helpers on `ℤ` -/

section ChooseHelpers

private lemma choose_add_succ_sub_one_eq_natChoose {d : ℤ} (hd : 0 ≤ d) (n : ℕ) :
    Ring.choose (d + (n + 1 : ℕ) - 1) (n + 1) = (Nat.choose (d.toNat + n) (n + 1) : ℤ) := by
  have hd' : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
  rw [show d + (n + 1 : ℕ) - 1 = ((d.toNat + n : ℕ) : ℤ) by push_cast; omega, Ring.choose_natCast]

private lemma choose_add_sub_one_nonneg {d : ℤ} (hd : 0 ≤ d) :
    ∀ i : ℕ, 0 ≤ Ring.choose (d + i - 1) i
  | 0 => by simp
  | n + 1 => by rw [choose_add_succ_sub_one_eq_natChoose hd n]; exact Nat.cast_nonneg _

private lemma choose_zero_add_sub_one :
    ∀ i : ℕ, Ring.choose ((0 : ℤ) + i - 1) i = if i = 0 then 1 else 0
  | 0 => by simp
  | n + 1 => by rw [choose_add_succ_sub_one_eq_natChoose le_rfl n]; simp

private lemma choose_add_sub_one_pos_of_pos {d : ℤ} (hd : 1 ≤ d) :
    ∀ i : ℕ, 0 < Ring.choose (d + i - 1) i
  | 0 => by simp
  | n + 1 => by
    rw [choose_add_succ_sub_one_eq_natChoose (by omega) n]
    exact_mod_cast Nat.choose_pos (show n + 1 ≤ d.toNat + n by omega)

private lemma choose_add_succ_sub_one_eq_zero_iff {d : ℤ} (hd : 0 ≤ d) (n : ℕ) :
    Ring.choose (d + (n + 1 : ℕ) - 1) (n + 1) = 0 ↔ d = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hd0 ↦ by subst hd0; rw [choose_zero_add_sub_one]; simp⟩
  by_contra hne; have := choose_add_sub_one_pos_of_pos (d := d) (by omega) (n + 1); omega

private lemma choose_sub_add_sum_Ico_nat (r : ℤ) :
    ∀ (c n : ℕ), Ring.choose (r - c + n) (n + 1) +
      ∑ j ∈ Finset.Ico (0 : ℤ) (c : ℤ), Ring.choose (r - j + n - 1) n = Ring.choose (r + n) (n + 1)
  | 0, _ => by simp
  | c + 1, n => by
    have hIco : Finset.Ico (0 : ℤ) ((c + 1 : ℕ) : ℤ) = insert (c : ℤ) (Finset.Ico 0 (c : ℤ)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [hIco, Finset.sum_insert (by simp), ← add_assoc]
    have hpas : Ring.choose (r - ((c + 1 : ℕ) : ℤ) + n) (n + 1) +
        Ring.choose (r - c + n - 1) n = Ring.choose (r - c + n) (n + 1) := by
      rw [show r - ((c + 1 : ℕ) : ℤ) + n = r - c + n - 1 by push_cast; ring]
      conv_rhs => rw [show r - c + n = (r - c + n - 1) + 1 by ring, Ring.choose_succ_succ]
      exact add_comm _ _
    rw [hpas, choose_sub_add_sum_Ico_nat r c n]

private lemma choose_sub_add_sum_Ico (r : ℤ) {c : ℤ} (hc : 0 ≤ c) (n : ℕ) :
    Ring.choose (r - c + (n + 1 : ℕ) - 1) (n + 1) +
      ∑ j ∈ Finset.Ico 0 c, Ring.choose (r - j + n - 1) n =
    Ring.choose (r + (n + 1 : ℕ) - 1) (n + 1) := by
  have hc' : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc
  rw [show r - c + (n + 1 : ℕ) - 1 = r - c + n by push_cast; ring,
    show r + (n + 1 : ℕ) - 1 = r + n by push_cast; ring]
  simpa [hc'] using choose_sub_add_sum_Ico_nat r c.toNat n

private lemma sum_range_succ_choose (d : ℤ) :
    ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), Ring.choose (d + i - 1) i = Ring.choose (d + m) m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_succ_choose d m,
      show d + ((m + 1 : ℕ) : ℤ) - 1 = d + m by push_cast; ring,
      show d + ((m + 1 : ℕ) : ℤ) = (d + m) + 1 by push_cast; ring, Ring.choose_succ_succ]

end ChooseHelpers

/-! ### 1. Uniform Top-Rank Exterior Polynomial and Full-Ground-Rank Polymatroids -/

section UniformTop
variable {α : Type*}

private lemma uniformTop_zero_rk (E I : Finset α) :
    (uniformTop E 0 le_rfl).rk I = 0 := by
  by_cases hI : ∃ e ∈ E, e ∈ I
  · exact uniformTop_rk_of_exists le_rfl hI
  · classical
    have hdisj : Disjoint I (uniformTop E 0 le_rfl).E := by
      rw [uniformTop_E]; exact Finset.disjoint_left.mpr fun e heI heE ↦ hI ⟨e, heE, heI⟩
    exact (uniformTop E 0 le_rfl).rk_eq_zero_of_disjoint hdisj

/-- Integer bases of `uniformTop E d hd` on a nonempty ground set `E` are precisely the nonnegative
integer vectors supported on `E` whose coordinates sum to `d`. -/
theorem isBase_uniformTop_iff {E : Finset α} {d : ℤ} (hd : 0 ≤ d) (hE : E.Nonempty) {a : α → ℤ} :
    (uniformTop E d hd).IsBase a ↔
      (∀ e ∉ E, a e = 0) ∧ (∀ e ∈ E, 0 ≤ a e) ∧ ∑ e ∈ E, a e = d := by
  obtain ⟨e₀, he₀⟩ := hE
  have hrkE : (uniformTop E d hd).rk E = d := uniformTop_rk_of_exists hd ⟨e₀, he₀, he₀⟩
  refine ⟨fun ha ↦ ⟨by simpa [uniformTop_E] using ha.1, fun e he ↦ ?_,
      by simpa [uniformTop_E, hrkE] using ha.sum_ground_eq_rk⟩,
    fun ⟨hout, hnn, hsum⟩ ↦ ⟨by simpa [uniformTop_E] using hout, fun I hI ↦ ?_,
      by simpa [uniformTop_E, hrkE] using hsum⟩⟩
  · classical
    have hsumE : ∑ x ∈ E, a x = d := by simpa [uniformTop_E, hrkE] using ha.sum_ground_eq_rk
    rcases (E.erase e).eq_empty_or_nonempty with her | ⟨y, hy⟩
    · have hsum_er : ∑ x ∈ E.erase e, a x = 0 := by simp [her]
      rw [← Finset.add_sum_erase E _ he, hsum_er, add_zero] at hsumE; omega
    · have hsubE : E.erase e ⊆ (uniformTop E d hd).E := by
        rw [uniformTop_E]; exact Finset.erase_subset e E
      have hle := ha.sum_le_rk_of_subset hsubE
      rw [uniformTop_rk_of_exists hd ⟨y, Finset.mem_of_mem_erase hy, hy⟩] at hle
      rw [← Finset.add_sum_erase E _ he] at hsumE; omega
  · rw [uniformTop_E] at hI
    rcases I.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · rw [uniformTop_rk_of_exists hd ⟨x, hI hx, hx⟩, ← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hI fun y hyE _ ↦ hnn y hyE

/-- At height `d = 0`, `(uniformTop E 0 le_rfl).exteriorPoly = 1` for every finite ground set
`E`. -/
@[simp, grind =] theorem uniformTop_zero_exteriorPoly (E : Finset α) :
    (uniformTop E 0 le_rfl).exteriorPoly = 1 := by
  classical
  induction E using Finset.induction_on with
  | empty => exact exteriorPoly_of_E_eq_empty (uniformTop_E ∅ 0 le_rfl)
  | insert t s hts ih =>
    have ht : t ∈ (uniformTop (insert t s) 0 le_rfl).E := by
      rw [uniformTop_E]; exact Finset.mem_insert_self t s
    have hdeg : (uniformTop (insert t s) 0 le_rfl).maxCoord t =
        (uniformTop (insert t s) 0 le_rfl).minCoord t := by
      rw [maxCoord_def, minCoord_eq, uniformTop_zero_rk, uniformTop_zero_rk, uniformTop_zero_rk,
        sub_self]
    have hdel : (uniformTop (insert t s) 0 le_rfl).delete {t} = uniformTop s 0 le_rfl := by
      refine ext (by simp [Finset.sdiff_singleton_eq_erase, hts]) fun I _ ↦ ?_
      rw [delete_rk, uniformTop_zero_rk, uniformTop_zero_rk]
    rw [exteriorPoly_eq_delete_of_maxCoord_eq_minCoord ht hdeg, hdel, ih]

private lemma uniformTop_minCoord_of_two_le_card {E : Finset α} {d : ℤ} (hd : 0 ≤ d)
    (hcard : 2 ≤ E.card) {t : α} (ht : t ∈ E) :
    (uniformTop E d hd).minCoord t = 0 := by
  classical
  obtain ⟨y, hy⟩ : (E.erase t).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ht]; omega)
  rw [minCoord_eq, uniformTop_E, uniformTop_rk_of_exists hd ⟨t, ht, ht⟩,
    uniformTop_rk_of_exists hd ⟨y, Finset.mem_of_mem_erase hy, hy⟩, sub_self]

private lemma uniformTop_contract_singleton {E : Finset α} [DecidableEq α] {d : ℤ} (hd : 0 ≤ d)
    {t : α} (ht : t ∈ E) :
    (uniformTop E d hd).contract {t} = uniformTop (E \ {t}) 0 le_rfl := by
  refine ext (by simp) fun I _ ↦ ?_
  rw [contract_rk, uniformTop_rk_singleton hd ht,
    uniformTop_rk_of_exists hd ⟨t, ht, by simp⟩, sub_self, uniformTop_zero_rk]

private lemma uniformTop_eraseSlice {E : Finset α} [DecidableEq α] {d : ℤ} (hd : 0 ≤ d)
    (hcard : 2 ≤ E.card) {t : α} (ht : t ∈ E)
    (ht' : t ∈ (uniformTop E d hd).E) {j : ℤ}
    (hj : j ∈ (uniformTop E d hd).coordRange t) :
    (uniformTop E d hd).eraseSlice ht' hj =
      uniformTop (E.erase t) (d - j) (by
        have hj' := (mem_coordRange_iff.mp hj).2
        rw [maxCoord_def, uniformTop_rk_singleton hd ht] at hj'; omega) := by
  have hj_nn : 0 ≤ j := by
    have hj1 := (mem_coordRange_iff.mp hj).1
    rwa [uniformTop_minCoord_of_two_le_card hd hcard ht] at hj1
  have hd_sub : 0 ≤ d - j := by
    have hj2 := (mem_coordRange_iff.mp hj).2
    rw [maxCoord_def, uniformTop_rk_singleton hd ht] at hj2; omega
  refine ext (by simp) fun I hI ↦ ?_
  rw [eraseSlice_rk_of_subset (uniformTop E d hd) ht' hj (by rwa [eraseSlice_E] at hI)]
  rw [eraseSlice_E, uniformTop_E] at hI
  rcases I.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp [uniformTop_rk_singleton hd ht, min_eq_left hd_sub]
  · have hyE : y ∈ E := Finset.mem_of_mem_erase (hI hy)
    rw [uniformTop_rk_of_exists hd ⟨y, hyE, hy⟩,
      uniformTop_rk_of_exists hd ⟨t, ht, Finset.mem_insert_self t I⟩,
      uniformTop_rk_of_exists hd_sub ⟨y, hI hy, hy⟩]
    exact min_eq_right (by omega)

private lemma coeff_uniformTop_exteriorPoly_aux :
    ∀ (n : ℕ) {E : Finset α}, E.card = n → ∀ {d : ℤ} (hd : 0 ≤ d) {i : ℕ}, i < n →
      (uniformTop E d hd).exteriorPoly.coeff i = Ring.choose (d + i - 1) i
  | _, _, _, _, _, 0, _ => by simp
  | 0, _, _, _, _, _ + 1, hi => by omega
  | m + 1, E, hcard, d, hd, k + 1, hi => by
    classical
    have hcard2 : 2 ≤ E.card := by omega
    obtain ⟨t, ht⟩ : E.Nonempty := Finset.card_pos.mp (by omega)
    have ht' : t ∈ (uniformTop E d hd).E := by rwa [uniformTop_E]
    have hrec := congrArg (fun p : Polynomial ℤ ↦ p.coeff (k + 1))
      ((uniformTop E d hd).exteriorPoly_eq_contract_add_sum ht')
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff] at hrec
    rw [hrec, uniformTop_contract_singleton hd ht, uniformTop_zero_exteriorPoly,
      Polynomial.coeff_one]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
    have hmin : (uniformTop E d hd).minCoord t = 0 :=
      uniformTop_minCoord_of_two_le_card hd hcard2 ht
    have hmax : (uniformTop E d hd).maxCoord t = d := uniformTop_rk_singleton hd ht
    have hsum : ∑ j ∈ (Finset.Ico ((uniformTop E d hd).minCoord t)
          ((uniformTop E d hd).maxCoord t)).attach,
        ((uniformTop E d hd).eraseSlice ht'
          ((uniformTop E d hd).mem_coordRange_of_mem_Ico j.property)).exteriorPoly.coeff k =
        ∑ j ∈ Finset.Ico 0 d, Ring.choose (d - j + k - 1) k := by
      rw [← Finset.sum_attach (Finset.Ico 0 d)]
      refine Finset.sum_bij (fun j _ ↦ ⟨j.val, ?_⟩)
        (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun b _ ↦ ⟨⟨b.val, ?_⟩, Finset.mem_attach _ _, rfl⟩) fun j _ ↦ ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp j.property
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp b.property
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · rw [uniformTop_eraseSlice hd hcard2 ht ht']
        have hcard_er : (E.erase t).card = m := by rw [Finset.card_erase_of_mem ht]; omega
        exact coeff_uniformTop_exteriorPoly_aux m hcard_er _ (by omega)
    have h0 : Ring.choose (d - d + (k + 1 : ℕ) - 1) (k + 1) = 0 := by
      have hk' : d - d + (k + 1 : ℕ) - 1 = (k : ℤ) := by push_cast; ring
      rw [hk', Ring.choose_natCast]
      exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)
    have hpas := choose_sub_add_sum_Ico d hd k
    rw [h0, zero_add] at hpas
    rw [hsum, hpas]

/-- For `i < E.card`, the degree-`i` coefficient of `(uniformTop E d hd).exteriorPoly` equals
`Ring.choose (d + i - 1) i`. -/
theorem coeff_uniformTop_exteriorPoly_of_lt {E : Finset α} {d : ℤ} (hd : 0 ≤ d) {i : ℕ}
    (hi : i < E.card) : (uniformTop E d hd).exteriorPoly.coeff i = Ring.choose (d + i - 1) i :=
  coeff_uniformTop_exteriorPoly_aux E.card rfl hd hi

/-- When `E` is nonempty and `E.card ≤ i`, `(uniformTop E d hd).exteriorPoly.coeff i = 0`. -/
theorem coeff_uniformTop_exteriorPoly_eq_zero_of_ge {E : Finset α} {d : ℤ} (hd : 0 ≤ d)
    (hE : E.Nonempty) {i : ℕ} (hi : E.card ≤ i) : (uniformTop E d hd).exteriorPoly.coeff i = 0 :=
  (uniformTop E d hd).coeff_exteriorPoly_eq_zero_of_ge (by rwa [uniformTop_E])
    (by rwa [uniformTop_E])

/-- Full coefficient formula for `(uniformTop E d hd).exteriorPoly` on a nonempty ground set `E`. -/
theorem coeff_uniformTop_exteriorPoly {E : Finset α} {d : ℤ} (hd : 0 ≤ d) (hE : E.Nonempty)
    (i : ℕ) : (uniformTop E d hd).exteriorPoly.coeff i =
      if i < E.card then Ring.choose (d + i - 1) i else 0 := by
  split_ifs with hi
  · exact coeff_uniformTop_exteriorPoly_of_lt hd hi
  · exact coeff_uniformTop_exteriorPoly_eq_zero_of_ge hd hE (Nat.le_of_not_lt hi)

/-- Explicit polynomial expansion of `(uniformTop E d hd).exteriorPoly` on a nonempty ground set. -/
theorem uniformTop_exteriorPoly {E : Finset α} {d : ℤ} (hd : 0 ≤ d) (hE : E.Nonempty) :
    (uniformTop E d hd).exteriorPoly =
      ∑ i ∈ Finset.range E.card, Polynomial.C (Ring.choose (d + i - 1) i) * Polynomial.X ^ i := by
  ext i; rw [Polynomial.finsetSum_coeff, coeff_uniformTop_exteriorPoly hd hE i]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

/-- Stars-and-bars cardinality of `(uniformTop E d hd).basesFinset` on a nonempty ground set `E`. -/
theorem card_uniformTop_basesFinset {E : Finset α} {d : ℤ} (hd : 0 ≤ d) (hE : E.Nonempty) :
    ((uniformTop E d hd).basesFinset.card : ℤ) = Ring.choose (d + E.card - 1) (E.card - 1) := by
  have hpos : 0 < E.card := Finset.card_pos.mpr hE
  rw [← eval_one_exteriorPoly, uniformTop_exteriorPoly hd hE, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  obtain ⟨m, hm⟩ : ∃ m, E.card = m + 1 := ⟨E.card - 1, (Nat.sub_add_cancel hpos).symm⟩
  rw [hm, sum_range_succ_choose]; congr 1; omega

/-- If `2 ≤ P.E.card` and every nonempty subset `I ⊆ P.E` has rank `P.rk P.E`, then submodularity
on two distinct singletons automatically forces `0 ≤ P.rk P.E`. -/
theorem rk_ground_nonneg_of_rk_eq_ground {P : BasePolymatroid α} (hcard : 2 ≤ P.E.card)
    (hrk : ∀ ⦃I : Finset α⦄, I ⊆ P.E → I.Nonempty → P.rk I = P.rk P.E) : 0 ≤ P.rk P.E := by
  classical
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < P.E.card)
  have hsub := P.rk_submod {x} {y}
  have hint : ({x} : Finset α) ∩ {y} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr hxy)
  rw [hint, P.rk_empty, hrk (Finset.singleton_subset_iff.mpr hx) ⟨x, by simp⟩,
    hrk (Finset.singleton_subset_iff.mpr hy) ⟨y, by simp⟩,
    hrk (Finset.union_subset (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_subset_iff.mpr hy)) ⟨x, by simp⟩] at hsub
  omega

/-- Any base polymatroid `P` with `0 ≤ P.rk P.E` satisfying `P.rk I = P.rk P.E` on all nonempty
`I ⊆ P.E` equals `uniformTop P.E (P.rk P.E) hd`. -/
theorem eq_uniformTop_of_rk_eq_ground {P : BasePolymatroid α} (hd : 0 ≤ P.rk P.E)
    (hrk : ∀ ⦃I : Finset α⦄, I ⊆ P.E → I.Nonempty → P.rk I = P.rk P.E) :
    P = uniformTop P.E (P.rk P.E) hd :=
  ext (uniformTop_E _ _ _).symm fun I hI ↦ by
    rcases I.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp
    · exact (hrk hI ⟨e, he⟩).trans (uniformTop_rk_of_exists hd ⟨e, hI he, he⟩).symm

/-- For any signed base polymatroid `P` whose nonempty ground subsets all have rank `P.rk P.E`,
`P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i` for every `i < P.E.card`. -/
theorem coeff_exteriorPoly_of_rk_eq_ground {P : BasePolymatroid α}
    (hrk : ∀ ⦃I : Finset α⦄, I ⊆ P.E → I.Nonempty → P.rk I = P.rk P.E) {i : ℕ}
    (hi : i < P.E.card) : P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i := by
  rcases le_or_gt P.E.card 1 with hle1 | hgt1
  · obtain rfl : i = 0 := by omega
    simp
  · have hd : 0 ≤ P.rk P.E := rk_ground_nonneg_of_rk_eq_ground hgt1 hrk
    rw [congrArg exteriorPoly (eq_uniformTop_of_rk_eq_ground hd hrk)]
    exact coeff_uniformTop_exteriorPoly_of_lt hd hi

/-- Dual interior polynomial formula via negation duality when all proper subsets have rank `0`. -/
theorem coeff_interiorPoly_of_rk_ssubset_eq_zero {P : BasePolymatroid α}
    (hrk : ∀ ⦃J : Finset α⦄, J ⊂ P.E → P.rk J = 0) {i : ℕ} (hi : i < P.E.card) :
    P.interiorPoly.coeff i = Ring.choose (-P.rk P.E + i - 1) i := by
  classical
  rw [← neg_exteriorPoly]
  have hneg_E : (-P).rk (-P).E = -P.rk P.E := by
    rw [neg_E, neg_rk_of_subset P Finset.Subset.rfl, Finset.sdiff_self, P.rk_empty, zero_sub]
  have hneg_rk : ∀ ⦃I : Finset α⦄, I ⊆ (-P).E → I.Nonempty → (-P).rk I = (-P).rk (-P).E :=
    fun I hI ⟨e, he⟩ ↦ by
      rw [neg_E] at hI
      have hss : P.E \ I ⊂ P.E :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h ↦ by
          have he' : e ∈ P.E \ I := h.symm ▸ hI he
          exact (Finset.mem_sdiff.mp he').2 he⟩
      rw [neg_rk_of_subset P hI, hrk hss, zero_sub, hneg_E]
  rw [coeff_exteriorPoly_of_rk_eq_ground hneg_rk (by simpa using hi), hneg_E]

end UniformTop

/-! ### 2. Nonnegative Base Polymatroids and Universal Exterior Coefficient Bound -/

section NonnegBounds
variable {α : Type*}

/-- A signed integer base polymatroid `P` is *nonnegative* (`P ⊆ ℤ_{≥ 0}^E`) when every integer
base `a` of `P` has nonnegative coordinates. -/
@[expose] def IsNonneg (P : BasePolymatroid α) : Prop := ∀ a, P.IsBase a → ∀ e, 0 ≤ a e

/-- Definitional unfolding of `BasePolymatroid.IsNonneg`. -/
theorem isNonneg_def (P : BasePolymatroid α) :
    P.IsNonneg = (∀ a, P.IsBase a → ∀ e, 0 ≤ a e) := rfl

/-- Pointwise characterization of `BasePolymatroid.IsNonneg`. -/
theorem isNonneg_iff {P : BasePolymatroid α} :
    P.IsNonneg ↔ ∀ a, P.IsBase a → ∀ e, 0 ≤ a e := Iff.rfl

/-- Since bases vanish outside `P.E`, `P.IsNonneg` is equivalent to nonnegativity on `P.E`. -/
theorem isNonneg_iff_on_ground {P : BasePolymatroid α} :
    P.IsNonneg ↔ ∀ a, P.IsBase a → ∀ e ∈ P.E, 0 ≤ a e :=
  ⟨fun h a ha e _ ↦ h a ha e, fun h a ha e ↦ by
    by_cases he : e ∈ P.E
    · exact h a ha e he
    · simp [ha.apply_eq_zero_of_notMem he]⟩

/-- `P.IsNonneg` holds if and only if every lower coordinate bound `P.minCoord t` (`t ∈ P.E`) is
nonnegative. -/
theorem isNonneg_iff_minCoord_nonneg {P : BasePolymatroid α} :
    P.IsNonneg ↔ ∀ t ∈ P.E, 0 ≤ P.minCoord t := by
  rw [isNonneg_iff_on_ground]
  refine ⟨fun h t ht ↦ ?_, fun h a ha e he ↦ (h e he).trans (ha.minCoord_le he)⟩
  obtain ⟨a, ha, hat⟩ := (P.exists_isBase_apply_eq_iff_mem_coordRange ht (P.minCoord t)).mpr
    (P.minCoord_mem_coordRange ht)
  exact hat ▸ h a (mem_basesFinset_iff.mp ha) t ht

/-- `P.IsNonneg` holds if and only if `P.rk` is monotone (`Monotone P.rk`). -/
theorem isNonneg_iff_monotone_rk {P : BasePolymatroid α} :
    P.IsNonneg ↔ Monotone P.rk := by
  classical
  refine ⟨fun h X Y hXY ↦ ?_, fun hmono ↦ isNonneg_iff_minCoord_nonneg.mpr fun t ht ↦ ?_⟩
  · have hX : P.rk X = P.rk (X ∩ P.E) := P.rk_eq_of_inter_eq fun e he ↦ by simp [he]
    have hY : P.rk Y = P.rk (Y ∩ P.E) := P.rk_eq_of_inter_eq fun e he ↦ by simp [he]
    rw [hX, hY]
    exact P.rk_mono_of_bases_nonneg (fun a ha e _ ↦ h a (mem_basesFinset_iff.mp ha) e)
      (Finset.inter_subset_inter_right hXY) Finset.inter_subset_right
  · rw [minCoord_eq]; have := hmono (Finset.erase_subset t P.E); omega

/-- Rank monotonicity for a nonnegative base polymatroid `P`. -/
theorem IsNonneg.rk_mono {P : BasePolymatroid α} (hP : P.IsNonneg) : Monotone P.rk :=
  isNonneg_iff_monotone_rk.mp hP

/-- Rank nonnegativity `0 ≤ P.rk I` for every subset `I : Finset α` when `P.IsNonneg`. -/
theorem IsNonneg.rk_nonneg {P : BasePolymatroid α} (hP : P.IsNonneg) (I : Finset α) :
    0 ≤ P.rk I := P.rk_empty ▸ hP.rk_mono (Finset.empty_subset I)

/-- Lower coordinate bounds on `P.E` are nonnegative when `P.IsNonneg`. -/
theorem IsNonneg.minCoord_nonneg {P : BasePolymatroid α} (hP : P.IsNonneg) {t : α} (ht : t ∈ P.E) :
    0 ≤ P.minCoord t := isNonneg_iff_minCoord_nonneg.mp hP t ht

/-- The empty base polymatroid is nonnegative. -/
@[simp, grind .] theorem empty_isNonneg : (empty α).IsNonneg :=
  isNonneg_iff_on_ground.mpr fun _ _ _ he ↦ (Finset.notMem_empty _ he).elim

/-- Every `uniformTop E d hd` (`0 ≤ d`) is nonnegative. -/
@[simp, grind .] theorem uniformTop_isNonneg (E : Finset α) (d : ℤ) (hd : 0 ≤ d) :
    (uniformTop E d hd).IsNonneg := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact isNonneg_iff_on_ground.mpr fun _ _ _ he ↦ (Finset.notMem_empty _ he).elim
  · exact isNonneg_iff_on_ground.mpr fun a ha e he ↦ ((isBase_uniformTop_iff hd hE).mp ha).2.1 e he

/-- Deletion preserves `BasePolymatroid.IsNonneg`. -/
theorem IsNonneg.delete {P : BasePolymatroid α} (hP : P.IsNonneg) (D : Finset α) :
    (P.delete D).IsNonneg := by
  classical
  exact isNonneg_iff_monotone_rk.mpr fun X Y hXY ↦ by
    rw [delete_rk, delete_rk]; exact hP.rk_mono (Finset.sdiff_subset_sdiff hXY Finset.Subset.rfl)

/-- Contraction preserves `BasePolymatroid.IsNonneg`. -/
theorem IsNonneg.contract {P : BasePolymatroid α} (hP : P.IsNonneg) (C : Finset α) :
    (P.contract C).IsNonneg := by
  classical
  exact isNonneg_iff_monotone_rk.mpr fun X Y hXY ↦ by
    rw [contract_rk, contract_rk]
    exact sub_le_sub_right (hP.rk_mono (Finset.union_subset_union_left hXY)) _

/-- Taking minors preserves `BasePolymatroid.IsNonneg`. -/
theorem IsMinor.isNonneg {P' P : BasePolymatroid α} (h : P'.IsMinor P) (hP : P.IsNonneg) :
    P'.IsNonneg := by obtain ⟨C, D, _, _, _, rfl⟩ := h; exact (hP.delete D).contract C

/-- Projected coordinate slices preserve `BasePolymatroid.IsNonneg`. -/
theorem IsNonneg.eraseSlice {P : BasePolymatroid α} (hP : P.IsNonneg) {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ P.coordRange t) : (P.eraseSlice ht hj).IsNonneg := by
  classical
  refine fun b hb e ↦ ?_
  obtain ⟨hbt, hupd⟩ := (isBase_eraseSlice_iff ht hj).mp hb
  rcases eq_or_ne e t with rfl | het
  · omega
  · simpa [Function.update_of_ne het] using hP (Function.update b t j) hupd e

/-- Translating by a vector that is nonnegative on `P.E` preserves `BasePolymatroid.IsNonneg`. -/
theorem IsNonneg.translate {P : BasePolymatroid α} (hP : P.IsNonneg) {c : α → ℤ}
    (hc : ∀ e ∈ P.E, 0 ≤ c e) : (P.translate c).IsNonneg := by
  classical
  refine isNonneg_iff_monotone_rk.mpr fun X Y hXY ↦ ?_
  rw [translate_rk, translate_rk]
  exact add_le_add (hP.rk_mono hXY) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.inter_subset_inter_right hXY) fun e he _ ↦ hc e (Finset.mem_inter.mp he).2)

/-- Positive and negative witnesses for `BasePolymatroid.IsNonneg` on `[Nontrivial α]`. -/
theorem exists_isNonneg_and_not_isNonneg [Nontrivial α] :
    ∃ P Q : BasePolymatroid α, P.E = Q.E ∧ P.IsNonneg ∧ ¬ Q.IsNonneg := by
  classical
  obtain ⟨x, y, _⟩ := exists_pair_ne α
  let P := uniformTop ({x, y} : Finset α) 1 zero_le_one
  refine ⟨P, -P, (neg_E P).symm, uniformTop_isNonneg _ _ _, fun hneg ↦ ?_⟩
  have hrk := hneg.rk_nonneg P.E
  rw [neg_rk_of_subset P Finset.Subset.rfl, Finset.sdiff_self, P.rk_empty, zero_sub] at hrk
  have hPE : P.rk P.E = 1 := by
    dsimp only [P]; rw [uniformTop_E, uniformTop_rk_of_exists zero_le_one ⟨x, by simp, by simp⟩]
  omega

/-- Every nonnegative base polymatroid `P` is contained in `uniformTop P.E (P.rk P.E) _`. -/
theorem IsNonneg.basesFinset_subset_uniformTop {P : BasePolymatroid α} (hP : P.IsNonneg) :
    P.basesFinset ⊆ (uniformTop P.E (P.rk P.E) (hP.rk_nonneg P.E)).basesFinset := by
  rw [basesFinset_subset_iff (uniformTop_E _ _ _).symm]
  refine ⟨?_, fun I hI ↦ ?_⟩
  · rw [uniformTop_E]
    rcases P.E.eq_empty_or_nonempty with hE | ⟨e, he⟩
    · simp [hE]
    · exact (uniformTop_rk_of_exists (hP.rk_nonneg P.E) ⟨e, he, he⟩).symm
  · rw [uniformTop_E] at hI
    rcases I.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp
    · rw [uniformTop_rk_of_exists (hP.rk_nonneg P.E) ⟨e, hI he, he⟩]; exact hP.rk_mono hI

/-- Universal coefficientwise upper bound for any nonnegative base polymatroid `P`. -/
theorem IsNonneg.coeff_exteriorPoly_le_choose {P : BasePolymatroid α} (hP : P.IsNonneg) (i : ℕ) :
    P.exteriorPoly.coeff i ≤ Ring.choose (P.rk P.E + i - 1) i := by
  rcases lt_or_ge i P.E.card with hi | hi
  · exact (coeff_exteriorPoly_le_of_basesFinset_subset (uniformTop_E _ _ _).symm
      hP.basesFinset_subset_uniformTop i).trans_eq
      (coeff_uniformTop_exteriorPoly_of_lt (hP.rk_nonneg P.E) hi)
  · rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · have := P.natDegree_exteriorPoly_le
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact choose_add_sub_one_nonneg (hP.rk_nonneg P.E) i

end NonnegBounds

/-! ### 3. Fault-Tolerant Full-Rank Characterizations of Maximal Exterior Coefficients -/

section FaultTolerantCriterion
variable {α : Type*}

private lemma eval_one_eq_sum_range_of_card {Q : BasePolymatroid α} {k : ℕ}
    (hcard : Q.E.card = k + 1) :
    (Q.basesFinset.card : ℤ) = ∑ i ∈ Finset.range (k + 1), Q.exteriorPoly.coeff i := by
  rw [← eval_one_exteriorPoly, Polynomial.eval_eq_sum_range' (n := k + 1)
    (by have := Q.natDegree_exteriorPoly_le; omega)]; simp

private lemma eraseSlice_rk_ground (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ P.coordRange t) :
    (P.eraseSlice ht hj).rk (P.eraseSlice ht hj).E = P.rk P.E - j := by
  classical
  rw [eraseSlice_E, eraseSlice_rk_of_subset P ht hj Finset.Subset.rfl, Finset.insert_erase ht]
  have hj_min := (mem_coordRange_iff.mp hj).1; rw [minCoord_eq] at hj_min
  exact min_eq_right (by omega)

private lemma contract_singleton_rk_ground (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    (P.contract {t}).rk (P.contract {t}).E = P.rk P.E - P.rk {t} := by
  classical
  rw [contract_E, contract_rk, Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr ht)]

private lemma forall_coeff_exteriorPoly_eq_choose_of_card_le {P : BasePolymatroid α}
    (hP : P.IsNonneg) {k : ℕ} (hnk : P.E.card ≤ k + 1) :
    (∀ i ≤ k + 1, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i) ↔
      ∀ ⦃I : Finset α⦄, I ⊆ P.E → P.E.card ≤ I.card + (k + 1) → P.rk I = P.rk P.E := by
  have hiff0 : (∀ i ≤ k + 1, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i) ↔
      P.rk P.E = 0 := by
    refine ⟨fun hall ↦ ?_, fun hrk0 i _ ↦ ?_⟩
    · rcases eq_or_ne P.E.card 0 with h0 | hn0
      · rw [Finset.card_eq_zero.mp h0, P.rk_empty]
      · obtain ⟨m, hm⟩ : ∃ m, P.E.card = m + 1 :=
          ⟨P.E.card - 1, (Nat.sub_add_cancel (by omega)).symm⟩
        have hn := hall (m + 1) (by omega)
        have hdeg := P.natDegree_exteriorPoly_le
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hn
        exact (choose_add_succ_sub_one_eq_zero_iff (hP.rk_nonneg P.E) m).mp hn.symm
    · have hP0 : P = uniformTop P.E 0 le_rfl :=
        ext (uniformTop_E _ _ _).symm fun I hI ↦
          (le_antisymm ((hP.rk_mono hI).trans_eq hrk0) (hP.rk_nonneg I)).trans
            (uniformTop_zero_rk P.E I).symm
      rw [hrk0, choose_zero_add_sub_one, congrArg exteriorPoly hP0,
        uniformTop_zero_exteriorPoly, Polynomial.coeff_one]
  have hiffR :
      (∀ ⦃I : Finset α⦄, I ⊆ P.E → P.E.card ≤ I.card + (k + 1) → P.rk I = P.rk P.E) ↔
        P.rk P.E = 0 :=
    ⟨fun hR ↦ (hR (Finset.empty_subset P.E) (by omega)).symm.trans P.rk_empty,
      fun hrk0 I hI _ ↦ by have := hP.rk_nonneg I; have := hP.rk_mono hI; omega⟩
  exact hiff0.trans hiffR.symm

private lemma forall_coeff_exteriorPoly_eq_choose_of_card_eq_succ {P : BasePolymatroid α}
    (hP : P.IsNonneg) {k : ℕ} (hcard' : P.E.card = (k + 1) + 1) :
    (∀ i ≤ k + 1, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i) ↔
      ∀ ⦃I : Finset α⦄, I ⊆ P.E → P.E.card ≤ I.card + (k + 1) → P.rk I = P.rk P.E := by
  let U := uniformTop P.E (P.rk P.E) (hP.rk_nonneg P.E)
  have hUE : U.E = P.E := uniformTop_E _ _ _
  have hR_iff : (∀ ⦃I : Finset α⦄, I ⊆ P.E → P.E.card ≤ I.card + (k + 1) →
      P.rk I = P.rk P.E) ↔ P = U := by
    refine ⟨fun hR ↦ eq_uniformTop_of_rk_eq_ground (hP.rk_nonneg P.E) fun I hI hne ↦ ?_,
      fun hPU I hI hle ↦ ?_⟩
    · have hpos : 1 ≤ I.card := Finset.card_pos.mpr hne
      exact hR hI (by omega)
    · obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      rw [congrArg (fun Q : BasePolymatroid α ↦ Q.rk I) hPU]
      exact uniformTop_rk_of_exists (hP.rk_nonneg P.E) ⟨e, hI he, he⟩
  rw [hR_iff]
  refine ⟨fun hall ↦ ?_, fun hPU i hi ↦ ?_⟩
  · by_contra hne
    have hsub : P.basesFinset ⊆ U.basesFinset := hP.basesFinset_subset_uniformTop
    have hneB : P.basesFinset ≠ U.basesFinset := fun heq ↦ hne (ext_basesFinset hUE.symm heq)
    have hlt : (P.basesFinset.card : ℤ) < (U.basesFinset.card : ℤ) :=
      Nat.cast_lt.mpr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneB⟩))
    have hsumP := eval_one_eq_sum_range_of_card hcard'
    have hsumU := eval_one_eq_sum_range_of_card (Q := U) (by rw [hUE]; exact hcard')
    have heq_sum : ∑ i ∈ Finset.range ((k + 1) + 1), P.exteriorPoly.coeff i =
        ∑ i ∈ Finset.range ((k + 1) + 1), U.exteriorPoly.coeff i :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [hall i (by omega)]
        exact (coeff_uniformTop_exteriorPoly_of_lt (hP.rk_nonneg P.E) (by omega)).symm
    omega
  · rw [congrArg exteriorPoly hPU]
    exact coeff_uniformTop_exteriorPoly_of_lt (hP.rk_nonneg P.E) (by omega)

private lemma forall_coeff_exteriorPoly_eq_choose_aux :
    ∀ (n : ℕ) {P : BasePolymatroid α}, P.E.card = n → P.IsNonneg → ∀ (k : ℕ),
      (∀ i ≤ k, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i) ↔
        ∀ ⦃I : Finset α⦄, I ⊆ P.E → P.E.card ≤ I.card + k → P.rk I = P.rk P.E
  | _, P, _, _, 0 =>
    ⟨fun _ I hI hle ↦ congrArg P.rk (Finset.eq_of_subset_of_card_le hI (by omega)),
      fun _ i hi ↦ by obtain rfl := Nat.eq_zero_of_le_zero hi; simp⟩
  | n, P, hcard, hP, k + 1 => by
    classical
    rcases le_or_gt n (k + 1) with hnk | hnk
    · exact forall_coeff_exteriorPoly_eq_choose_of_card_le hP (hcard.trans_le hnk)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hnk) with hbase | hstep
      · exact forall_coeff_exteriorPoly_eq_choose_of_card_eq_succ hP (hcard.trans hbase.symm)
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
        refine ⟨fun hall ↦ ?_, fun hR i hi ↦ ?_⟩
        · by_contra hnotR
          push Not at hnotR
          obtain ⟨I₀, hI₀E, hI₀card, hI₀ne⟩ := hnotR
          obtain ⟨t', ht'I₀⟩ := Finset.card_pos.mp (by omega : 0 < I₀.card)
          have ht'E : t' ∈ P.E := hI₀E ht'I₀
          have hcon_card : (P.contract {t'}).E.card = m := by
            rw [contract_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht'E]; omega
          have hcon_rkE := contract_singleton_rk_ground P ht'E
          have hcon_fail : ¬ ∀ ⦃I : Finset α⦄, I ⊆ (P.contract {t'}).E →
              (P.contract {t'}).E.card ≤ I.card + (k + 1) →
                (P.contract {t'}).rk I = (P.contract {t'}).rk (P.contract {t'}).E := by
            intro hcon_all
            have hI₁con : I₀.erase t' ⊆ (P.contract {t'}).E := by
              rw [contract_E]
              exact fun x hx ↦ Finset.mem_sdiff.mpr ⟨hI₀E (Finset.mem_of_mem_erase hx),
                Finset.notMem_singleton.mpr (Finset.ne_of_mem_erase hx)⟩
            have hI₁card := Finset.card_erase_add_one ht'I₀
            have h1 := hcon_all hI₁con (by omega)
            have hU : I₀.erase t' ∪ {t'} = I₀ := by
              rw [Finset.union_comm, Finset.singleton_union, Finset.insert_erase ht'I₀]
            rw [contract_rk, hU, hcon_rkE] at h1
            omega
          have hnot_con := mt (forall_coeff_exteriorPoly_eq_choose_aux m hcon_card
            (hP.contract {t'}) (k + 1)).mp hcon_fail
          push Not at hnot_con
          obtain ⟨i, hi_le, hi_ne⟩ := hnot_con
          have hi_ne0 : i ≠ 0 := fun h0 ↦ by subst h0; simp at hi_ne
          obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, (Nat.sub_add_cancel (by omega)).symm⟩
          rw [hcon_rkE] at hi_ne
          have hcon_le := (hP.contract {t'}).coeff_exteriorPoly_le_choose (i' + 1)
          rw [hcon_rkE] at hcon_le
          have hrec := congrArg (fun p : Polynomial ℤ ↦ p.coeff (i' + 1))
            (P.exteriorPoly_eq_contract_add_sum ht'E)
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul,
            Polynomial.finsetSum_coeff] at hrec
          have hslice_le : ∑ j ∈ (Finset.Ico (P.minCoord t') (P.maxCoord t')).attach,
              (P.eraseSlice ht'E (P.mem_coordRange_of_mem_Ico j.property)).exteriorPoly.coeff i' ≤
              ∑ j ∈ Finset.Ico 0 (P.rk {t'}), Ring.choose (P.rk P.E - j + i' - 1) i' := by
            calc
              ∑ j ∈ (Finset.Ico (P.minCoord t') (P.maxCoord t')).attach,
                  (P.eraseSlice ht'E (P.mem_coordRange_of_mem_Ico j.property)).exteriorPoly.coeff i'
                ≤ ∑ j ∈ (Finset.Ico (P.minCoord t') (P.maxCoord t')).attach,
                    Ring.choose (P.rk P.E - j.val + i' - 1) i' :=
                  Finset.sum_le_sum fun j _ ↦ by
                    let hj := P.mem_coordRange_of_mem_Ico j.property
                    rw [← eraseSlice_rk_ground P ht'E hj]
                    exact (hP.eraseSlice ht'E hj).coeff_exteriorPoly_le_choose i'
              _ = ∑ j ∈ Finset.Ico (P.minCoord t') (P.maxCoord t'),
                    Ring.choose (P.rk P.E - j + i' - 1) i' :=
                  Finset.sum_attach _ fun j ↦ Ring.choose (P.rk P.E - j + i' - 1) i'
              _ ≤ ∑ j ∈ Finset.Ico 0 (P.rk {t'}), Ring.choose (P.rk P.E - j + i' - 1) i' := by
                  have hmin0 := hP.minCoord_nonneg ht'E
                  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j hj _ ↦ ?_
                  · rw [Finset.mem_Ico] at hj ⊢; rw [maxCoord_def] at hj; exact ⟨by omega, hj.2⟩
                  · rw [Finset.mem_Ico] at hj
                    have ht'_le : P.rk {t'} ≤ P.rk P.E :=
                      hP.rk_mono (Finset.singleton_subset_iff.mpr ht'E)
                    exact choose_add_sub_one_nonneg (by omega) i'
          have hpas := choose_sub_add_sum_Ico (P.rk P.E) (hP.rk_nonneg {t'}) i'
          have heq_i := hall (i' + 1) hi_le
          omega
        · rcases eq_or_ne i 0 with rfl | hi0
          · simp
          · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, (Nat.sub_add_cancel (by omega)).symm⟩
            obtain ⟨t, ht⟩ : P.E.Nonempty := Finset.card_pos.mp (by omega)
            have hmin0 : P.minCoord t = 0 := by
              rw [minCoord_eq, hR (Finset.erase_subset t P.E)
                (by rw [Finset.card_erase_of_mem ht]; omega), sub_self]
            have hcon_card : (P.contract {t}).E.card = m := by
              rw [contract_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]; omega
            have hcon_rkE := contract_singleton_rk_ground P ht
            have hcon_R : ∀ ⦃I : Finset α⦄, I ⊆ (P.contract {t}).E →
                (P.contract {t}).E.card ≤ I.card + (k + 1) →
                  (P.contract {t}).rk I = (P.contract {t}).rk (P.contract {t}).E :=
              fun I hI hle ↦ by
              rw [contract_E] at hI
              have htI : t ∉ I := fun h ↦
                (Finset.mem_sdiff.mp (hI h)).2 (Finset.mem_singleton_self t)
              have hIU : I ∪ {t} ⊆ P.E := Finset.union_subset
                (hI.trans Finset.sdiff_subset) (Finset.singleton_subset_iff.mpr ht)
              have hcardIU : (I ∪ {t}).card = I.card + 1 := by
                rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem htI]
              rw [contract_rk, hcon_rkE, hR hIU (by omega)]
            have hcon_eq := (forall_coeff_exteriorPoly_eq_choose_aux m hcon_card
              (hP.contract {t}) (k + 1)).mpr hcon_R (i' + 1) hi
            rw [hcon_rkE] at hcon_eq
            have hrec := congrArg (fun p : Polynomial ℤ ↦ p.coeff (i' + 1))
              (P.exteriorPoly_eq_contract_add_sum ht)
            simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul,
              Polynomial.finsetSum_coeff] at hrec
            have hmax_eq : P.maxCoord t = P.rk {t} := rfl
            have hslice_eq : ∑ j ∈ (Finset.Ico (P.minCoord t) (P.maxCoord t)).attach,
                (P.eraseSlice ht (P.mem_coordRange_of_mem_Ico j.property)).exteriorPoly.coeff i' =
                ∑ j ∈ Finset.Ico 0 (P.rk {t}), Ring.choose (P.rk P.E - j + i' - 1) i' := by
              rw [← Finset.sum_attach (Finset.Ico 0 (P.rk {t}))]
              refine Finset.sum_bij (fun j _ ↦ ⟨j.val, ?_⟩)
                (fun _ _ ↦ Finset.mem_attach _ _)
                (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
                (fun b _ ↦ ⟨⟨b.val, ?_⟩, Finset.mem_attach _ _, rfl⟩)
                fun j _ ↦ ?_
              · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp j.property
                exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp b.property
                exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              · let hj := P.mem_coordRange_of_mem_Ico j.property
                let Pj := P.eraseSlice ht hj
                have hPj_card : Pj.E.card = m := by
                  rw [eraseSlice_E, Finset.card_erase_of_mem ht]; omega
                have hPj_rkE : Pj.rk Pj.E = P.rk P.E - j.val := eraseSlice_rk_ground P ht hj
                have hPj_R : ∀ ⦃I : Finset α⦄, I ⊆ Pj.E → Pj.E.card ≤ I.card + k →
                    Pj.rk I = Pj.rk Pj.E := fun I hI hle ↦ by
                  rw [eraseSlice_E] at hI
                  have htI : t ∉ I := fun h ↦ (Finset.mem_erase.mp (hI h)).1 rfl
                  have hIE : I ⊆ P.E := hI.trans (Finset.erase_subset t P.E)
                  have hinsE : insert t I ⊆ P.E := Finset.insert_subset ht hIE
                  have hcard_ins : (insert t I).card = I.card + 1 :=
                    Finset.card_insert_of_notMem htI
                  obtain ⟨hj1, _⟩ := Finset.mem_Ico.mp j.property
                  rw [eraseSlice_rk_of_subset P ht hj hI, hPj_rkE,
                    hR hIE (by omega), hR hinsE (by omega)]
                  exact min_eq_right (by omega)
                have hcoeff := (forall_coeff_exteriorPoly_eq_choose_aux m hPj_card
                  (hP.eraseSlice ht hj) k).mpr hPj_R i' (by omega)
                rwa [hPj_rkE] at hcoeff
            rw [hrec, hcon_eq, hslice_eq, choose_sub_add_sum_Ico (P.rk P.E) (hP.rk_nonneg {t}) i']

/-- `[DecidableEq α]`-free full-rank characterization for arbitrary `k : ℕ`: on any nonnegative base
polymatroid `P`, `(∀ i ≤ k, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i)` holds if
and only if `P.rk I = P.rk P.E` for every `I ⊆ P.E` with `P.E.card ≤ I.card + k`. -/
theorem IsNonneg.forall_coeff_exteriorPoly_eq_choose_iff_of_card_le {P : BasePolymatroid α}
    (hP : P.IsNonneg) (k : ℕ) :
    (∀ i ≤ k, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i) ↔
      ∀ ⦃I : Finset α⦄, I ⊆ P.E → P.E.card ≤ I.card + k → P.rk I = P.rk P.E :=
  forall_coeff_exteriorPoly_eq_choose_aux P.E.card rfl hP k

/-- Full-rank characterization of maximal exterior polynomial coefficients for arbitrary `k : ℕ`: on
any nonnegative base polymatroid `P`,
`(∀ i ≤ k, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i)` holds if and only if
`P.rk (P.E \ J) = P.rk P.E` for every `J ⊆ P.E` with `J.card ≤ k`. -/
theorem IsNonneg.forall_coeff_exteriorPoly_eq_choose_iff [DecidableEq α] {P : BasePolymatroid α}
    (hP : P.IsNonneg) (k : ℕ) :
    (∀ i ≤ k, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i) ↔
      ∀ J ⊆ P.E, J.card ≤ k → P.rk (P.E \ J) = P.rk P.E := by
  rw [hP.forall_coeff_exteriorPoly_eq_choose_iff_of_card_le k]
  refine ⟨fun h J hJ hcard ↦ ?_, fun h I hI hcard ↦ ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card hJ; exact h Finset.sdiff_subset (by omega)
  · have := Finset.card_sdiff_add_card_eq_card hI
    simpa [Finset.sdiff_sdiff_eq_self hI] using h (P.E \ I) Finset.sdiff_subset (by omega)

/-- `[DecidableEq α]`-free $k$-fault-tolerant full-rank characterization for `k ≤ P.E.card`: on any
nonnegative base polymatroid `P`,
`(∀ i ≤ k, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i)` holds if and only if
`P.rk I = P.rk P.E` for every `I ⊆ P.E` with `I.card + k = P.E.card`. -/
theorem IsNonneg.forall_coeff_exteriorPoly_eq_choose_iff_of_card_eq {P : BasePolymatroid α}
    (hP : P.IsNonneg) {k : ℕ} (hk : k ≤ P.E.card) :
    (∀ i ≤ k, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i) ↔
      ∀ ⦃I : Finset α⦄, I ⊆ P.E → I.card + k = P.E.card → P.rk I = P.rk P.E := by
  rw [hP.forall_coeff_exteriorPoly_eq_choose_iff_of_card_le k]
  refine ⟨fun h I hI heq ↦ h hI (by omega), fun h I hI hle ↦ ?_⟩
  obtain ⟨I', hI'sub, hI'card⟩ :=
    Finset.exists_subset_card_eq (s := I) (n := P.E.card - k) (by omega)
  have hrkI' : P.rk I' = P.rk P.E := h (hI'sub.trans hI) (by omega)
  exact le_antisymm (hP.rk_mono hI) (hrkI' ▸ hP.rk_mono hI'sub)

/-- $k$-fault-tolerant full-rank characterization for `k ≤ P.E.card`: on any nonnegative base
polymatroid `P`, `(∀ i ≤ k, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i)` holds if
and only if `P.rk (P.E \ J) = P.rk P.E` for every `J ⊆ P.E` with `J.card = k`. -/
theorem IsNonneg.forall_coeff_exteriorPoly_eq_choose_iff_of_le [DecidableEq α]
    {P : BasePolymatroid α} (hP : P.IsNonneg) {k : ℕ} (hk : k ≤ P.E.card) :
    (∀ i ≤ k, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i) ↔
      ∀ J ⊆ P.E, J.card = k → P.rk (P.E \ J) = P.rk P.E := by
  rw [hP.forall_coeff_exteriorPoly_eq_choose_iff_of_card_eq hk]
  refine ⟨fun h J hJ hcard ↦ ?_, fun h I hI hcard ↦ ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card hJ; exact h Finset.sdiff_subset (by omega)
  · have := Finset.card_sdiff_add_card_eq_card hI
    simpa [Finset.sdiff_sdiff_eq_self hI] using h (P.E \ I) Finset.sdiff_subset (by omega)

end FaultTolerantCriterion

/-! ### 4. Sharpness of `k ≤ P.E.card` and Counterexamples for `P.E.card < k` -/

section SharpnessAndCounterexamples
variable {α : Type*}

/-- Whenever `1 ≤ P.rk P.E`, `P.exteriorPoly.coeff P.E.card = 0` whereas
`0 < Ring.choose (P.rk P.E + P.E.card - 1) P.E.card`. -/
theorem coeff_exteriorPoly_card_lt_choose_of_rk_pos {P : BasePolymatroid α} (hrk : 1 ≤ P.rk P.E) :
    P.exteriorPoly.coeff P.E.card = 0 ∧ 0 < Ring.choose (P.rk P.E + P.E.card - 1) P.E.card := by
  have hE : P.E.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h, P.rk_empty] at hrk; omega
  exact ⟨P.coeff_exteriorPoly_eq_zero_of_ge hE le_rfl,
    choose_add_sub_one_pos_of_pos hrk P.E.card⟩

/-- General refutation of the unguarded exact-size equivalence when `P.E.card < k` and
`1 ≤ P.rk P.E`: `∀ J ⊆ P.E, J.card = k → P.rk (P.E \ J) = P.rk P.E` holds vacuously while
`∀ i ≤ k, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i` fails at `i = P.E.card`. -/
theorem vacuous_sdiff_and_not_forall_coeff_exteriorPoly_eq_choose [DecidableEq α]
    {P : BasePolymatroid α} {k : ℕ} (hk : P.E.card < k) (hrk : 1 ≤ P.rk P.E) :
    (∀ J ⊆ P.E, J.card = k → P.rk (P.E \ J) = P.rk P.E) ∧
      ¬ (∀ i ≤ k, P.exteriorPoly.coeff i = Ring.choose (P.rk P.E + i - 1) i) := by
  refine ⟨fun J hJ hcard ↦ absurd (hcard ▸ Finset.card_le_card hJ) (by omega), fun hall ↦ ?_⟩
  obtain ⟨hc0, hpos⟩ := coeff_exteriorPoly_card_lt_choose_of_rk_pos hrk
  have heq := hall P.E.card hk.le; omega

/-- Concrete `1`-element counterexample (`P = uniformTop {x} 1`, `k = 2`) refuting the unguarded
exact-size full-rank criterion at `i = 1`. -/
theorem exists_isNonneg_card_one_vacuous_two_and_coeff_one_ne_choose [Nonempty α] [DecidableEq α] :
    ∃ P : BasePolymatroid α, P.IsNonneg ∧ P.E.card = 1 ∧
      (∀ J ⊆ P.E, J.card = 2 → P.rk (P.E \ J) = P.rk P.E) ∧
      P.exteriorPoly.coeff 1 = 0 ∧ Ring.choose (P.rk P.E + (1 : ℕ) - 1) 1 = 1 := by
  obtain ⟨x⟩ := ‹Nonempty α›
  let P := uniformTop ({x} : Finset α) 1 zero_le_one
  have hPE : P.E = {x} := uniformTop_E _ _ _
  have hcard : P.E.card = 1 := by rw [hPE, Finset.card_singleton]
  have hrk : P.rk P.E = 1 := by
    rw [hPE]; exact uniformTop_rk_singleton zero_le_one (Finset.mem_singleton_self x)
  refine ⟨P, uniformTop_isNonneg _ _ _, hcard,
    (vacuous_sdiff_and_not_forall_coeff_exteriorPoly_eq_choose (k := 2) (by omega) (by omega)).1,
    P.coeff_exteriorPoly_eq_zero_of_ge ⟨x, by rw [hPE]; simp⟩ (by omega), by rw [hrk]; simp⟩

/-- Concrete `2`-element counterexample (`P = uniformTop {x, y} 1`, `k = 3`) where `i = 1` holds
while equality fails at `i = P.E.card = 2 ≤ 3`. -/
theorem exists_isNonneg_card_two_vacuous_three_and_coeff_two_ne_choose [Nontrivial α]
    [DecidableEq α] :
    ∃ P : BasePolymatroid α, P.IsNonneg ∧ P.E.card = 2 ∧
      (∀ J ⊆ P.E, J.card = 3 → P.rk (P.E \ J) = P.rk P.E) ∧
      P.exteriorPoly.coeff 1 = Ring.choose (P.rk P.E + (1 : ℕ) - 1) 1 ∧
      P.exteriorPoly.coeff 2 = 0 ∧ Ring.choose (P.rk P.E + (2 : ℕ) - 1) 2 = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let P := uniformTop ({x, y} : Finset α) 1 zero_le_one
  have hPE : P.E = {x, y} := uniformTop_E _ _ _
  have hcard : P.E.card = 2 := by rw [hPE]; exact Finset.card_pair hxy
  have hrk : P.rk P.E = 1 := by
    rw [hPE]; exact uniformTop_rk_of_exists zero_le_one ⟨x, by simp, by simp⟩
  refine ⟨P, uniformTop_isNonneg _ _ _, hcard,
    (vacuous_sdiff_and_not_forall_coeff_exteriorPoly_eq_choose (k := 3) (by omega) (by omega)).1,
    ?_, P.coeff_exteriorPoly_eq_zero_of_ge ⟨x, by rw [hPE]; simp⟩ (by omega), ?_⟩
  · rw [hrk]
    exact coeff_uniformTop_exteriorPoly_of_lt zero_le_one (by rw [Finset.card_pair hxy]; omega)
  · rw [hrk]; simpa using Ring.choose_natCast (R := ℤ) 2 2

/-- Positive and negative `2`-element witnesses on `[Nontrivial α]` separating `1`-fault-tolerant
full rank (`coeff 1 = Ring.choose (rk E) 1`) from strict inequality (`coeff 1 < Ring.choose (rk E)
1`) among nonnegative base polymatroids of ground rank `1`. -/
theorem exists_isNonneg_coeff_one_eq_choose_and_lt_choose [Nontrivial α] :
    ∃ P Q : BasePolymatroid α, P.E = Q.E ∧ P.E.card = 2 ∧ P.IsNonneg ∧ Q.IsNonneg ∧
      P.rk P.E = 1 ∧ Q.rk Q.E = 1 ∧
      P.exteriorPoly.coeff 1 = Ring.choose (P.rk P.E + (1 : ℕ) - 1) 1 ∧
      Q.exteriorPoly.coeff 1 < Ring.choose (Q.rk Q.E + (1 : ℕ) - 1) 1 := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let E : Finset α := {x, y}
  let P := uniformTop E 1 zero_le_one
  let c : α → ℤ := fun e ↦ if e = x then 1 else 0
  let Q := (uniformTop E 0 le_rfl).translate c
  have hPE : P.E = E := uniformTop_E _ _ _
  have hQE : Q.E = E := (translate_E _ c).trans (uniformTop_E _ _ _)
  have hPrk : P.rk P.E = 1 := by
    rw [hPE]; exact uniformTop_rk_of_exists zero_le_one ⟨x, by simp [E], by simp [E]⟩
  have hQnn : Q.IsNonneg :=
    (uniformTop_isNonneg E 0 le_rfl).translate fun e _ ↦ by dsimp [c]; split_ifs <;> omega
  have hQrk : Q.rk Q.E = 1 := by
    rw [hQE]; dsimp only [Q]
    rw [translate_rk, uniformTop_E, Finset.inter_self, uniformTop_zero_rk, zero_add]
    simp [E, c, hxy]
  have hQpoly : Q.exteriorPoly = 1 := by
    dsimp only [Q]; rw [translate_exteriorPoly, uniformTop_zero_exteriorPoly]
  refine ⟨P, Q, hPE.trans hQE.symm, by rw [hPE, Finset.card_pair hxy], uniformTop_isNonneg _ _ _,
    hQnn, hPrk, hQrk, ?_, ?_⟩
  · rw [hPrk]
    exact coeff_uniformTop_exteriorPoly_of_lt zero_le_one (by rw [Finset.card_pair hxy]; omega)
  · rw [hQpoly, hQrk, Polynomial.coeff_one]; simp

end SharpnessAndCounterexamples

/-! ### 5. Exterior Coefficient Positivity from Redundant Non-Loop Subsets -/

section RedundantPositivity
variable {α : Type*}

private lemma coeff_exteriorPoly_pos_of_rk_sdiff_eq_aux [DecidableEq α] :
    ∀ (k : ℕ) {P : BasePolymatroid α}, P.IsNonneg → ∀ {J : Finset α}, J ⊆ P.E → J.card = k →
      P.rk (P.E \ J) = P.rk P.E → (∀ e ∈ J, 1 ≤ P.rk {e}) → 0 < P.exteriorPoly.coeff k
  | 0, _, _, _, _, _, _, _ => by simp
  | k + 1, P, hP, J, hJE, hcard, hrk, hpos => by
    obtain ⟨t, htJ⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
    have htE : t ∈ P.E := hJE htJ
    have hsub : P.E \ J ⊆ P.E.erase t := by
      rw [← Finset.sdiff_singleton_eq_erase]
      exact Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.singleton_subset_iff.mpr htJ)
    have hrk_et : P.rk (P.E.erase t) = P.rk P.E :=
      le_antisymm (hP.rk_mono (Finset.erase_subset t P.E)) (hrk ▸ hP.rk_mono hsub)
    have hmin0 : P.minCoord t = 0 := by rw [minCoord_eq, hrk_et, sub_self]
    have hmax1 : 1 ≤ P.maxCoord t := hpos t htJ
    let j₀ : ↥(Finset.Ico (P.minCoord t) (P.maxCoord t)) :=
      ⟨P.minCoord t, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hrec := congrArg (fun p : Polynomial ℤ ↦ p.coeff (k + 1))
      (P.exteriorPoly_eq_contract_add_sum htE)
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff] at hrec
    have hcon_nn : 0 ≤ (P.contract {t}).exteriorPoly.coeff (k + 1) :=
      coeff_exteriorPoly_nonneg _ _
    let g : ↥(Finset.Ico (P.minCoord t) (P.maxCoord t)) → ℤ :=
      fun j ↦ (P.eraseSlice htE (P.mem_coordRange_of_mem_Ico j.property)).exteriorPoly.coeff k
    have hg0 : g j₀ = (P.delete {t}).exteriorPoly.coeff k :=
      congrArg (fun Q : BasePolymatroid α ↦ Q.exteriorPoly.coeff k)
        (eraseSlice_minCoord_eq_delete P htE)
    have hsum_ge : (P.delete {t}).exteriorPoly.coeff k ≤
        ∑ j ∈ (Finset.Ico (P.minCoord t) (P.maxCoord t)).attach, g j :=
      hg0 ▸ Finset.single_le_sum (f := g) (fun j _ ↦ coeff_exteriorPoly_nonneg _ _)
        (Finset.mem_attach _ j₀)
    let J' := J.erase t
    have hJ'E : J' ⊆ (P.delete {t}).E := by
      rw [delete_E, Finset.sdiff_singleton_eq_erase]; exact Finset.erase_subset_erase t hJE
    have hJ'card : J'.card = k := by
      dsimp only [J']; have := Finset.card_erase_of_mem htJ; omega
    have hJ'rk : (P.delete {t}).rk ((P.delete {t}).E \ J') =
        (P.delete {t}).rk (P.delete {t}).E := by
      have hset : ((P.E \ {t}) \ J') \ {t} = P.E \ J := by
        ext e; simp only [J', Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
        have : e = t → e ∈ J := fun h ↦ h ▸ htJ
        tauto
      rw [delete_E, delete_rk, delete_rk, hset, Finset.sdiff_idem, Finset.sdiff_singleton_eq_erase,
        hrk, hrk_et]
    have hJ'pos : ∀ e ∈ J', 1 ≤ (P.delete {t}).rk {e} := fun e heJ' ↦ by
      have het : e ≠ t := (Finset.mem_erase.mp heJ').1
      have hs : ({e} : Finset α) \ {t} = {e} := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ het⟩⟩
      rw [delete_rk, hs]; exact hpos e (Finset.erase_subset t J heJ')
    have hih := coeff_exteriorPoly_pos_of_rk_sdiff_eq_aux k (hP.delete {t})
      hJ'E hJ'card hJ'rk hJ'pos
    change P.exteriorPoly.coeff (k + 1) =
      (P.contract {t}).exteriorPoly.coeff (k + 1) +
        ∑ j ∈ (Finset.Ico (P.minCoord t) (P.maxCoord t)).attach, g j at hrec
    omega

/-- **Redundant Non-Loop Exterior Coefficient Positivity (`P.E \ J` form)**: if `P` is nonnegative
and `J ⊆ P.E` satisfies `P.rk (P.E \ J) = P.rk P.E` and `∀ e ∈ J, 1 ≤ P.rk {e}`, then
`0 < P.exteriorPoly.coeff i` for every `i ≤ J.card`. -/
theorem IsNonneg.coeff_exteriorPoly_pos_of_rk_sdiff_eq [DecidableEq α] {P : BasePolymatroid α}
    (hP : P.IsNonneg) {J : Finset α} (hJE : J ⊆ P.E) (hrk : P.rk (P.E \ J) = P.rk P.E)
    (hpos : ∀ e ∈ J, 1 ≤ P.rk {e}) {i : ℕ} (hi : i ≤ J.card) :
    0 < P.exteriorPoly.coeff i :=
  coeff_exteriorPoly_pos_of_le hi
    (coeff_exteriorPoly_pos_of_rk_sdiff_eq_aux J.card hP hJE rfl hrk hpos)

/-- Under the hypotheses of `IsNonneg.coeff_exteriorPoly_pos_of_rk_sdiff_eq`,
`J.card ≤ P.exteriorPoly.natDegree`. -/
theorem IsNonneg.card_le_natDegree_exteriorPoly_of_rk_sdiff_eq [DecidableEq α]
    {P : BasePolymatroid α} (hP : P.IsNonneg) {J : Finset α} (hJE : J ⊆ P.E)
    (hrk : P.rk (P.E \ J) = P.rk P.E) (hpos : ∀ e ∈ J, 1 ≤ P.rk {e}) :
    J.card ≤ P.exteriorPoly.natDegree :=
  (P.coeff_exteriorPoly_pos_iff_le_natDegree J.card).mp
    (hP.coeff_exteriorPoly_pos_of_rk_sdiff_eq hJE hrk hpos le_rfl)

/-- **`[DecidableEq α]`-free Redundant Non-Loop Exterior Coefficient Positivity**: if `P` is
nonnegative and `I ⊆ P.E` satisfies `P.rk I = P.rk P.E` and `∀ e ∈ P.E, e ∉ I → 1 ≤ P.rk {e}`, then
`0 < P.exteriorPoly.coeff i` for every `i ≤ P.E.card - I.card`. -/
theorem IsNonneg.coeff_exteriorPoly_pos_of_rk_eq {P : BasePolymatroid α} (hP : P.IsNonneg)
    {I : Finset α} (hIE : I ⊆ P.E) (hrk : P.rk I = P.rk P.E)
    (hpos : ∀ e ∈ P.E, e ∉ I → 1 ≤ P.rk {e}) {i : ℕ} (hi : i ≤ P.E.card - I.card) :
    0 < P.exteriorPoly.coeff i := by
  classical
  have hcard : (P.E \ I).card = P.E.card - I.card := by
    have := Finset.card_sdiff_add_card_eq_card hIE; omega
  exact hP.coeff_exteriorPoly_pos_of_rk_sdiff_eq Finset.sdiff_subset
    (by rwa [Finset.sdiff_sdiff_eq_self hIE])
    (fun e he ↦ hpos e (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2)
    (hcard ▸ hi)

/-- `[DecidableEq α]`-free degree lower bound `P.E.card - I.card ≤ P.exteriorPoly.natDegree` when
`I ⊆ P.E` satisfies `P.rk I = P.rk P.E` and `∀ e ∈ P.E, e ∉ I → 1 ≤ P.rk {e}`. -/
theorem IsNonneg.sub_card_le_natDegree_exteriorPoly_of_rk_eq {P : BasePolymatroid α}
    (hP : P.IsNonneg) {I : Finset α} (hIE : I ⊆ P.E) (hrk : P.rk I = P.rk P.E)
    (hpos : ∀ e ∈ P.E, e ∉ I → 1 ≤ P.rk {e}) :
    P.E.card - I.card ≤ P.exteriorPoly.natDegree :=
  (P.coeff_exteriorPoly_pos_iff_le_natDegree _).mp
    (hP.coeff_exteriorPoly_pos_of_rk_eq hIE hrk hpos le_rfl)

/-- **Linear Exterior Coefficient Positivity**: on any signed integer base polymatroid `P`,
`0 < P.exteriorPoly.coeff 1` if and only if some `e ∈ P.E` satisfies
`P.rk P.E < P.rk (P.E \ {e}) + P.rk {e}`. -/
theorem coeff_one_exteriorPoly_pos_iff [DecidableEq α] (P : BasePolymatroid α) :
    0 < P.exteriorPoly.coeff 1 ↔ ∃ e ∈ P.E, P.rk P.E < P.rk (P.E \ {e}) + P.rk {e} := by
  refine ⟨fun hpos ↦ ?_, fun ⟨t, ht, hlt⟩ ↦ ?_⟩
  · rcases P.E.eq_empty_or_nonempty with hE | hE
    · rw [coeff_one_exteriorPoly_of_E_eq_empty hE] at hpos; omega
    · by_contra hall; push Not at hall
      obtain ⟨a, ha⟩ := P.basesFinset_nonempty
      have haB : P.IsBase a := mem_basesFinset_iff.mp ha
      have ha_eq : ∀ e ∈ P.E, a e = P.minCoord e := fun e he ↦ by
        have hlo := haB.minCoord_le he
        have hhi := haB.le_maxCoord e
        have hmin_eq : P.minCoord e = P.rk P.E - P.rk (P.E \ {e}) := by
          rw [minCoord_eq, Finset.sdiff_singleton_eq_erase]
        have hmax_eq : P.maxCoord e = P.rk {e} := rfl
        have := hall e he; omega
      have hsum : ∑ e ∈ P.E, P.minCoord e = P.rk P.E := by
        rw [← haB.sum_ground_eq_rk]
        exact Finset.sum_congr rfl fun e he ↦ (ha_eq e he).symm
      rw [coeff_one_exteriorPoly_eq_rk_sub_sum_minCoord hE, hsum, sub_self] at hpos; omega
  · have hmin_lt : P.minCoord t < P.maxCoord t := by
      have hmin_eq : P.minCoord t = P.rk P.E - P.rk (P.E \ {t}) := by
        rw [minCoord_eq, Finset.sdiff_singleton_eq_erase]
      have hmax_eq : P.maxCoord t = P.rk {t} := rfl
      omega
    let j₀ : ↥(Finset.Ico (P.minCoord t) (P.maxCoord t)) :=
      ⟨P.minCoord t, Finset.mem_Ico.mpr ⟨le_rfl, hmin_lt⟩⟩
    have hrec := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1)
      (P.exteriorPoly_eq_contract_add_sum ht)
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff] at hrec
    have hcon_nn : 0 ≤ (P.contract {t}).exteriorPoly.coeff 1 := coeff_exteriorPoly_nonneg _ _
    let g : ↥(Finset.Ico (P.minCoord t) (P.maxCoord t)) → ℤ :=
      fun j ↦ (P.eraseSlice ht (P.mem_coordRange_of_mem_Ico j.property)).exteriorPoly.coeff 0
    have hg0 : g j₀ = 1 := coeff_zero_exteriorPoly _
    have hsum_ge : 1 ≤ ∑ j ∈ (Finset.Ico (P.minCoord t) (P.maxCoord t)).attach, g j :=
      hg0 ▸ Finset.single_le_sum (f := g) (fun j _ ↦ coeff_exteriorPoly_nonneg _ _)
        (Finset.mem_attach _ j₀)
    change P.exteriorPoly.coeff 1 = (P.contract {t}).exteriorPoly.coeff 1 +
      ∑ j ∈ (Finset.Ico (P.minCoord t) (P.maxCoord t)).attach, g j at hrec
    omega

/-!
Note on sharpness: neither hypothesis in `IsNonneg.coeff_exteriorPoly_pos_of_rk_sdiff_eq` can be
dropped (`P₁ = {(1, 0)}` has `rk (E \ {y}) = rk E` with `rk {y} = 0` and `exteriorPoly = 1`, while
`P₂ = {(1, 1)}` has `∀ e ∈ E, 1 ≤ rk {e}` with `rk (E \ {y}) < rk E` and `exteriorPoly = 1`), and
for `k ≥ 2` its converse fails (`f(∅) = 0`, `f({e}) = 2`, `f(S) = 3` for `|S| ≥ 2` on `Fin 3` has
`0 < exteriorPoly.coeff 2` while `rk (E \ J) = 2 < 3 = rk E` for all `|J| = 2`).
-/

/-- Sharpness witness on `[Nontrivial α] [DecidableEq α]`: neither `P.rk (P.E \ J) = P.rk P.E` alone
nor `∀ e ∈ J, 1 ≤ P.rk {e}` alone suffices for `0 < P.exteriorPoly.coeff 1`. -/
theorem exists_isNonneg_redundant_pos_sharpness [Nontrivial α] [DecidableEq α] :
    ∃ (P₁ P₂ : BasePolymatroid α) (J : Finset α),
      P₁.E = P₂.E ∧ J ⊆ P₁.E ∧ J.card = 1 ∧ P₁.IsNonneg ∧ P₂.IsNonneg ∧
        P₁.rk (P₁.E \ J) = P₁.rk P₁.E ∧ P₁.exteriorPoly.coeff 1 = 0 ∧
        (∀ e ∈ J, 1 ≤ P₂.rk {e}) ∧ P₂.exteriorPoly.coeff 1 = 0 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let E : Finset α := {x, y}
  let P₁ := (uniformTop E 0 le_rfl).translate (fun z ↦ if z = x then 1 else 0)
  let P₂ := (uniformTop E 0 le_rfl).translate (fun _ ↦ 1)
  have hE₁ : P₁.E = E := by simp [P₁]
  have hE₂ : P₂.E = E := by simp [P₂]
  have hnn₁ : P₁.IsNonneg :=
    (uniformTop_isNonneg E 0 le_rfl).translate fun e _ ↦ by split_ifs <;> omega
  have hnn₂ : P₂.IsNonneg := (uniformTop_isNonneg E 0 le_rfl).translate fun _ _ ↦ zero_le_one
  have hsdiff : E \ {y} = {x} := by
    ext z; simp only [E, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hzy⟩ ↦ h.elim id fun h' ↦ (hzy h').elim, fun hzx ↦ ⟨Or.inl hzx, hzx ▸ hxy⟩⟩
  refine ⟨P₁, P₂, {y}, hE₁.trans hE₂.symm, by simp [hE₁, E], Finset.card_singleton y,
    hnn₁, hnn₂, ?_, ?_, ?_, ?_⟩
  · rw [hE₁, hsdiff]
    dsimp only [P₁]
    rw [translate_rk_of_subset _ _ (Finset.singleton_subset_iff.mpr (by simp [E])),
      translate_rk_of_subset _ _ (show E ⊆ (uniformTop E 0 le_rfl).E from Finset.Subset.rfl),
      uniformTop_rk_singleton le_rfl (by simp [E]),
      uniformTop_rk_of_exists le_rfl ⟨x, by simp [E], by simp [E]⟩, Finset.sum_pair hxy]
    simp [hxy.symm]
  · dsimp only [P₁]
    rw [translate_exteriorPoly, uniformTop_zero_exteriorPoly, Polynomial.coeff_one]
    simp
  · intro e he
    obtain rfl := Finset.mem_singleton.mp he
    dsimp only [P₂]
    rw [translate_rk_of_subset _ _ (Finset.singleton_subset_iff.mpr (by simp [E])),
      uniformTop_rk_singleton le_rfl (by simp [E]), Finset.sum_singleton]
    omega
  · dsimp only [P₂]
    rw [translate_exteriorPoly, uniformTop_zero_exteriorPoly, Polynomial.coeff_one]
    simp

/-- Three-element counterexample on `Fin 3` showing the converse of
`IsNonneg.coeff_exteriorPoly_pos_of_rk_sdiff_eq` fails at `k = 2`: `0 < P.exteriorPoly.coeff 2`
holds even though `P.rk (P.E \ J) < P.rk P.E` for every `2`-element subset `J ⊆ P.E`. -/
theorem exists_fin3_isNonneg_coeff_two_pos_not_rk_sdiff_eq :
    ∃ P : BasePolymatroid (Fin 3), P.E = Finset.univ ∧ P.IsNonneg ∧
      0 < P.exteriorPoly.coeff 2 ∧
      ∀ J ⊆ P.E, J.card = 2 → P.rk (P.E \ J) < P.rk P.E := by
  let f : Finset (Fin 3) → ℤ := fun X ↦ min 3 (2 * (X.card : ℤ))
  have hf0 : f ∅ = 0 := by simp [f]
  have hf_sub : ∀ ⦃X Y : Finset (Fin 3)⦄, X ⊆ Finset.univ → Y ⊆ Finset.univ →
      f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y := fun X Y _ _ ↦ by
    have hcard := Finset.card_inter_add_card_union X Y
    have hX : X.card ≤ 3 := Finset.card_le_univ X
    have hY : Y.card ≤ 3 := Finset.card_le_univ Y
    have hI : (X ∩ Y).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
    have hU : X.card ≤ (X ∪ Y).card := Finset.card_le_card Finset.subset_union_left
    have hU3 : (X ∪ Y).card ≤ 3 := Finset.card_le_univ (X ∪ Y)
    dsimp only [f]; omega
  let P := ofFinsetRank Finset.univ f hf0 hf_sub
  have hPnn : P.IsNonneg := isNonneg_iff_monotone_rk.mpr fun X Y hXY ↦ by
    simp only [P, ofFinsetRank_rk, Finset.inter_univ, f]
    have := Finset.card_le_card hXY; omega
  have ht : (2 : Fin 3) ∈ P.E := Finset.mem_univ _
  have hmin0 : P.minCoord 2 = 0 := by
    rw [minCoord_eq]
    have hc1 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    have hc2 : ((Finset.univ : Finset (Fin 3)).erase 2).card = 2 := by decide
    simp [P, f, hc1, hc2]
  have hmax2 : P.maxCoord 2 = 2 := by
    change P.rk {2} = 2; simp [P, f]
  let j₀ : ↥(Finset.Ico (P.minCoord 2) (P.maxCoord 2)) :=
    ⟨P.minCoord 2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hdel_pos : 0 < (P.delete {2}).exteriorPoly.coeff 1 := by
    rw [coeff_one_exteriorPoly_pos_iff]
    have hmem0 : (0 : Fin 3) ∈ (P.delete {2}).E := by
      simp [P, delete_E]
    refine ⟨0, hmem0, ?_⟩
    have hc1 : ((Finset.univ : Finset (Fin 3)) \ {2}).card = 2 := by decide
    have hc2 : ((((Finset.univ : Finset (Fin 3)) \ {2}) \ {0}) \ {2}).card = 1 := by decide
    have hc3 : (({0} : Finset (Fin 3)) \ {2}).card = 1 := by decide
    have h1 : (P.delete {2}).rk (P.delete {2}).E = 3 := by
      simp [P, delete_E, delete_rk, f, hc1]
    have h2 : (P.delete {2}).rk ((P.delete {2}).E \ {0}) = 2 := by
      simp [P, delete_E, delete_rk, f, hc2]
    have h3 : (P.delete {2}).rk {0} = 2 := by
      simp [P, delete_rk, f, hc3]
    omega
  have hrec := congrArg (fun p : Polynomial ℤ ↦ p.coeff 2) (P.exteriorPoly_eq_contract_add_sum ht)
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff] at hrec
  have hcon_nn : 0 ≤ (P.contract {2}).exteriorPoly.coeff 2 := coeff_exteriorPoly_nonneg _ _
  let g : ↥(Finset.Ico (P.minCoord 2) (P.maxCoord 2)) → ℤ :=
    fun j ↦ (P.eraseSlice ht (P.mem_coordRange_of_mem_Ico j.property)).exteriorPoly.coeff 1
  have hg0 : g j₀ = (P.delete {2}).exteriorPoly.coeff 1 :=
    congrArg (fun Q : BasePolymatroid (Fin 3) ↦ Q.exteriorPoly.coeff 1)
      (eraseSlice_minCoord_eq_delete P ht)
  have hsum_ge : (P.delete {2}).exteriorPoly.coeff 1 ≤
      ∑ j ∈ (Finset.Ico (P.minCoord 2) (P.maxCoord 2)).attach, g j :=
    hg0 ▸ Finset.single_le_sum (f := g) (fun j _ ↦ coeff_exteriorPoly_nonneg _ _)
      (Finset.mem_attach _ j₀)
  change P.exteriorPoly.coeff 2 = (P.contract {2}).exteriorPoly.coeff 2 +
    ∑ j ∈ (Finset.Ico (P.minCoord 2) (P.maxCoord 2)).attach, g j at hrec
  refine ⟨P, rfl, hPnn, by omega, fun J hJ hJcard ↦ ?_⟩
  have hs_card : (Finset.univ \ J).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hJ
    have h2 : P.E = Finset.univ := rfl
    have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    rw [h2] at h1; omega
  simp [P, f, hs_card]

end RedundantPositivity

end BasePolymatroid

/-! ### 6. Classical `Polymatroid` Corollaries -/

namespace Polymatroid
variable {α : Type*}

/-- Every classical nonnegative `P : Polymatroid α` embeds as a nonnegative `BasePolymatroid α`. -/
@[simp, grind .] theorem toBasePolymatroid_isNonneg (P : Polymatroid α) :
    P.toBasePolymatroid.IsNonneg := fun _ ha e ↦ P.toBasePolymatroid_isBase_nonneg ha e

private lemma toBasePolymatroid_rk_E (P : Polymatroid α) :
    P.toBasePolymatroid.rk P.toBasePolymatroid.E = (P.r : ℤ) := by
  rw [toBasePolymatroid_E, toBasePolymatroid_rk, Set.Finite.coe_toFinset, P.rk_ground]

private lemma toBasePolymatroid_card_E (P : Polymatroid α) :
    P.toBasePolymatroid.E.card = P.E.ncard := by
  rw [toBasePolymatroid_E, Set.ncard_eq_toFinset_card P.E P.finite_ground]

private lemma forall_sdiff_toFinset_iff [DecidableEq α] (P : Polymatroid α) (pred : ℕ → Prop) :
    (∀ J ⊆ P.toBasePolymatroid.E, pred J.card →
        P.toBasePolymatroid.rk (P.toBasePolymatroid.E \ J) =
          P.toBasePolymatroid.rk P.toBasePolymatroid.E) ↔
      ∀ J ⊆ P.E, pred J.ncard → P.rk (P.E \ J) = P.r := by
  refine ⟨fun h J hJE hpred ↦ ?_, fun h J hJE hpred ↦ ?_⟩
  · have hJfin : J.Finite := P.finite_ground.subset hJE
    have hsub : hJfin.toFinset ⊆ P.toBasePolymatroid.E := by
      rw [toBasePolymatroid_E]; exact Set.Finite.toFinset_subset_toFinset.mpr hJE
    have heq := h hJfin.toFinset hsub (by rwa [← Set.ncard_eq_toFinset_card J hJfin])
    rw [toBasePolymatroid_rk, P.toBasePolymatroid_rk_E, toBasePolymatroid_E, Finset.coe_sdiff,
      Set.Finite.coe_toFinset, Set.Finite.coe_toFinset] at heq
    exact Int.ofNat.inj heq
  · have hJE_set : (J : Set α) ⊆ P.E := by
      rw [toBasePolymatroid_E] at hJE; exact (Finset.coe_subset.mpr hJE).trans (by simp)
    rw [toBasePolymatroid_rk, P.toBasePolymatroid_rk_E, toBasePolymatroid_E, Finset.coe_sdiff,
      Set.Finite.coe_toFinset]
    exact congrArg Nat.cast (h (J : Set α) hJE_set (by rwa [Set.ncard_coe_finset]))

/-- Full-ground-rank exterior polynomial formula for a classical `P : Polymatroid α`. -/
theorem coeff_exteriorPoly_toBasePolymatroid_of_rk_eq_r (P : Polymatroid α)
    (hrk : ∀ ⦃I : Set α⦄, I ⊆ P.E → I.Nonempty → P.rk I = P.r) {i : ℕ} (hi : i < P.E.ncard) :
    P.toBasePolymatroid.exteriorPoly.coeff i = Ring.choose ((P.r : ℤ) + i - 1) i := by
  rw [← P.toBasePolymatroid_rk_E]
  refine BasePolymatroid.coeff_exteriorPoly_of_rk_eq_ground (fun I hI hne ↦ ?_)
    (by rwa [P.toBasePolymatroid_card_E])
  rw [toBasePolymatroid_rk, P.toBasePolymatroid_rk_E]
  have hIE : (I : Set α) ⊆ P.E := by
    rw [toBasePolymatroid_E] at hI; exact (Finset.coe_subset.mpr hI).trans (by simp)
  exact congrArg Nat.cast (hrk hIE (Finset.coe_nonempty.mpr hne))

/-- Universal exterior coefficient upper bound for any classical `P : Polymatroid α`. -/
theorem coeff_exteriorPoly_toBasePolymatroid_le_choose (P : Polymatroid α) (i : ℕ) :
    P.toBasePolymatroid.exteriorPoly.coeff i ≤ Ring.choose ((P.r : ℤ) + i - 1) i :=
  P.toBasePolymatroid_rk_E ▸ P.toBasePolymatroid_isNonneg.coeff_exteriorPoly_le_choose i

/-- Unrestricted-$k$ full-rank characterization for a classical `P : Polymatroid α`. -/
theorem forall_coeff_exteriorPoly_toBasePolymatroid_eq_choose_iff (P : Polymatroid α) (k : ℕ) :
    (∀ i ≤ k, P.toBasePolymatroid.exteriorPoly.coeff i = Ring.choose ((P.r : ℤ) + i - 1) i) ↔
      ∀ J ⊆ P.E, J.ncard ≤ k → P.rk (P.E \ J) = P.r := by
  classical
  rw [← P.toBasePolymatroid_rk_E,
    P.toBasePolymatroid_isNonneg.forall_coeff_exteriorPoly_eq_choose_iff k]
  exact P.forall_sdiff_toFinset_iff (· ≤ k)

/-- $k$-fault-tolerant full-rank characterization (`k ≤ P.E.ncard`) for `P : Polymatroid α`. -/
theorem forall_coeff_exteriorPoly_toBasePolymatroid_eq_choose_iff_of_le (P : Polymatroid α)
    {k : ℕ} (hk : k ≤ P.E.ncard) :
    (∀ i ≤ k, P.toBasePolymatroid.exteriorPoly.coeff i = Ring.choose ((P.r : ℤ) + i - 1) i) ↔
      ∀ J ⊆ P.E, J.ncard = k → P.rk (P.E \ J) = P.r := by
  classical
  have hk' : k ≤ P.toBasePolymatroid.E.card := by rwa [P.toBasePolymatroid_card_E]
  rw [← P.toBasePolymatroid_rk_E,
    P.toBasePolymatroid_isNonneg.forall_coeff_exteriorPoly_eq_choose_iff_of_le hk']
  exact P.forall_sdiff_toFinset_iff (· = k)

/-- Redundant non-loop exterior coefficient positivity for a classical `P : Polymatroid α`: if
`J ⊆ P.E` satisfies `P.rk (P.E \ J) = P.r` and `∀ e ∈ J, 1 ≤ P.rk {e}`, then
`0 < P.toBasePolymatroid.exteriorPoly.coeff i` for every `i ≤ J.ncard`. -/
theorem coeff_exteriorPoly_toBasePolymatroid_pos_of_rk_sdiff_eq (P : Polymatroid α)
    {J : Set α} (hJE : J ⊆ P.E) (hrk : P.rk (P.E \ J) = P.r)
    (hpos : ∀ e ∈ J, 1 ≤ P.rk {e}) {i : ℕ} (hi : i ≤ J.ncard) :
    0 < P.toBasePolymatroid.exteriorPoly.coeff i := by
  classical
  have hJfin : J.Finite := P.finite_ground.subset hJE
  have hsub : hJfin.toFinset ⊆ P.toBasePolymatroid.E := by
    rw [toBasePolymatroid_E]; exact Set.Finite.toFinset_subset_toFinset.mpr hJE
  have hrk' : P.toBasePolymatroid.rk (P.toBasePolymatroid.E \ hJfin.toFinset) =
      P.toBasePolymatroid.rk P.toBasePolymatroid.E := by
    rw [toBasePolymatroid_rk, P.toBasePolymatroid_rk_E, toBasePolymatroid_E, Finset.coe_sdiff,
      Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
    exact congrArg Nat.cast hrk
  have hpos' : ∀ e ∈ hJfin.toFinset, 1 ≤ P.toBasePolymatroid.rk {e} := fun e he ↦ by
    rw [toBasePolymatroid_rk, Finset.coe_singleton]
    exact_mod_cast hpos e ((Set.Finite.mem_toFinset hJfin).mp he)
  have hi' : i ≤ hJfin.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card J hJfin]
  exact P.toBasePolymatroid_isNonneg.coeff_exteriorPoly_pos_of_rk_sdiff_eq hsub hrk' hpos' hi'

end Polymatroid
