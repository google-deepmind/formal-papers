module

public import PaperLib.Combinatorics.Additive.GaoConstant

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.Data.ZMod.Units

/-!
# Inverse Product-One Theorems for Finite Cyclic Groups

This module proves the inverse Erdős–Ginzburg–Ziv theorem at extremal length `2 * |G| - 2` and the
inverse `2 * |G|`-product-one theorem at extremal length `3 * |G| - 2` for finite cyclic groups
`G` of order `n ≥ 2`, together with their additive `ZMod n` counterparts.

The proof proceeds under standard Lean axioms via `Nat.prime_composite_induction`:
- **Prime order `p`**: every element has multiplicity at most `p - 1`. When some element achieves
  multiplicity `p - 1`, translating it to `0` and iterating `ZMod.cauchy_davenport` over `{0, t}`
  forces all remaining `p - 1` elements to coincide; when every multiplicity is at most `p - 2`,
  pigeonhole rules out `p ∈ {2, 3}` and produces a `4`-element sumset from two disjoint pairs for
  `p ≥ 5`, after which iterating `ZMod.cauchy_davenport` across `p - 4` remaining disjoint pairs of
  distinct elements covers all of `ZMod p`.
- **Composite order `m * k` (`m, k ≥ 2`)**: projecting along `ZMod (m * k) →+ ZMod m`, greedily
  extracting `2 * k - 2` blocks of length `m` in the kernel, applying the induction hypotheses on
  `m` and `k`, and swapping elements between kernel blocks and the remainder shows that both fibers
  are constant of multiplicity `m * k - 1`.
- **Length `3 * n - 2`**: extracting one `n`-zero-sum subsequence via `ZMod.erdos_ginzburg_ziv`,
  applying the `2 * n - 2` inverse theorem to the remainder, and taking `(n - 2)`-element
  complements yields the `(2 * n - 1, n - 1)` characterization.

## Main declarations

- `ZMod.not_exists_submultiset_card_sum_eq_zero_iff`: additive inverse Erdős–Ginzburg–Ziv theorem
  for multisets of cardinality `2 * n - 2` over `ZMod n` (`2 ≤ n`).
- `ZMod.not_exists_submultiset_two_mul_card_sum_eq_zero_iff`: additive inverse `2 * n`-zero-sum
  theorem for multisets of cardinality `3 * n - 2` over `ZMod n` (`2 ≤ n`).
- `Multiset.not_hasProdOneSubseq_card_iff_of_isCyclic`: multiplicative inverse Erdős–Ginzburg–Ziv
  theorem for multisets of cardinality `2 * |G| - 2` over a finite cyclic group `G` (`2 ≤ |G|`).
- `Multiset.not_hasProdOneSubseq_two_mul_card_iff_of_isCyclic`: multiplicative inverse
  `2 * |G|`-product-one theorem for multisets of cardinality `3 * |G| - 2` over a finite cyclic
  group `G` (`2 ≤ |G|`).
- `Multiset.exists_extremal_prodOne_free_zmod4`,
  `Multiset.exists_extremal_two_mul_prodOne_free_zmod4`: non-vacuity witnesses on the composite
  cyclic carrier `Multiplicative (ZMod 4)`.

## References

* Jun Seok Oh, Sávio Ribas, Kevin Zhao, Qinghai Zhong, *On zero-sum problems over metacyclic
  groups $C_n \rtimes_s C_2$*, arXiv:2511.18246 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Pointwise

section Helpers

private lemma replicate_le_replicate {α : Type*} (a : α) {m n : ℕ} (h : m ≤ n) :
    Multiset.replicate m a ≤ Multiset.replicate n a := by
  classical
  rwa [← Multiset.le_count_iff_replicate_le, Multiset.count_replicate_self]

private lemma exists_le_of_le_map {α β : Type*} (f : α → β) {S : Multiset α} {T' : Multiset β}
    (h : T' ≤ S.map f) : ∃ T ≤ S, T.map f = T' := by
  classical
  induction T' using Multiset.induction_on generalizing S with
  | empty => exact ⟨0, Multiset.zero_le S, Multiset.map_zero f⟩
  | cons b T' ih =>
    rcases Multiset.mem_map.mp (Multiset.mem_of_le h (Multiset.mem_cons_self b T')) with
      ⟨a, ha, rfl⟩
    rcases Multiset.exists_cons_of_mem ha with ⟨S₁, rfl⟩
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    rcases ih h with ⟨T₁, hT₁, hmap⟩
    exact ⟨a ::ₘ T₁, Multiset.cons_le_cons a hT₁, by simp [hmap]⟩

private lemma le_replicate_add_replicate {α : Type*} {k₁ k₂ : ℕ} {a b : α} {t : Multiset α}
    (h : t ≤ Multiset.replicate k₁ a + Multiset.replicate k₂ b) :
    ∃ i ≤ k₁, ∃ j ≤ k₂, t = Multiset.replicate i a + Multiset.replicate j b := by
  classical
  induction k₁ generalizing t with
  | zero =>
    rw [Multiset.replicate_zero, zero_add] at h
    refine ⟨0, le_rfl, t.card,
      (Multiset.card_le_card h).trans_eq (Multiset.card_replicate _ _), ?_⟩
    simpa using Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦
      Multiset.eq_of_mem_replicate (Multiset.mem_of_le h hx)⟩
  | succ k₁ ih =>
    rw [Multiset.replicate_succ, Multiset.cons_add] at h
    by_cases ha : a ∈ t
    · rcases Multiset.exists_cons_of_mem ha with ⟨t', rfl⟩
      rcases ih ((Multiset.cons_le_cons_iff a).mp h) with ⟨i, hi, j, hj, rfl⟩
      exact ⟨i + 1, Nat.succ_le_succ hi, j, hj,
        by simp [Multiset.replicate_succ, Multiset.cons_add]⟩
    · have ht : t ≤ Multiset.replicate k₁ a + Multiset.replicate k₂ b := by
        rw [Multiset.le_iff_count] at h ⊢
        intro x
        have hx := h x
        by_cases hxa : x = a
        · subst hxa; simp [Multiset.count_eq_zero.mpr ha]
        · simpa [Multiset.count_cons_of_ne hxa] using hx
      rcases ih ht with ⟨i, hi, j, hj, rfl⟩
      exact ⟨i, Nat.le_succ_of_le hi, j, hj, rfl⟩

private lemma eq_replicate_add_replicate_of_mem_pair {α : Type*} {a b : α} {s : Multiset α}
    (h : ∀ x ∈ s, x = a ∨ x = b) :
    ∃ i j : ℕ, s = Multiset.replicate i a + Multiset.replicate j b := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | cons x tl ih =>
    rcases ih (fun y hy ↦ h y (Multiset.mem_cons_of_mem hy)) with ⟨i, j, rfl⟩
    rcases h x (Multiset.mem_cons_self x _) with rfl | rfl
    · exact ⟨i + 1, j, by simp [Multiset.replicate_succ, Multiset.cons_add]⟩
    · exact ⟨i, j + 1, by simp [Multiset.replicate_succ]⟩

private lemma multiset_card_sum {α : Type*} {𝓜 : Multiset (Multiset α)} {m : ℕ}
    (h : ∀ U ∈ 𝓜, U.card = m) : 𝓜.sum.card = 𝓜.card * m := by
  induction 𝓜 using Multiset.induction_on with
  | empty => simp
  | cons U tl ih =>
    rw [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons,
      h U (Multiset.mem_cons_self U tl), ih (fun V hV ↦ h V (Multiset.mem_cons_of_mem hV)),
      add_mul, one_mul, add_comm]

private lemma multiset_sum_sum {α : Type*} [AddCommMonoid α] (𝓜 : Multiset (Multiset α)) :
    𝓜.sum.sum = (𝓜.map Multiset.sum).sum := by
  induction 𝓜 using Multiset.induction_on with
  | empty => simp
  | cons U tl ih =>
    rw [Multiset.sum_cons, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons, ih]

private lemma sum_replicate_replicate {α : Type*} (c m : ℕ) (x : α) :
    (Multiset.replicate c (Multiset.replicate m x)).sum = Multiset.replicate (c * m) x := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Multiset.replicate_succ, Multiset.sum_cons, ih, add_mul, one_mul, add_comm,
      Multiset.replicate_add]

private lemma not_zero_sum_replicate_pair {n : ℕ} (hn : 2 ≤ n) {a b : ZMod n}
    (hab : IsUnit (a - b)) :
    ¬ ∃ t ≤ Multiset.replicate (n - 1) a + Multiset.replicate (n - 1) b,
      t.card = n ∧ t.sum = 0 := by
  rintro ⟨t, hle, htc, htsum⟩
  rcases le_replicate_add_replicate hle with ⟨i, hi, j, hj, rfl⟩
  simp only [Multiset.card_add, Multiset.card_replicate] at htc
  simp only [Multiset.sum_add, Multiset.sum_replicate] at htsum
  have hcalc : (i : ZMod n) * (a - b) = 0 := by
    have hnb : (n : ZMod n) * b = 0 := by simp
    have hij : ((i + j : ℕ) : ZMod n) = (n : ZMod n) := congrArg Nat.cast htc
    calc
      (i : ZMod n) * (a - b)
          = (i : ZMod n) * a + (j : ZMod n) * b - ((i + j : ℕ) : ZMod n) * b := by push_cast; ring
      _ = i • a + j • b - (n : ZMod n) * b := by rw [nsmul_eq_mul, nsmul_eq_mul, hij]
      _ = 0 := by rw [htsum, hnb, sub_zero]
  have hi0 : (i : ZMod n) = 0 := hab.mul_left_eq_zero.mp hcalc
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff i n).mp hi0)

private lemma not_two_mul_zero_sum_replicate_pair {n : ℕ} (hn : 2 ≤ n) {a b : ZMod n}
    (hab : IsUnit (a - b)) :
    ¬ ∃ t ≤ Multiset.replicate (2 * n - 1) a + Multiset.replicate (n - 1) b,
      t.card = 2 * n ∧ t.sum = 0 := by
  rintro ⟨t, hle, htc, htsum⟩
  rcases le_replicate_add_replicate hle with ⟨i, hi, j, hj, rfl⟩
  simp only [Multiset.card_add, Multiset.card_replicate] at htc
  simp only [Multiset.sum_add, Multiset.sum_replicate] at htsum
  have hba : IsUnit (b - a) := by simpa using hab.neg
  have hcalc : (j : ZMod n) * (b - a) = 0 := by
    have hna : ((2 * n : ℕ) : ZMod n) * a = 0 := by push_cast; simp
    have hij : ((i + j : ℕ) : ZMod n) = ((2 * n : ℕ) : ZMod n) := congrArg Nat.cast htc
    calc
      (j : ZMod n) * (b - a)
          = (i : ZMod n) * a + (j : ZMod n) * b - ((i + j : ℕ) : ZMod n) * a := by push_cast; ring
      _ = i • a + j • b - ((2 * n : ℕ) : ZMod n) * a := by rw [nsmul_eq_mul, nsmul_eq_mul, hij]
      _ = 0 := by rw [htsum, hna, sub_zero]
  have hj0 : (j : ZMod n) = 0 := hba.mul_left_eq_zero.mp hcalc
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff j n).mp hj0)

private lemma isUnit_sub_of_no_zero_sum {n : ℕ} (hn : 2 ≤ n) {a b : ZMod n}
    (hno : ¬ ∃ t ≤ Multiset.replicate (n - 1) a + Multiset.replicate (n - 1) b,
      t.card = n ∧ t.sum = 0) :
    IsUnit (a - b) := by
  have _ : NeZero n := ⟨by omega⟩
  rw [← ZMod.natCast_zmod_val (a - b), ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set d := Nat.gcd (a - b).val n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have hd2 : 2 ≤ d := by omega
  obtain ⟨q, hdq⟩ := exists_eq_mul_right_of_dvd (Nat.gcd_dvd_right (a - b).val n)
  obtain ⟨c, hc⟩ := exists_eq_mul_right_of_dvd (Nat.gcd_dvd_left (a - b).val n)
  have hq_pos : 1 ≤ q := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp at hdq; omega
    · omega
  have hq_lt : q < n := by nlinarith
  refine hno ⟨Multiset.replicate q a + Multiset.replicate (n - q) b,
    add_le_add (replicate_le_replicate a (by omega)) (replicate_le_replicate b (by omega)), ?_, ?_⟩
  · simp only [Multiset.card_add, Multiset.card_replicate]; omega
  · simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul]
    have hqc : ((q * (a - b).val : ℕ) : ZMod n) = 0 := by
      have heq : q * (a - b).val = n * c := calc
        q * (a - b).val = q * (d * c) := congrArg (q * ·) hc
        _ = (d * q) * c := by ring
        _ = n * c := congrArg (· * c) hdq.symm
      rw [heq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hnb : ((q + (n - q) : ℕ) : ZMod n) * b = 0 := by
      rw [Nat.add_sub_of_le hq_lt.le, ZMod.natCast_self, zero_mul]
    calc
      (q : ZMod n) * a + ((n - q : ℕ) : ZMod n) * b
          = (q : ZMod n) * (a - b) + ((q + (n - q) : ℕ) : ZMod n) * b := by push_cast; ring
      _ = (q : ZMod n) * ((a - b).val : ZMod n) := by rw [hnb, add_zero, ZMod.natCast_zmod_val]
      _ = ((q * (a - b).val : ℕ) : ZMod n) := by push_cast; rfl
      _ = 0 := hqc

private lemma map_affine_sum_of_dvd {m : ℕ} {t : Multiset (ZMod m)} (ht : m ∣ t.card)
    (c a : ZMod m) :
    (t.map fun x ↦ c * (x - a)).sum = c * t.sum := by
  have hgen : ∀ u : Multiset (ZMod m),
      (u.map fun x ↦ c * (x - a)).sum = c * (u.sum - u.card • a) := by
    intro u
    induction u using Multiset.induction_on with
    | empty => simp
    | cons x tl ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, Multiset.card_cons,
        add_nsmul, one_nsmul]
      ring
  rw [hgen t]
  rcases ht with ⟨k, hk⟩
  have hka : t.card • a = 0 := by
    rw [hk, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
  rw [hka, sub_zero]

private lemma isUnit_ne_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) {x : ZMod n} (hx : IsUnit x) :
    x ≠ 0 := by
  have _ : Fact (1 < n) := ⟨by omega⟩
  exact hx.ne_zero

end Helpers

section PrimeCase

private lemma mem_of_card_ge_prime {p : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
    (hB : p ≤ B.card) (z : ZMod p) : z ∈ B := by
  by_contra hz
  have hle : (insert z B).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem hz, ZMod.card] at hle
  omega

private lemma cauchy_davenport_subset_sums {p : ℕ} [Fact p.Prime] {U : Multiset (ZMod p)}
    (hU0 : ∀ t ∈ U, t ≠ 0) {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ∃ B : Finset (ZMod p),
      min p (A.card + U.card) ≤ B.card ∧
      ∀ y ∈ B, ∃ v ≤ U, ∃ x ∈ A, y = x + v.sum := by
  classical
  have hp : p.Prime := Fact.out
  induction U using Multiset.induction_on with
  | empty => exact ⟨A, by simp, fun y hy ↦ ⟨0, le_rfl, y, hy, by simp⟩⟩
  | cons t U' ih =>
    rcases ih (fun z hz ↦ hU0 z (Multiset.mem_cons_of_mem hz)) with ⟨B', hB'card, hB'mem⟩
    have hB'ne : B'.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]; rintro rfl
      have := hp.two_le; have := hA.card_pos
      simp only [Finset.card_empty] at hB'card; omega
    let D : Finset (ZMod p) := {0, t}
    have ht0 : t ≠ 0 := hU0 t (Multiset.mem_cons_self t U')
    have hDcard : D.card = 2 := Finset.card_pair ht0.symm
    refine ⟨B' + D, ?_, ?_⟩
    · have hcd := ZMod.cauchy_davenport (t := D) hp hB'ne (Finset.insert_nonempty 0 {t})
      rw [hDcard] at hcd; rw [Multiset.card_cons]; omega
    · intro y hy
      rcases Finset.mem_add.mp hy with ⟨y₁, hy₁, d, hd, rfl⟩
      rcases hB'mem y₁ hy₁ with ⟨v', hv', x, hx, rfl⟩
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with hd | hd <;> subst d
      · exact ⟨v', hv'.trans (Multiset.le_cons_self U' t), x, hx, by ring⟩
      · exact ⟨t ::ₘ v', Multiset.cons_le_cons t hv', x, hx, by rw [Multiset.sum_cons]; ring⟩

private lemma zmod_inverse_egz_prime_case_a {p : ℕ} [Fact p.Prime] {s : Multiset (ZMod p)}
    (hs : s.card = 2 * p - 2) (hno : ¬ ∃ t ≤ s, t.card = p ∧ t.sum = 0)
    {a : ZMod p} (ha : s.count a = p - 1) :
    ∃ x y : ZMod p, IsUnit (x - y) ∧
      s = Multiset.replicate (p - 1) x + Multiset.replicate (p - 1) y := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  let s' : Multiset (ZMod p) := s.map (· - a)
  have hs'_no : ¬ ∃ t ≤ s', t.card = p ∧ t.sum = 0 := by
    rintro ⟨t', ht's, ht'c, ht'sum⟩
    rcases exists_le_of_le_map (· - a) ht's with ⟨t, hts, rfl⟩
    have htc : t.card = p := by simpa using ht'c
    have hsum := map_affine_sum_of_dvd (m := p) (t := t) ⟨1, by omega⟩ 1 a
    simp only [one_mul] at hsum
    exact hno ⟨t, hts, htc, hsum.symm.trans ht'sum⟩
  have hrep0 : Multiset.replicate (p - 1) 0 ≤ s' := by
    rw [← Multiset.le_count_iff_replicate_le]
    have hcnt := Multiset.count_map_eq_count' (· - a) s (sub_left_injective (b := a)) a
    simpa [ha] using hcnt.ge
  rcases Multiset.le_iff_exists_add.mp hrep0 with ⟨T, hT_eq⟩
  have hT_card : T.card = p - 1 := by
    have hsc : s'.card = 2 * p - 2 := by simpa [s'] using hs
    rw [hT_eq, Multiset.card_add, Multiset.card_replicate] at hsc; omega
  have hT_no_ne : ∀ u ≤ T, u ≠ 0 → u.sum ≠ 0 := by
    intro u hu hune husum
    have huc_pos : 0 < u.card := Multiset.card_pos.mpr hune
    have huc_le : u.card ≤ p - 1 := (Multiset.card_le_card hu).trans_eq hT_card
    refine hs'_no ⟨Multiset.replicate (p - u.card) 0 + u, ?_, ?_, by simp [husum]⟩
    · rw [hT_eq]; exact add_le_add (replicate_le_replicate 0 (by omega)) hu
    · simp only [Multiset.card_add, Multiset.card_replicate]; omega
  have h0_notMem : (0 : ZMod p) ∉ T := fun h0 ↦
    hT_no_ne {0} (Multiset.singleton_le.mpr h0) (by simp) (by simp)
  obtain ⟨b, hbT⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < T.card))
  have hT_all_b : ∀ c ∈ T, c = b := by
    intro c hcT
    by_contra hcb
    rcases Multiset.exists_cons_of_mem hbT with ⟨T₁, hT₁⟩
    have hcT₁ : c ∈ T₁ := (Multiset.mem_cons.mp (hT₁ ▸ hcT)).resolve_left hcb
    rcases Multiset.exists_cons_of_mem hcT₁ with ⟨U, rfl⟩
    have hp3 : 3 ≤ p := by rw [hT₁, Multiset.card_cons, Multiset.card_cons] at hT_card; omega
    have hb0 : b ≠ 0 := fun h ↦ h0_notMem (h ▸ hbT)
    have hc0 : c ≠ 0 := fun h ↦ h0_notMem (h ▸ hcT)
    have hU0 : ∀ z ∈ U, z ≠ 0 := fun z hz h ↦
      h0_notMem (by rw [hT₁, ← h]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz))
    let A₀ : Finset (ZMod p) := {b, c, b + c}
    have hA₀_card : A₀.card = 3 := by
      have hbc1 : b ∉ ({c, b + c} : Finset (ZMod p)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hcb, fun h ↦ hc0 (add_left_cancel (by simpa using h.symm : b + c = b + 0))⟩
      have hbc2 : c ∉ ({b + c} : Finset (ZMod p)) := by
        simp only [Finset.mem_singleton]
        exact fun h ↦ hb0 (add_right_cancel (by simpa using h.symm : b + c = 0 + c))
      simp [A₀, hbc1, hbc2]
    rcases cauchy_davenport_subset_sums hU0 (Finset.insert_nonempty b {c, b + c}) with
      ⟨B, hBcard, hBmem⟩
    have hUcard : U.card = p - 3 := by
      rw [hT₁, Multiset.card_cons, Multiset.card_cons] at hT_card; omega
    have h0B : (0 : ZMod p) ∈ B :=
      mem_of_card_ge_prime (by rw [hA₀_card, hUcard] at hBcard; omega) 0
    rcases hBmem 0 h0B with ⟨v, hvU, x, hxA₀, hxsum⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA₀
    rcases hxA₀ with hxb | hxc | hxbc <;> subst x
    · exact hT_no_ne (b ::ₘ v)
        (hT₁ ▸ Multiset.cons_le_cons b (hvU.trans (Multiset.le_cons_self U c)))
        (by simp) (by rw [Multiset.sum_cons]; exact hxsum.symm)
    · refine hT_no_ne (c ::ₘ v) ?_ (by simp) (by rw [Multiset.sum_cons]; exact hxsum.symm)
      rw [hT₁]; exact (Multiset.cons_le_cons c hvU).trans (Multiset.le_cons_self (c ::ₘ U) b)
    · exact hT_no_ne (b ::ₘ c ::ₘ v)
        (hT₁ ▸ Multiset.cons_le_cons b (Multiset.cons_le_cons c hvU))
        (by simp) (by rw [Multiset.sum_cons, Multiset.sum_cons, ← add_assoc]; exact hxsum.symm)
  have hT_rep : T = Multiset.replicate (p - 1) b := Multiset.eq_replicate.mpr ⟨hT_card, hT_all_b⟩
  have hb_unit : IsUnit (-b) :=
    isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr fun h ↦ h0_notMem (h ▸ hbT))
  refine ⟨a, b + a, by simpa using hb_unit, ?_⟩
  have hs_back : s'.map (· + a) = s := by simp [s']
  rw [← hs_back, hT_eq, hT_rep, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate,
    zero_add]

private def pairsMultiset {α : Type*} (L : List (α × α)) : Multiset α :=
  L.foldr (fun pq acc ↦ pq.1 ::ₘ pq.2 ::ₘ acc) 0

private lemma exists_disjoint_pairs {α : Type*} [DecidableEq α] :
    ∀ k : ℕ, ∀ R : Multiset α, R.card = 2 * k + 2 → (∀ z : α, R.count z ≤ k + 2) →
      ∃ u v : α, ∃ L : List (α × α),
        L.length = k ∧ (∀ pq ∈ L, pq.1 ≠ pq.2) ∧ R = u ::ₘ v ::ₘ pairsMultiset L
  | 0, R, hRcard, _ => by
    obtain ⟨u, hu⟩ :=
      Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < R.card))
    rcases Multiset.exists_cons_of_mem hu with ⟨R₁, rfl⟩
    rw [Multiset.card_cons] at hRcard
    obtain ⟨v, hv⟩ :=
      Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < R₁.card))
    rcases Multiset.exists_cons_of_mem hv with ⟨R₂, rfl⟩
    rw [Multiset.card_cons] at hRcard
    have hR₂ : R₂ = 0 := Multiset.card_eq_zero.mp (by omega)
    exact ⟨u, v, [], rfl, by simp, by simp [pairsMultiset, hR₂]⟩
  | k + 1, R, hRcard, hRcnt => by
    have hex_pair : ∃ x y : α, x ≠ y ∧ ∃ R' : Multiset α,
        R = x ::ₘ y ::ₘ R' ∧ ∀ z : α, R'.count z ≤ k + 2 := by
      by_cases hmax : ∃ x : α, R.count x = k + 3
      · rcases hmax with ⟨x, hx⟩
        have hx_mem : x ∈ R := Multiset.count_pos.mp (by omega)
        have hex_y : ∃ y ∈ R, y ≠ x := by
          by_contra hall; push Not at hall
          have hrep : R = Multiset.replicate R.card x := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
          have hcnt : R.count x = R.card := by
            conv_lhs => rw [hrep]; exact Multiset.count_replicate_self x R.card
          omega
        rcases hex_y with ⟨y, hy_mem, hyx⟩
        rcases Multiset.exists_cons_of_mem hx_mem with ⟨R₁, hR₁⟩
        have hy_R₁ : y ∈ R₁ := (Multiset.mem_cons.mp (hR₁ ▸ hy_mem)).resolve_left hyx
        rcases Multiset.exists_cons_of_mem hy_R₁ with ⟨R', rfl⟩
        refine ⟨x, y, hyx.symm, R', hR₁, fun z ↦ ?_⟩
        by_cases hzx : z = x
        · subst hzx; rw [hR₁, Multiset.count_cons_self, Multiset.count_cons_of_ne hyx.symm] at hx
          omega
        · by_cases hzy : z = y
          · subst hzy; have hy_le := hRcnt z
            rw [hR₁, Multiset.count_cons_of_ne hyx, Multiset.count_cons_self] at hy_le; omega
          · by_contra hgt
            have hz_cnt : k + 3 ≤ R.count z := by
              rw [hR₁, Multiset.count_cons_of_ne hzx, Multiset.count_cons_of_ne hzy]; omega
            have hle_sum : Multiset.replicate (k + 3) x + Multiset.replicate (k + 3) z ≤ R := by
              rw [Multiset.le_iff_count]; intro w; rw [Multiset.count_add]
              by_cases hwx : w = x
              · subst hwx
                rw [Multiset.count_replicate_self,
                  Multiset.count_eq_zero.mpr (fun hm ↦ hzx (Multiset.eq_of_mem_replicate hm).symm),
                  add_zero, hx]
              · by_cases hwz : w = z
                · subst hwz
                  rwa [Multiset.count_eq_zero.mpr (fun hm ↦ hzx (Multiset.eq_of_mem_replicate hm)),
                    zero_add, Multiset.count_replicate_self]
                · rw [Multiset.count_eq_zero.mpr (fun hm ↦ hwx (Multiset.eq_of_mem_replicate hm)),
                    Multiset.count_eq_zero.mpr (fun hm ↦ hwz (Multiset.eq_of_mem_replicate hm)),
                    add_zero]
                  exact Nat.zero_le _
            have hcard_le := Multiset.card_le_card hle_sum
            simp only [Multiset.card_add, Multiset.card_replicate] at hcard_le; omega
      · push Not at hmax
        have hle_all : ∀ z : α, R.count z ≤ k + 2 := fun z ↦
          Nat.lt_succ_iff.mp (lt_of_le_of_ne (hRcnt z) (hmax z))
        obtain ⟨x, hx_mem⟩ :=
          Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < R.card))
        have hex_y : ∃ y ∈ R, y ≠ x := by
          by_contra hall; push Not at hall
          have hrep : R = Multiset.replicate R.card x := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
          have hcnt : R.count x = R.card := by
            conv_lhs => rw [hrep]; exact Multiset.count_replicate_self x R.card
          have := hle_all x; omega
        rcases hex_y with ⟨y, hy_mem, hyx⟩
        rcases Multiset.exists_cons_of_mem hx_mem with ⟨R₁, hR₁⟩
        have hy_R₁ : y ∈ R₁ := (Multiset.mem_cons.mp (hR₁ ▸ hy_mem)).resolve_left hyx
        rcases Multiset.exists_cons_of_mem hy_R₁ with ⟨R', rfl⟩
        refine ⟨x, y, hyx.symm, R', hR₁, fun z ↦ ?_⟩
        have hleR : R' ≤ R := by
          rw [hR₁]; exact (Multiset.le_cons_self R' y).trans (Multiset.le_cons_self (y ::ₘ R') x)
        exact (Multiset.count_le_of_le z hleR).trans (hle_all z)
    rcases hex_pair with ⟨x, y, hxy, R', hR_eq, hR'_cnt⟩
    have hR'_card : R'.card = 2 * k + 2 := by
      rw [hR_eq, Multiset.card_cons, Multiset.card_cons] at hRcard; omega
    rcases exists_disjoint_pairs k R' hR'_card hR'_cnt with ⟨u, v, L, hLlen, hLne, hR'_decomp⟩
    refine ⟨u, v, (x, y) :: L, by simp [hLlen], ?_, ?_⟩
    · intro pq hpq
      rcases List.mem_cons.mp hpq with rfl | hpq
      · exact hxy
      · exact hLne pq hpq
    · simp only [hR_eq, hR'_decomp, pairsMultiset, List.foldr_cons, ← Multiset.singleton_add]
      ac_rfl

private lemma cauchy_davenport_pairs {p : ℕ} [Fact p.Prime] {P₁₂ : Multiset (ZMod p)}
    {A₄ : Finset (ZMod p)} (hA₄ : A₄.Nonempty)
    (hA₄_sub : ∀ z ∈ A₄, ∃ t₀ ≤ P₁₂, t₀.card = 2 ∧ t₀.sum = z)
    (L : List (ZMod p × ZMod p)) (hLne : ∀ pq ∈ L, pq.1 ≠ pq.2) :
    ∃ B : Finset (ZMod p),
      min p (A₄.card + L.length) ≤ B.card ∧
      ∀ z ∈ B, ∃ t₀ ≤ P₁₂ + pairsMultiset L, t₀.card = 2 + L.length ∧ t₀.sum = z := by
  classical
  have hp : p.Prime := Fact.out
  induction L with
  | nil => exact ⟨A₄, by simp, fun z hz ↦ by simpa [pairsMultiset] using hA₄_sub z hz⟩
  | cons pq tl ih =>
    rcases ih (fun rs hrs ↦ hLne rs (List.mem_cons_of_mem pq hrs)) with ⟨B', hB'card, hB'sub⟩
    have hB'ne : B'.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]; rintro rfl
      have := hp.two_le; have := hA₄.card_pos
      simp only [Finset.card_empty] at hB'card; omega
    let D : Finset (ZMod p) := {pq.1, pq.2}
    have hDcard : D.card = 2 := Finset.card_pair (hLne pq List.mem_cons_self)
    have heq_cons : P₁₂ + pairsMultiset (pq :: tl) =
        pq.1 ::ₘ pq.2 ::ₘ (P₁₂ + pairsMultiset tl) := by
      simp only [pairsMultiset, List.foldr_cons, ← Multiset.singleton_add]; ac_rfl
    refine ⟨B' + D, ?_, ?_⟩
    · have hcd := ZMod.cauchy_davenport (t := D) hp hB'ne (Finset.insert_nonempty pq.1 {pq.2})
      rw [hDcard] at hcd; rw [List.length_cons]; omega
    · intro z hz
      rcases Finset.mem_add.mp hz with ⟨z₁, hz₁, d, hd, rfl⟩
      rcases hB'sub z₁ hz₁ with ⟨t₁, ht₁_le, ht₁_card, rfl⟩
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with hd | hd <;> subst d
      · refine ⟨pq.1 ::ₘ t₁, ?_, by simp [ht₁_card]; omega, by rw [Multiset.sum_cons]; ring⟩
        rw [heq_cons]
        exact (Multiset.cons_le_cons pq.1 ht₁_le).trans
          (Multiset.cons_le_cons pq.1 (Multiset.le_cons_self _ pq.2))
      · refine ⟨pq.2 ::ₘ t₁, ?_, by simp [ht₁_card]; omega, by rw [Multiset.sum_cons]; ring⟩
        rw [heq_cons]
        exact (Multiset.cons_le_cons pq.2 ht₁_le).trans (Multiset.le_cons_self _ pq.1)

private lemma card_four_sumset_same {p : ℕ} {a x y : ZMod p}
    (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y) (hsum : x + y ≠ 2 * a) :
    4 ≤ (({a, x} : Finset (ZMod p)) + ({a, y} : Finset (ZMod p))).card := by
  classical
  let S₄ : Finset (ZMod p) := {2 * a, a + x, a + y, x + y}
  have hsub : S₄ ⊆ ({a, x} : Finset (ZMod p)) + ({a, y} : Finset (ZMod p)) := by
    intro z hz
    simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [two_mul]; exact Finset.add_mem_add (by simp) (by simp)
    · rw [add_comm]; exact Finset.add_mem_add (by simp) (by simp)
    · exact Finset.add_mem_add (by simp) (by simp)
    · exact Finset.add_mem_add (by simp) (by simp)
  have h1 : 2 * a ∉ ({a + x, a + y, x + y} : Finset (ZMod p)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ hxa (sub_eq_zero.mp (by linear_combination -h)),
      fun h ↦ hya (sub_eq_zero.mp (by linear_combination -h)), hsum.symm⟩
  have h2 : a + x ∉ ({a + y, x + y} : Finset (ZMod p)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hxy (sub_eq_zero.mp (by linear_combination h)),
      fun h ↦ hya (sub_eq_zero.mp (by linear_combination -h))⟩
  have h3 : a + y ∉ ({x + y} : Finset (ZMod p)) := by
    simp only [Finset.mem_singleton]
    exact fun h ↦ hxa (sub_eq_zero.mp (by linear_combination -h))
  have hcard : S₄.card = 4 := by simp [S₄, h1, h2, h3]
  exact hcard ▸ Finset.card_le_card hsub

private lemma card_four_sumset_three {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {a b c : ZMod p}
    (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c) (hsum : b + c = 2 * a) :
    4 ≤ (({b, c} : Finset (ZMod p)) + ({a, b} : Finset (ZMod p))).card := by
  classical
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h3
    have hdvd := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h3)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  let S₄ : Finset (ZMod p) := {b + a, 2 * b, c + a, c + b}
  have hsub : S₄ ⊆ ({b, c} : Finset (ZMod p)) + ({a, b} : Finset (ZMod p)) := by
    intro z hz
    simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Finset.add_mem_add (by simp) (by simp)
    · rw [two_mul]; exact Finset.add_mem_add (by simp) (by simp)
    · exact Finset.add_mem_add (by simp) (by simp)
    · exact Finset.add_mem_add (by simp) (by simp)
  have h1 : b + a ∉ ({2 * b, c + a, c + b} : Finset (ZMod p)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ hba (sub_eq_zero.mp (by linear_combination -h)),
      fun h ↦ hbc (sub_eq_zero.mp (by linear_combination h)),
      fun h ↦ hca (sub_eq_zero.mp (by linear_combination -h))⟩
  have h2 : 2 * b ∉ ({c + a, c + b} : Finset (ZMod p)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ hbc (sub_eq_zero.mp (by linear_combination h))⟩
    have h3ba : (3 : ZMod p) * (b - a) = 0 := by linear_combination h + hsum
    exact hba (sub_eq_zero.mp ((mul_eq_zero.mp h3ba).resolve_left h3_ne))
  have h3 : c + a ∉ ({c + b} : Finset (ZMod p)) := by
    simp only [Finset.mem_singleton]
    exact fun h ↦ hba (sub_eq_zero.mp (by linear_combination -h))
  have hcard : S₄.card = 4 := by simp [S₄, h1, h2, h3]
  exact hcard ▸ Finset.card_le_card hsub

private lemma exists_four_sumset_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {s : Multiset (ZMod p)}
    (hs : s.card = 2 * p - 2) (hcnt : ∀ x : ZMod p, s.count x ≤ p - 2) :
    ∃ p₁ q₁ p₂ q₂ : ZMod p,
      (p₁ ::ₘ q₁ ::ₘ p₂ ::ₘ q₂ ::ₘ 0) ≤ s ∧
      4 ≤ (({p₁, q₁} : Finset (ZMod p)) + ({p₂, q₂} : Finset (ZMod p))).card := by
  classical
  have hex_a : ∃ a : ZMod p, 2 ≤ s.count a := by
    by_contra hall; push Not at hall
    have hsum : s.card ≤ p := calc
      s.card = ∑ x : ZMod p, s.count x := by simp
      _ ≤ ∑ _ : ZMod p, 1 := Finset.sum_le_sum fun x _ ↦ Nat.lt_succ_iff.mp (hall x)
      _ = p := by simp
    omega
  rcases hex_a with ⟨a, ha2⟩
  have hex_b : ∃ b ∈ s, b ≠ a := by
    by_contra hall; push Not at hall
    have hrep : s = Multiset.replicate s.card a := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
    have hca : s.count a = s.card := by
      conv_lhs => rw [hrep]; exact Multiset.count_replicate_self a s.card
    have := hcnt a; omega
  rcases hex_b with ⟨b, hbs, hba⟩
  have hex_c : ∃ c ∈ s, c ≠ a ∧ c ≠ b := by
    by_contra hall; push Not at hall
    rcases eq_replicate_add_replicate_of_mem_pair (a := a) (b := b)
      (fun x hx ↦ or_iff_not_imp_left.mpr (hall x hx)) with ⟨i, j, hs_eq⟩
    have hi : i = s.count a := by
      rw [hs_eq, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero.mpr (fun hm ↦ hba (Multiset.eq_of_mem_replicate hm).symm), add_zero]
    have hj : j = s.count b := by
      rw [hs_eq, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero.mpr (fun hm ↦ hba (Multiset.eq_of_mem_replicate hm)), zero_add]
    have hcard_eq : s.card = i + j := by simp [hs_eq]
    have := hcnt a; have := hcnt b; omega
  rcases hex_c with ⟨c, hcs, hca, hcb⟩
  have hle_two_a : ∀ x y : ZMod p, x ∈ s → y ∈ s → x ≠ a → y ≠ a → x ≠ y →
      (a ::ₘ x ::ₘ a ::ₘ y ::ₘ 0) ≤ s := by
    intro x y hxs hys hxa hya hxy
    rw [Multiset.le_iff_count]; intro z
    by_cases hza : z = a
    · subst hza; simpa [Ne.symm hxa, Ne.symm hya] using ha2
    · by_cases hzx : z = x
      · subst hzx; simpa [hza, hxy] using Nat.succ_le_of_lt (Multiset.count_pos.mpr hxs)
      · by_cases hzy : z = y
        · subst hzy; simpa [hza, hzx] using Nat.succ_le_of_lt (Multiset.count_pos.mpr hys)
        · simp [hza, hzx, hzy]
  by_cases hbc_sum : b + c ≠ 2 * a
  · exact ⟨a, b, a, c, hle_two_a b c hbs hcs hba hca hcb.symm,
      card_four_sumset_same hba hca hcb.symm hbc_sum⟩
  · push Not at hbc_sum
    by_cases hex_w : ∃ w ∈ s, w ≠ a ∧ w ≠ b ∧ w ≠ c
    · rcases hex_w with ⟨w, hws, hwa, hwb, hwc⟩
      have hbw_sum : b + w ≠ 2 * a := fun h ↦ hwc (add_left_cancel (h.trans hbc_sum.symm))
      exact ⟨a, b, a, w, hle_two_a b w hbs hws hba hwa hwb.symm,
        card_four_sumset_same hba hwa hwb.symm hbw_sum⟩
    · push Not at hex_w
      have hcard_abc : s.card = s.count a + s.count b + s.count c := by
        have hsub : s.toFinset ⊆ ({a, b, c} : Finset (ZMod p)) := by
          intro x hx
          simp only [Multiset.mem_toFinset] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hxa : x = a
          · exact Or.inl hxa
          · by_cases hxb : x = b
            · exact Or.inr (Or.inl hxb)
            · exact Or.inr (Or.inr (hex_w x hx hxa hxb))
        have hsum_eq : ∑ x ∈ ({a, b, c} : Finset (ZMod p)), s.count x = s.card := by
          rw [← Multiset.toFinset_sum_count_eq s]
          exact (Finset.sum_subset hsub fun x _ hx ↦
            Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hx)).symm
        have hab_not : a ∉ ({b, c} : Finset (ZMod p)) := by simp [Ne.symm hba, Ne.symm hca]
        have hbc_not : b ∉ ({c} : Finset (ZMod p)) := by simp [Ne.symm hcb]
        rw [← hsum_eq, Finset.sum_insert hab_not, Finset.sum_insert hbc_not, Finset.sum_singleton,
          add_assoc]
      have hbc_ge : 2 ≤ s.count b ∨ 2 ≤ s.count c := by have := hcnt a; omega
      have hle_two_x : ∀ x y : ZMod p, 2 ≤ s.count x → y ∈ s → x ≠ a → y ≠ a → x ≠ y →
          (x ::ₘ y ::ₘ a ::ₘ x ::ₘ 0) ≤ s := by
        intro x y hx2 hys hxa hya hxy
        rw [Multiset.le_iff_count]; intro z
        by_cases hzx : z = x
        · subst hzx; simpa [hxy, hxa] using hx2
        · by_cases hzy : z = y
          · subst hzy; simpa [hzx, hya] using Nat.succ_le_of_lt (Multiset.count_pos.mpr hys)
          · by_cases hza : z = a
            · subst hza; simpa [hzx, hzy] using Nat.le_trans (by decide) ha2
            · simp [hzx, hzy, hza]
      rcases hbc_ge with hb2 | hc2
      · exact ⟨b, c, a, b, hle_two_x b c hb2 hcs hba hca hcb.symm,
          card_four_sumset_three hp5 hba hca hcb.symm hbc_sum⟩
      · exact ⟨c, b, a, c, hle_two_x c b hc2 hbs hca hba hcb,
          card_four_sumset_three hp5 hca hba hcb (by linear_combination hbc_sum)⟩

private lemma zmod_inverse_egz_prime_case_b {p : ℕ} [Fact p.Prime] {s : Multiset (ZMod p)}
    (hs : s.card = 2 * p - 2) (hno : ¬ ∃ t ≤ s, t.card = p ∧ t.sum = 0)
    (hcnt : ∀ x : ZMod p, s.count x ≤ p - 2) : False := by
  classical
  have hp : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by
    by_contra hlt5
    have hp2 : 2 ≤ p := hp.two_le
    have hsum_le : s.card ≤ p * (p - 2) := calc
      s.card = ∑ x : ZMod p, s.count x := by simp
      _ ≤ ∑ _ : ZMod p, (p - 2) := Finset.sum_le_sum fun x _ ↦ hcnt x
      _ = p * (p - 2) := by simp
    rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl
    · omega
    · omega
    · exact absurd hp (by decide)
  rcases exists_four_sumset_le hp5 hs hcnt with ⟨p₁, q₁, p₂, q₂, hP₁₂_le, hA₄_card⟩
  let P₁₂ : Multiset (ZMod p) := p₁ ::ₘ q₁ ::ₘ p₂ ::ₘ q₂ ::ₘ 0
  let A₄ : Finset (ZMod p) := ({p₁, q₁} : Finset (ZMod p)) + ({p₂, q₂} : Finset (ZMod p))
  change 4 ≤ A₄.card at hA₄_card
  rcases Multiset.le_iff_exists_add.mp hP₁₂_le with ⟨R, hs_eq⟩
  have hR_card : R.card = 2 * (p - 4) + 2 := by
    have hPcard : P₁₂.card = 4 := by simp [P₁₂]
    rw [hs_eq, Multiset.card_add, hPcard] at hs; omega
  have hR_cnt : ∀ z : ZMod p, R.count z ≤ (p - 4) + 2 := fun z ↦
    (Multiset.count_le_of_le z (hs_eq ▸ Multiset.le_add_left R P₁₂)).trans
      (by have := hcnt z; omega)
  rcases exists_disjoint_pairs (p - 4) R hR_card hR_cnt with ⟨u, v, L, hLlen, hLne, hR_eq⟩
  have hA₄_sub : ∀ z ∈ A₄, ∃ t₀ ≤ P₁₂, t₀.card = 2 ∧ t₀.sum = z := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂ <;> subst x₁ <;> subst x₂
    · have heq : P₁₂ = p₁ ::ₘ p₂ ::ₘ q₁ ::ₘ q₂ ::ₘ 0 := by
        simp only [P₁₂, ← Multiset.singleton_add]; ac_rfl
      exact ⟨p₁ ::ₘ p₂ ::ₘ 0, heq ▸ Multiset.cons_le_cons p₁
        (Multiset.cons_le_cons p₂ (Multiset.zero_le _)), by simp, by simp⟩
    · have heq : P₁₂ = p₁ ::ₘ q₂ ::ₘ q₁ ::ₘ p₂ ::ₘ 0 := by
        simp only [P₁₂, ← Multiset.singleton_add]; ac_rfl
      exact ⟨p₁ ::ₘ q₂ ::ₘ 0, heq ▸ Multiset.cons_le_cons p₁
        (Multiset.cons_le_cons q₂ (Multiset.zero_le _)), by simp, by simp⟩
    · have heq : P₁₂ = q₁ ::ₘ p₂ ::ₘ p₁ ::ₘ q₂ ::ₘ 0 := by
        simp only [P₁₂, ← Multiset.singleton_add]; ac_rfl
      exact ⟨q₁ ::ₘ p₂ ::ₘ 0, heq ▸ Multiset.cons_le_cons q₁
        (Multiset.cons_le_cons p₂ (Multiset.zero_le _)), by simp, by simp⟩
    · have heq : P₁₂ = q₁ ::ₘ q₂ ::ₘ p₁ ::ₘ p₂ ::ₘ 0 := by
        simp only [P₁₂, ← Multiset.singleton_add]; ac_rfl
      exact ⟨q₁ ::ₘ q₂ ::ₘ 0, heq ▸ Multiset.cons_le_cons q₁
        (Multiset.cons_le_cons q₂ (Multiset.zero_le _)), by simp, by simp⟩
  rcases cauchy_davenport_pairs (Finset.card_pos.mp (by omega)) hA₄_sub L hLne with
    ⟨B, hBcard, hBsub⟩
  have hmem : -(u + v) ∈ B :=
    mem_of_card_ge_prime (by rw [hLlen] at hBcard; omega) (-(u + v))
  rcases hBsub (-(u + v)) hmem with ⟨t₀, ht₀_le, ht₀_card, ht₀_sum⟩
  have hs_decomp : s = u ::ₘ v ::ₘ (P₁₂ + pairsMultiset L) := by
    rw [hs_eq, hR_eq]
    simp only [P₁₂, ← Multiset.singleton_add]
    ac_rfl
  refine hno ⟨u ::ₘ v ::ₘ t₀, hs_decomp ▸ Multiset.cons_le_cons u (Multiset.cons_le_cons v ht₀_le),
    ?_, ?_⟩
  · rw [Multiset.card_cons, Multiset.card_cons, ht₀_card, hLlen]; omega
  · rw [Multiset.sum_cons, Multiset.sum_cons, ht₀_sum]; abel

private lemma zmod_inverse_egz_prime {p : ℕ} (hp : p.Prime) {s : Multiset (ZMod p)}
    (hs : s.card = 2 * p - 2) (hno : ¬ ∃ t ≤ s, t.card = p ∧ t.sum = 0) :
    ∃ a b : ZMod p, IsUnit (a - b) ∧
      s = Multiset.replicate (p - 1) a + Multiset.replicate (p - 1) b := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have hcnt_le : ∀ x : ZMod p, s.count x ≤ p - 1 := by
    intro x
    by_contra hgt
    have hrep : Multiset.replicate p x ≤ s := Multiset.le_count_iff_replicate_le.mp (by omega)
    exact hno ⟨Multiset.replicate p x, hrep, Multiset.card_replicate p x, by simp⟩
  by_cases hex : ∃ a : ZMod p, s.count a = p - 1
  · rcases hex with ⟨a, ha⟩
    exact zmod_inverse_egz_prime_case_a hs hno ha
  · push Not at hex
    have hcnt_le2 : ∀ x : ZMod p, s.count x ≤ p - 2 := fun x ↦
      Nat.le_sub_one_of_lt (lt_of_le_of_ne (hcnt_le x) (hex x))
    exact (zmod_inverse_egz_prime_case_b hs hno hcnt_le2).elim

end PrimeCase

section ThreeMulSubTwoHelper

private lemma zmod_eq_replicate_zero_one_of_no_two_mul_zero_sum {m : ℕ} (hm : 2 ≤ m)
    {U : Multiset (ZMod m)} (hUcard : U.card = m) (hUsum : U.sum = 0)
    (hno : ¬ ∃ Z ≤ U + (Multiset.replicate (m - 1) 0 + Multiset.replicate (m - 1) 1),
      Z.card = 2 * m ∧ Z.sum = 0) :
    U = Multiset.replicate m 0 ∨ U = Multiset.replicate m 1 := by
  have _ : NeZero m := ⟨by omega⟩
  have hall01 : ∀ x ∈ U, x = 0 ∨ x = 1 := by
    intro x hx
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hx0, hx1⟩
    have hval_ne0 : x.val ≠ 0 := fun h ↦ hx0 (by rw [← ZMod.natCast_zmod_val x, h]; simp)
    have hval_ne1 : x.val ≠ 1 := fun h ↦ hx1 (by rw [← ZMod.natCast_zmod_val x, h]; simp)
    have hval_lt : x.val < m := x.val_lt
    let W : Multiset (ZMod m) := U + (Multiset.replicate (m - 1) 0 + Multiset.replicate (m - 1) 1)
    let C : Multiset (ZMod m) :=
      {x} + (Multiset.replicate (x.val - 2) 0 + Multiset.replicate (m - 1 - x.val) 1)
    have hCW : C ≤ W := add_le_add (Multiset.singleton_le.mpr hx)
      (add_le_add (replicate_le_replicate 0 (by omega)) (replicate_le_replicate 1 (by omega)))
    rcases Multiset.le_iff_exists_add.mp hCW with ⟨Z, hW_eq⟩
    have hCcard : C.card = m - 2 := by
      simp only [C, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate]; omega
    have hWcard : W.card = 3 * m - 2 := by
      simp only [W, hUcard, Multiset.card_add, Multiset.card_replicate]; omega
    have hZcard : Z.card = 2 * m := by
      rw [hW_eq, Multiset.card_add, hCcard] at hWcard; omega
    have hCsum : C.sum = ((m - 1 : ℕ) : ZMod m) := by
      simp only [C, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, nsmul_zero,
        zero_add, nsmul_one]
      conv_lhs => arg 1; rw [← ZMod.natCast_zmod_val x]
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
    have hZsum : Z.sum = 0 := by
      have hsum_eq : C.sum + Z.sum = W.sum := by rw [← Multiset.sum_add, ← hW_eq]
      have hWsum : W.sum = ((m - 1 : ℕ) : ZMod m) := by simp [W, hUsum]
      rw [hCsum, hWsum] at hsum_eq
      exact add_left_cancel (hsum_eq.trans (add_zero _).symm)
    have hZW : Z ≤ W := by rw [hW_eq]; exact le_add_self
    exact hno ⟨Z, hZW, hZcard, hZsum⟩
  rcases eq_replicate_add_replicate_of_mem_pair hall01 with ⟨i, j, hU_eq⟩
  have hij : i + j = m := by simpa [hU_eq] using hUcard
  have hj0 : (j : ZMod m) = 0 := by simpa [hU_eq] using hUsum
  have hdvd : m ∣ j := (ZMod.natCast_eq_zero_iff j m).mp hj0
  rcases eq_or_ne j 0 with rfl | hj_ne
  · left; have hi : i = m := by omega
    simp [hU_eq, hi]
  · right
    have hj_ge : m ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero hj_ne) hdvd
    have hj_eq : j = m := by omega
    have hi0 : i = 0 := by omega
    simp [hU_eq, hi0, hj_eq]

private lemma zmod_eq_replicate_of_no_two_mul_zero_sum {m : ℕ} (hm : 2 ≤ m)
    {U : Multiset (ZMod m)} (hUcard : U.card = m) (hUsum : U.sum = 0)
    {a b : ZMod m} (hab : IsUnit (a - b))
    (hno : ¬ ∃ Z ≤ U + (Multiset.replicate (m - 1) a + Multiset.replicate (m - 1) b),
      Z.card = 2 * m ∧ Z.sum = 0) :
    U = Multiset.replicate m a ∨ U = Multiset.replicate m b := by
  have hba : IsUnit (b - a) := by simpa using hab.neg
  let u : (ZMod m)ˣ := hba.unit
  have hu : (u : ZMod m) = b - a := hba.unit_spec
  let g : ZMod m → ZMod m := fun x ↦ (↑u⁻¹ : ZMod m) * (x - a)
  have hga : g a = 0 := by simp [g]
  have hgb : g b = 1 := by simp [g, ← hu]
  have hginj : Function.Injective g := by
    intro x y hxy
    have hmul : (u : ZMod m) * g x = (u : ZMod m) * g y := congrArg _ hxy
    simp only [g, ← mul_assoc, Units.mul_inv, one_mul] at hmul
    exact sub_left_injective hmul
  have hU'_card : (U.map g).card = m := by simpa using hUcard
  have hU'_sum : (U.map g).sum = 0 := by
    have h := map_affine_sum_of_dvd (m := m) (t := U) ⟨1, by omega⟩ (↑u⁻¹) a
    simpa [g, hUsum] using h
  have hno' : ¬ ∃ Z' ≤ U.map g + (Multiset.replicate (m - 1) 0 + Multiset.replicate (m - 1) 1),
      Z'.card = 2 * m ∧ Z'.sum = 0 := by
    rintro ⟨Z', hZ'le, hZ'card, hZ'sum⟩
    have hmapW :
        (U + (Multiset.replicate (m - 1) a + Multiset.replicate (m - 1) b)).map g =
          U.map g + (Multiset.replicate (m - 1) 0 + Multiset.replicate (m - 1) 1) := by
      simp [Multiset.map_add, Multiset.map_replicate, hga, hgb]
    rw [← hmapW] at hZ'le
    rcases exists_le_of_le_map g hZ'le with ⟨Z, hZle, rfl⟩
    have hZcard : Z.card = 2 * m := by simpa using hZ'card
    have hsum :=
      map_affine_sum_of_dvd (m := m) (t := Z) ⟨2, by rw [mul_comm]; exact hZcard⟩ (↑u⁻¹) a
    have huZ : (↑u⁻¹ : ZMod m) * Z.sum = 0 := hsum.symm.trans hZ'sum
    have hZ0 : Z.sum = 0 := by
      have hmul := congrArg ((u : ZMod m) * ·) huZ
      simpa [← mul_assoc] using hmul
    exact hno ⟨Z, hZle, hZcard, hZ0⟩
  rcases zmod_eq_replicate_zero_one_of_no_two_mul_zero_sum hm hU'_card hU'_sum hno' with h0 | h1
  · left; exact Multiset.map_injective hginj (by simpa [Multiset.map_replicate, hga] using h0)
  · right; exact Multiset.map_injective hginj (by simpa [Multiset.map_replicate, hgb] using h1)

end ThreeMulSubTwoHelper

section CompositeCase

private def zmodScaleHom (m k : ℕ) [NeZero k] : ZMod k →+ ZMod (m * k) where
  toFun y := ((m * y.val : ℕ) : ZMod (m * k))
  map_zero' := by simp
  map_add' x y := by
    have hdiv := Nat.div_add_mod (x.val + y.val) k
    rw [ZMod.val_add]
    have hmul : m * ((x.val + y.val) % k) + (m * k) * ((x.val + y.val) / k) =
        m * x.val + m * y.val := by linear_combination m * hdiv
    have hcast : ((m * ((x.val + y.val) % k) + (m * k) * ((x.val + y.val) / k) : ℕ) :
        ZMod (m * k)) = ((m * x.val + m * y.val : ℕ) : ZMod (m * k)) := congrArg Nat.cast hmul
    simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hcast

private lemma zmodScaleHom_div {m k : ℕ} [NeZero k] (hm : 0 < m) (hk : 0 < k) {x : ZMod (m * k)}
    (hx : ZMod.castHom ⟨k, rfl⟩ (ZMod m) x = 0) :
    zmodScaleHom m k ((x.val / m : ℕ) : ZMod k) = x := by
  have _ : NeZero (m * k) := ⟨(Nat.mul_pos hm hk).ne'⟩
  have hcast_x : ZMod.castHom ⟨k, rfl⟩ (ZMod m) x = (x.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact map_natCast _ x.val
  have hdvd : m ∣ x.val := (ZMod.natCast_eq_zero_iff x.val m).mp (hcast_x.symm.trans hx)
  have hdiv_lt : x.val / m < k :=
    (Nat.div_lt_iff_lt_mul hm).mpr (x.val_lt.trans_eq (mul_comm m k))
  simp only [zmodScaleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.val_natCast_of_lt hdiv_lt,
    Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]

private lemma extract_ker_blocks {m k : ℕ} (hm : 2 ≤ m) {s : Multiset (ZMod (m * k))}
    (hs : s.card = 2 * (m * k) - 2) :
    ∀ j ≤ 2 * k - 2,
      ∃ 𝓜 : Multiset (Multiset (ZMod (m * k))), ∃ R : Multiset (ZMod (m * k)),
        𝓜.card = j ∧ 𝓜.sum + R = s ∧
        ∀ U ∈ 𝓜, U.card = m ∧ ZMod.castHom ⟨k, rfl⟩ (ZMod m) U.sum = 0
  | 0, _ => ⟨0, s, by simp, by simp, by simp⟩
  | j + 1, hj => by
    let π : ZMod (m * k) →+ ZMod m := (ZMod.castHom ⟨k, rfl⟩ (ZMod m)).toAddMonoidHom
    rcases extract_ker_blocks hm hs j (Nat.le_of_succ_le hj) with ⟨𝓜, R, h𝓜c, hsum, h𝓜⟩
    have hRcard : 2 * m - 1 ≤ (R.map π).card := by
      have h𝓜sum_card : 𝓜.sum.card = j * m :=
        (multiset_card_sum fun U hU ↦ (h𝓜 U hU).1).trans (by rw [h𝓜c])
      have hsc : j * m + R.card = 2 * (m * k) - 2 := by
        rw [← h𝓜sum_card, ← Multiset.card_add, hsum, hs]
      have hj_mul : (j + 3) * m ≤ 2 * (m * k) :=
        (Nat.mul_le_mul_right m (by omega : j + 3 ≤ 2 * k)).trans_eq (by ring)
      have h3m : 3 * m = m + m + m := by ring
      rw [add_mul, h3m] at hj_mul
      rw [Multiset.card_map]
      omega
    have : NeZero m := ⟨by omega⟩
    rcases ZMod.erdos_ginzburg_ziv_multiset (R.map π) hRcard with ⟨U', hU'R, hU'c, hU'sum⟩
    rcases exists_le_of_le_map π hU'R with ⟨U, hUR, rfl⟩
    rcases Multiset.le_iff_exists_add.mp hUR with ⟨R', rfl⟩
    refine ⟨U ::ₘ 𝓜, R', by simp [h𝓜c], ?_, ?_⟩
    · rw [Multiset.sum_cons, ← hsum]; ac_rfl
    · intro V hV
      rcases Multiset.mem_cons.mp hV with rfl | hV
      · exact ⟨by simpa using hU'c, by simpa [π, map_multiset_sum] using hU'sum⟩
      · exact h𝓜 V hV

private lemma no_zero_sum_block_quotients {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    {s : Multiset (ZMod (m * k))} (hno : ¬ ∃ t ≤ s, t.card = m * k ∧ t.sum = 0)
    {𝓜 : Multiset (Multiset (ZMod (m * k)))} (h𝓜le : 𝓜.sum ≤ s)
    (h𝓜 : ∀ U ∈ 𝓜, U.card = m ∧ ZMod.castHom ⟨k, rfl⟩ (ZMod m) U.sum = 0) :
    ¬ ∃ w ≤ 𝓜.map (fun U ↦ ((U.sum.val / m : ℕ) : ZMod k)), w.card = k ∧ w.sum = 0 := by
  have _ : NeZero k := ⟨by omega⟩
  let q : Multiset (ZMod (m * k)) → ZMod k := fun U ↦ ((U.sum.val / m : ℕ) : ZMod k)
  rintro ⟨w, hw_le, hw_card, hw_sum⟩
  rcases exists_le_of_le_map q hw_le with ⟨𝓑, h𝓑_le, rfl⟩
  have h𝓑_card : 𝓑.card = k := by simpa using hw_card
  have h𝓑_mem : ∀ U ∈ 𝓑, U.card = m ∧ ZMod.castHom ⟨k, rfl⟩ (ZMod m) U.sum = 0 :=
    fun U hU ↦ h𝓜 U (Multiset.mem_of_le h𝓑_le hU)
  refine hno ⟨𝓑.sum, ?_, ?_, ?_⟩
  · rcases Multiset.le_iff_exists_add.mp h𝓑_le with ⟨𝓒, rfl⟩
    rw [Multiset.sum_add] at h𝓜le
    exact le_self_add.trans h𝓜le
  · rw [multiset_card_sum (fun U hU ↦ (h𝓑_mem U hU).1), h𝓑_card, mul_comm]
  · rw [multiset_sum_sum]
    have hmap_eq : 𝓑.map Multiset.sum = 𝓑.map (fun U ↦ zmodScaleHom m k (q U)) :=
      Multiset.map_congr rfl fun U hU ↦
        (zmodScaleHom_div (by omega) (by omega) (h𝓑_mem U hU).2).symm
    have hcomp : 𝓑.map (fun U ↦ zmodScaleHom m k (q U)) = (𝓑.map q).map (zmodScaleHom m k) :=
      (Multiset.map_map (zmodScaleHom m k) q 𝓑).symm
    rw [hmap_eq, hcomp, ← map_multiset_sum, hw_sum, map_zero]

private lemma eq_of_update_replicate_pair {k : ℕ} (hk : 2 ≤ k) {w₀ : Multiset (ZMod k)}
    {c d u v u' v' : ZMod k}
    (huv : IsUnit (u - v)) (hu'v' : IsUnit (u' - v'))
    (hc : c ::ₘ w₀ = Multiset.replicate (k - 1) u + Multiset.replicate (k - 1) v)
    (hd : d ::ₘ w₀ = Multiset.replicate (k - 1) u' + Multiset.replicate (k - 1) v') :
    d = c := by
  have huv_ne : u ≠ v := sub_ne_zero.mp (isUnit_ne_zero_of_two_le hk huv)
  have hu'v'_ne : u' ≠ v' := sub_ne_zero.mp (isUnit_ne_zero_of_two_le hk hu'v')
  have hc_mem : c ∈ Multiset.replicate (k - 1) u + Multiset.replicate (k - 1) v :=
    hc ▸ Multiset.mem_cons_self c w₀
  have hc_uv : c = u ∨ c = v := by
    rcases Multiset.mem_add.mp hc_mem with h | h
    · exact Or.inl (Multiset.eq_of_mem_replicate h)
    · exact Or.inr (Multiset.eq_of_mem_replicate h)
  suffices ∀ x y : ZMod k, x ≠ y →
      c = x → c ::ₘ w₀ = Multiset.replicate (k - 1) x + Multiset.replicate (k - 1) y → d = c by
    rcases hc_uv with hcu | hcv
    · exact this u v huv_ne hcu hc
    · exact this v u huv_ne.symm hcv (by rwa [add_comm] at hc)
  intro x y hxy hcx hcxy
  subst hcx
  rcases eq_or_lt_of_le hk with hk2 | hk3
  · subst hk2
    have hw₀ : w₀ = {y} := (Multiset.cons_inj_right c).mp (by simpa [Multiset.cons_add] using hcxy)
    have hdy : d ≠ y := by
      rintro rfl
      rw [hw₀] at hd
      have hu'_mem : u' ∈ (d ::ₘ {d} : Multiset (ZMod 2)) :=
        hd ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by decide, rfl⟩))
      have hv'_mem : v' ∈ (d ::ₘ {d} : Multiset (ZMod 2)) :=
        hd ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by decide, rfl⟩))
      have hu'd : u' = d := by simpa using hu'_mem
      have hv'd : v' = d := by simpa using hv'_mem
      exact hu'v'_ne (hu'd.trans hv'd.symm)
    have hc_lt := c.val_lt; have hd_lt := d.val_lt; have hy_lt := y.val_lt
    have hcy : c.val ≠ y.val := fun h ↦ hxy (ZMod.val_injective 2 h)
    have hdy' : d.val ≠ y.val := fun h ↦ hdy (ZMod.val_injective 2 h)
    exact ZMod.val_injective 2 (by omega)
  · by_contra hdc
    have hcnt_w₀ : w₀.count c = k - 2 := by
      have h1 := congrArg (fun m ↦ m.count c) hcxy
      rw [Multiset.count_cons_self, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero.mpr (fun hm ↦ hxy (Multiset.eq_of_mem_replicate hm)), add_zero] at h1
      omega
    have hcnt_d : (d ::ₘ w₀).count c = k - 2 := by
      rw [Multiset.count_cons_of_ne (Ne.symm hdc), hcnt_w₀]
    have hcnt_rhs :
        (Multiset.replicate (k - 1) u' + Multiset.replicate (k - 1) v').count c = k - 1 ∨
          (Multiset.replicate (k - 1) u' + Multiset.replicate (k - 1) v').count c = 0 := by
      rw [Multiset.count_add]
      by_cases hcu' : c = u'
      · subst hcu'
        left
        rw [Multiset.count_replicate_self,
          Multiset.count_eq_zero.mpr (fun hm ↦ hu'v'_ne (Multiset.eq_of_mem_replicate hm)),
          add_zero]
      · by_cases hcv' : c = v'
        · subst hcv'
          left
          rw [Multiset.count_replicate_self,
            Multiset.count_eq_zero.mpr (fun hm ↦ hu'v'_ne (Multiset.eq_of_mem_replicate hm).symm),
            zero_add]
        · right
          rw [Multiset.count_eq_zero.mpr (fun hm ↦ hcu' (Multiset.eq_of_mem_replicate hm)),
            Multiset.count_eq_zero.mpr (fun hm ↦ hcv' (Multiset.eq_of_mem_replicate hm)), add_zero]
    rw [hd] at hcnt_d
    rcases hcnt_rhs with h | h <;> omega

private lemma zmod_composite_fiber_and_swap {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (ih_k : ∀ s : Multiset (ZMod k), s.card = 2 * k - 2 →
      (¬ ∃ t ≤ s, t.card = k ∧ t.sum = 0) →
      ∃ a b : ZMod k, IsUnit (a - b) ∧
        s = Multiset.replicate (k - 1) a + Multiset.replicate (k - 1) b)
    {s R : Multiset (ZMod (m * k))} {𝓜 : Multiset (Multiset (ZMod (m * k)))}
    (hno : ¬ ∃ t ≤ s, t.card = m * k ∧ t.sum = 0)
    (h𝓜c : 𝓜.card = 2 * k - 2) (hsum : 𝓜.sum + R = s)
    (h𝓜 : ∀ U ∈ 𝓜, U.card = m ∧ ZMod.castHom ⟨k, rfl⟩ (ZMod m) U.sum = 0)
    (hno_2k_sub_1 : ¬ ∃ 𝓝 : Multiset (Multiset (ZMod (m * k))),
      𝓝.card = 2 * k - 1 ∧ 𝓝.sum ≤ s ∧
      ∀ U ∈ 𝓝, U.card = m ∧ ZMod.castHom ⟨k, rfl⟩ (ZMod m) U.sum = 0)
    {a₀ b₀ : ZMod m} (hab₀ : IsUnit (a₀ - b₀))
    (hR_map : R.map (ZMod.castHom ⟨k, rfl⟩ (ZMod m)).toAddMonoidHom =
      Multiset.replicate (m - 1) a₀ + Multiset.replicate (m - 1) b₀) :
    (∀ U ∈ 𝓜,
      U.map (ZMod.castHom ⟨k, rfl⟩ (ZMod m)).toAddMonoidHom = Multiset.replicate m a₀ ∨
        U.map (ZMod.castHom ⟨k, rfl⟩ (ZMod m)).toAddMonoidHom = Multiset.replicate m b₀) ∧
    (∀ U ∈ 𝓜, ∀ x ∈ U, ∀ y ∈ R,
      ZMod.castHom ⟨k, rfl⟩ (ZMod m) x = ZMod.castHom ⟨k, rfl⟩ (ZMod m) y → x = y) := by
  classical
  have _ : NeZero m := ⟨by omega⟩
  have _ : NeZero k := ⟨by omega⟩
  let π : ZMod (m * k) →+ ZMod m := (ZMod.castHom ⟨k, rfl⟩ (ZMod m)).toAddMonoidHom
  let q : Multiset (ZMod (m * k)) → ZMod k := fun U ↦ ((U.sum.val / m : ℕ) : ZMod k)
  refine ⟨fun U hU ↦ ?_, fun U hU x hx y hy hπxy ↦ ?_⟩
  · refine zmod_eq_replicate_of_no_two_mul_zero_sum hm (by simpa using (h𝓜 U hU).1)
      (by simpa [π, map_multiset_sum] using (h𝓜 U hU).2) hab₀ ?_
    rintro ⟨Z', hZ'le, hZ'card, hZ'sum⟩
    rw [← hR_map, ← Multiset.map_add] at hZ'le
    rcases exists_le_of_le_map π hZ'le with ⟨Z, hZle, rfl⟩
    have hZcard : Z.card = 2 * m := by simpa using hZ'card
    rcases ZMod.erdos_ginzburg_ziv_multiset (Z.map π) (by rw [Multiset.card_map, hZcard]; omega)
      with ⟨V₁', hV₁'le, hV₁'c, hV₁'sum⟩
    rcases exists_le_of_le_map π hV₁'le with ⟨V₁, hV₁Z, rfl⟩
    rcases Multiset.le_iff_exists_add.mp hV₁Z with ⟨V₂, hZ_eq⟩
    have hV₁c : V₁.card = m := by simpa using hV₁'c
    have hV₂c : V₂.card = m := by rw [hZ_eq, Multiset.card_add, hV₁c] at hZcard; omega
    have hV₂sum : (V₂.map π).sum = 0 := by
      rw [hZ_eq, Multiset.map_add, Multiset.sum_add, hV₁'sum, zero_add] at hZ'sum
      exact hZ'sum
    rcases Multiset.exists_cons_of_mem hU with ⟨𝓜₀, h𝓜₀⟩
    refine hno_2k_sub_1 ⟨V₁ ::ₘ V₂ ::ₘ 𝓜₀, ?_, ?_, ?_⟩
    · rw [h𝓜₀, Multiset.card_cons] at h𝓜c
      rw [Multiset.card_cons, Multiset.card_cons]; omega
    · rw [Multiset.sum_cons, Multiset.sum_cons, ← add_assoc, ← hZ_eq, ← hsum, h𝓜₀,
        Multiset.sum_cons]
      have heq : U + 𝓜₀.sum + R = (U + R) + 𝓜₀.sum := by ac_rfl
      rw [heq]; exact add_le_add hZle le_rfl
    · intro W hW
      simp only [Multiset.mem_cons] at hW
      rcases hW with rfl | rfl | hW
      · exact ⟨hV₁c, by simpa [π, map_multiset_sum] using hV₁'sum⟩
      · exact ⟨hV₂c, by simpa [π, map_multiset_sum] using hV₂sum⟩
      · exact h𝓜 W (h𝓜₀ ▸ Multiset.mem_cons_of_mem hW)
  · rcases Multiset.exists_cons_of_mem hU with ⟨𝓜₀, h𝓜₀⟩
    rcases Multiset.exists_cons_of_mem hx with ⟨U₀, hU₀⟩
    rcases Multiset.exists_cons_of_mem hy with ⟨R₀, hR₀⟩
    let U' : Multiset (ZMod (m * k)) := y ::ₘ U₀
    let 𝓜' : Multiset (Multiset (ZMod (m * k))) := U' ::ₘ 𝓜₀
    have hU'c : U'.card = m := by simpa [U', hU₀] using (h𝓜 U hU).1
    have hU'π : ZMod.castHom ⟨k, rfl⟩ (ZMod m) U'.sum = 0 := by
      have hUπ : π U.sum = 0 := (h𝓜 U hU).2
      rw [hU₀, Multiset.sum_cons, map_add] at hUπ
      simpa [U', π, Multiset.sum_cons, map_add, hπxy] using hUπ
    have h𝓜'le : 𝓜'.sum ≤ s := by
      have heq : 𝓜'.sum + (x ::ₘ R₀) = s := by
        rw [← hsum, h𝓜₀, hU₀, hR₀]
        simp only [𝓜', U', Multiset.sum_cons]
        simp only [← Multiset.singleton_add]
        ac_rfl
      exact heq ▸ le_self_add
    have h𝓜'_mem : ∀ W ∈ 𝓜', W.card = m ∧ ZMod.castHom ⟨k, rfl⟩ (ZMod m) W.sum = 0 := by
      intro W hW
      rcases Multiset.mem_cons.mp hW with rfl | hW
      · exact ⟨hU'c, hU'π⟩
      · exact h𝓜 W (h𝓜₀ ▸ Multiset.mem_cons_of_mem hW)
    have h𝓜le : 𝓜.sum ≤ s := hsum ▸ le_self_add
    rcases ih_k (𝓜.map q) (by simp [h𝓜c]) (no_zero_sum_block_quotients hm hk hno h𝓜le h𝓜) with
      ⟨u, v, huv, hw⟩
    rcases ih_k (𝓜'.map q) (by rw [Multiset.card_map, Multiset.card_cons]; simpa [h𝓜₀] using h𝓜c)
      (no_zero_sum_block_quotients hm hk hno h𝓜'le h𝓜'_mem) with ⟨u', v', hu'v', hw'⟩
    rw [h𝓜₀, Multiset.map_cons] at hw
    simp only [𝓜', Multiset.map_cons] at hw'
    have hq_eq : q U' = q U := eq_of_update_replicate_pair hk huv hu'v' hw hw'
    have hsum_eq : U'.sum = U.sum := by
      rw [← zmodScaleHom_div (by omega) (by omega) hU'π,
        ← zmodScaleHom_div (by omega) (by omega) (h𝓜 U hU).2]
      exact congrArg (zmodScaleHom m k) hq_eq
    rw [hU₀, Multiset.sum_cons] at hsum_eq
    simpa [U'] using hsum_eq.symm

private lemma zmod_inverse_egz_composite {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (ih_m : ∀ s : Multiset (ZMod m), s.card = 2 * m - 2 →
      (¬ ∃ t ≤ s, t.card = m ∧ t.sum = 0) →
      ∃ a b : ZMod m, IsUnit (a - b) ∧
        s = Multiset.replicate (m - 1) a + Multiset.replicate (m - 1) b)
    (ih_k : ∀ s : Multiset (ZMod k), s.card = 2 * k - 2 →
      (¬ ∃ t ≤ s, t.card = k ∧ t.sum = 0) →
      ∃ a b : ZMod k, IsUnit (a - b) ∧
        s = Multiset.replicate (k - 1) a + Multiset.replicate (k - 1) b)
    {s : Multiset (ZMod (m * k))} (hs : s.card = 2 * (m * k) - 2)
    (hno : ¬ ∃ t ≤ s, t.card = m * k ∧ t.sum = 0) :
    ∃ a b : ZMod (m * k), IsUnit (a - b) ∧
      s = Multiset.replicate (m * k - 1) a + Multiset.replicate (m * k - 1) b := by
  classical
  have _ : NeZero m := ⟨by omega⟩
  have _ : NeZero k := ⟨by omega⟩
  let π : ZMod (m * k) →+ ZMod m := (ZMod.castHom ⟨k, rfl⟩ (ZMod m)).toAddMonoidHom
  let q : Multiset (ZMod (m * k)) → ZMod k := fun U ↦ ((U.sum.val / m : ℕ) : ZMod k)
  rcases extract_ker_blocks hm hs (2 * k - 2) le_rfl with ⟨𝓜, R, h𝓜c, hsum, h𝓜⟩
  have hno_2k_sub_1 : ¬ ∃ 𝓝 : Multiset (Multiset (ZMod (m * k))),
      𝓝.card = 2 * k - 1 ∧ 𝓝.sum ≤ s ∧
      ∀ U ∈ 𝓝, U.card = m ∧ ZMod.castHom ⟨k, rfl⟩ (ZMod m) U.sum = 0 := by
    rintro ⟨𝓝, h𝓝c, h𝓝le, h𝓝⟩
    have hw_card : 2 * k - 1 ≤ (𝓝.map q).card := by simp [h𝓝c]
    rcases ZMod.erdos_ginzburg_ziv_multiset (𝓝.map q) hw_card with ⟨w, hw_le, hw_c, hw_sum⟩
    exact no_zero_sum_block_quotients hm hk hno h𝓝le h𝓝 ⟨w, hw_le, hw_c, hw_sum⟩
  have hR_card : R.card = 2 * m - 2 := by
    have h1 : 𝓜.sum.card = (2 * k - 2) * m := by
      rw [multiset_card_sum fun U hU ↦ (h𝓜 U hU).1, h𝓜c]
    have h2 : (2 * k - 2) * m + R.card = 2 * (m * k) - 2 := by
      rw [← h1, ← Multiset.card_add, hsum, hs]
    have h2m : 2 * m ≤ 2 * k * m := Nat.mul_le_mul_right m (by omega : 2 ≤ 2 * k)
    have hkm : 2 * k * m = 2 * (m * k) := by ring
    rw [Nat.sub_mul, hkm] at h2
    rw [hkm] at h2m
    omega
  have hR_no : ¬ ∃ t' ≤ R.map π, t'.card = m ∧ t'.sum = 0 := by
    rintro ⟨t', ht'R, ht'c, ht'sum⟩
    rcases exists_le_of_le_map π ht'R with ⟨U₀, hU₀R, rfl⟩
    refine hno_2k_sub_1 ⟨U₀ ::ₘ 𝓜, by rw [Multiset.card_cons, h𝓜c]; omega, ?_, ?_⟩
    · rw [Multiset.sum_cons, ← hsum, add_comm]
      exact add_le_add le_rfl hU₀R
    · intro V hV
      rcases Multiset.mem_cons.mp hV with rfl | hV
      · exact ⟨by simpa using ht'c, by simpa [π, map_multiset_sum] using ht'sum⟩
      · exact h𝓜 V hV
  rcases ih_m (R.map π) (by simpa using hR_card) hR_no with ⟨a₀, b₀, hab₀, hR_map⟩
  have hab₀_ne : a₀ ≠ b₀ := sub_ne_zero.mp (isUnit_ne_zero_of_two_le hm hab₀)
  obtain ⟨hU_fiber, hswap⟩ :=
    zmod_composite_fiber_and_swap hm hk ih_k hno h𝓜c hsum h𝓜 hno_2k_sub_1 hab₀ hR_map
  have hra_mem : a₀ ∈ R.map π := by
    rw [hR_map]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  have hrb_mem : b₀ ∈ R.map π := by
    rw [hR_map]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  rcases Multiset.mem_map.mp hra_mem with ⟨ra, hraR, hraπ⟩
  rcases Multiset.mem_map.mp hrb_mem with ⟨rb, hrbR, hrbπ⟩
  have hU_const : ∀ U ∈ 𝓜, U = Multiset.replicate m ra ∨ U = Multiset.replicate m rb := by
    intro U hU
    rcases hU_fiber U hU with hUa | hUb
    · left
      refine Multiset.eq_replicate.mpr ⟨(h𝓜 U hU).1, fun x hx ↦ hswap U hU x hx ra hraR ?_⟩
      have hxπ : π x ∈ U.map π := Multiset.mem_map_of_mem π hx
      rw [hUa] at hxπ
      exact (Multiset.eq_of_mem_replicate hxπ).trans hraπ.symm
    · right
      refine Multiset.eq_replicate.mpr ⟨(h𝓜 U hU).1, fun x hx ↦ hswap U hU x hx rb hrbR ?_⟩
      have hxπ : π x ∈ U.map π := Multiset.mem_map_of_mem π hx
      rw [hUb] at hxπ
      exact (Multiset.eq_of_mem_replicate hxπ).trans hrbπ.symm
  rcases eq_replicate_add_replicate_of_mem_pair hU_const with ⟨ca, cb, h𝓜_eq⟩
  have hcab : ca + cb = 2 * k - 2 := by simpa [h𝓜_eq] using h𝓜c
  rcases ih_k (𝓜.map q) (by simp [h𝓜c])
    (no_zero_sum_block_quotients hm hk hno (hsum ▸ le_self_add) h𝓜) with ⟨u, v, huv, hw⟩
  have huv_ne : u ≠ v := sub_ne_zero.mp (isUnit_ne_zero_of_two_le hk huv)
  let ua : ZMod k := q (Multiset.replicate m ra)
  let ub : ZMod k := q (Multiset.replicate m rb)
  have hw_ab : Multiset.replicate ca ua + Multiset.replicate cb ub =
      Multiset.replicate (k - 1) u + Multiset.replicate (k - 1) v := by
    simpa [h𝓜_eq, ua, ub, Multiset.map_add, Multiset.map_replicate] using hw
  have huab_ne : ua ≠ ub := by
    intro heq
    have hrep : Multiset.replicate (ca + cb) ua =
        Multiset.replicate (k - 1) u + Multiset.replicate (k - 1) v := by
      simpa [heq, Multiset.replicate_add] using hw_ab
    have hu_eq : u = ua := Multiset.eq_of_mem_replicate (by
      rw [hrep]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
    have hv_eq : v = ua := Multiset.eq_of_mem_replicate (by
      rw [hrep]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
    exact huv_ne (hu_eq.trans hv_eq.symm)
  have hca_pos : 0 < ca := by
    by_contra hca0
    have hca0' : ca = 0 := by omega
    subst hca0'
    simp only [Multiset.replicate_zero, zero_add] at hw_ab
    have hu_eq : u = ub := Multiset.eq_of_mem_replicate (by
      rw [hw_ab]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
    have hv_eq : v = ub := Multiset.eq_of_mem_replicate (by
      rw [hw_ab]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
    exact huv_ne (hu_eq.trans hv_eq.symm)
  have hca_eq : ca = k - 1 := by
    have hua_mem : ua ∈ Multiset.replicate (k - 1) u + Multiset.replicate (k - 1) v := by
      rw [← hw_ab]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hca_pos.ne', rfl⟩))
    have hcnt := congrArg (fun t ↦ t.count ua) hw_ab
    rw [Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero.mpr (fun hm ↦ huab_ne (Multiset.eq_of_mem_replicate hm)),
      add_zero, Multiset.count_add] at hcnt
    rcases Multiset.mem_add.mp hua_mem with h | h
    · obtain rfl := Multiset.eq_of_mem_replicate h
      rwa [Multiset.count_replicate_self,
        Multiset.count_eq_zero.mpr (fun hm ↦ huv_ne (Multiset.eq_of_mem_replicate hm)), add_zero]
        at hcnt
    · obtain rfl := Multiset.eq_of_mem_replicate h
      rwa [Multiset.count_replicate_self,
        Multiset.count_eq_zero.mpr (fun hm ↦ huv_ne (Multiset.eq_of_mem_replicate hm).symm),
        zero_add] at hcnt
  have hcb_eq : cb = k - 1 := by omega
  have hmem_ra_𝓜 : Multiset.replicate m ra ∈ 𝓜 := by
    rw [h𝓜_eq, hca_eq]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  have hmem_rb_𝓜 : Multiset.replicate m rb ∈ 𝓜 := by
    rw [h𝓜_eq, hcb_eq]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  have hR_all : ∀ y ∈ R, y = ra ∨ y = rb := by
    intro y hy
    have hyπ : π y ∈ R.map π := Multiset.mem_map_of_mem π hy
    rw [hR_map] at hyπ
    rcases Multiset.mem_add.mp hyπ with hya | hyb
    · left
      exact (hswap (Multiset.replicate m ra) hmem_ra_𝓜 ra
        (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩) y hy
        (hraπ.trans (Multiset.eq_of_mem_replicate hya).symm)).symm
    · right
      exact (hswap (Multiset.replicate m rb) hmem_rb_𝓜 rb
        (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩) y hy
        (hrbπ.trans (Multiset.eq_of_mem_replicate hyb).symm)).symm
  rcases eq_replicate_add_replicate_of_mem_pair hR_all with ⟨ia, ib, hR_eq⟩
  have hiab : ia + ib = 2 * m - 2 := by simpa [hR_eq] using hR_card
  have hia_eq : ia = m - 1 := by
    have hmap_cnt := congrArg (fun t ↦ (t.map π).count a₀) hR_eq
    rw [hR_map, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate, hraπ, hrbπ,
      Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero.mpr (fun hm ↦ hab₀_ne (Multiset.eq_of_mem_replicate hm)),
      add_zero, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero.mpr (fun hm ↦ hab₀_ne (Multiset.eq_of_mem_replicate hm)),
      add_zero] at hmap_cnt
    exact hmap_cnt.symm
  have hib_eq : ib = m - 1 := by omega
  have hs_rep : s = Multiset.replicate (m * k - 1) ra + Multiset.replicate (m * k - 1) rb := by
    have hlen : (k - 1) * m + (m - 1) = m * k - 1 := by
      have hle : m ≤ k * m := le_mul_of_one_le_left (Nat.zero_le m) (by omega)
      have hkm : k * m = m * k := mul_comm k m
      rw [Nat.sub_mul, one_mul, hkm]
      rw [hkm] at hle
      omega
    rw [← hsum, h𝓜_eq, hca_eq, hcb_eq, hR_eq, hia_eq, hib_eq, Multiset.sum_add,
      sum_replicate_replicate, sum_replicate_replicate]
    calc
      (Multiset.replicate ((k - 1) * m) ra + Multiset.replicate ((k - 1) * m) rb) +
          (Multiset.replicate (m - 1) ra + Multiset.replicate (m - 1) rb)
          = (Multiset.replicate ((k - 1) * m) ra + Multiset.replicate (m - 1) ra) +
            (Multiset.replicate ((k - 1) * m) rb + Multiset.replicate (m - 1) rb) := by ac_rfl
      _ = Multiset.replicate ((k - 1) * m + (m - 1)) ra +
            Multiset.replicate ((k - 1) * m + (m - 1)) rb := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add]
      _ = Multiset.replicate (m * k - 1) ra + Multiset.replicate (m * k - 1) rb := by rw [hlen]
  refine ⟨ra, rb, isUnit_sub_of_no_zero_sum (by nlinarith) (hs_rep ▸ hno), hs_rep⟩

end CompositeCase

namespace ZMod

/-- **Additive inverse Erdős–Ginzburg–Ziv theorem**: for `2 ≤ n`, a multiset `s` over `ZMod n` of
cardinality `2 * n - 2` contains no zero-sum submultiset of cardinality `n` if and only if
`s = replicate (n - 1) a + replicate (n - 1) b` for some `a, b : ZMod n` such that `a - b` is a
unit in `ZMod n`. -/
theorem not_exists_submultiset_card_sum_eq_zero_iff {n : ℕ} (hn : 2 ≤ n)
    {s : Multiset (ZMod n)} (hs : s.card = 2 * n - 2) :
    (¬ ∃ t ≤ s, t.card = n ∧ t.sum = 0) ↔
      ∃ a b : ZMod n, IsUnit (a - b) ∧
        s = Multiset.replicate (n - 1) a + Multiset.replicate (n - 1) b := by
  refine ⟨?_, ?_⟩
  · revert hn s
    exact Nat.prime_composite_induction
      (motive := fun m ↦ 2 ≤ m → ∀ {s : Multiset (ZMod m)}, s.card = 2 * m - 2 →
        (¬ ∃ t ≤ s, t.card = m ∧ t.sum = 0) →
        ∃ a b : ZMod m, IsUnit (a - b) ∧
          s = Multiset.replicate (m - 1) a + Multiset.replicate (m - 1) b)
      (by omega) (by omega)
      (fun p hp _ _ hs hno ↦ zmod_inverse_egz_prime hp hs hno)
      (fun m hm ih_m k hk ih_k _ _ hs hno ↦
        zmod_inverse_egz_composite hm hk (fun _ ↦ ih_m hm) (fun _ ↦ ih_k hk) hs hno)
      n
  · rintro ⟨a, b, hab, rfl⟩
    exact not_zero_sum_replicate_pair hn hab

/-- **Additive inverse `2 * n`-zero-sum theorem**: for `2 ≤ n`, a multiset `s` over `ZMod n` of
cardinality `3 * n - 2` contains no zero-sum submultiset of cardinality `2 * n` if and only if
`s = replicate (2 * n - 1) a + replicate (n - 1) b` for some `a, b : ZMod n` such that `a - b` is a
unit in `ZMod n`. -/
theorem not_exists_submultiset_two_mul_card_sum_eq_zero_iff {n : ℕ} (hn : 2 ≤ n)
    {s : Multiset (ZMod n)} (hs : s.card = 3 * n - 2) :
    (¬ ∃ t ≤ s, t.card = 2 * n ∧ t.sum = 0) ↔
      ∃ a b : ZMod n, IsUnit (a - b) ∧
        s = Multiset.replicate (2 * n - 1) a + Multiset.replicate (n - 1) b := by
  refine ⟨fun hno ↦ ?_, ?_⟩
  · have _ : NeZero n := ⟨by omega⟩
    rcases ZMod.erdos_ginzburg_ziv_multiset s (by omega) with ⟨U, hUs, hUc, hUsum⟩
    rcases Multiset.le_iff_exists_add.mp hUs with ⟨R, rfl⟩
    have hRc : R.card = 2 * n - 2 := by
      rw [Multiset.card_add, hUc] at hs; omega
    have hRno : ¬ ∃ V ≤ R, V.card = n ∧ V.sum = 0 := by
      rintro ⟨V, hVR, hVc, hVsum⟩
      exact hno ⟨U + V, add_le_add le_rfl hVR, by rw [Multiset.card_add, hUc, hVc]; ring,
        by rw [Multiset.sum_add, hUsum, hVsum, add_zero]⟩
    rcases (not_exists_submultiset_card_sum_eq_zero_iff hn hRc).mp hRno with ⟨a, b, hab, hR_eq⟩
    have hno' : ¬ ∃ Z ≤ U + (Multiset.replicate (n - 1) a + Multiset.replicate (n - 1) b),
        Z.card = 2 * n ∧ Z.sum = 0 := by rwa [← hR_eq]
    have hlen : n + (n - 1) = 2 * n - 1 := by omega
    rcases zmod_eq_replicate_of_no_two_mul_zero_sum hn hUc hUsum hab hno' with hUa | hUb
    · refine ⟨a, b, hab, ?_⟩
      rw [hUa, hR_eq, ← add_assoc, ← Multiset.replicate_add, hlen]
    · refine ⟨b, a, by simpa using hab.neg, ?_⟩
      calc
        U + R = Multiset.replicate n b +
            (Multiset.replicate (n - 1) a + Multiset.replicate (n - 1) b) := by rw [hUb, hR_eq]
        _ = (Multiset.replicate n b + Multiset.replicate (n - 1) b) +
            Multiset.replicate (n - 1) a := by ac_rfl
        _ = Multiset.replicate (2 * n - 1) b + Multiset.replicate (n - 1) a := by
          rw [← Multiset.replicate_add, hlen]
  · rintro ⟨a, b, hab, rfl⟩
    exact not_two_mul_zero_sum_replicate_pair hn hab

end ZMod

namespace Multiset

section CyclicInverseBridge

private lemma multiset_prod_map_ofAdd {n : ℕ} (t : Multiset (ZMod n)) :
    (t.map Multiplicative.ofAdd).prod = Multiplicative.ofAdd t.sum := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons x tl ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.sum_cons, ofAdd_add]

private lemma hasProdOneSubseq_multiplicative_iff {n k : ℕ} (s : Multiset (ZMod n)) :
    (s.map Multiplicative.ofAdd).HasProdOneSubseq k ↔ ∃ t ≤ s, t.card = k ∧ t.sum = 0 := by
  rw [hasProdOneSubseq_iff_exists_prod_eq_one]
  constructor
  · rintro ⟨T, hTs, hTc, hT1⟩
    rcases exists_le_of_le_map Multiplicative.ofAdd hTs with ⟨t, hts, rfl⟩
    rw [multiset_prod_map_ofAdd] at hT1
    exact ⟨t, hts, by simpa using hTc, Multiplicative.ofAdd.injective hT1⟩
  · rintro ⟨t, hts, htc, htsum⟩
    exact ⟨t.map Multiplicative.ofAdd, map_le_map hts, by simpa using htc,
      by rw [multiset_prod_map_ofAdd, htsum, ofAdd_zero]⟩

private lemma isUnit_intCast_sub_iff_gcd_eq_one {n : ℕ} (t₁ t₂ : ℤ) :
    IsUnit (((t₁ : ZMod n) - (t₂ : ZMod n))) ↔ Int.gcd (t₁ - t₂) n = 1 := by
  rw [← Int.cast_sub, ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm,
    Int.isCoprime_iff_gcd_eq_one]

private lemma zpowers_ofAdd_one_zmod4 :
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 4)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  refine ⟨(Multiplicative.toAdd x).val, ?_⟩
  change Multiplicative.ofAdd ((Multiplicative.toAdd x).val • (1 : ZMod 4)) = x
  simp

private lemma not_hasProdOneSubseq_iff_of_zmod_inv {G : Type*} [Group G] [IsCyclic G]
    (hG : 2 ≤ Nat.card G) {k c₁ c₂ : ℕ} {S : Multiset G} (hS : S.card = c₁ + c₂)
    (hzmod : ∀ {s : Multiset (ZMod (Nat.card G))}, s.card = c₁ + c₂ →
      ((¬ ∃ t ≤ s, t.card = k ∧ t.sum = 0) ↔
        ∃ a b : ZMod (Nat.card G), IsUnit (a - b) ∧
          s = Multiset.replicate c₁ a + Multiset.replicate c₂ b)) :
    ¬ S.HasProdOneSubseq k ↔
      ∃ g : G, Subgroup.zpowers g = ⊤ ∧ ∃ t₁ t₂ : ℤ,
        Int.gcd (t₁ - t₂) (Nat.card G) = 1 ∧
        S = Multiset.replicate c₁ (g ^ t₁) + Multiset.replicate c₂ (g ^ t₂) := by
  set n := Nat.card G
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hnot
    obtain ⟨g, hg_top⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
    have hg : ∀ x : G, x ∈ Subgroup.zpowers g := (Subgroup.eq_top_iff' _).mp hg_top
    let e : Multiplicative (ZMod n) ≃* G := zmodMulEquivOfGenerator hg rfl
    let s : Multiset (ZMod n) := (S.map e.symm).map Multiplicative.toAdd
    have hs_map : s.map Multiplicative.ofAdd = S.map e.symm := by simp [s]
    have hno_s : ¬ ∃ t ≤ s, t.card = k ∧ t.sum = 0 := by
      rwa [← hasProdOneSubseq_multiplicative_iff, hs_map, hasProdOneSubseq_map_mulEquiv_iff]
    rcases (hzmod (by simpa [s] using hS)).mp hno_s with ⟨a, b, hab, hs_eq⟩
    refine ⟨g, hg_top, a.val, b.val, ?_, ?_⟩
    · rw [← isUnit_intCast_sub_iff_gcd_eq_one (n := n)]
      simpa using hab
    · have hS_back : (S.map e.symm).map e = S := by simp
      have ha_eq : e (Multiplicative.ofAdd a) = g ^ (a.val : ℤ) := by
        rw [← zmodMulEquivOfGenerator_apply_ofAdd_intCast hg rfl (a.val : ℤ)]
        simp [e]
      have hb_eq : e (Multiplicative.ofAdd b) = g ^ (b.val : ℤ) := by
        rw [← zmodMulEquivOfGenerator_apply_ofAdd_intCast hg rfl (b.val : ℤ)]
        simp [e]
      rw [← hS_back, ← hs_map, hs_eq]
      simp [Multiset.map_add, Multiset.map_replicate, ha_eq, hb_eq]
  · rintro ⟨g, hg_top, t₁, t₂, hgcd, rfl⟩
    have hg : ∀ x : G, x ∈ Subgroup.zpowers g := (Subgroup.eq_top_iff' _).mp hg_top
    let e : Multiplicative (ZMod n) ≃* G := zmodMulEquivOfGenerator hg rfl
    rw [← hasProdOneSubseq_map_mulEquiv_iff e.symm]
    let s : Multiset (ZMod n) :=
      Multiset.replicate c₁ (t₁ : ZMod n) + Multiset.replicate c₂ (t₂ : ZMod n)
    have he_symm : ∀ t : ℤ, e.symm (g ^ t) = Multiplicative.ofAdd (t : ZMod n) := fun t ↦
      e.symm_apply_eq.mpr (zmodMulEquivOfGenerator_apply_ofAdd_intCast hg rfl t).symm
    have hmap_eq :
        (Multiset.replicate c₁ (g ^ t₁) + Multiset.replicate c₂ (g ^ t₂)).map e.symm =
          s.map Multiplicative.ofAdd := by
      simp [s, Multiset.map_add, Multiset.map_replicate, he_symm]
    rw [hmap_eq, hasProdOneSubseq_multiplicative_iff]
    exact (hzmod (by simp [s])).mpr
      ⟨t₁, t₂, (isUnit_intCast_sub_iff_gcd_eq_one t₁ t₂).mpr hgcd, rfl⟩

end CyclicInverseBridge

/-- **Inverse Erdős–Ginzburg–Ziv theorem for finite cyclic groups**: let `G` be a cyclic group with
`2 ≤ Nat.card G` (so `G` is finite), and let `S : Multiset G` have cardinality
`2 * Nat.card G - 2`. Then `S` has no `Nat.card G`-product-one subsequence if and only if there
exist a generator `g` of `G` and integers `t₁, t₂` with `Int.gcd (t₁ - t₂) (Nat.card G) = 1` such
that `S = replicate (Nat.card G - 1) (g ^ t₁) + replicate (Nat.card G - 1) (g ^ t₂)`. -/
theorem not_hasProdOneSubseq_card_iff_of_isCyclic {G : Type*} [Group G] [IsCyclic G]
    (hG : 2 ≤ Nat.card G) {S : Multiset G} (hS : S.card = 2 * Nat.card G - 2) :
    ¬ S.HasProdOneSubseq (Nat.card G) ↔
      ∃ g : G, Subgroup.zpowers g = ⊤ ∧ ∃ t₁ t₂ : ℤ,
        Int.gcd (t₁ - t₂) (Nat.card G) = 1 ∧
        S = Multiset.replicate (Nat.card G - 1) (g ^ t₁) +
          Multiset.replicate (Nat.card G - 1) (g ^ t₂) :=
  not_hasProdOneSubseq_iff_of_zmod_inv hG (by omega) fun hs ↦
    ZMod.not_exists_submultiset_card_sum_eq_zero_iff hG (by omega)

/-- **Inverse `2 * |G|`-product-one theorem for finite cyclic groups**: let `G` be a cyclic group
with `2 ≤ Nat.card G` (so `G` is finite), and let `S : Multiset G` have cardinality
`3 * Nat.card G - 2`. Then `S` has no `(2 * Nat.card G)`-product-one subsequence if and only if
there exist a generator `g` of `G` and integers `t₁, t₂` with `Int.gcd (t₁ - t₂) (Nat.card G) = 1`
such that `S = replicate (2 * Nat.card G - 1) (g ^ t₁) + replicate (Nat.card G - 1) (g ^ t₂)`. -/
theorem not_hasProdOneSubseq_two_mul_card_iff_of_isCyclic {G : Type*} [Group G] [IsCyclic G]
    (hG : 2 ≤ Nat.card G) {S : Multiset G} (hS : S.card = 3 * Nat.card G - 2) :
    ¬ S.HasProdOneSubseq (2 * Nat.card G) ↔
      ∃ g : G, Subgroup.zpowers g = ⊤ ∧ ∃ t₁ t₂ : ℤ,
        Int.gcd (t₁ - t₂) (Nat.card G) = 1 ∧
        S = Multiset.replicate (2 * Nat.card G - 1) (g ^ t₁) +
          Multiset.replicate (Nat.card G - 1) (g ^ t₂) :=
  not_hasProdOneSubseq_iff_of_zmod_inv hG (by omega) fun hs ↦
    ZMod.not_exists_submultiset_two_mul_card_sum_eq_zero_iff hG (by omega)

/-- Non-vacuity extremal witness at length `6 = 2 * 4 - 2` on the composite cyclic group
`Multiplicative (ZMod 4)`. -/
theorem exists_extremal_prodOne_free_zmod4 :
    ∃ S : Multiset (Multiplicative (ZMod 4)),
      S.card = 6 ∧ ¬ S.HasProdOneSubseq (Nat.card (Multiplicative (ZMod 4))) := by
  have hcard : Nat.card (Multiplicative (ZMod 4)) = 4 := by simp
  let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  let S : Multiset (Multiplicative (ZMod 4)) :=
    replicate 3 (g ^ (1 : ℤ)) + replicate 3 (g ^ (0 : ℤ))
  have hS_card : S.card = 2 * Nat.card (Multiplicative (ZMod 4)) - 2 := by rw [hcard]; simp [S]
  refine ⟨S, by simp [S], ?_⟩
  rw [not_hasProdOneSubseq_card_iff_of_isCyclic (by omega) hS_card]
  exact ⟨g, zpowers_ofAdd_one_zmod4, 1, 0, by rw [hcard]; decide, by rw [hcard]⟩

/-- Non-vacuity extremal witness at length `10 = 3 * 4 - 2` on the composite cyclic group
`Multiplicative (ZMod 4)`. -/
theorem exists_extremal_two_mul_prodOne_free_zmod4 :
    ∃ S : Multiset (Multiplicative (ZMod 4)),
      S.card = 10 ∧ ¬ S.HasProdOneSubseq (2 * Nat.card (Multiplicative (ZMod 4))) := by
  have hcard : Nat.card (Multiplicative (ZMod 4)) = 4 := by simp
  let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  let S : Multiset (Multiplicative (ZMod 4)) :=
    replicate 7 (g ^ (1 : ℤ)) + replicate 3 (g ^ (0 : ℤ))
  have hS_card : S.card = 3 * Nat.card (Multiplicative (ZMod 4)) - 2 := by rw [hcard]; simp [S]
  refine ⟨S, by simp [S], ?_⟩
  rw [not_hasProdOneSubseq_two_mul_card_iff_of_isCyclic (by omega) hS_card]
  exact ⟨g, zpowers_ofAdd_one_zmod4, 1, 0, by rw [hcard]; decide, by rw [hcard]⟩

end Multiset
