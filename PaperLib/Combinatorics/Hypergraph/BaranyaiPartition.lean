module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Partition.Finpartition

import TauCeti.Combinatorics.Network.Rounding

/-!
# Baranyai's Hypergraph Factorization Theorem

This module proves Baranyai's hypergraph factorization theorem and its regular `k`-uniform
factorization corollaries under standard Lean axioms via the Brouwer–Schrijver network-rounding
argument powered by `TauCeti.exists_integerRounding_mem_Icc` over `ℚ`.

Given a finite vertex type `V` of cardinality `v`, an edge size `k ≤ v`, and target class sizes
`c : Fin t → ℕ` summing to `v.choose k`, the complete `k`-uniform hypergraph on `V` can be
partitioned into `t` classes `P 0, ..., P (t - 1)` of sizes `c 0, ..., c (t - 1)` so that every
vertex `x : V` has degree either `⌊(c i * k) / v⌋` or `⌈(c i * k) / v⌉` in class `P i`. In
particular, when `0 < k ≤ v` and `g = Nat.gcd v k`, the `k`-element subsets of `V` partition
into `v.choose k / (v / g)` regular `(k / g)`-factors of size `v / g` (and into `1`-factors when
`k ∣ v`).

## Main declarations

- `Finset.eq_natDiv_or_ite_iff_floor_or_ceil`: equivalence between the natural-number division
  dichotomy and `Int.floor` / `Int.ceil` over any ordered floor field `R` (such as `ℚ` or `ℝ`).
- `Finset.exists_partition_powersetCard_of_sum_eq`: Baranyai's theorem for indexed families
  `P : Fin t → Finset (Finset V)` with natural-number degree bounds.
- `Finset.exists_partition_powersetCard_of_sum_eq_floor_ceil`: Baranyai's theorem with
  vertex-degree bounds expressed via `Int.floor` and `Int.ceil` over any ordered floor field `R`.
- `Finset.exists_finpartition_powersetCard_of_sum_eq`: `Finpartition` form of Baranyai's theorem
  when `∀ i, 0 < c i`, equipped with a part equivalence `P.parts ≃ Fin t`.
- `Finset.exists_finpartition_powersetCard_regular`: generalized regular factorization of the
  complete `k`-uniform hypergraph into `(k / Nat.gcd v k)`-factors of size `v / Nat.gcd v k`.
- `Finset.exists_finpartition_powersetCard_of_dvd`: Baranyai's `1`-factorization theorem when
  `k ∣ Fintype.card V`.
- `Finset.exists_oneFactorization_fin_four`, `Finset.exists_oneFactorization_fin_six`,
  `Finset.not_exists_oneFactorization_fin_five`, `Finset.exists_twoFactorization_fin_five`,
  `Finset.exists_partition_powersetCard_fin_four_irregular`: concrete `[Nontrivial]` positive,
  negative, and irregular witnesses on `Fin 4`, `Fin 5`, and `Fin 6`.

## References

* Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon Lee, *Achieving the Exactly Optimal Privacy-Utility
  Trade-Off With Low Communication Cost via Shared Randomness*, arXiv:2307.03962 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace Finset

/-! ### Brouwer–Schrijver network rounding machinery -/

private inductive BaranyaiNode (ℓ t : ℕ) : Type
  | sub : Finset (Fin ℓ) → BaranyaiNode ℓ t
  | col : Fin t → BaranyaiNode ℓ t
  | sink : BaranyaiNode ℓ t
  deriving DecidableEq

private def baranyaiNodeEquiv (ℓ t : ℕ) :
    BaranyaiNode ℓ t ≃ (Finset (Fin ℓ) ⊕ Fin t) ⊕ Unit where
  toFun
    | .sub A => Sum.inl (Sum.inl A)
    | .col i => Sum.inl (Sum.inr i)
    | .sink => Sum.inr ()
  invFun
    | Sum.inl (Sum.inl A) => .sub A
    | Sum.inl (Sum.inr i) => .col i
    | Sum.inr () => .sink
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨A | i⟩ | ⟨⟩) <;> rfl

private instance (ℓ t : ℕ) : Fintype (BaranyaiNode ℓ t) :=
  Fintype.ofEquiv _ (baranyaiNodeEquiv ℓ t).symm

private inductive BaranyaiArrow (ℓ t : ℕ) : BaranyaiNode ℓ t → BaranyaiNode ℓ t → Type
  | subCol (A : Finset (Fin ℓ)) (i : Fin t) : BaranyaiArrow ℓ t (.sub A) (.col i)
  | colSink (i : Fin t) : BaranyaiArrow ℓ t (.col i) .sink

private instance (ℓ t : ℕ) (u v : BaranyaiNode ℓ t) : Fintype (BaranyaiArrow ℓ t u v) :=
  match u, v with
  | .sub A, .col i =>
    { elems := {.subCol A i}, complete := fun e ↦ by cases e; exact mem_singleton_self _ }
  | .col i, .sink =>
    { elems := {.colSink i}, complete := fun e ↦ by cases e; exact mem_singleton_self _ }
  | .sub _, .sub _ => ⟨∅, fun e ↦ nomatch e⟩
  | .sub _, .sink => ⟨∅, fun e ↦ nomatch e⟩
  | .col _, .sub _ => ⟨∅, fun e ↦ nomatch e⟩
  | .col _, .col _ => ⟨∅, fun e ↦ nomatch e⟩
  | .sink, _ => ⟨∅, fun e ↦ nomatch e⟩

private lemma sum_baranyaiNode {ℓ t : ℕ} {K : Type*} [AddCommMonoid K]
    (g : BaranyaiNode ℓ t → K) :
    ∑ v : BaranyaiNode ℓ t, g v =
      (∑ A : Finset (Fin ℓ), g (.sub A) + ∑ i : Fin t, g (.col i)) + g .sink := by
  rw [Fintype.sum_equiv (baranyaiNodeEquiv ℓ t) g
    (fun x ↦ match x with
      | Sum.inl (Sum.inl A) => g (.sub A)
      | Sum.inl (Sum.inr i) => g (.col i)
      | Sum.inr () => g .sink)
    (fun v ↦ by cases v <;> rfl)]
  simp [Fintype.sum_sum_type, one_nsmul]

private def mkBaranyaiAssign {ℓ t : ℕ} {K : Type*}
    (u : Finset (Fin ℓ) → Fin t → K) (v : Fin t → K) :
    TauCeti.Assignment (BaranyaiArrow ℓ t) K
  | .sub A, .col i, _ => u A i
  | .col i, .sink, _ => v i

private lemma excessAt_baranyai_sub {ℓ t : ℕ} {K : Type*} [AddCommGroup K]
    (h : TauCeti.Assignment (BaranyaiArrow ℓ t) K) (A : Finset (Fin ℓ)) :
    TauCeti.excessAt h (.sub A) = - ∑ i : Fin t, h (BaranyaiArrow.subCol A i) := by
  rw [TauCeti.excessAt_def, sum_baranyaiNode, sum_baranyaiNode]
  have h0 : ∀ w, ∑ e : BaranyaiArrow ℓ t w (.sub A), h e = 0 := fun w ↦ by
    cases w <;> exact Finset.sum_eq_zero fun e _ ↦ nomatch e
  have h1 : ∀ B, ∑ e : BaranyaiArrow ℓ t (.sub A) (.sub B), h e = 0 := fun _ ↦
    Finset.sum_eq_zero fun e _ ↦ nomatch e
  have h2 : ∑ e : BaranyaiArrow ℓ t (.sub A) .sink, h e = 0 :=
    Finset.sum_eq_zero fun e _ ↦ nomatch e
  have h3 : ∀ i, ∑ e : BaranyaiArrow ℓ t (.sub A) (.col i), h e =
      h (BaranyaiArrow.subCol A i) := fun i ↦
    Fintype.sum_eq_single (BaranyaiArrow.subCol A i) fun e he ↦ by
      cases e; exact (he rfl).elim
  simp [h0, h1, h2, h3]

private lemma excessAt_baranyai_col {ℓ t : ℕ} {K : Type*} [AddCommGroup K]
    (h : TauCeti.Assignment (BaranyaiArrow ℓ t) K) (i : Fin t) :
    TauCeti.excessAt h (.col i) =
      (∑ A : Finset (Fin ℓ), h (BaranyaiArrow.subCol A i)) - h (BaranyaiArrow.colSink i) := by
  rw [TauCeti.excessAt_def, sum_baranyaiNode, sum_baranyaiNode]
  have h0 : ∀ A, ∑ e : BaranyaiArrow ℓ t (.sub A) (.col i), h e =
      h (BaranyaiArrow.subCol A i) := fun A ↦
    Fintype.sum_eq_single (BaranyaiArrow.subCol A i) fun e he ↦ by
      cases e; exact (he rfl).elim
  have h1 : ∀ j, ∑ e : BaranyaiArrow ℓ t (.col j) (.col i), h e = 0 := fun _ ↦
    Finset.sum_eq_zero fun e _ ↦ nomatch e
  have h2 : ∑ e : BaranyaiArrow ℓ t .sink (.col i), h e = 0 :=
    Finset.sum_eq_zero fun e _ ↦ nomatch e
  have h3 : ∀ w, w ≠ .sink → ∑ e : BaranyaiArrow ℓ t (.col i) w, h e = 0 := fun w hw ↦ by
    cases w
    · exact Finset.sum_eq_zero fun e _ ↦ nomatch e
    · exact Finset.sum_eq_zero fun e _ ↦ nomatch e
    · exact (hw rfl).elim
  have h4 : ∑ e : BaranyaiArrow ℓ t (.col i) .sink, h e =
      h (BaranyaiArrow.colSink i) :=
    Fintype.sum_eq_single (BaranyaiArrow.colSink i) fun e he ↦ by
      cases e; exact (he rfl).elim
  simp [h0, h1, h2, h3 (.sub _), h3 (.col _), h4]

private lemma excessAt_baranyai_sink {ℓ t : ℕ} {K : Type*} [AddCommGroup K]
    (h : TauCeti.Assignment (BaranyaiArrow ℓ t) K) :
    TauCeti.excessAt h .sink = ∑ i : Fin t, h (BaranyaiArrow.colSink i) := by
  rw [TauCeti.excessAt_def, sum_baranyaiNode, sum_baranyaiNode]
  have h0 : ∀ A, ∑ e : BaranyaiArrow ℓ t (.sub A) .sink, h e = 0 := fun _ ↦
    Finset.sum_eq_zero fun e _ ↦ nomatch e
  have h1 : ∀ i, ∑ e : BaranyaiArrow ℓ t (.col i) .sink, h e =
      h (BaranyaiArrow.colSink i) := fun i ↦
    Fintype.sum_eq_single (BaranyaiArrow.colSink i) fun e he ↦ by
      cases e; exact (he rfl).elim
  have h2 : ∑ e : BaranyaiArrow ℓ t .sink .sink, h e = 0 :=
    Finset.sum_eq_zero fun e _ ↦ nomatch e
  have h3 : ∀ w, ∑ e : BaranyaiArrow ℓ t .sink w, h e = 0 := fun w ↦ by
    cases w <;> exact Finset.sum_eq_zero fun e _ ↦ nomatch e
  simp [h0, h1, h2, h3]

/-! ### Splitting subsets of `Fin (ℓ + 1)` -/

private def finsetFinSuccLift0 {ℓ : ℕ} (A : Finset (Fin ℓ)) : Finset (Fin (ℓ + 1)) :=
  A.map Fin.castSuccEmb

private def finsetFinSuccLift1 {ℓ : ℕ} (A : Finset (Fin ℓ)) : Finset (Fin (ℓ + 1)) :=
  insert (Fin.last ℓ) (A.map Fin.castSuccEmb)

private def finsetFinSuccDrop {ℓ : ℕ} (B : Finset (Fin (ℓ + 1))) : Finset (Fin ℓ) :=
  Finset.univ.filter fun y : Fin ℓ ↦ Fin.castSucc y ∈ B

private lemma mem_finsetFinSuccDrop {ℓ : ℕ} {B : Finset (Fin (ℓ + 1))} {y : Fin ℓ} :
    y ∈ finsetFinSuccDrop B ↔ Fin.castSucc y ∈ B := by
  simp [finsetFinSuccDrop]

private lemma last_notMem_finsetFinSuccLift0 {ℓ : ℕ} (A : Finset (Fin ℓ)) :
    Fin.last ℓ ∉ finsetFinSuccLift0 A := by
  simp [finsetFinSuccLift0, Fin.castSucc_ne_last]

private lemma last_mem_finsetFinSuccLift1 {ℓ : ℕ} (A : Finset (Fin ℓ)) :
    Fin.last ℓ ∈ finsetFinSuccLift1 A :=
  mem_insert_self _ _

private lemma castSucc_mem_finsetFinSuccLift0 {ℓ : ℕ} {A : Finset (Fin ℓ)} {y : Fin ℓ} :
    Fin.castSucc y ∈ finsetFinSuccLift0 A ↔ y ∈ A := by
  simp [finsetFinSuccLift0]

private lemma castSucc_mem_finsetFinSuccLift1 {ℓ : ℕ} {A : Finset (Fin ℓ)} {y : Fin ℓ} :
    Fin.castSucc y ∈ finsetFinSuccLift1 A ↔ y ∈ A := by
  simp [finsetFinSuccLift1, Fin.castSucc_ne_last]

private lemma card_finsetFinSuccLift0 {ℓ : ℕ} (A : Finset (Fin ℓ)) :
    (finsetFinSuccLift0 A).card = A.card := by
  simp [finsetFinSuccLift0]

private lemma card_finsetFinSuccLift1 {ℓ : ℕ} (A : Finset (Fin ℓ)) :
    (finsetFinSuccLift1 A).card = A.card + 1 := by
  change (insert (Fin.last ℓ) (finsetFinSuccLift0 A)).card = A.card + 1
  rw [card_insert_of_notMem (last_notMem_finsetFinSuccLift0 A), card_finsetFinSuccLift0]

private lemma finsetFinSuccDrop_lift0 {ℓ : ℕ} (A : Finset (Fin ℓ)) :
    finsetFinSuccDrop (finsetFinSuccLift0 A) = A := by
  ext y
  simp [mem_finsetFinSuccDrop, castSucc_mem_finsetFinSuccLift0]

private lemma finsetFinSuccDrop_lift1 {ℓ : ℕ} (A : Finset (Fin ℓ)) :
    finsetFinSuccDrop (finsetFinSuccLift1 A) = A := by
  ext y
  simp [mem_finsetFinSuccDrop, castSucc_mem_finsetFinSuccLift1]

private lemma finsetFinSuccLift0_drop {ℓ : ℕ} {B : Finset (Fin (ℓ + 1))}
    (hB : Fin.last ℓ ∉ B) : finsetFinSuccLift0 (finsetFinSuccDrop B) = B := by
  ext z
  cases z using Fin.lastCases with
  | last => simp [hB, last_notMem_finsetFinSuccLift0]
  | cast y => simp [castSucc_mem_finsetFinSuccLift0, mem_finsetFinSuccDrop]

private lemma finsetFinSuccLift1_drop {ℓ : ℕ} {B : Finset (Fin (ℓ + 1))}
    (hB : Fin.last ℓ ∈ B) : finsetFinSuccLift1 (finsetFinSuccDrop B) = B := by
  ext z
  cases z using Fin.lastCases with
  | last => simp [hB, last_mem_finsetFinSuccLift1]
  | cast y => simp [castSucc_mem_finsetFinSuccLift1, mem_finsetFinSuccDrop]

private def finsetFinSuccEquiv (ℓ : ℕ) :
    Finset (Fin (ℓ + 1)) ≃ Finset (Fin ℓ) ⊕ Finset (Fin ℓ) where
  toFun B := if Fin.last ℓ ∈ B then Sum.inr (finsetFinSuccDrop B)
    else Sum.inl (finsetFinSuccDrop B)
  invFun := Sum.elim finsetFinSuccLift0 finsetFinSuccLift1
  left_inv B := by
    by_cases hB : Fin.last ℓ ∈ B <;> simp only [hB, ↓reduceIte, Sum.elim_inr, Sum.elim_inl]
    · exact finsetFinSuccLift1_drop hB
    · exact finsetFinSuccLift0_drop hB
  right_inv x := by
    cases x with
    | inl A => simp [last_notMem_finsetFinSuccLift0, finsetFinSuccDrop_lift0]
    | inr A => simp [last_mem_finsetFinSuccLift1, finsetFinSuccDrop_lift1]

private lemma sum_finset_fin_succ {ℓ : ℕ} {K : Type*} [AddCommMonoid K]
    (F : Finset (Fin (ℓ + 1)) → K) :
    ∑ B : Finset (Fin (ℓ + 1)), F B =
      ∑ A : Finset (Fin ℓ), F (finsetFinSuccLift0 A) +
        ∑ A : Finset (Fin ℓ), F (finsetFinSuccLift1 A) := by
  rw [Fintype.sum_equiv (finsetFinSuccEquiv ℓ) F
    (Sum.elim (fun A ↦ F (finsetFinSuccLift0 A)) (fun A ↦ F (finsetFinSuccLift1 A)))
    (fun B ↦ by
      by_cases hB : Fin.last ℓ ∈ B <;>
        simp only [finsetFinSuccEquiv, Equiv.coe_fn_mk, hB, ↓reduceIte,
          Sum.elim_inr, Sum.elim_inl]
      · rw [finsetFinSuccLift1_drop hB]
      · rw [finsetFinSuccLift0_drop hB])]
  simp [Fintype.sum_sum_type]

/-! ### Prefix-counting arithmetic and binomial identities -/

private def baranyaiLo (n k : ℕ) {t : ℕ} (c : Fin t → ℕ) (i : Fin t) : ℕ :=
  (c i * k) / n

private def baranyaiHi (n k : ℕ) {t : ℕ} (c : Fin t → ℕ) (i : Fin t) : ℕ :=
  if n ∣ c i * k then baranyaiLo n k c i else baranyaiLo n k c i + 1

private lemma baranyaiLo_le_baranyaiHi {n k t : ℕ} (c : Fin t → ℕ) (i : Fin t) :
    baranyaiLo n k c i ≤ baranyaiHi n k c i := by
  dsimp [baranyaiHi]
  split_ifs <;> omega

private lemma baranyaiHi_le_baranyaiLo_add_one {n k t : ℕ} (c : Fin t → ℕ) (i : Fin t) :
    baranyaiHi n k c i ≤ baranyaiLo n k c i + 1 := by
  dsimp [baranyaiHi]
  split_ifs <;> omega

private lemma mul_baranyaiLo_le {n k t : ℕ} (c : Fin t → ℕ) (i : Fin t) :
    n * baranyaiLo n k c i ≤ c i * k :=
  Nat.mul_div_le (c i * k) n

private lemma le_mul_baranyaiHi {n k t : ℕ} (hn : 0 < n) (c : Fin t → ℕ) (i : Fin t) :
    c i * k ≤ n * baranyaiHi n k c i := by
  dsimp [baranyaiHi, baranyaiLo]
  split_ifs with hdvd
  · exact (Nat.mul_div_cancel' hdvd).ge
  · have hmod := Nat.div_add_mod (c i * k) n
    have hlt := Nat.mod_lt (c i * k) hn
    nlinarith

private lemma eq_lo_or_hi_of_int_bounds {a b : ℕ} {z : ℤ}
    (hab : a ≤ b) (hba : b ≤ a + 1) (hla : (a : ℤ) ≤ z) (hzb : z ≤ (b : ℤ)) :
    z.toNat = a ∨ z.toNat = b := by
  omega

private def baranyaiAvail (n k ℓ : ℕ) (A : Finset (Fin ℓ)) : ℕ :=
  if A.card ≤ k then (n - ℓ).choose (k - A.card) else 0

private def baranyaiNeed (n k ℓ : ℕ) (A : Finset (Fin ℓ)) : ℕ :=
  if A.card + 1 ≤ k then (n - ℓ - 1).choose (k - (A.card + 1)) else 0

private lemma baranyaiNeed_le_baranyaiAvail {n k ℓ : ℕ} (hℓ : ℓ < n) (A : Finset (Fin ℓ)) :
    baranyaiNeed n k ℓ A ≤ baranyaiAvail n k ℓ A := by
  dsimp [baranyaiNeed, baranyaiAvail]
  split_ifs with h1 h2
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt hℓ)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt h1)
    have hm' : n - ℓ - 1 = m := by omega
    have hr' : k - (A.card + 1) = r := by omega
    rw [hm', hr', hm, hr, Nat.choose_succ_succ']
    exact Nat.le_add_right _ _
  · omega
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private lemma baranyaiAvail_sub_baranyaiNeed (n k ℓ : ℕ) (A : Finset (Fin ℓ)) :
    baranyaiAvail n k ℓ A - baranyaiNeed n k ℓ A =
      if A.card ≤ k then (n - (ℓ + 1)).choose (k - A.card) else 0 := by
  dsimp [baranyaiAvail, baranyaiNeed]
  split_ifs with h1 h2
  · by_cases hℓ : ℓ < n
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt hℓ)
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt h2)
      have hm1 : n - ℓ - 1 = m := by omega
      have hm2 : n - (ℓ + 1) = m := by omega
      have hr1 : k - (A.card + 1) = r := by omega
      rw [hm1, hm2, hr1, hm, hr, Nat.choose_succ_succ', Nat.add_sub_cancel_left]
    · have h0 : n - ℓ = 0 := by omega
      have h0' : n - (ℓ + 1) = 0 := by omega
      have hk1 : 0 < k - A.card := by omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hk1
      rw [h0, h0', hr, Nat.choose_zero_succ, Nat.zero_sub]
  · have heq : A.card = k := by omega
    rw [heq, Nat.sub_self, Nat.choose_zero_right, Nat.choose_zero_right, Nat.sub_zero]
  · exact Nat.zero_sub _
  · exact Nat.zero_sub _

private lemma baranyaiAvail_mul_sub_card {n k ℓ : ℕ} (hℓ : ℓ < n) (A : Finset (Fin ℓ)) :
    baranyaiAvail n k ℓ A * (k - A.card) = (n - ℓ) * baranyaiNeed n k ℓ A := by
  dsimp [baranyaiAvail, baranyaiNeed]
  split_ifs with h1 h2
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt hℓ)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt h2)
    have hm' : n - ℓ - 1 = m := by omega
    have hr' : k - (A.card + 1) = r := by omega
    rw [hm', hr', hm, hr]
    exact (Nat.add_one_mul_choose_eq m r).symm
  · have h0 : k - A.card = 0 := by omega
    rw [h0, Nat.mul_zero, Nat.mul_zero]
  · omega
  · have h0 : k - A.card = 0 := by omega
    rw [h0, Nat.mul_zero, Nat.mul_zero]

/-! ### Inductive prefix-counting invariant -/

private def BaranyaiPrefix (n k t ℓ : ℕ) (c : Fin t → ℕ)
    (m : Finset (Fin ℓ) → Fin t → ℕ) : Prop :=
  (∀ A : Finset (Fin ℓ), ∑ i : Fin t, m A i = baranyaiAvail n k ℓ A) ∧
  (∀ i : Fin t, ∑ A : Finset (Fin ℓ), m A i = c i) ∧
  (∀ (x : Fin ℓ) (i : Fin t),
    ∑ A : Finset (Fin ℓ) with x ∈ A, m A i = baranyaiLo n k c i ∨
    ∑ A : Finset (Fin ℓ) with x ∈ A, m A i = baranyaiHi n k c i) ∧
  (∀ i : Fin t,
    (n - ℓ) * baranyaiLo n k c i ≤ ∑ A : Finset (Fin ℓ), (k - A.card) * m A i ∧
    ∑ A : Finset (Fin ℓ), (k - A.card) * m A i ≤ (n - ℓ) * baranyaiHi n k c i)

private lemma baranyai_prefix_base {n k t : ℕ} (hn : 0 < n) (c : Fin t → ℕ)
    (hc : ∑ i : Fin t, c i = n.choose k) :
    BaranyaiPrefix n k t 0 c (fun _ i ↦ c i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    have hA : A = ∅ := by ext x; exact x.elim0
    subst hA
    simpa [baranyaiAvail] using hc
  · intro i
    simp
  · intro x
    exact x.elim0
  · intro i
    have hcard : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext A
      simp only [mem_univ, mem_singleton, true_iff]
      ext x
      exact x.elim0
    simp only [Nat.sub_zero, hcard, sum_singleton, card_empty, Nat.mul_comm k (c i)]
    exact ⟨mul_baranyaiLo_le c i, le_mul_baranyaiHi hn c i⟩

private lemma baranyai_prefix_step {n k t ℓ : ℕ} (hℓ : ℓ < n) (c : Fin t → ℕ)
    {m : Finset (Fin ℓ) → Fin t → ℕ} (hm : BaranyaiPrefix n k t ℓ c m) :
    ∃ m' : Finset (Fin (ℓ + 1)) → Fin t → ℕ, BaranyaiPrefix n k t (ℓ + 1) c m' := by
  rcases hm with ⟨hsum_col, hsum_sub, hdeg, hrem⟩
  let rem : Fin t → ℕ := fun i ↦ ∑ A : Finset (Fin ℓ), (k - A.card) * m A i
  let lo : TauCeti.Assignment (BaranyaiArrow ℓ t) ℤ :=
    mkBaranyaiAssign (fun _ _ ↦ 0) fun i ↦
      max (baranyaiLo n k c i : ℤ)
        ((rem i : ℤ) - ((n - ℓ - 1 : ℕ) : ℤ) * (baranyaiHi n k c i : ℤ))
  let hi : TauCeti.Assignment (BaranyaiArrow ℓ t) ℤ :=
    mkBaranyaiAssign (fun A i ↦ (m A i : ℤ)) fun i ↦
      min (baranyaiHi n k c i : ℤ)
        ((rem i : ℤ) - ((n - ℓ - 1 : ℕ) : ℤ) * (baranyaiLo n k c i : ℤ))
  let f : TauCeti.Assignment (BaranyaiArrow ℓ t) ℚ :=
    mkBaranyaiAssign
      (fun A i ↦ (m A i : ℚ) * (baranyaiNeed n k ℓ A : ℚ) / (baranyaiAvail n k ℓ A : ℚ))
      (fun i ↦ (rem i : ℚ) / ((n - ℓ : ℕ) : ℚ))
  have hd_pos : (0 : ℚ) < ((n - ℓ : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt hℓ
  have hd_eq : ((n - ℓ : ℕ) : ℤ) - 1 = ((n - ℓ - 1 : ℕ) : ℤ) := by omega
  let subCol (A : Finset (Fin ℓ)) (i : Fin t) : BaranyaiArrow ℓ t (.sub A) (.col i) :=
    .subCol A i
  let colSink (i : Fin t) : BaranyaiArrow ℓ t (.col i) .sink := .colSink i
  have hflow_col_sum : ∀ i : Fin t,
      ∑ A : Finset (Fin ℓ), f (subCol A i) = f (colSink i) := by
    intro i
    have hterm : ∀ A : Finset (Fin ℓ),
        f (subCol A i) =
          ((m A i : ℚ) * ((k - A.card : ℕ) : ℚ)) / ((n - ℓ : ℕ) : ℚ) := by
      intro A
      change (m A i : ℚ) * (baranyaiNeed n k ℓ A : ℚ) / (baranyaiAvail n k ℓ A : ℚ) = _
      by_cases hav : baranyaiAvail n k ℓ A = 0
      · have hm_zero : m A i = 0 := by
          have hs := hsum_col A
          rw [hav, Finset.sum_eq_zero_iff] at hs
          exact hs i (mem_univ i)
        simp [hm_zero, hav]
      · have hav_pos : (baranyaiAvail n k ℓ A : ℚ) ≠ 0 := by exact_mod_cast hav
        have hd_ne : ((n - ℓ : ℕ) : ℚ) ≠ 0 := hd_pos.ne'
        have hid : (baranyaiAvail n k ℓ A : ℚ) * ((k - A.card : ℕ) : ℚ) =
            ((n - ℓ : ℕ) : ℚ) * (baranyaiNeed n k ℓ A : ℚ) := by
          exact_mod_cast baranyaiAvail_mul_sub_card hℓ A
        rw [div_eq_div_iff hav_pos hd_ne]
        calc
          (m A i : ℚ) * (baranyaiNeed n k ℓ A : ℚ) * ((n - ℓ : ℕ) : ℚ)
              = (m A i : ℚ) * (((n - ℓ : ℕ) : ℚ) * (baranyaiNeed n k ℓ A : ℚ)) := by ring
          _ = (m A i : ℚ) * ((baranyaiAvail n k ℓ A : ℚ) * ((k - A.card : ℕ) : ℚ)) := by
              rw [hid]
          _ = (m A i : ℚ) * ((k - A.card : ℕ) : ℚ) * (baranyaiAvail n k ℓ A : ℚ) := by ring
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    change (∑ A : Finset (Fin ℓ), (m A i : ℚ) * ((k - A.card : ℕ) : ℚ)) / ((n - ℓ : ℕ) : ℚ) =
      (rem i : ℚ) / ((n - ℓ : ℕ) : ℚ)
    congr 1
    push_cast [rem]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    ring
  have hex_sub : ∀ A : Finset (Fin ℓ),
      TauCeti.excessAt f (.sub A) = -((baranyaiNeed n k ℓ A : ℕ) : ℚ) := by
    intro A
    rw [excessAt_baranyai_sub]
    congr 1
    change ∑ i : Fin t,
        (m A i : ℚ) * (baranyaiNeed n k ℓ A : ℚ) / (baranyaiAvail n k ℓ A : ℚ) =
      (baranyaiNeed n k ℓ A : ℚ)
    by_cases hav : baranyaiAvail n k ℓ A = 0
    · have hnd : baranyaiNeed n k ℓ A = 0 :=
        Nat.eq_zero_of_le_zero (hav ▸ baranyaiNeed_le_baranyaiAvail hℓ A)
      simp [hav, hnd]
    · have hav_pos : (baranyaiAvail n k ℓ A : ℚ) ≠ 0 := by exact_mod_cast hav
      simp_rw [mul_div_assoc, ← Finset.sum_mul]
      have hsum_q : (∑ i : Fin t, (m A i : ℚ)) = (baranyaiAvail n k ℓ A : ℚ) := by
        exact_mod_cast hsum_col A
      rw [hsum_q]
      field_simp [hav_pos]
  let b : BaranyaiNode ℓ t → ℤ
    | .sub A => -(baranyaiNeed n k ℓ A : ℤ)
    | .col _ => 0
    | .sink => (∑ A : Finset (Fin ℓ), baranyaiNeed n k ℓ A : ℤ)
  have hb : ∀ v : BaranyaiNode ℓ t, TauCeti.excessAt f v = (b v : ℚ) := by
    intro v
    cases v with
    | sub A => exact hex_sub A
    | col i =>
      rw [excessAt_baranyai_col, hflow_col_sum i, sub_self]
      simp [b]
    | sink =>
      have htot := TauCeti.sum_excessAt f
      rw [sum_baranyaiNode] at htot
      have hcols : ∑ i : Fin t, TauCeti.excessAt f (.col i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [excessAt_baranyai_col, hflow_col_sum i, sub_self]
      have hsubs : ∑ A : Finset (Fin ℓ), TauCeti.excessAt f (.sub A) =
          -((∑ A : Finset (Fin ℓ), baranyaiNeed n k ℓ A : ℕ) : ℚ) := by
        simp_rw [hex_sub, Finset.sum_neg_distrib]
        push_cast
        rfl
      rw [hcols, hsubs, add_zero] at htot
      have hsink : TauCeti.excessAt f .sink =
          ((∑ A : Finset (Fin ℓ), baranyaiNeed n k ℓ A : ℕ) : ℚ) := by linarith
      simpa [b] using hsink
  have h1q : ∀ i, ((n - ℓ : ℕ) : ℚ) * (baranyaiLo n k c i : ℚ) ≤ (rem i : ℚ) := fun i ↦ by
    exact_mod_cast (hrem i).1
  have h2q : ∀ i, (rem i : ℚ) ≤ ((n - ℓ : ℕ) : ℚ) * (baranyaiHi n k c i : ℚ) := fun i ↦ by
    exact_mod_cast (hrem i).2
  have hd_sub : ((n - ℓ - 1 : ℕ) : ℚ) = ((n - ℓ : ℕ) : ℚ) - 1 := by exact_mod_cast hd_eq.symm
  have hf_mem : f ∈ Set.Icc (lo.map (Int.castAddHom ℚ)) (hi.map (Int.castAddHom ℚ)) := by
    refine ⟨fun x y e ↦ ?_, fun x y e ↦ ?_⟩
    · cases e with
      | subCol A i =>
        change (0 : ℚ) ≤
          (m A i : ℚ) * (baranyaiNeed n k ℓ A : ℚ) / (baranyaiAvail n k ℓ A : ℚ)
        positivity
      | colSink i =>
        simp only [TauCeti.Assignment.map_apply, Int.coe_castAddHom]
        change ((max (baranyaiLo n k c i : ℤ)
          ((rem i : ℤ) - ((n - ℓ - 1 : ℕ) : ℤ) * (baranyaiHi n k c i : ℤ)) : ℤ) : ℚ) ≤
          (rem i : ℚ) / ((n - ℓ : ℕ) : ℚ)
        push_cast
        rw [max_le_iff]
        refine ⟨by rw [le_div_iff₀ hd_pos]; nlinarith [h1q i],
          by rw [le_div_iff₀ hd_pos, hd_sub]; nlinarith [h2q i]⟩
    · cases e with
      | subCol A i =>
        simp only [TauCeti.Assignment.map_apply, Int.coe_castAddHom]
        change (m A i : ℚ) * (baranyaiNeed n k ℓ A : ℚ) / (baranyaiAvail n k ℓ A : ℚ) ≤
          (m A i : ℚ)
        by_cases hav : baranyaiAvail n k ℓ A = 0
        · simp [hav]
        · have hle : (baranyaiNeed n k ℓ A : ℚ) ≤ (baranyaiAvail n k ℓ A : ℚ) := by
            exact_mod_cast baranyaiNeed_le_baranyaiAvail hℓ A
          have hav_pos : (0 : ℚ) < (baranyaiAvail n k ℓ A : ℚ) := by
            exact_mod_cast Nat.pos_of_ne_zero hav
          rw [div_le_iff₀ hav_pos]
          exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      | colSink i =>
        simp only [TauCeti.Assignment.map_apply, Int.coe_castAddHom]
        change (rem i : ℚ) / ((n - ℓ : ℕ) : ℚ) ≤
          ((min (baranyaiHi n k c i : ℤ)
            ((rem i : ℤ) - ((n - ℓ - 1 : ℕ) : ℤ) * (baranyaiLo n k c i : ℤ)) : ℤ) : ℚ)
        push_cast
        rw [le_min_iff]
        refine ⟨by rw [div_le_iff₀ hd_pos]; nlinarith [h2q i],
          by rw [div_le_iff₀ hd_pos, hd_sub]; nlinarith [h1q i]⟩
  obtain ⟨g, hg_mem, hg_ex⟩ := TauCeti.exists_integerRounding_mem_Icc lo hi f b hf_mem hb
  let gSub : Finset (Fin ℓ) → Fin t → ℤ := fun A i ↦ g (subCol A i)
  let gSink : Fin t → ℤ := fun i ↦ g (colSink i)
  have hg_sub_nonneg : ∀ A i, 0 ≤ gSub A i := fun A i ↦ hg_mem.1 (.sub A) (.col i) (subCol A i)
  have hg_sub_le : ∀ A i, gSub A i ≤ (m A i : ℤ) :=
    fun A i ↦ hg_mem.2 (.sub A) (.col i) (subCol A i)
  have hg_sub_nat_le : ∀ A i, (gSub A i).toNat ≤ m A i := fun A i ↦ by
    have h1 := hg_sub_nonneg A i
    have h2 := hg_sub_le A i
    omega
  have hg_sub_cast : ∀ A i, ((gSub A i).toNat : ℤ) = gSub A i :=
    fun A i ↦ Int.toNat_of_nonneg (hg_sub_nonneg A i)
  let m' : Finset (Fin (ℓ + 1)) → Fin t → ℕ := fun B i ↦
    if Fin.last ℓ ∈ B then (gSub (finsetFinSuccDrop B) i).toNat
    else m (finsetFinSuccDrop B) i - (gSub (finsetFinSuccDrop B) i).toNat
  have hm'_lift0 : ∀ A i, m' (finsetFinSuccLift0 A) i = m A i - (gSub A i).toNat := fun A i ↦ by
    dsimp only [m']
    split_ifs with h
    · exact False.elim (last_notMem_finsetFinSuccLift0 A h)
    · rw [finsetFinSuccDrop_lift0]
  have hm'_lift1 : ∀ A i, m' (finsetFinSuccLift1 A) i = (gSub A i).toNat := fun A i ↦ by
    dsimp only [m']
    split_ifs with h
    · rw [finsetFinSuccDrop_lift1]
    · exact False.elim (h (last_mem_finsetFinSuccLift1 A))
  have hg_sub_sum : ∀ A, ∑ i : Fin t, (gSub A i).toNat = baranyaiNeed n k ℓ A := fun A ↦ by
    have h := hg_ex (.sub A)
    rw [excessAt_baranyai_sub] at h
    change - ∑ i : Fin t, gSub A i = -(baranyaiNeed n k ℓ A : ℤ) at h
    have h1 : ∑ i : Fin t, gSub A i = (baranyaiNeed n k ℓ A : ℤ) := by linarith
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sum]
    simp_rw [hg_sub_cast]
    exact h1
  have hg_col_eq : ∀ i, ∑ A : Finset (Fin ℓ), gSub A i = gSink i := fun i ↦ by
    have h := hg_ex (.col i)
    rw [excessAt_baranyai_col] at h
    change (∑ A : Finset (Fin ℓ), gSub A i) - gSink i = 0 at h
    exact sub_eq_zero.mp h
  have hg_sink_lo : ∀ i, (baranyaiLo n k c i : ℤ) ≤ gSink i := fun i ↦
    (le_max_left _ _).trans (hg_mem.1 (.col i) .sink (colSink i))
  have hg_sink_hi : ∀ i, gSink i ≤ (baranyaiHi n k c i : ℤ) := fun i ↦
    (hg_mem.2 (.col i) .sink (colSink i)).trans (min_le_left _ _)
  have hg_col_nat : ∀ i, ∑ A : Finset (Fin ℓ), (gSub A i).toNat = (gSink i).toNat := fun i ↦ by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sum]
    simp_rw [hg_sub_cast]
    rw [hg_col_eq i, Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg _) (hg_sink_lo i))]
  refine ⟨m', ?_, ?_, ?_, ?_⟩
  · intro B
    by_cases hB : Fin.last ℓ ∈ B
    · set A := finsetFinSuccDrop B
      have hcard : B.card = A.card + 1 := by
        rw [← finsetFinSuccLift1_drop hB, card_finsetFinSuccLift1]
      have hm'_eq : ∀ i, m' B i = (gSub A i).toNat := fun i ↦ by simp [m', hB, A]
      simp_rw [hm'_eq, hg_sub_sum A]
      dsimp [baranyaiAvail, baranyaiNeed]
      rw [hcard]
      have hn_sub : n - ℓ - 1 = n - (ℓ + 1) := by omega
      rw [hn_sub]
    · set A := finsetFinSuccDrop B
      have hcard : B.card = A.card := by
        rw [← finsetFinSuccLift0_drop hB, card_finsetFinSuccLift0]
      have hm'_eq : ∀ i, m' B i = m A i - (gSub A i).toNat := fun i ↦ by simp [m', hB, A]
      simp_rw [hm'_eq]
      have hsplit : ∑ i : Fin t, (m A i - (gSub A i).toNat) +
          ∑ i : Fin t, (gSub A i).toNat = ∑ i : Fin t, m A i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hg_sub_nat_le A i)
      rw [hg_sub_sum A, hsum_col A] at hsplit
      have hsub : ∑ i : Fin t, (m A i - (gSub A i).toNat) =
          baranyaiAvail n k ℓ A - baranyaiNeed n k ℓ A := by omega
      rw [hsub, baranyaiAvail_sub_baranyaiNeed]
      dsimp [baranyaiAvail]
      rw [hcard]
  · intro i
    rw [sum_finset_fin_succ]
    simp_rw [hm'_lift0, hm'_lift1, ← Finset.sum_add_distrib]
    rw [← hsum_sub i]
    exact Finset.sum_congr rfl fun A _ ↦ Nat.sub_add_cancel (hg_sub_nat_le A i)
  · intro x i
    cases x using Fin.lastCases with
    | last =>
      have hsum_last : ∑ B : Finset (Fin (ℓ + 1)) with Fin.last ℓ ∈ B, m' B i =
          ∑ A : Finset (Fin ℓ), (gSub A i).toNat := by
        simp_rw [Finset.sum_filter]
        rw [sum_finset_fin_succ]
        have h0 : ∑ A : Finset (Fin ℓ),
            (if Fin.last ℓ ∈ finsetFinSuccLift0 A then m' (finsetFinSuccLift0 A) i else 0) = 0 :=
          Finset.sum_eq_zero fun A _ ↦ by simp [last_notMem_finsetFinSuccLift0]
        have h1 : ∑ A : Finset (Fin ℓ),
            (if Fin.last ℓ ∈ finsetFinSuccLift1 A then m' (finsetFinSuccLift1 A) i else 0) =
            ∑ A : Finset (Fin ℓ), (gSub A i).toNat :=
          Finset.sum_congr rfl fun A _ ↦ by simp [last_mem_finsetFinSuccLift1, hm'_lift1]
        rw [h0, h1, zero_add]
      rw [hsum_last, hg_col_nat i]
      exact eq_lo_or_hi_of_int_bounds (baranyaiLo_le_baranyaiHi c i)
        (baranyaiHi_le_baranyaiLo_add_one c i) (hg_sink_lo i) (hg_sink_hi i)
    | cast y =>
      have hsum_cast : ∑ B : Finset (Fin (ℓ + 1)) with Fin.castSucc y ∈ B, m' B i =
          ∑ A : Finset (Fin ℓ) with y ∈ A, m A i := by
        simp_rw [Finset.sum_filter]
        rw [sum_finset_fin_succ]
        simp_rw [castSucc_mem_finsetFinSuccLift0, castSucc_mem_finsetFinSuccLift1,
          hm'_lift0, hm'_lift1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        by_cases hy : y ∈ A
        · simp [hy, Nat.sub_add_cancel (hg_sub_nat_le A i)]
        · simp [hy]
      rw [hsum_cast]
      exact hdeg y i
  · intro i
    have hsplit : ((∑ B : Finset (Fin (ℓ + 1)), (k - B.card) * m' B i : ℕ) : ℤ) =
        (rem i : ℤ) - ∑ A : Finset (Fin ℓ), gSub A i := by
      rw [sum_finset_fin_succ]
      simp_rw [card_finsetFinSuccLift0, card_finsetFinSuccLift1, hm'_lift0, hm'_lift1]
      push_cast [rem]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      have hnat_sub : ((m A i - (gSub A i).toNat : ℕ) : ℤ) = (m A i : ℤ) - gSub A i := by
        rw [Int.ofNat_sub (hg_sub_nat_le A i), hg_sub_cast]
      rw [hnat_sub, hg_sub_cast]
      by_cases hAk : A.card < k
      · have hsub1 : ((k - (A.card + 1) : ℕ) : ℤ) = ((k - A.card : ℕ) : ℤ) - 1 := by omega
        rw [hsub1]
        ring
      · have hkA : k - A.card = 0 := by omega
        have hkA1 : k - (A.card + 1) = 0 := by omega
        have hg0 : gSub A i = 0 := by
          by_cases hAk_eq : A.card = k
          · have hnd : baranyaiNeed n k ℓ A = 0 := by
              dsimp [baranyaiNeed]
              split_ifs with h
              · omega
              · rfl
            have hsub_ex := hg_ex (.sub A)
            rw [excessAt_baranyai_sub] at hsub_ex
            change - ∑ j : Fin t, gSub A j = -(baranyaiNeed n k ℓ A : ℤ) at hsub_ex
            rw [hnd] at hsub_ex
            simp only [Nat.cast_zero, neg_zero, neg_eq_zero] at hsub_ex
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hg_sub_nonneg A j)).mp
              hsub_ex i (mem_univ i)
          · have hav0 : baranyaiAvail n k ℓ A = 0 := by
              have hgt : ¬ A.card ≤ k := by omega
              simp [baranyaiAvail, hgt]
            have hm0 : m A i = 0 := by
              have hs := hsum_col A
              rw [hav0, Finset.sum_eq_zero_iff] at hs
              exact hs i (mem_univ i)
            have hle_m := hg_sub_le A i
            have hnn_g := hg_sub_nonneg A i
            omega
        simp [hkA, hkA1, hg0]
    have hsum_rem : ((∑ B : Finset (Fin (ℓ + 1)), (k - B.card) * m' B i : ℕ) : ℤ) =
        (rem i : ℤ) - gSink i := by
      rw [hsplit, hg_col_eq i]
    have hlo2 : (rem i : ℤ) - ((n - ℓ - 1 : ℕ) : ℤ) * (baranyaiHi n k c i : ℤ) ≤ gSink i :=
      (le_max_right _ _).trans (hg_mem.1 (.col i) .sink (colSink i))
    have hhi2 : gSink i ≤ (rem i : ℤ) - ((n - ℓ - 1 : ℕ) : ℤ) * (baranyaiLo n k c i : ℤ) :=
      (hg_mem.2 (.col i) .sink (colSink i)).trans (min_le_right _ _)
    have hn_eq : n - (ℓ + 1) = n - ℓ - 1 := by omega
    rw [hn_eq]
    omega

private lemma exists_baranyai_prefix {n k t : ℕ} (hn : 0 < n) (c : Fin t → ℕ)
    (hc : ∑ i : Fin t, c i = n.choose k) (ℓ : ℕ) (hℓ : ℓ ≤ n) :
    ∃ m : Finset (Fin ℓ) → Fin t → ℕ, BaranyaiPrefix n k t ℓ c m := by
  induction ℓ with
  | zero => exact ⟨fun _ i ↦ c i, baranyai_prefix_base hn c hc⟩
  | succ ℓ ih =>
    obtain ⟨m, hm⟩ := ih (Nat.le_of_succ_le hℓ)
    exact baranyai_prefix_step hℓ c hm

private lemma exists_partition_powersetCard_fin {n k t : ℕ} (hk : k ≤ n) (c : Fin t → ℕ)
    (hc : ∑ i : Fin t, c i = n.choose k) :
    ∃ P : Fin t → Finset (Finset (Fin n)),
      (∀ i, ∀ s ∈ P i, s.card = k) ∧
      (∀ i, (P i).card = c i) ∧
      (∀ s : Finset (Fin n), s.card = k → ∃! i, s ∈ P i) ∧
      (∀ i x,
        #{s ∈ P i | x ∈ s} = (c i * k) / n ∨
        #{s ∈ P i | x ∈ s} = if n ∣ c i * k then (c i * k) / n else (c i * k) / n + 1) := by
  by_cases hn : n = 0
  · subst hn
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rw [Nat.choose_zero_right] at hc
    obtain ⟨i₀, hi₀, hother⟩ : ∃ i₀ : Fin t, c i₀ = 1 ∧ ∀ j : Fin t, j ≠ i₀ → c j = 0 := by
      have hpos : 0 < ∑ i : Fin t, c i := by omega
      obtain ⟨i₀, -, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hle_sum : ∀ j : Fin t, j ≠ i₀ → c i₀ + c j ≤ ∑ l : Fin t, c l := fun j hj ↦ by
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀)]
        exact Nat.add_le_add_left
          (Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _)
            (mem_erase.mpr ⟨hj, mem_univ j⟩)) _
      have hi₀_le := Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀)
      have hi₀_eq : c i₀ = 1 := by omega
      exact ⟨i₀, hi₀_eq, fun j hj ↦ by have := hle_sum j hj; omega⟩
    refine ⟨fun i ↦ if i = i₀ then {∅} else ∅,
      fun i s hs ↦ by dsimp only at hs; split_ifs at hs <;> simp_all,
      fun i ↦ by dsimp only; split_ifs with hi <;> simp [*],
      fun s hs ↦ ⟨i₀, by simp [Finset.card_eq_zero.mp hs],
        fun j hj ↦ by_contra fun hne ↦ by simp [hne] at hj⟩,
      fun _ x ↦ x.elim0⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨m, hsum_col, hsum_sub, hdeg, _⟩ := exists_baranyai_prefix hn_pos c hc n le_rfl
    have havail_n : ∀ A : Finset (Fin n),
        baranyaiAvail n k n A = if A.card = k then 1 else 0 := by
      intro A
      dsimp [baranyaiAvail]
      rw [Nat.sub_self]
      by_cases hkA : A.card = k
      · simp [hkA]
      · split_ifs with hle
        · have hne : k - A.card ≠ 0 := by omega
          obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hne)
          rw [hr, Nat.choose_zero_succ]
        · simp
    have hm_le_one : ∀ A i, m A i ≤ 1 := fun A i ↦ by
      have h1 := Finset.single_le_sum (f := m A) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      rw [hsum_col A, havail_n A] at h1
      split_ifs at h1 <;> omega
    have hm_zero_or_one : ∀ A i, m A i = 0 ∨ m A i = 1 := fun A i ↦ by
      have := hm_le_one A i
      omega
    let P : Fin t → Finset (Finset (Fin n)) := fun i ↦ Finset.univ.filter fun A ↦ m A i = 1
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · intro i s hs
      simp only [P, mem_filter, mem_univ, true_and] at hs
      have hsum : 1 ≤ ∑ j : Fin t, m s j := by
        rw [← hs]
        exact Finset.single_le_sum (f := m s) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      rw [hsum_col s, havail_n s] at hsum
      split_ifs at hsum with hk_eq
      · exact hk_eq
      · omega
    · intro i
      have hcard_eq : (P i).card = ∑ A : Finset (Fin n), m A i := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rcases hm_zero_or_one A i with h | h <;> simp [h]
      rw [hcard_eq, hsum_sub i]
    · intro s hs
      have hsum : ∑ i : Fin t, m s i = 1 := by
        rw [hsum_col s, havail_n s]
        simp [hs]
      obtain ⟨i, -, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i, m s i ≠ 0)
      have hi_one : m s i = 1 := (hm_zero_or_one s i).resolve_left hi_ne
      refine ⟨i, by simp [P, hi_one], fun j hj ↦ ?_⟩
      simp only [P, mem_filter, mem_univ, true_and] at hj
      by_contra hji
      have h2 : m s i + m s j ≤ ∑ l : Fin t, m s l := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i)]
        exact Nat.add_le_add_left
          (Finset.single_le_sum (f := m s) (fun _ _ ↦ Nat.zero_le _)
            (mem_erase.mpr ⟨hji, mem_univ j⟩)) _
      omega
    · intro i x
      have hdeg_eq : #{s ∈ P i | x ∈ s} = ∑ A : Finset (Fin n) with x ∈ A, m A i := by
        rw [Finset.card_filter]
        simp only [P, Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        by_cases hx : x ∈ A
        · rcases hm_zero_or_one A i with h | h <;> simp [hx, h]
        · simp [hx]
      rw [hdeg_eq]
      exact hdeg x i

/-! ### Main theorems -/

/-- For positive `n : ℕ`, a natural number `m` equals either `a / n` or the integer ceiling of
`a / n` (`if n ∣ a then a / n else a / n + 1`) if and only if `(m : ℤ)` equals `⌊(a : R) / n⌋` or
`⌈(a : R) / n⌉` in any ordered floor field `R` (such as `ℚ` or `ℝ`). -/
theorem eq_natDiv_or_ite_iff_floor_or_ceil
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R]
    {m a n : ℕ} (hn : 0 < n) :
    (m = a / n ∨ m = if n ∣ a then a / n else a / n + 1) ↔
      ((m : ℤ) = ⌊(a : R) / n⌋ ∨ (m : ℤ) = ⌈(a : R) / n⌉) := by
  have hnR : (0 : R) < (n : R) := Nat.cast_pos.mpr hn
  have hfloor : ⌊(a : R) / n⌋ = ((a / n : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast, le_div_iff₀ hnR, div_lt_iff₀ hnR]
    constructor
    · exact_mod_cast (Nat.mul_comm _ _).trans_le (Nat.mul_div_le a n)
    · have hmod := Nat.div_add_mod a n
      have hlt := Nat.mod_lt a hn
      have hnat : a < (a / n + 1) * n := by nlinarith
      exact_mod_cast hnat
  have hceil : ⌈(a : R) / n⌉ = ((if n ∣ a then a / n else a / n + 1 : ℕ) : ℤ) := by
    split_ifs with hdvd
    · obtain ⟨q, hq⟩ := hdvd
      have ha_eq : (a : R) / n = ((a / n : ℕ) : R) := by
        rw [hq, Nat.mul_div_cancel_left q hn]
        push_cast
        field_simp [hnR.ne']
      rw [ha_eq, ← Int.cast_natCast, Int.ceil_intCast]
    · rw [Int.ceil_eq_iff, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right, lt_div_iff₀ hnR, div_le_iff₀ hnR]
      have hmod := Nat.div_add_mod a n
      have hmod_pos : 0 < a % n := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hdvd)
      have hmod_lt : a % n < n := Nat.mod_lt a hn
      have h1 : (a / n) * n < a := by nlinarith
      have h2 : a ≤ (a / n + 1) * n := by nlinarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [hfloor, hceil]
  exact or_congr Int.natCast_inj.symm Int.natCast_inj.symm

/-- **Baranyai's theorem** (indexed set-family form): for every finite vertex type `V`,
`k ≤ Fintype.card V`, and part sizes `c : Fin t → ℕ` summing to `(Fintype.card V).choose k`, the
`k`-element subsets of `V` can be partitioned into `t` families `P 0, ..., P (t - 1)` such that
`#(P i) = c i` and every vertex `x : V` lies in either `(c i * k) / v` or `⌈(c i * k) / v⌉`
sets of `P i`, where `v = Fintype.card V`. -/
theorem exists_partition_powersetCard_of_sum_eq
    {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ} (hk : k ≤ Fintype.card V)
    (c : Fin t → ℕ) (hc : ∑ i, c i = (Fintype.card V).choose k) :
    ∃ P : Fin t → Finset (Finset V),
      (∀ i, ∀ s ∈ P i, #s = k) ∧
      (∀ i, #(P i) = c i) ∧
      (∀ s : Finset V, #s = k → ∃! i, s ∈ P i) ∧
      (∀ i x,
        #{s ∈ P i | x ∈ s} = (c i * k) / Fintype.card V ∨
        #{s ∈ P i | x ∈ s} =
          if Fintype.card V ∣ c i * k then (c i * k) / Fintype.card V
          else (c i * k) / Fintype.card V + 1) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  obtain ⟨P₀, hcard₀, hpart₀, huniq₀, hdeg₀⟩ := exists_partition_powersetCard_fin hk c hc
  let mapEmb : Finset (Fin (Fintype.card V)) ↪ Finset V :=
    ⟨fun s ↦ s.map e.symm.toEmbedding, Finset.map_injective e.symm.toEmbedding⟩
  let P : Fin t → Finset (Finset V) := fun i ↦ (P₀ i).map mapEmb
  have hmem_iff : ∀ i (s : Finset V), s ∈ P i ↔ s.map e.toEmbedding ∈ P₀ i := by
    intro i s
    simp only [P, mem_map, mapEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u, hu, rfl⟩
      convert hu using 1
      ext y
      simp
    · intro hs
      refine ⟨s.map e.toEmbedding, hs, ?_⟩
      ext x
      simp
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro i s hs
    simp only [P, mem_map, mapEmb, Function.Embedding.coeFn_mk] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    rw [card_map]
    exact hcard₀ i u hu
  · intro i
    rw [Finset.card_map, hpart₀ i]
  · intro s hs
    have hs₀ : (s.map e.toEmbedding).card = k := by rw [card_map, hs]
    obtain ⟨i, hi, hi_uniq⟩ := huniq₀ (s.map e.toEmbedding) hs₀
    exact ⟨i, (hmem_iff i s).mpr hi, fun j hj ↦ hi_uniq j ((hmem_iff j s).mp hj)⟩
  · intro i x
    have hcard_filt : #{s ∈ P i | x ∈ s} = #{u ∈ P₀ i | e x ∈ u} := by
      refine Finset.card_bij (fun s _ ↦ s.map e.toEmbedding) ?_ ?_ ?_
      · intro s hs
        simp only [mem_filter] at hs ⊢
        exact ⟨(hmem_iff i s).mp hs.1, mem_map.mpr ⟨x, hs.2, rfl⟩⟩
      · intro s₁ _ s₂ _ heq
        exact Finset.map_injective e.toEmbedding heq
      · intro u hu
        simp only [mem_filter] at hu
        refine ⟨u.map e.symm.toEmbedding, mem_filter.mpr ⟨(hmem_iff i _).mpr ?_, ?_⟩, ?_⟩
        · convert hu.1 using 1
          ext y
          simp
        · exact mem_map.mpr ⟨e x, hu.2, e.symm_apply_apply x⟩
        · ext y
          simp
    rw [hcard_filt]
    exact hdeg₀ i (e x)

/-- **Baranyai's theorem** with vertex-degree bounds expressed via `Int.floor` and `Int.ceil` over
any ordered floor field `R` (such as `ℚ` or `ℝ`). -/
theorem exists_partition_powersetCard_of_sum_eq_floor_ceil
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R]
    {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ} (hk : k ≤ Fintype.card V)
    (c : Fin t → ℕ) (hc : ∑ i, c i = (Fintype.card V).choose k) :
    ∃ P : Fin t → Finset (Finset V),
      (∀ i, ∀ s ∈ P i, #s = k) ∧
      (∀ i, #(P i) = c i) ∧
      (∀ s : Finset V, #s = k → ∃! i, s ∈ P i) ∧
      (∀ i x,
        (#{s ∈ P i | x ∈ s} : ℤ) = ⌊((c i * k : ℕ) : R) / Fintype.card V⌋ ∨
        (#{s ∈ P i | x ∈ s} : ℤ) = ⌈((c i * k : ℕ) : R) / Fintype.card V⌉) := by
  obtain ⟨P, hcard, hpart, huniq, hdeg⟩ := exists_partition_powersetCard_of_sum_eq hk c hc
  refine ⟨P, hcard, hpart, huniq, fun i x ↦ ?_⟩
  have hv_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  exact (eq_natDiv_or_ite_iff_floor_or_ceil R hv_pos).mp (hdeg i x)

/-- **Baranyai's theorem** (`Finpartition` form): when every prescribed part size `c i` is positive
and `∑ i, c i = (Fintype.card V).choose k`, there exists a `Finpartition` of
`(univ : Finset V).powersetCard k` together with an equivalence `e : P.parts ≃ Fin t` matching
part cardinalities `c i` and almost-regular vertex degrees. -/
theorem exists_finpartition_powersetCard_of_sum_eq
    {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ} (hk : k ≤ Fintype.card V)
    (c : Fin t → ℕ) (hc_pos : ∀ i, 0 < c i)
    (hc : ∑ i, c i = (Fintype.card V).choose k) :
    ∃ (P : Finpartition ((Finset.univ : Finset V).powersetCard k)) (e : P.parts ≃ Fin t),
      (∀ C : P.parts, #C.val = c (e C)) ∧
      (∀ C : P.parts, ∀ x : V,
        #{s ∈ C.val | x ∈ s} = (c (e C) * k) / Fintype.card V ∨
        #{s ∈ C.val | x ∈ s} =
          if Fintype.card V ∣ c (e C) * k then (c (e C) * k) / Fintype.card V
          else (c (e C) * k) / Fintype.card V + 1) := by
  obtain ⟨P, hcard, hpart, huniq, hdeg⟩ := exists_partition_powersetCard_of_sum_eq hk c hc
  have hP_ne : ∀ i, (P i).Nonempty := fun i ↦
    Finset.card_pos.mp ((hpart i).symm ▸ hc_pos i)
  have hP_inj : Function.Injective P := fun i j hij ↦ by
    obtain ⟨s, hs⟩ := hP_ne i
    have hsj : s ∈ P j := hij ▸ hs
    exact (huniq s (hcard i s hs)).unique hs hsj
  let parts : Finset (Finset (Finset V)) := Finset.univ.image P
  have hparts_sub : ∀ C ∈ parts, C ⊆ (Finset.univ : Finset V).powersetCard k := by
    intro C hC s hs
    rw [mem_image] at hC
    obtain ⟨i, -, rfl⟩ := hC
    exact mem_powersetCard.mpr ⟨subset_univ s, hcard i s hs⟩
  have hparts_uniq : ∀ s ∈ (Finset.univ : Finset V).powersetCard k,
      ∃! C, C ∈ parts ∧ s ∈ C := by
    intro s hs
    have hsk : s.card = k := (mem_powersetCard.mp hs).2
    obtain ⟨i, hi, hi_uniq⟩ := huniq s hsk
    refine ⟨P i, ⟨mem_image_of_mem P (mem_univ i), hi⟩, ?_⟩
    rintro C ⟨hC_mem, hsC⟩
    rw [mem_image] at hC_mem
    obtain ⟨j, -, rfl⟩ := hC_mem
    rw [hi_uniq j hsC]
  have hparts_nonempty : ∅ ∉ parts := by
    intro hmem
    rw [mem_image] at hmem
    obtain ⟨i, -, hi⟩ := hmem
    obtain ⟨s, hs⟩ := hP_ne i
    rw [hi] at hs
    exact Finset.notMem_empty s hs
  let Q : Finpartition ((Finset.univ : Finset V).powersetCard k) :=
    Finpartition.ofExistsUnique parts hparts_sub hparts_uniq hparts_nonempty
  let toPart : Fin t → Q.parts := fun i ↦ ⟨P i, by
    simp only [Q, Finpartition.ofExistsUnique_parts, parts]
    exact mem_image_of_mem P (mem_univ i)⟩
  have hbij : Function.Bijective toPart := by
    refine ⟨fun i j hij ↦ hP_inj (congrArg Subtype.val hij), fun C ↦ ?_⟩
    have hC := C.property
    simp only [Q, Finpartition.ofExistsUnique_parts, parts, mem_image, mem_univ, true_and] at hC
    obtain ⟨i, hi⟩ := hC
    exact ⟨i, Subtype.ext hi⟩
  let e : Q.parts ≃ Fin t := (Equiv.ofBijective toPart hbij).symm
  have hC_eq : ∀ C : Q.parts, C.val = P (e C) := fun C ↦ by
    have h := (Equiv.ofBijective toPart hbij).apply_symm_apply C
    exact (congrArg Subtype.val h).symm
  refine ⟨Q, e, fun C ↦ ?_, fun C x ↦ ?_⟩
  · rw [hC_eq C, hpart (e C)]
  · rw [hC_eq C]
    exact hdeg (e C) x

private lemma div_gcd_dvd_choose {v k : ℕ} (hk_pos : 0 < k) (hk : k ≤ v) :
    v / Nat.gcd v k ∣ v.choose k := by
  have hv_pos : 0 < v := hk_pos.trans_le hk
  let g := Nat.gcd v k
  let s := v / g
  let α := k / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right v hk_pos
  have hs_mul : g * s = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left v k)
  have hα_mul : g * α = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right v k)
  have hcop : s.Coprime α := Nat.coprime_div_gcd_div_gcd hg_pos
  have hchoose : v * (v - 1).choose (k - 1) = v.choose k * k := by
    have hv_eq : (v - 1) + 1 = v := Nat.sub_add_cancel hv_pos
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk_pos
    simpa only [hv_eq, hk_eq] using Nat.add_one_mul_choose_eq (v - 1) (k - 1)
  have hmul : s * (v - 1).choose (k - 1) = α * v.choose k := by
    apply Nat.mul_left_cancel hg_pos
    calc
      g * (s * (v - 1).choose (k - 1)) = (g * s) * (v - 1).choose (k - 1) := by ring
      _ = v * (v - 1).choose (k - 1) := by rw [hs_mul]
      _ = v.choose k * k := hchoose
      _ = v.choose k * (g * α) := by rw [hα_mul]
      _ = g * (α * v.choose k) := by ring
  exact hcop.dvd_of_dvd_mul_left ⟨(v - 1).choose (k - 1), hmul.symm⟩

/-- **Regular Baranyai factorization theorem**: whenever `0 < k ≤ v := Fintype.card V`, writing
`g := Nat.gcd v k`, the complete `k`-uniform hypergraph `(univ : Finset V).powersetCard k` admits
a `Finpartition` into `v.choose k / (v / g)` parts, each of cardinality `v / g` and regular vertex
degree `k / g`. -/
theorem exists_finpartition_powersetCard_regular
    {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ Fintype.card V) :
    let v := Fintype.card V
    let g := Nat.gcd v k
    ∃ P : Finpartition ((Finset.univ : Finset V).powersetCard k),
      #P.parts = v.choose k / (v / g) ∧
      ∀ C ∈ P.parts, #C = v / g ∧ ∀ x : V, #{s ∈ C | x ∈ s} = k / g := by
  intro v g
  have hv_pos : 0 < v := hk_pos.trans_le hk
  let s := v / g
  let α := k / g
  let t := v.choose k / s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right v hk_pos
  have hg_le_v : g ≤ v := Nat.gcd_le_left k hv_pos
  have hs_pos : 0 < s := Nat.div_pos hg_le_v hg_pos
  have hs_dvd : s ∣ v.choose k := div_gcd_dvd_choose hk_pos hk
  have hs_mul : g * s = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left v k)
  have hα_mul : g * α = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right v k)
  let c : Fin t → ℕ := fun _ ↦ s
  have hc_sum : ∑ i : Fin t, c i = v.choose k := by
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.div_mul_cancel hs_dvd]
  obtain ⟨P, e, hcard, hdeg⟩ :=
    exists_finpartition_powersetCard_of_sum_eq hk c (fun _ ↦ hs_pos) hc_sum
  have hparts_card : #P.parts = t := by
    rw [← Fintype.card_coe P.parts, Fintype.card_congr e, Fintype.card_fin]
  have hck_eq : ∀ i, c i * k = v * α := fun _ ↦ by
    calc
      s * k = s * (g * α) := by rw [hα_mul]
      _ = (g * s) * α := by ring
      _ = v * α := by rw [hs_mul]
  refine ⟨P, hparts_card, fun C hC ↦ ?_⟩
  have hC_card := hcard ⟨C, hC⟩
  simp only [c] at hC_card
  refine ⟨hC_card, fun x ↦ ?_⟩
  have hC_deg := hdeg ⟨C, hC⟩ x
  have hdiv_eq : (c (e ⟨C, hC⟩) * k) / Fintype.card V = α := by
    rw [hck_eq (e ⟨C, hC⟩), Nat.mul_div_cancel_left α hv_pos]
  have hdvd : Fintype.card V ∣ c (e ⟨C, hC⟩) * k := ⟨α, hck_eq (e ⟨C, hC⟩)⟩
  dsimp only at hC_deg
  simp only [hdiv_eq, hdvd, ↓reduceIte, or_self] at hC_deg
  exact hC_deg

/-- **Baranyai's `1`-factorization theorem**: whenever `0 < k ≤ Fintype.card V` and
`k ∣ Fintype.card V`, the complete `k`-uniform hypergraph `(univ : Finset V).powersetCard k` admits
a `Finpartition` into `(Fintype.card V).choose k / (Fintype.card V / k)` perfect matchings
(`1`-factors), each of size `Fintype.card V / k` and covering every vertex exactly once. -/
theorem exists_finpartition_powersetCard_of_dvd
    {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ Fintype.card V) (hdvd : k ∣ Fintype.card V) :
    ∃ P : Finpartition ((Finset.univ : Finset V).powersetCard k),
      #P.parts = (Fintype.card V).choose k / (Fintype.card V / k) ∧
      ∀ C ∈ P.parts, #C = Fintype.card V / k ∧ ∀ x : V, #{s ∈ C | x ∈ s} = 1 := by
  have hgcd : Nat.gcd (Fintype.card V) k = k := Nat.gcd_eq_right hdvd
  obtain ⟨P, hparts, hdeg⟩ := exists_finpartition_powersetCard_regular (V := V) hk_pos hk
  simp only [hgcd, Nat.div_self hk_pos] at hparts hdeg
  exact ⟨P, hparts, hdeg⟩

/-! ### Concrete witnesses on `Fin 4`, `Fin 5`, and `Fin 6` -/

/-- `K_4` admits a `1`-factorization into `3` perfect matchings of size `2`. -/
theorem exists_oneFactorization_fin_four :
    ∃ P : Finpartition ((Finset.univ : Finset (Fin 4)).powersetCard 2),
      #P.parts = 3 ∧ ∀ C ∈ P.parts, #C = 2 ∧ ∀ x : Fin 4, #{s ∈ C | x ∈ s} = 1 := by
  obtain ⟨P, hparts, hdeg⟩ := exists_finpartition_powersetCard_of_dvd (V := Fin 4) (k := 2)
    (by decide) (by decide) (by decide)
  exact ⟨P, by norm_num at hparts; exact hparts, by simpa using hdeg⟩

/-- `K_6` admits a `1`-factorization into `5` perfect matchings of size `3`. -/
theorem exists_oneFactorization_fin_six :
    ∃ P : Finpartition ((Finset.univ : Finset (Fin 6)).powersetCard 2),
      #P.parts = 5 ∧ ∀ C ∈ P.parts, #C = 3 ∧ ∀ x : Fin 6, #{s ∈ C | x ∈ s} = 1 := by
  obtain ⟨P, hparts, hdeg⟩ := exists_finpartition_powersetCard_of_dvd (V := Fin 6) (k := 2)
    (by decide) (by decide) (by decide)
  exact ⟨P, by norm_num at hparts; exact hparts, by simpa using hdeg⟩

/-- `K_5` admits no `1`-factorization into parts covering every vertex once, since `2 ∤ 5`. -/
theorem not_exists_oneFactorization_fin_five :
    ¬ ∃ P : Finpartition ((Finset.univ : Finset (Fin 5)).powersetCard 2),
      ∀ C ∈ P.parts, ∀ x : Fin 5, #{s ∈ C | x ∈ s} = 1 := by
  rintro ⟨P, hP⟩
  have hne : ((Finset.univ : Finset (Fin 5)).powersetCard 2) ≠ ∅ := by
    rw [Finset.ne_empty_iff_nonempty, ← Finset.card_pos, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    decide
  obtain ⟨C, hC⟩ := P.parts_nonempty hne
  have hdouble : ∑ s ∈ C, #s = ∑ x : Fin 5, #{s ∈ C | x ∈ s} := by
    have hL : ∑ s ∈ C, #s = ∑ s ∈ C, ∑ x : Fin 5, if x ∈ s then 1 else 0 :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hR : ∑ x : Fin 5, #{s ∈ C | x ∈ s} =
        ∑ x : Fin 5, ∑ s ∈ C, if x ∈ s then 1 else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by rw [Finset.card_filter]
    rw [hL, hR, Finset.sum_comm]
  have hleft : ∑ s ∈ C, #s = 2 * #C := by
    have hsz : ∀ s ∈ C, #s = 2 := fun s hs ↦
      (Finset.mem_powersetCard.mp (P.le hC hs)).2
    rw [Finset.sum_congr rfl hsz, Finset.sum_const, smul_eq_mul, mul_comm]
  have hright : ∑ x : Fin 5, #{s ∈ C | x ∈ s} = 5 := by
    rw [Finset.sum_congr rfl fun x _ ↦ hP C hC x, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, mul_one]
  omega

/-- By contrast, `K_5` admits a `2`-factorization into `2` parts of size `5` where every vertex
has degree `2`. -/
theorem exists_twoFactorization_fin_five :
    ∃ P : Finpartition ((Finset.univ : Finset (Fin 5)).powersetCard 2),
      #P.parts = 2 ∧ ∀ C ∈ P.parts, #C = 5 ∧ ∀ x : Fin 5, #{s ∈ C | x ∈ s} = 2 := by
  obtain ⟨P, hparts, hdeg⟩ := exists_finpartition_powersetCard_regular (V := Fin 5) (k := 2)
    (by decide) (by decide)
  exact ⟨P, by norm_num at hparts; exact hparts, by simpa using hdeg⟩

/-- Non-uniform witness on `Fin 4` (`k = 2`, `c i = i + 1` for `i : Fin 3`): the `6` edges of
`K_4` partition into parts of sizes `1, 2, 3` whose vertex degrees lie in `{0, 1}`, `{1}`, and
`{1, 2}`. -/
theorem exists_partition_powersetCard_fin_four_irregular :
    let c : Fin 3 → ℕ := fun i ↦ i.val + 1
    ∃ P : Fin 3 → Finset (Finset (Fin 4)),
      (∀ i, ∀ s ∈ P i, #s = 2) ∧
      (∀ i, #(P i) = c i) ∧
      (∀ s : Finset (Fin 4), #s = 2 → ∃! i, s ∈ P i) ∧
      (∀ x : Fin 4, #{s ∈ P 0 | x ∈ s} = 0 ∨ #{s ∈ P 0 | x ∈ s} = 1) ∧
      (∀ x : Fin 4, #{s ∈ P 1 | x ∈ s} = 1) ∧
      (∀ x : Fin 4, #{s ∈ P 2 | x ∈ s} = 1 ∨ #{s ∈ P 2 | x ∈ s} = 2) := by
  intro c
  have hc : ∑ i : Fin 3, c i = (Fintype.card (Fin 4)).choose 2 := by decide
  obtain ⟨P, hcard, hpart, huniq, hdeg⟩ :=
    exists_partition_powersetCard_of_sum_eq (V := Fin 4) (k := 2) (by decide) c hc
  refine ⟨P, hcard, hpart, huniq, ?_, ?_, ?_⟩
  · simpa [c] using hdeg 0
  · intro x
    simpa [c] using hdeg 1 x
  · simpa [c] using hdeg 2

end Finset

end
