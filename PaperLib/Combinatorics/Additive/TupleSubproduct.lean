module

public import PaperLib.Combinatorics.Additive.Kneser
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Restricted Subproduct Sets of Set-Tuples and Iterated Kneser Theory

This module develops restricted `k`-fold subproduct sets `Finset.tupleProd L k` (additively
`Finset.tupleSum L k`) for finite lists of finite subsets `L : List (Finset G)` in a commutative
group `G`, proves the iterated Kneser theorem for finite lists of nonempty finsets, and develops
the coset-multiplicity functional `Finset.mulTuplePsi` together with its quotient-group and
subgroup-descent invariance identities.

These set-tuple constructions provide the algebraic and quotient-coset foundation for the
chain-singleton absorption proof of the DeVos–Goddyn–Mohar theorem in
`PaperLib.Combinatorics.Additive.SubproductStabilizer`.

## Main declarations

- `Finset.list_prod_card_mul_stabilizer_le`, `Finset.list_sum_card_add_stabilizer_le`: iterated
  Kneser theorem for nonempty lists of nonempty finsets.
- `Finset.tupleProd`, `Finset.tupleSum`: the `k`-fold restricted subproduct (subsum) finset of a
  list of finsets `L : List (Finset G)`.
- `Finset.tupleSupp`, `Finset.tupleMu`, `Finset.cosetNu`, `Finset.mulTuplePsi`,
  `Finset.addTuplePsi`: support, element multiplicity, coset intersection multiplicity, and scaled
  truncated coset-multiplicity functional of a finset list.
- `Finset.mulTuplePsi_eq_quotient`, `Finset.addTuplePsi_eq_quotient`,
  `Finset.mulTuplePsi_subgroup_quotient`, `Finset.addTuplePsi_addSubgroup_quotient`: quotient-group
  and intermediate-subgroup scaling identities for `mulTuplePsi` and `addTuplePsi`.
- `Finset.exists_list_sum_tight_nontrivial_stabilizer`: concrete non-vacuity and sharpness witness
  in `ZMod 6` for iterated Kneser and `tupleSum` with nontrivial stabilizer of cardinality `2`.

## References

* Bela Bajnok, Peter Pal Pach, *On sumsets of nonbases of maximum size*, arXiv:2211.13678 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Pointwise

namespace Finset

/-! ### Iterated Kneser theorem for lists of finsets -/

section IteratedKneser

variable {G : Type*} [CommGroup G] [DecidableEq G]

@[to_additive]
lemma list_prod_nonempty {L : List (Finset G)} (hL : ∀ A ∈ L, A.Nonempty) :
    L.prod.Nonempty := by
  induction L with
  | nil => exact Finset.one_nonempty
  | cons A L' ih =>
    rw [List.prod_cons]
    exact (hL A List.mem_cons_self).mul (ih fun B hB ↦ hL B (List.mem_cons_of_mem A hB))

@[to_additive]
private lemma mulStabilizer_eq_of_subset {S K : Finset G} (hS : S.Nonempty)
    (hSK : S * K = S) (hsub : S.mulStabilizer ⊆ K) :
    S.mulStabilizer = K := by
  apply Finset.Subset.antisymm hsub
  intro k hk
  rw [Finset.mem_mulStabilizer_iff hS]
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [Finset.card_smul_finset])
  obtain ⟨s, hs, rfl⟩ := Finset.mem_smul_finset.mp hx
  rw [smul_eq_mul, mul_comm]
  exact hSK ▸ Finset.mul_mem_mul hs hk

/-- Iterated Kneser's multiplication theorem for a nonempty list of nonempty finsets:
`∑_{A ∈ L} #(A * K) ≤ #L.prod + (L.length - 1) * #K`, where `K := L.prod.mulStabilizer`. -/
@[to_additive
/-- Iterated Kneser's addition theorem for a nonempty list of nonempty finsets:
`∑_{A ∈ L} #(A + K) ≤ #L.sum + (L.length - 1) * #K`, where `K := L.sum.addStabilizer`. -/]
theorem list_prod_card_mul_stabilizer_le :
    ∀ {n : ℕ} {L : List (Finset G)}, L.length = n → L ≠ [] → (∀ A ∈ L, A.Nonempty) →
      (L.map fun A ↦ #(A * L.prod.mulStabilizer)).sum ≤
        #L.prod + (L.length - 1) * #L.prod.mulStabilizer
  | 0, L, hlen, hne, _ => absurd (List.eq_nil_of_length_eq_zero hlen) hne
  | 1, [A], _, _, hL => by
    have hA : A.Nonempty := hL A List.mem_cons_self
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.length_singleton, Nat.sub_self, zero_mul,
      Finset.mul_mulStabilizer_eq_self hA, le_rfl]
  | n + 2, A :: B :: L'', hlen, _, hL => by
    have hA : A.Nonempty := hL A List.mem_cons_self
    have hB : B.Nonempty := hL B (List.mem_cons_of_mem A List.mem_cons_self)
    have hL'' : ∀ C ∈ L'', C.Nonempty :=
      fun C hC ↦ hL C (List.mem_cons_of_mem A (List.mem_cons_of_mem B hC))
    set Q : Finset G := (B :: L'').prod
    have hQ : Q.Nonempty := list_prod_nonempty fun C hC ↦ hL C (List.mem_cons_of_mem A hC)
    set P : Finset G := (A :: B :: L'').prod
    have hP_eq : P = A * Q := List.prod_cons
    have hP : P.Nonempty := hP_eq ▸ hA.mul hQ
    set K : Finset G := P.mulStabilizer
    have hK_ne : K.Nonempty := Finset.mulStabilizer_nonempty hP
    have hKK : K * K = K := Finset.mulStabilizer_mul_self hP
    have hPK : P * K = P := Finset.mul_mulStabilizer_eq_self hP
    have hQK_ne : (Q * K).Nonempty := hQ.mul hK_ne
    have hAQK : A * (Q * K) = P := by rw [← mul_assoc, hP_eq.symm, hPK]
    have hQK_stab : (Q * K).mulStabilizer = K := by
      refine mulStabilizer_eq_of_subset hQK_ne (by rw [mul_assoc, hKK]) ?_
      have hsub := Finset.mulStabilizer_subset_mulStabilizer_mul_left hA hQK_ne
      rwa [hAQK] at hsub
    set L₁ : List (Finset G) := (B * K) :: L''
    have hL₁_prod : L₁.prod = Q * K := by
      simp only [L₁, Q, List.prod_cons]
      ac_rfl
    have hL₁_ne : ∀ C ∈ L₁, C.Nonempty := by
      intro C hC
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact hB.mul hK_ne
      · exact hL'' C hC'
    have ih := list_prod_card_mul_stabilizer_le (n := n + 1)
      (by simp at hlen ⊢; omega) (List.cons_ne_nil _ _) hL₁_ne
    rw [hL₁_prod, hQK_stab] at ih
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih
    rw [mul_assoc, hKK] at ih
    have hkneser := Finset.card_mul_stabilizer_add_le hA hQK_ne
    rw [hAQK] at hkneser
    have hQKK : (Q * K) * K = Q * K := by rw [mul_assoc, hKK]
    rw [hQKK] at hkneser
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    change #(A * K) + (#(B * K) + (L''.map fun C ↦ #(C * K)).sum) ≤
      #P + (L''.length + 1) * #K
    calc #(A * K) + (#(B * K) + (L''.map fun C ↦ #(C * K)).sum)
        ≤ #(A * K) + (#(Q * K) + L''.length * #K) := Nat.add_le_add_left ih _
      _ = (#(A * K) + #(Q * K)) + L''.length * #K := by omega
      _ ≤ (#P + #K) + L''.length * #K := Nat.add_le_add_right hkneser _
      _ = #P + (L''.length + 1) * #K := by rw [add_one_mul]; omega

end IteratedKneser

/-! ### Tuple subproduct sets and multiplicity functionals -/

section TupleSubprod

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- The `k`-fold restricted subproduct set of a list of finsets `L : List (Finset G)`, consisting of
all elements of products `S.prod` over sublists `S` of `L` of length `k`. -/
@[to_additive
/-- The `k`-fold restricted subsum set of a list of finsets `L : List (Finset G)`, consisting of all
elements of sums `S.sum` over sublists `S` of `L` of length `k`. -/]
def tupleProd (L : List (Finset G)) : ℕ → Finset G :=
  L.foldr (fun A f k ↦ match k with | 0 => 1 | k + 1 => A * f k ∪ f (k + 1))
    (fun k ↦ match k with | 0 => 1 | _ + 1 => ∅)

@[to_additive (attr := simp)]
lemma tupleProd_zero (L : List (Finset G)) : tupleProd L 0 = 1 := by
  cases L <;> rfl

@[to_additive (attr := simp)]
lemma tupleProd_nil_succ (k : ℕ) : tupleProd ([] : List (Finset G)) (k + 1) = ∅ :=
  rfl

@[to_additive]
lemma tupleProd_cons_succ (A : Finset G) (L : List (Finset G)) (k : ℕ) :
    tupleProd (A :: L) (k + 1) = A * tupleProd L k ∪ tupleProd L (k + 1) :=
  rfl

@[to_additive]
lemma tupleProd_eq_empty_of_length_lt :
    ∀ {L : List (Finset G)} {k : ℕ}, L.length < k → tupleProd L k = ∅
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | [], _ + 1, _ => rfl
  | _ :: L, k + 1, h => by
    simp only [List.length_cons] at h
    rw [tupleProd_cons_succ, tupleProd_eq_empty_of_length_lt (by omega : L.length < k),
      tupleProd_eq_empty_of_length_lt (by omega : L.length < k + 1), Finset.mul_empty,
      Finset.union_empty]

@[to_additive]
lemma tupleProd_length (L : List (Finset G)) : tupleProd L L.length = L.prod := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    simp only [List.length_cons, tupleProd_cons_succ, ih,
      tupleProd_eq_empty_of_length_lt (Nat.lt_succ_self L.length), Finset.union_empty,
      List.prod_cons]

@[to_additive (attr := simp, grind =)]
lemma mem_tupleProd_iff :
    ∀ {L : List (Finset G)} {k : ℕ} {g : G},
      g ∈ tupleProd L k ↔ ∃ S : List (Finset G), S.Sublist L ∧ S.length = k ∧ g ∈ S.prod
  | L, 0, g => by
    simp only [tupleProd_zero, Finset.mem_one]
    refine ⟨fun hg ↦ ⟨[], List.nil_sublist L, rfl, by simp [hg]⟩, ?_⟩
    rintro ⟨S, _, hlen, hg⟩
    rw [List.eq_nil_of_length_eq_zero hlen] at hg
    simpa using hg
  | [], k + 1, _ => by
    simp only [tupleProd_nil_succ, Finset.notMem_empty, List.sublist_nil, false_iff]
    rintro ⟨S, rfl, hlen, _⟩
    exact Nat.succ_ne_zero k hlen.symm
  | A :: L, k + 1, g => by
    rw [tupleProd_cons_succ, Finset.mem_union, Finset.mem_mul]
    constructor
    · rintro (⟨a, ha, b, hb, rfl⟩ | hg)
      · obtain ⟨S, hSL, hlen, hbS⟩ := mem_tupleProd_iff.mp hb
        refine ⟨A :: S, hSL.cons_cons A, by simp [hlen], ?_⟩
        rw [List.prod_cons]
        exact Finset.mul_mem_mul ha hbS
      · obtain ⟨S, hSL, hlen, hgS⟩ := mem_tupleProd_iff.mp hg
        exact ⟨S, hSL.cons A, hlen, hgS⟩
    · rintro ⟨S, hS, hlen, hgS⟩
      cases hS with
      | cons _ hSL =>
        exact Or.inr (mem_tupleProd_iff.mpr ⟨S, hSL, hlen, hgS⟩)
      | cons_cons _ hSL =>
        rename_i S'
        rw [List.length_cons, Nat.add_right_cancel_iff] at hlen
        rw [List.prod_cons] at hgS
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hgS
        exact Or.inl ⟨a, ha, b, mem_tupleProd_iff.mpr ⟨S', hSL, hlen, hb⟩, rfl⟩

@[to_additive]
lemma tupleProd_perm {L₁ L₂ : List (Finset G)} (hp : L₁.Perm L₂) :
    ∀ k : ℕ, tupleProd L₁ k = tupleProd L₂ k := by
  induction hp with
  | nil => intro _; rfl
  | cons A _ ih =>
    intro k
    cases k with
    | zero => simp only [tupleProd_zero]
    | succ k => simp only [tupleProd_cons_succ, ih]
  | swap A B L =>
    intro k
    cases k with
    | zero => simp only [tupleProd_zero]
    | succ k =>
      cases k with
      | zero =>
        simp only [tupleProd_cons_succ, tupleProd_zero, mul_one]
        ext x
        simp only [Finset.mem_union]
        tauto
      | succ k =>
        simp only [tupleProd_cons_succ, Finset.mul_union, ← mul_assoc, mul_comm B A]
        ext x
        simp only [Finset.mem_union]
        tauto
  | trans _ _ ih₁ ih₂ =>
    intro k
    exact (ih₁ k).trans (ih₂ k)

@[to_additive]
lemma tupleProd_sublist {L₁ L₂ : List (Finset G)} (hs : L₁.Sublist L₂) (k : ℕ) :
    tupleProd L₁ k ⊆ tupleProd L₂ k := by
  intro g hg
  obtain ⟨S, hSL₁, hlen, hgS⟩ := mem_tupleProd_iff.mp hg
  exact mem_tupleProd_iff.mpr ⟨S, hSL₁.trans hs, hlen, hgS⟩

@[to_additive]
lemma mul_tupleProd_subset_append (L₁ L₂ : List (Finset G)) (k₁ k₂ : ℕ) :
    tupleProd L₁ k₁ * tupleProd L₂ k₂ ⊆ tupleProd (L₁ ++ L₂) (k₁ + k₂) := by
  intro g hg
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := Finset.mem_mul.mp hg
  obtain ⟨S₁, hS₁, hl₁, hp₁⟩ := mem_tupleProd_iff.mp hg₁
  obtain ⟨S₂, hS₂, hl₂, hp₂⟩ := mem_tupleProd_iff.mp hg₂
  refine mem_tupleProd_iff.mpr ⟨S₁ ++ S₂, hS₁.append hS₂, ?_, ?_⟩
  · rw [List.length_append, hl₁, hl₂]
  · rw [List.prod_append]
    exact Finset.mul_mem_mul hp₁ hp₂

@[to_additive]
lemma tupleProd_map_hom {Q : Type*} [CommGroup Q] [DecidableEq Q]
    (f : G →* Q) (L : List (Finset G)) (k : ℕ) :
    (tupleProd L k).image f = tupleProd (L.map fun A ↦ A.image f) k := by
  induction L generalizing k with
  | nil =>
    cases k with
    | zero => simp [tupleProd_zero, Finset.singleton_one]
    | succ k => simp [tupleProd_nil_succ]
  | cons A L ih =>
    cases k with
    | zero => simp [tupleProd_zero, Finset.singleton_one]
    | succ k =>
      simp only [List.map_cons, tupleProd_cons_succ, Finset.image_union, ← ih,
        Finset.image_mul]

/-- Union of all finsets in `L : List (Finset α)`. -/
def tupleSupp {α : Type*} [DecidableEq α] (L : List (Finset α)) : Finset α :=
  L.foldr (· ∪ ·) ∅

/-- Number of finsets in `L : List (Finset α)` containing `x : α`. -/
def tupleMu {α : Type*} [DecidableEq α] (L : List (Finset α)) (x : α) : ℕ :=
  L.countP fun A ↦ decide (x ∈ A)

/-- Number of finsets in `L : List (Finset α)` that have nonempty intersection with `c`. -/
def cosetNu {α : Type*} [DecidableEq α] (L : List (Finset α)) (c : Finset α) : ℕ :=
  L.countP fun A ↦ decide (A ∩ c).Nonempty

lemma tupleMu_def {α : Type*} [DecidableEq α] (L : List (Finset α)) (x : α) :
    tupleMu L x = L.countP fun A ↦ decide (x ∈ A) :=
  rfl

lemma cosetNu_def {α : Type*} [DecidableEq α] (L : List (Finset α)) (c : Finset α) :
    cosetNu L c = L.countP fun A ↦ decide (A ∩ c).Nonempty :=
  rfl

@[simp, grind =]
lemma mem_tupleSupp_iff {α : Type*} [DecidableEq α] {L : List (Finset α)} {x : α} :
    x ∈ tupleSupp L ↔ ∃ A ∈ L, x ∈ A := by
  induction L with
  | nil => simp [tupleSupp]
  | cons A L ih =>
    change x ∈ A ∪ tupleSupp L ↔ _
    rw [Finset.mem_union, ih]
    simp

lemma tupleMu_pos_iff {α : Type*} [DecidableEq α] {L : List (Finset α)} {x : α} :
    0 < tupleMu L x ↔ x ∈ tupleSupp L := by
  rw [tupleMu, List.countP_pos_iff, mem_tupleSupp_iff]
  simp only [decide_eq_true_eq]

lemma tupleMu_eq_zero_of_notMem {α : Type*} [DecidableEq α] {L : List (Finset α)} {x : α}
    (hx : x ∉ tupleSupp L) : tupleMu L x = 0 :=
  Nat.eq_zero_of_not_pos fun h ↦ hx (tupleMu_pos_iff.mp h)

lemma tupleSupp_perm {α : Type*} [DecidableEq α] {L₁ L₂ : List (Finset α)}
    (hp : L₁.Perm L₂) : tupleSupp L₁ = tupleSupp L₂ := by
  ext x
  simp only [mem_tupleSupp_iff, hp.mem_iff]

lemma tupleMu_perm {α : Type*} [DecidableEq α] {L₁ L₂ : List (Finset α)}
    (hp : L₁.Perm L₂) (x : α) : tupleMu L₁ x = tupleMu L₂ x :=
  hp.countP_eq _

lemma cosetNu_perm {α : Type*} [DecidableEq α] {L₁ L₂ : List (Finset α)}
    (hp : L₁.Perm L₂) (c : Finset α) : cosetNu L₁ c = cosetNu L₂ c :=
  hp.countP_eq _

lemma tupleMu_le_length {α : Type*} [DecidableEq α] (L : List (Finset α)) (x : α) :
    tupleMu L x ≤ L.length :=
  List.countP_le_length

lemma sum_tupleMu_eq_sum_card {α : Type*} [DecidableEq α] (L : List (Finset α)) :
    ∑ x ∈ tupleSupp L, tupleMu L x = (L.map Finset.card).sum := by
  induction L with
  | nil => simp [tupleSupp]
  | cons A L ih =>
    have hsubA : A ⊆ tupleSupp (A :: L) := Finset.subset_union_left
    have hsubL : tupleSupp L ⊆ tupleSupp (A :: L) := Finset.subset_union_right
    have h_step : ∀ x, tupleMu (A :: L) x = (if x ∈ A then 1 else 0) + tupleMu L x := by
      intro x
      simp only [tupleMu, List.countP_cons, decide_eq_true_eq]
      omega
    simp_rw [h_step, Finset.sum_add_distrib]
    have hA_sum : (∑ x ∈ tupleSupp (A :: L), if x ∈ A then 1 else 0) = #A := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsubA]
    have hL_sum : ∑ x ∈ tupleSupp (A :: L), tupleMu L x = ∑ x ∈ tupleSupp L, tupleMu L x := by
      symm
      exact Finset.sum_subset hsubL fun x _ hx ↦ tupleMu_eq_zero_of_notMem hx
    rw [hA_sum, hL_sum, ih, List.map_cons, List.sum_cons]

lemma tupleSupp_map_singleton {α : Type*} [DecidableEq α] (l : List α) :
    tupleSupp (l.map fun a ↦ ({a} : Finset α)) = (Multiset.ofList l).toFinset := by
  ext x
  simp [mem_tupleSupp_iff]

lemma tupleMu_map_singleton {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    tupleMu (l.map fun a ↦ ({a} : Finset α)) x = (Multiset.ofList l).count x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, tupleMu, List.countP_cons, Finset.mem_singleton, decide_eq_true_eq]
    have hcount : ((a :: l : List α) : Multiset α).count x =
        (if x = a then 1 else 0) + (Multiset.ofList l).count x := by
      change (a ::ₘ Multiset.ofList l).count x = _
      rw [Multiset.count_cons]
      split_ifs with h <;> omega
    change tupleMu (l.map fun b ↦ ({b} : Finset α)) x + (if x = a then 1 else 0) = _
    rw [ih, hcount]
    omega

@[to_additive tupleSum_one_eq_tupleSupp]
lemma tupleProd_one_eq_tupleSupp (L : List (Finset G)) :
    tupleProd L 1 = tupleSupp L := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    simp only [tupleProd_cons_succ, tupleProd_zero, mul_one, ih, tupleSupp, List.foldr_cons]

/-- Truncated coset-multiplicity functional scaled by `#K`:
`(∑ c ∈ (tupleSupp L).image (· • K), min k (cosetNu L c)) * #K`. -/
@[to_additive
/-- Additive truncated coset-multiplicity functional scaled by `#K`:
`(∑ c ∈ (tupleSupp L).image (· +ᵥ K), min k (cosetNu L c)) * #K`. -/]
def mulTuplePsi (L : List (Finset G)) (k : ℕ) (K : Finset G) : ℕ :=
  (∑ c ∈ (tupleSupp L).image (fun g ↦ g • K), min k (cosetNu L c)) * #K

@[to_additive]
lemma mulTuplePsi_perm {L₁ L₂ : List (Finset G)} (hp : L₁.Perm L₂) (k : ℕ) (K : Finset G) :
    mulTuplePsi L₁ k K = mulTuplePsi L₂ k K := by
  simp only [mulTuplePsi, tupleSupp_perm hp, cosetNu_perm hp]

/-! ### Quotient-coset scaling identities -/

private lemma sum_image_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f₁ : α → β) (f₂ : α → γ) (F₁ : β → ℕ) (F₂ : γ → ℕ)
    (h_iff : ∀ x ∈ s, ∀ y ∈ s, f₁ x = f₁ y ↔ f₂ x = f₂ y)
    (h_val : ∀ x ∈ s, F₁ (f₁ x) = F₂ (f₂ x)) :
    ∑ b ∈ s.image f₁, F₁ b = ∑ c ∈ s.image f₂, F₂ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    have hs_iff : ∀ x ∈ s, ∀ y ∈ s, f₁ x = f₁ y ↔ f₂ x = f₂ y :=
      fun x hx y hy ↦ h_iff x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have hs_val : ∀ x ∈ s, F₁ (f₁ x) = F₂ (f₂ x) :=
      fun x hx ↦ h_val x (Finset.mem_insert_of_mem hx)
    have hmem_iff : f₁ a ∈ s.image f₁ ↔ f₂ a ∈ s.image f₂ := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨y, hy, hfy⟩ ↦ ⟨y, hy, (h_iff y (Finset.mem_insert_of_mem hy) a
        (Finset.mem_insert_self a s)).mp hfy⟩,
        fun ⟨y, hy, hfy⟩ ↦ ⟨y, hy, (h_iff y (Finset.mem_insert_of_mem hy) a
        (Finset.mem_insert_self a s)).mpr hfy⟩⟩
    rw [Finset.image_insert, Finset.image_insert]
    by_cases hmem : f₁ a ∈ s.image f₁
    · rw [Finset.insert_eq_of_mem hmem, Finset.insert_eq_of_mem (hmem_iff.mp hmem)]
      exact ih hs_iff hs_val
    · have hmem₂ : f₂ a ∉ s.image f₂ := fun h ↦ hmem (hmem_iff.mpr h)
      rw [Finset.sum_insert hmem, Finset.sum_insert hmem₂,
        h_val a (Finset.mem_insert_self a s), ih hs_iff hs_val]

@[to_additive]
lemma mulTuplePsi_singleton_one (L : List (Finset G)) (k : ℕ) :
    mulTuplePsi L k {1} = ∑ g ∈ tupleSupp L, min k (tupleMu L g) := by
  have hsmul : ∀ g : G, g • ({1} : Finset G) = {g} := by
    intro g
    ext y
    simp
  have hnu : ∀ g : G, cosetNu L (g • ({1} : Finset G)) = tupleMu L g := by
    intro g
    simp only [cosetNu, tupleMu, hsmul]
    congr 1
    ext A
    by_cases hg : g ∈ A <;> simp [hg]
  simp only [mulTuplePsi, Finset.card_singleton, mul_one]
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun g _ ↦ by rw [hnu]
  · intro x _ y _ hxy
    simpa [hsmul] using hxy

@[to_additive]
lemma mulTuplePsi_eq_sum_of_card_eq_one (L : List (Finset G)) (k : ℕ) {K : Finset G}
    (h1 : (1 : G) ∈ K) (hcard : #K = 1) :
    mulTuplePsi L k K = ∑ g ∈ tupleSupp L, min k (tupleMu L g) := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  rw [ha] at h1 ⊢
  rw [(Finset.mem_singleton.mp h1).symm]
  exact mulTuplePsi_singleton_one L k

@[to_additive]
lemma smul_finset_eq_iff_of_subgroup {K : Finset G} (h1 : (1 : G) ∈ K)
    (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (hinv : ∀ x ∈ K, x⁻¹ ∈ K) (g₁ g₂ : G) :
    g₁ • K = g₂ • K ↔ g₂⁻¹ * g₁ ∈ K := by
  constructor
  · intro heq
    have hg₁ : g₁ ∈ g₂ • K := heq ▸ Finset.mem_smul_finset.mpr ⟨1, h1, mul_one g₁⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hg₁
    simpa [smul_eq_mul] using hy
  · intro hmem
    ext z
    simp only [Finset.mem_smul_finset, smul_eq_mul]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(g₂⁻¹ * g₁) * y, hmul _ hmem _ hy, by rw [← mul_assoc, mul_inv_cancel_left]⟩
    · rintro ⟨y, hy, rfl⟩
      have hmem' : g₁⁻¹ * g₂ ∈ K := by
        have := hinv _ hmem
        rwa [mul_inv_rev, inv_inv] at this
      exact ⟨(g₁⁻¹ * g₂) * y, hmul _ hmem' _ hy, by rw [← mul_assoc, mul_inv_cancel_left]⟩

/-- Quotient representation of `mulTuplePsi`: for any subgroup `H` with finite carrier `K`,
`mulTuplePsi L k K` equals `#K` times the sum of `k`-truncated element multiplicities of the
quotient-projected tuple `L.map (Finset.image (QuotientGroup.mk' H))`. -/
@[to_additive
/-- Quotient representation of `addTuplePsi`: for any additive subgroup `H` with finite carrier `K`,
`addTuplePsi L k K` equals `#K` times the sum of `k`-truncated element multiplicities of the
quotient-projected tuple `L.map (Finset.image (QuotientAddGroup.mk' H))`. -/]
lemma mulTuplePsi_eq_quotient (H : Subgroup G) {K : Finset G}
    (hK : ∀ g, g ∈ K ↔ g ∈ H) [DecidableEq (G ⧸ H)] (L : List (Finset G)) (k : ℕ) :
    mulTuplePsi L k K =
      (∑ q ∈ tupleSupp (L.map fun A ↦ A.image (QuotientGroup.mk' H)),
        min k (tupleMu (L.map fun A ↦ A.image (QuotientGroup.mk' H)) q)) * #K := by
  set π := QuotientGroup.mk' H
  set L_Q := L.map fun A ↦ A.image π
  have h1 : (1 : G) ∈ K := (hK 1).mpr H.one_mem
  have hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K :=
    fun x hx y hy ↦ (hK _).mpr (H.mul_mem ((hK x).mp hx) ((hK y).mp hy))
  have hinv : ∀ x ∈ K, x⁻¹ ∈ K := fun x hx ↦ (hK _).mpr (H.inv_mem ((hK x).mp hx))
  have hsupp : tupleSupp L_Q = (tupleSupp L).image π := by
    ext q
    simp only [L_Q, mem_tupleSupp_iff, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, hq⟩
      obtain ⟨a, ha, hqa⟩ := Finset.mem_image.mp hq
      exact ⟨a, ⟨A, hA, ha⟩, hqa⟩
    · rintro ⟨a, ⟨A, hA, ha⟩, hqa⟩
      exact ⟨A.image π, ⟨A, hA, rfl⟩, Finset.mem_image.mpr ⟨a, ha, hqa⟩⟩
  have hinter : ∀ (A : Finset G) (g : G), (A ∩ (g • K)).Nonempty ↔ π g ∈ A.image π := by
    intro A g
    simp only [Finset.Nonempty, Finset.mem_inter, Finset.mem_smul_finset, smul_eq_mul,
      Finset.mem_image]
    constructor
    · rintro ⟨a, ha, y, hy, rfl⟩
      refine ⟨g * y, ha, ?_⟩
      have hy1 : π y = 1 := (QuotientGroup.eq_one_iff y).mpr ((hK y).mp hy)
      rw [map_mul, hy1, mul_one]
    · rintro ⟨a, ha, hpa⟩
      have hmem : g⁻¹ * a ∈ K := (hK _).mpr (QuotientGroup.eq.mp hpa.symm)
      exact ⟨a, ha, g⁻¹ * a, hmem, mul_inv_cancel_left g a⟩
  have hnu : ∀ g : G, cosetNu L (g • K) = tupleMu L_Q (π g) := by
    intro g
    simp only [cosetNu, tupleMu, L_Q, List.countP_map]
    congr 1
    ext A
    simp [hinter A g]
  rw [mulTuplePsi, hsupp]
  congr 1
  refine sum_image_eq_of_iff (tupleSupp L) (fun g ↦ g • K) π
    (fun c ↦ min k (cosetNu L c)) (fun q ↦ min k (tupleMu L_Q q)) ?_ ?_
  · intro x _ y _
    rw [smul_finset_eq_iff_of_subgroup h1 hmul hinv, hK, ← QuotientGroup.eq]
    exact eq_comm
  · intro x _
    rw [hnu]

@[to_additive]
lemma smul_image_quotient_props {K K' : Finset G} (H' : Subgroup G)
    (h1 : (1 : G) ∈ K) (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (hinv : ∀ x ∈ K, x⁻¹ ∈ K)
    (hK' : ∀ g, g ∈ K' ↔ g ∈ H') (hsub : K' ⊆ K) [DecidableEq (G ⧸ H')] :
    let π' := QuotientGroup.mk' H'
    (∀ u : G, (u • K).image π' = π' u • K.image π') ∧
    (∀ (A : Finset G) (u : G), (A ∩ (u • K)).image π' = A.image π' ∩ (u • K).image π') ∧
    (∀ u₁ u₂ : G, (u₁ • K).image π' = (u₂ • K).image π' ↔ u₁ • K = u₂ • K) ∧
    (∀ (L : List (Finset G)) (u : G),
      cosetNu (L.map fun A ↦ A.image π') ((u • K).image π') = cosetNu L (u • K)) := by
  intro π'
  set K_Q := K.image π'
  have h1Q : (1 : G ⧸ H') ∈ K_Q := Finset.mem_image.mpr ⟨1, h1, map_one π'⟩
  have hmulQ : ∀ x ∈ K_Q, ∀ y ∈ K_Q, x * y ∈ K_Q := by
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨x * y, hmul x hx y hy, map_mul π' x y⟩
  have hinvQ : ∀ x ∈ K_Q, x⁻¹ ∈ K_Q := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨x⁻¹, hinv x hx, map_inv π' x⟩
  have himg : ∀ u : G, (u • K).image π' = π' u • K_Q := by
    intro u
    ext q
    simp only [K_Q, Finset.mem_image, Finset.mem_smul_finset, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨π' y, ⟨y, hy, rfl⟩, (map_mul π' u y).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨u * y, ⟨y, hy, rfl⟩, map_mul π' u y⟩
  have hinter : ∀ (A : Finset G) (u : G),
      (A ∩ (u • K)).image π' = A.image π' ∩ (u • K).image π' := by
    intro A u
    apply Finset.Subset.antisymm (Finset.image_inter_subset _ _ _)
    intro q hq
    obtain ⟨hqA, hqu⟩ := Finset.mem_inter.mp hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqA
    obtain ⟨w, hw, hpw⟩ := Finset.mem_image.mp hqu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hw
    have hz : (u • y)⁻¹ * a ∈ K := hsub ((hK' _).mpr (QuotientGroup.eq.mp hpw))
    refine Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨ha, ?_⟩)
    refine Finset.mem_smul_finset.mpr ⟨y * ((u • y)⁻¹ * a), hmul y hy _ hz, ?_⟩
    simp only [smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel_left]
  have hinj : ∀ u₁ u₂ : G, (u₁ • K).image π' = (u₂ • K).image π' ↔ u₁ • K = u₂ • K := by
    intro u₁ u₂
    rw [himg u₁, himg u₂, smul_finset_eq_iff_of_subgroup h1Q hmulQ hinvQ,
      smul_finset_eq_iff_of_subgroup h1 hmul hinv, ← map_inv, ← map_mul]
    simp only [K_Q, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, hpw⟩
      have hz : w⁻¹ * (u₂⁻¹ * u₁) ∈ K := hsub ((hK' _).mpr (QuotientGroup.eq.mp hpw))
      have := hmul w hw _ hz
      rwa [mul_inv_cancel_left] at this
    · intro hmem
      exact ⟨u₂⁻¹ * u₁, hmem, rfl⟩
  have hnu : ∀ (L : List (Finset G)) (u : G),
      cosetNu (L.map fun A ↦ A.image π') ((u • K).image π') = cosetNu L (u • K) := by
    intro L u
    simp only [cosetNu, List.countP_map]
    congr 1
    ext A
    simp [← hinter A u]
  exact ⟨himg, hinter, hinj, hnu⟩

/-- Intermediate-subgroup scaling of `mulTuplePsi`: for any finite subgroup carrier `K` containing
the finite carrier `K'` of a subgroup `H'`, `mulTuplePsi L k K` factors through the quotient
`G ⧸ H'` via `#K'` times `mulTuplePsi` of the projected tuple and subgroup `K.image π'`. -/
@[to_additive
/-- Intermediate-subgroup scaling of `addTuplePsi`: for any finite additive subgroup carrier `K`
containing the finite carrier `K'` of an additive subgroup `H'`, `addTuplePsi L k K` factors through
the quotient `G ⧸ H'` via `#K'` times `addTuplePsi` of the projected tuple and subgroup
`K.image π'`. -/]
lemma mulTuplePsi_subgroup_quotient {K K' : Finset G} (H' : Subgroup G)
    (h1 : (1 : G) ∈ K) (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (hinv : ∀ x ∈ K, x⁻¹ ∈ K)
    (hK' : ∀ g, g ∈ K' ↔ g ∈ H') (hsub : K' ⊆ K) [DecidableEq (G ⧸ H')]
    (L : List (Finset G)) (k : ℕ) :
    let π' := QuotientGroup.mk' H'
    #K = #(K.image π') * #K' ∧
      mulTuplePsi L k K =
        mulTuplePsi (L.map fun A ↦ A.image π') k (K.image π') * #K' := by
  intro π'
  obtain ⟨himg, _, hinj, hnu⟩ := smul_image_quotient_props H' h1 hmul hinv hK' hsub
  have hKK' : K * K' = K := by
    apply Finset.Subset.antisymm
    · rintro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp hz
      exact hmul x hx y (hsub hy)
    · intro x hx
      exact Finset.mem_mul.mpr ⟨x, hx, 1, (hK' 1).mpr H'.one_mem, mul_one x⟩
  have hcardK : #K = #(K.image π') * #K' := by
    have hc := Finset.card_mul_subgroup_eq_card_image_mul_card H' hK' K
    rwa [hKK'] at hc
  refine ⟨hcardK, ?_⟩
  set L_Q := L.map fun A ↦ A.image π'
  set K_Q := K.image π'
  have hsupp : (tupleSupp L_Q).image (fun q ↦ q • K_Q) =
      (tupleSupp L).image (fun g ↦ (g • K).image π') := by
    ext c
    simp only [L_Q, Finset.mem_image, mem_tupleSupp_iff, List.mem_map]
    constructor
    · rintro ⟨q, ⟨_, ⟨A, hA, rfl⟩, hq⟩, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨a, ⟨A, hA, ha⟩, himg a⟩
    · rintro ⟨a, ⟨A, hA, ha⟩, rfl⟩
      exact ⟨π' a, ⟨A.image π', ⟨A, hA, rfl⟩, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩, (himg a).symm⟩
  rw [mulTuplePsi, mulTuplePsi, hcardK, ← mul_assoc]
  congr 2
  rw [hsupp]
  refine sum_image_eq_of_iff (tupleSupp L) (fun g ↦ g • K) (fun g ↦ (g • K).image π')
    (fun c ↦ min k (cosetNu L c)) (fun c ↦ min k (cosetNu L_Q c)) ?_ ?_
  · intro x _ y _
    exact (hinj x y).symm
  · intro x _
    rw [hnu L x]

private lemma exists_max_nat_le {P : ℕ → Prop} {B : ℕ}
    (h0 : ∃ n, P n) (hB : ∀ n, P n → n ≤ B) :
    ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  induction B with
  | zero =>
    obtain ⟨n, hn⟩ := h0
    exact ⟨n, hn, fun k hk ↦ by have := hB k hk; omega⟩
  | succ B ih =>
    by_cases hsucc : P (B + 1)
    · exact ⟨B + 1, hsucc, fun k hk ↦ hB k hk⟩
    · refine ih fun k hk ↦ Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (hB k hk) ?_)
      rintro rfl
      exact hsucc hk

private lemma min_sub_min_le {k r N M a b : ℕ}
    (hrk : r ≤ k) (hrN : r ≤ N) (hMk : M ≤ k - r) (hbN : b ≤ N) (haM : a ≤ M) :
    r + min k (a + b) ≤ min k (N + M) + min r b := by
  omega

private lemma countP_sub_le_length_sub {α : Type*} {M L : List α} (P : α → Bool)
    (h : M.Sublist L) :
    L.countP P - M.countP P ≤ L.length - M.length := by
  induction h with
  | slnil => simp
  | @cons M L a h' ih =>
    have hlen : M.length ≤ L.length := h'.length_le
    have hcnt : M.countP P ≤ L.countP P := h'.countP_le
    simp only [List.countP_cons, List.length_cons]
    cases P a <;> simp <;> omega
  | @cons_cons M L a _ ih =>
    simp only [List.countP_cons, List.length_cons]
    cases P a <;> simp <;> omega

private lemma sum_mul_nat {α : Type*} (s : Finset α) (f : α → ℕ) (n : ℕ) :
    (∑ x ∈ s, f x) * n = ∑ x ∈ s, f x * n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mul, ih]

@[to_additive]
private lemma mem_list_prod_iff_exists_pairs :
    ∀ {S : List (Finset G)} {g : G},
      g ∈ S.prod ↔ ∃ pairs : List (Finset G × G),
        pairs.map Prod.fst = S ∧ (∀ p ∈ pairs, p.2 ∈ p.1) ∧ (pairs.map Prod.snd).prod = g
  | [], g => by
    simp only [List.prod_nil, Finset.mem_one]
    refine ⟨fun hg ↦ ⟨[], rfl, by simp, hg.symm⟩, ?_⟩
    rintro ⟨pairs, hmap, _, hprod⟩
    rw [List.map_eq_nil_iff.mp hmap] at hprod
    exact hprod.symm
  | A :: S, g => by
    rw [List.prod_cons, Finset.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨pairs, hmap, hmem, hprod⟩ := mem_list_prod_iff_exists_pairs.mp hb
      refine ⟨(A, a) :: pairs, by simp [hmap], ?_, by simp [hprod]⟩
      rintro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ha
      · exact hmem p hp'
    · rintro ⟨pairs, hmap, hmem, hprod⟩
      cases pairs with
      | nil => simp at hmap
      | cons p pairs' =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        obtain ⟨rfl, hmap'⟩ := hmap
        refine ⟨p.2, hmem p List.mem_cons_self, (pairs'.map Prod.snd).prod, ?_, ?_⟩
        · exact mem_list_prod_iff_exists_pairs.mpr
            ⟨pairs', hmap', fun q hq ↦ hmem q (List.mem_cons_of_mem p hq), rfl⟩
        · simpa using hprod

@[to_additive]
private lemma map_singleton_prod (ss : List G) :
    (ss.map fun s ↦ ({s} : Finset G)).prod = {ss.prod} := by
  induction ss with
  | nil => simp [Finset.singleton_one]
  | cons s ss ih => simp [List.prod_cons, ih]

@[to_additive]
lemma tupleProd_cons_singleton_succ (A : Finset G) (x : G) (R : List (Finset G)) (m : ℕ) :
    tupleProd (A :: ({x} : Finset G) :: R) (m + 2) =
      A * ({x} * tupleProd R m) ∪ tupleProd (insert x A :: R) (m + 2) := by
  rw [tupleProd_cons_succ, tupleProd_cons_succ, tupleProd_cons_succ,
    tupleProd_cons_succ, Finset.mul_union]
  have hinsert : insert x A = A ∪ {x} := Finset.union_comm {x} A ▸ rfl
  rw [hinsert, Finset.union_mul]
  ext g
  simp only [Finset.mem_union]
  tauto

@[to_additive]
lemma list_prod_tupleProd_subset (blocks : List (List (Finset G) × ℕ)) :
    (blocks.map fun b ↦ tupleProd b.1 b.2).prod ⊆
      tupleProd (blocks.flatMap Prod.fst) (blocks.map Prod.snd).sum := by
  induction blocks with
  | nil => simp [tupleProd_zero]
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.sum_cons]
    exact (Finset.mul_subset_mul_left ih).trans (mul_tupleProd_subset_append _ _ _ _)

@[to_additive]
lemma list_prod_subset_smul {K : Finset G} (h1 : (1 : G) ∈ K)
    (hmul : ∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) :
    ∀ {fs : List (Finset G)} {gs : List G},
      List.Forall₂ (fun F g ↦ F ⊆ g • K) fs gs → fs.prod ⊆ gs.prod • K
  | [], [], .nil => by
    intro z hz
    rw [List.prod_nil, Finset.mem_one] at hz
    exact Finset.mem_smul_finset.mpr ⟨1, h1, by simp [hz]⟩
  | F :: fs, g :: gs, .cons hFg hrest => by
    intro z hz
    rw [List.prod_cons] at hz ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hz
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_smul_finset.mp (hFg ha)
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_smul_finset.mp
      (list_prod_subset_smul h1 hmul hrest hb)
    refine Finset.mem_smul_finset.mpr ⟨y₁ * y₂, hmul y₁ hy₁ y₂ hy₂, ?_⟩
    simp only [smul_eq_mul]
    ac_rfl

@[to_additive]
lemma tupleProd_subset_pow_smul {K : Finset G} (h1 : (1 : G) ∈ K)
    (hmul : ∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) {M : List (Finset G)} {u : G} {r : ℕ}
    (hM : ∀ B ∈ M, B ⊆ u • K) :
    tupleProd M r ⊆ u ^ r • K := by
  intro w hw
  obtain ⟨S, hSM, hlen, hwS⟩ := mem_tupleProd_iff.mp hw
  have hforall : List.Forall₂ (fun F g ↦ F ⊆ g • K) S (List.replicate r u) := by
    rw [← hlen]
    clear hlen hwS
    induction S with
    | nil => exact .nil
    | cons B S' ih =>
      exact .cons (hM B (hSM.subset List.mem_cons_self))
        (ih ((List.tail_sublist (B :: S')).trans hSM))
  exact List.prod_replicate r u ▸ list_prod_subset_smul h1 hmul hforall hwS

@[to_additive]
lemma tupleProd_mono_forall₂ :
    ∀ {L₁ L₂ : List (Finset G)},
      List.Forall₂ (· ⊆ ·) L₁ L₂ → ∀ k : ℕ, tupleProd L₁ k ⊆ tupleProd L₂ k
  | [], [], .nil, k => by cases k <;> simp
  | _ :: _, _ :: _, .cons _ hL, 0 => by simp
  | _ :: _, _ :: _, .cons hAB hL, k + 1 =>
    Finset.union_subset_union
      (Finset.mul_subset_mul hAB (tupleProd_mono_forall₂ hL k))
      (tupleProd_mono_forall₂ hL (k + 1))

private lemma tupleMu_filter_inter {α : Type*} [DecidableEq α] (L : List (Finset α))
    {c : Finset α} {q : α} (hq : q ∈ c) :
    tupleMu L q = tupleMu (L.filter fun A ↦ decide (A ∩ c).Nonempty) q := by
  simp only [tupleMu, List.countP_filter]
  congr 1
  ext A
  by_cases hqA : q ∈ A
  · have hne : (A ∩ c).Nonempty := ⟨q, Finset.mem_inter.mpr ⟨hqA, hq⟩⟩
    simp [hqA, hne]
  · simp [hqA]

/-- Per-coset overcount of `d * min k (cosetNu L c)` relative to `∑_{q ∈ c} min k (tupleMu L q)`. -/
def cosetDelta {α : Type*} [DecidableEq α] (L : List (Finset α)) (k d : ℕ) (c : Finset α) : ℕ :=
  d * min k (cosetNu L c) - ∑ q ∈ c, min k (tupleMu L q)

private lemma sum_min_tupleMu_le_mul_min_cosetNu {α : Type*} [DecidableEq α]
    (L : List (Finset α)) (k : ℕ) (c : Finset α) :
    ∑ q ∈ c, min k (tupleMu L q) ≤ #c * min k (cosetNu L c) := by
  have hle : ∀ q ∈ c, min k (tupleMu L q) ≤ min k (cosetNu L c) := by
    intro q hq
    have hmu : tupleMu L q ≤ cosetNu L c := by
      simp only [tupleMu, cosetNu]
      refine List.countP_mono_left fun A _ hqA ↦ ?_
      rw [decide_eq_true_eq] at hqA ⊢
      exact ⟨q, Finset.mem_inter.mpr ⟨hqA, hq⟩⟩
    omega
  calc ∑ q ∈ c, min k (tupleMu L q)
      ≤ ∑ _q ∈ c, min k (cosetNu L c) := Finset.sum_le_sum hle
    _ = #c * min k (cosetNu L c) := by rw [Finset.sum_const, smul_eq_mul]

/-- Total `cosetDelta` over any family of `K`-cosets plus `mulTuplePsi L k {1}` is at most
`mulTuplePsi L k K`. -/
@[to_additive
/-- Total `cosetDelta` over any family of `K`-cosets plus `addTuplePsi L k {0}` is at most
`addTuplePsi L k K`. -/]
lemma sum_cosetDelta_le_sub_mulTuplePsi {K : Finset G}
    (h1 : (1 : G) ∈ K) (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (hinv : ∀ x ∈ K, x⁻¹ ∈ K)
    (L : List (Finset G)) (k : ℕ) {E : Finset (Finset G)}
    (hE : ∀ c ∈ E, ∃ g : G, c = g • K) :
    (∑ c ∈ E, cosetDelta L k #K c) + mulTuplePsi L k {1} ≤ mulTuplePsi L k K := by
  set C_all := (tupleSupp L).image (fun g ↦ g • K)
  have hsub_sum : ∑ c ∈ E, cosetDelta L k #K c ≤ ∑ c ∈ C_all, cosetDelta L k #K c := by
    refine Finset.sum_le_sum_of_ne_zero fun c hc hne ↦ ?_
    obtain ⟨g, rfl⟩ := hE c hc
    by_contra hnot
    have hnu0 : cosetNu L (g • K) = 0 := by
      rw [cosetNu, List.countP_eq_zero]
      intro A hA
      simp only [decide_eq_true_eq]
      rintro ⟨a, ha⟩
      obtain ⟨haA, hagK⟩ := Finset.mem_inter.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hagK
      have heq : (g • y) • K = g • K := by
        rw [smul_finset_eq_iff_of_subgroup h1 hmul hinv]
        simpa [smul_eq_mul, ← mul_assoc] using hy
      exact hnot (heq ▸ Finset.mem_image_of_mem _ (mem_tupleSupp_iff.mpr ⟨A, hA, haA⟩))
    simp [cosetDelta, hnu0] at hne
  have hcard : ∀ c ∈ C_all, #c = #K := by
    intro c hc
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.card_smul_finset g K
  have hexact : ∀ c ∈ C_all,
      cosetDelta L k #K c + ∑ q ∈ c, min k (tupleMu L q) = #K * min k (cosetNu L c) := by
    intro c hc
    rw [cosetDelta, Nat.sub_add_cancel]
    rw [← hcard c hc]
    exact sum_min_tupleMu_le_mul_min_cosetNu L k c
  have hdisj : (C_all : Set (Finset G)).PairwiseDisjoint id := by
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨g₂, _, rfl⟩ := Finset.mem_image.mp hc₂
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_smul_finset.mp hz₁
    obtain ⟨y₂, hy₂, hzy₂⟩ := Finset.mem_smul_finset.mp hz₂
    rw [smul_finset_eq_iff_of_subgroup h1 hmul hinv]
    have hg : g₂⁻¹ * g₁ = y₂ * y₁⁻¹ := by
      simp only [smul_eq_mul] at hzy₂
      calc g₂⁻¹ * g₁ = g₂⁻¹ * (g₁ * y₁) * y₁⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
        _ = y₂ * y₁⁻¹ := by rw [← hzy₂, inv_mul_cancel_left]
    rw [hg]
    exact hmul y₂ hy₂ y₁⁻¹ (hinv y₁ hy₁)
  have hbiUnion : ∑ c ∈ C_all, ∑ q ∈ c, min k (tupleMu L q) = mulTuplePsi L k {1} := by
    change ∑ c ∈ C_all, ∑ q ∈ id c, min k (tupleMu L q) = mulTuplePsi L k {1}
    rw [← Finset.sum_biUnion hdisj, mulTuplePsi_singleton_one]
    symm
    refine Finset.sum_subset (fun g hg ↦ Finset.mem_biUnion.mpr ⟨g • K,
      Finset.mem_image_of_mem _ hg, Finset.mem_smul_finset.mpr ⟨1, h1, mul_one g⟩⟩) ?_
    intro g _ hg
    rw [tupleMu_eq_zero_of_notMem hg, Nat.min_zero]
  calc (∑ c ∈ E, cosetDelta L k #K c) + mulTuplePsi L k {1}
      ≤ (∑ c ∈ C_all, cosetDelta L k #K c) + ∑ c ∈ C_all, ∑ q ∈ c, min k (tupleMu L q) := by
        rw [hbiUnion]
        exact Nat.add_le_add_right hsub_sum _
    _ = ∑ c ∈ C_all, (cosetDelta L k #K c + ∑ q ∈ c, min k (tupleMu L q)) :=
        Finset.sum_add_distrib.symm
    _ = ∑ c ∈ C_all, #K * min k (cosetNu L c) := Finset.sum_congr rfl hexact
    _ = mulTuplePsi L k K := by
        rw [mulTuplePsi, sum_mul_nat]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Coset-level lower bound relating `r * (d - 1)` to `cosetDelta` and a smaller subproduct
cardinality `Z_card`. -/
lemma mul_pred_le_cosetDelta_add {α : Type*} [DecidableEq α]
    {L M : List (Finset α)} {c : Finset α} {k d r Z_card : ℕ}
    (hcard : #c = d) (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hsub : M.Sublist L) (hM : ∀ B ∈ M, (B ∩ c).Nonempty)
    (hrM : r ≤ M.length) (hextra : cosetNu L c - M.length ≤ k - r)
    (hZ1 : 1 ≤ Z_card)
    (hih : ∑ q ∈ tupleSupp (M.map (· ∩ c)), min r (tupleMu (M.map (· ∩ c)) q) ≤
      Z_card + (r - 1)) :
    r * (d - 1) ≤ cosetDelta L k d c + (Z_card - 1) := by
  set P : Finset α → Bool := fun A ↦ decide (A ∩ c).Nonempty
  set L_c := L.filter P
  have hM_filt : M.filter P = M := List.filter_eq_self.mpr fun B hB ↦ decide_eq_true (hM B hB)
  have hM_sub : M.Sublist L_c := hM_filt ▸ hsub.filter P
  have hLc_len : L_c.length = cosetNu L c := List.countP_eq_length_filter.symm
  have hML : M.length ≤ cosetNu L c := hLc_len ▸ hM_sub.length_le
  have hpt : ∀ q ∈ c,
      r + min k (tupleMu L q) ≤ min k (cosetNu L c) + min r (tupleMu (M.map (· ∩ c)) q) := by
    intro q hq
    have hL_eq : tupleMu L q = tupleMu L_c q := tupleMu_filter_inter L hq
    have hM_eq : tupleMu (M.map (· ∩ c)) q = tupleMu M q := by
      simp only [tupleMu, List.countP_map]
      congr 1
      ext B
      simp [Finset.mem_inter, hq]
    have hsub_mu : tupleMu M q ≤ tupleMu L_c q := hM_sub.countP_le
    have haM : tupleMu L_c q - tupleMu M q ≤ cosetNu L c - M.length := by
      rw [← hLc_len]
      exact countP_sub_le_length_sub _ hM_sub
    have hbN : tupleMu M q ≤ M.length := tupleMu_le_length M q
    have hstep := min_sub_min_le hrk hrM hextra hbN haM
    rw [Nat.add_sub_of_le hML, Nat.sub_add_cancel hsub_mu, ← hL_eq, ← hM_eq] at hstep
    exact hstep
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard] at hsum
  have hsupp_eq : ∑ q ∈ c, min r (tupleMu (M.map (· ∩ c)) q) =
      ∑ q ∈ tupleSupp (M.map (· ∩ c)), min r (tupleMu (M.map (· ∩ c)) q) := by
    symm
    refine Finset.sum_subset (fun q hq ↦ ?_) fun q _ hq ↦ by
      rw [tupleMu_eq_zero_of_notMem hq, Nat.min_zero]
    obtain ⟨_, hmem, hqB⟩ := mem_tupleSupp_iff.mp hq
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hmem
    exact (Finset.mem_inter.mp hqB).2
  rw [hsupp_eq] at hsum
  have hle_sum : ∑ q ∈ c, min k (tupleMu L q) ≤ d * min k (cosetNu L c) := by
    rw [← hcard]
    exact sum_min_tupleMu_le_mul_min_cosetNu L k c
  have hrd : r * (d - 1) + r = d * r := by
    calc r * (d - 1) + r = r * (d - 1 + 1) := by rw [mul_add, mul_one]
      _ = d * r := by rw [Nat.sub_add_cancel hd, mul_comm]
  rw [cosetDelta]
  omega

/-- Full-length `tupleProd` bound when `L.length = k` and `tupleProd L k` has trivial stabilizer. -/
@[to_additive]
lemma tupleProd_full_length_bound {L : List (Finset G)} {k : ℕ}
    (hk1 : 1 ≤ k) (hlen : L.length = k) (hne : ∀ A ∈ L, A.Nonempty)
    (htriv : #(tupleProd L k).mulStabilizer = 1) :
    ∑ g ∈ tupleSupp L, min k (tupleMu L g) ≤ #(tupleProd L k) + (k - 1) := by
  have hX_eq : tupleProd L k = L.prod := hlen ▸ tupleProd_length L
  have hL_ne : L ≠ [] := by
    rintro rfl
    simp at hlen
    omega
  have hprod_ne : L.prod.Nonempty := list_prod_nonempty hne
  have hK_triv : L.prod.mulStabilizer = {1} := by
    rw [hX_eq] at htriv
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp htriv
    have h1 : (1 : G) ∈ L.prod.mulStabilizer := Finset.one_mem_mulStabilizer hprod_ne
    rw [ha] at h1 ⊢
    rw [(Finset.mem_singleton.mp h1).symm]
  have hkneser := list_prod_card_mul_stabilizer_le hlen hL_ne hne
  rw [hK_triv, Finset.card_singleton, mul_one, hlen] at hkneser
  have hfun : (fun A : Finset G ↦ #(A * {1})) = Finset.card := by
    ext A
    rw [Finset.singleton_one, mul_one]
  rw [hfun, ← sum_tupleMu_eq_sum_card, ← hX_eq] at hkneser
  have hmin_eq : ∑ g ∈ tupleSupp L, min k (tupleMu L g) = ∑ g ∈ tupleSupp L, tupleMu L g :=
    Finset.sum_congr rfl fun g _ ↦ Nat.min_eq_right (hlen ▸ tupleMu_le_length L g)
  rw [hmin_eq]
  exact hkneser

private lemma sublist_insert_of_filter_length_lt {α : Type*} {S M : List α} (P : α → Bool)
    (h : S.Sublist M) (hlt : (S.filter P).length < (M.filter P).length) :
    ∃ (B : α) (S' : List α), P B = true ∧ S'.Sublist M ∧ S'.Perm (B :: S) := by
  induction h with
  | slnil => exact absurd hlt (Nat.lt_irrefl _)
  | @cons S M A h' ih =>
    by_cases hPA : P A = true
    · exact ⟨A, A :: S, hPA, h'.cons_cons A, List.Perm.refl _⟩
    · simp only [Bool.not_eq_true] at hPA
      obtain ⟨B, S', hPB, hS'M, hperm⟩ := ih (by simpa [hPA] using hlt)
      exact ⟨B, S', hPB, hS'M.cons A, hperm⟩
  | @cons_cons S M A h' ih =>
    have hlt' : (S.filter P).length < (M.filter P).length := by
      by_cases hPA : P A = true
      · simp only [List.filter_cons_of_pos hPA, List.length_cons] at hlt
        omega
      · simp only [Bool.not_eq_true] at hPA
        simpa [hPA] using hlt
    obtain ⟨B, S', hPB, hS'M, hperm⟩ := ih hlt'
    exact ⟨B, A :: S', hPB, hS'M.cons_cons A, (hperm.cons A).trans (List.Perm.swap B A S)⟩

@[to_additive]
private lemma cosetNu_lt_of_mul_witness {A_p : Finset G} {x : G} {R L' S : List (Finset G)}
    {X' K : Finset G} {m : ℕ} {z u v p : G}
    (hmul : ∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) (hinv : ∀ a ∈ K, a⁻¹ ∈ K)
    (hL' : L'.Perm (insert x A_p :: R))
    (hX'_sub : tupleProd L' (m + 2) ⊆ X') (hX'K : X' * K = X') (hz_not : z ∉ X')
    (hu : u ∈ insert x A_p) (hv_inter : (insert x A_p ∩ (v • K)).Nonempty)
    (hSR : S.Sublist R) (hS_len : S.length = m) (hp : p ∈ S.prod)
    (hz_coset : z ∈ (u * v * p) • K) :
    cosetNu L' (v • K) ≤ m + 1 := by
  by_contra hlt
  push Not at hlt
  set c := v • K
  set P : Finset G → Bool := fun A ↦ decide (A ∩ c).Nonempty
  have hnu_perm : cosetNu L' c = 1 + (R.filter P).length := by
    rw [cosetNu_perm hL', cosetNu, List.countP_cons, decide_eq_true hv_inter,
      List.countP_eq_length_filter]
    simp [P, add_comm]
  have hfilt_lt : (S.filter P).length < (R.filter P).length := by
    have hle : (S.filter P).length ≤ m := hS_len ▸ List.length_filter_le P S
    omega
  obtain ⟨B, S', hPB, hS'R, hperm⟩ := sublist_insert_of_filter_length_lt P hSR hfilt_lt
  obtain ⟨b, hbBc⟩ := decide_eq_true_iff.mp hPB
  obtain ⟨hbB, hbc⟩ := Finset.mem_inter.mp hbBc
  have hbp : b * p ∈ tupleProd R (m + 1) := by
    refine mem_tupleProd_iff.mpr ⟨S', hS'R, ?_, ?_⟩
    · rw [hperm.length_eq, List.length_cons, hS_len]
    · rw [hperm.prod_eq, List.prod_cons]
      exact Finset.mul_mem_mul hbB hp
  have hubp_X' : u * (b * p) ∈ X' := by
    apply hX'_sub
    rw [tupleProd_perm hL', tupleProd_cons_succ]
    exact Finset.mem_union_left _ (Finset.mul_mem_mul hu hbp)
  obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_smul_finset.mp hbc
  obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_smul_finset.mp hz_coset
  have hz_in : (u * v * p) • y₂ ∈ X' * K := by
    refine Finset.mem_mul.mpr ⟨u * ((v • y₁) * p), hubp_X', y₁⁻¹ * y₂,
      hmul _ (hinv y₁ hy₁) y₂ hy₂, ?_⟩
    simp only [smul_eq_mul]
    calc u * (v * y₁ * p) * (y₁⁻¹ * y₂)
        = u * v * p * (y₁ * y₁⁻¹) * y₂ := by ac_rfl
      _ = u * v * p * y₂ := by rw [mul_inv_cancel, mul_one]
  rw [hX'K] at hz_in
  exact hz_not hz_in

/-- Maximal-pairs witness outside a `K`-invariant set `X'` containing `tupleProd L' (m + 2)`. -/
@[to_additive]
lemma exists_maximal_mul_witness {C_other : List (Finset G)} {A_p : Finset G}
    {x z₀ : G} {S_rem' : List G} {L' : List (Finset G)} {X' K : Finset G} {m : ℕ}
    (h1 : (1 : G) ∈ K) (hmul : ∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) (hinv : ∀ a ∈ K, a⁻¹ ∈ K)
    (hL' : L'.Perm (insert x A_p :: (C_other ++ S_rem'.map fun s ↦ ({s} : Finset G))))
    (hX'_sub : tupleProd L' (m + 2) ⊆ X') (hX'K : X' * K = X')
    (hz₀_X : z₀ ∈ A_p * ({x} * tupleProd (C_other ++ S_rem'.map fun s ↦ ({s} : Finset G)) m))
    (hz₀_not : z₀ ∉ X') :
    ∃ (z a_p : G) (pairs : List (Finset G × G)) (S_used : List G),
      z ∈ z₀ • K ∧ z ∉ X' ∧ a_p ∈ A_p ∧
      (pairs.map Prod.fst).Sublist C_other ∧ (∀ p ∈ pairs, p.2 ∈ p.1) ∧
      S_used.Sublist S_rem' ∧ pairs.length + S_used.length = m ∧
      z = a_p * x * (pairs.map Prod.snd).prod * S_used.prod ∧
      cosetNu L' (a_p • K) ≤ m + 1 ∧ cosetNu L' (x • K) ≤ m + 1 ∧
      ∀ e : Finset G, 1 ≤ (S_used.filter fun s ↦ decide (s • K = e)).length →
        (C_other.filter fun A ↦ decide (A ∩ e).Nonempty).length ≤
          ((pairs.map Prod.fst).filter fun A ↦ decide (A ∩ e).Nonempty).length := by
  set T := S_rem'.map fun s ↦ ({s} : Finset G)
  have hcoset_disj : ∀ w ∈ z₀ • K, w ∉ X' := by
    intro w hw hwX'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hw
    have hz₀_in : z₀ ∈ X' * K := Finset.mem_mul.mpr
      ⟨z₀ * y, hwX', y⁻¹, hinv y hy, by rw [mul_assoc, mul_inv_cancel, mul_one]⟩
    rw [hX'K] at hz₀_in
    exact hz₀_not hz₀_in
  let Valid (n : ℕ) : Prop :=
    ∃ (z a_p : G) (pairs : List (Finset G × G)) (S_used : List G),
      z ∈ z₀ • K ∧ a_p ∈ A_p ∧ (pairs.map Prod.fst).Sublist C_other ∧
      (∀ p ∈ pairs, p.2 ∈ p.1) ∧ S_used.Sublist S_rem' ∧
      pairs.length + S_used.length = m ∧
      z = a_p * x * (pairs.map Prod.snd).prod * S_used.prod ∧ pairs.length = n
  have h0 : ∃ n, Valid n := by
    obtain ⟨a_p, ha_p, u, hu, rfl⟩ := Finset.mem_mul.mp hz₀_X
    obtain ⟨x', hx', p, hp, rfl⟩ := Finset.mem_mul.mp hu
    obtain rfl := (Finset.mem_singleton.mp hx').symm
    obtain ⟨S, hS_sub, hS_len, hpS⟩ := mem_tupleProd_iff.mp hp
    obtain ⟨w_C, S_T, rfl, hw_sub, hST_sub⟩ := List.sublist_append_iff.mp hS_sub
    obtain ⟨S_used, hSu_sub, rfl⟩ := List.sublist_map_iff.mp hST_sub
    rw [List.prod_append] at hpS
    obtain ⟨p_C, hp_C, p_S, hp_S, rfl⟩ := Finset.mem_mul.mp hpS
    obtain ⟨pairs, hmap, hmem, hprod_C⟩ := mem_list_prod_iff_exists_pairs.mp hp_C
    have hp_S_eq : p_S = S_used.prod :=
      Finset.mem_singleton.mp (map_singleton_prod S_used ▸ hp_S)
    refine ⟨pairs.length, a_p * (x * (p_C * p_S)), a_p, pairs, S_used,
      Finset.mem_smul_finset.mpr ⟨1, h1, mul_one _⟩, ha_p, hmap ▸ hw_sub, hmem, hSu_sub, ?_, ?_,
      rfl⟩
    · rw [List.length_append, List.length_map] at hS_len
      rw [← hS_len, ← hmap, List.length_map]
    · rw [← hprod_C, hp_S_eq]
      ac_rfl
  have hB : ∀ n, Valid n → n ≤ C_other.length := by
    rintro _ ⟨_, _, pairs, _, _, _, hsub, _, _, _, _, rfl⟩
    have := hsub.length_le
    rwa [List.length_map] at this
  obtain ⟨n_max, ⟨z, a_p, pairs, S_used, hzK, ha_p, hw_sub, hmem, hSu_sub, hlen, hz_eq, rfl⟩,
    hmax⟩ := exists_max_nat_le h0 hB
  have hz_not : z ∉ X' := hcoset_disj z hzK
  have hS_prod : (pairs.map Prod.snd).prod * S_used.prod ∈
      ((pairs.map Prod.fst) ++ S_used.map fun s ↦ ({s} : Finset G)).prod := by
    rw [List.prod_append, map_singleton_prod]
    exact Finset.mul_mem_mul (mem_list_prod_iff_exists_pairs.mpr ⟨pairs, rfl, hmem, rfl⟩)
      (Finset.mem_singleton_self _)
  have hS_sub_all : ((pairs.map Prod.fst) ++ S_used.map fun s ↦ ({s} : Finset G)).Sublist
      (C_other ++ T) := hw_sub.append (hSu_sub.map _)
  have hS_len_all : ((pairs.map Prod.fst) ++ S_used.map fun s ↦ ({s} : Finset G)).length = m := by
    simp [hlen]
  have hnu_a : cosetNu L' (a_p • K) ≤ m + 1 := by
    refine cosetNu_lt_of_mul_witness hmul hinv hL' hX'_sub hX'K hz_not
      (Finset.mem_insert_self x A_p) ⟨a_p, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem ha_p,
        Finset.mem_smul_finset.mpr ⟨1, h1, mul_one a_p⟩⟩⟩ hS_sub_all hS_len_all hS_prod ?_
    refine Finset.mem_smul_finset.mpr ⟨1, h1, ?_⟩
    simp only [smul_eq_mul, mul_one, hz_eq]
    ac_rfl
  have hnu_x : cosetNu L' (x • K) ≤ m + 1 := by
    refine cosetNu_lt_of_mul_witness hmul hinv hL' hX'_sub hX'K hz_not
      (Finset.mem_insert_of_mem ha_p) ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x A_p,
        Finset.mem_smul_finset.mpr ⟨1, h1, mul_one x⟩⟩⟩ hS_sub_all hS_len_all hS_prod ?_
    refine Finset.mem_smul_finset.mpr ⟨1, h1, ?_⟩
    simp only [smul_eq_mul, mul_one, hz_eq]
    ac_rfl
  refine ⟨z, a_p, pairs, S_used, hzK, hz_not, ha_p, hw_sub, hmem, hSu_sub, hlen, hz_eq,
    hnu_a, hnu_x, ?_⟩
  intro e hSe_pos
  by_contra hlt
  push Not at hlt
  set P_e : Finset G → Bool := fun A ↦ decide (A ∩ e).Nonempty
  obtain ⟨B, w_C', hPB, hw_C'_sub, hperm_C⟩ :=
    sublist_insert_of_filter_length_lt P_e hw_sub hlt
  obtain ⟨b, hbBe⟩ := decide_eq_true_iff.mp hPB
  obtain ⟨hbB, hbe⟩ := Finset.mem_inter.mp hbBe
  have hSe_ne : (S_used.filter fun s ↦ decide (s • K = e)) ≠ [] :=
    List.ne_nil_of_length_pos hSe_pos
  obtain ⟨s₀, hs₀_mem⟩ := List.exists_mem_of_ne_nil _ hSe_ne
  obtain ⟨hs₀_Su, hs₀_e⟩ := List.mem_filter.mp hs₀_mem
  rw [decide_eq_true_eq] at hs₀_e
  obtain ⟨S_pre, S_post, rfl⟩ := List.append_of_mem hs₀_Su
  set S_used' := S_pre ++ S_post
  have hSu'_sub : S_used'.Sublist S_rem' :=
    (List.Sublist.append_left (List.tail_sublist (s₀ :: S_post)) S_pre).trans hSu_sub
  have hp_C' : b * (pairs.map Prod.snd).prod ∈ w_C'.prod := by
    rw [hperm_C.prod_eq, List.prod_cons]
    exact Finset.mul_mem_mul hbB (mem_list_prod_iff_exists_pairs.mpr ⟨pairs, rfl, hmem, rfl⟩)
  obtain ⟨pairs', hmap', hmem', hprod'⟩ := mem_list_prod_iff_exists_pairs.mp hp_C'
  have hpairs'_len : pairs'.length = pairs.length + 1 := by
    have := congrArg List.length hmap'
    rw [List.length_map, hperm_C.length_eq, List.length_cons, List.length_map] at this
    exact this
  set z' := a_p * x * (pairs'.map Prod.snd).prod * S_used'.prod
  have hz'_K : z' ∈ z₀ • K := by
    rw [← hs₀_e] at hbe
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_smul_finset.mp hbe
    obtain ⟨y₂, hy₂, hzy₂⟩ := Finset.mem_smul_finset.mp hzK
    refine Finset.mem_smul_finset.mpr ⟨y₂ * y₁, hmul y₂ hy₂ y₁ hy₁, ?_⟩
    have hSu_prod : (S_pre ++ s₀ :: S_post).prod = s₀ * S_used'.prod := by
      simp only [S_used', List.prod_append, List.prod_cons]
      ac_rfl
    simp only [smul_eq_mul] at hzy₂
    simp only [z', hprod', smul_eq_mul]
    rw [← mul_assoc, hzy₂, hz_eq, hSu_prod]
    ac_rfl
  have hvalid' : Valid (pairs.length + 1) := by
    refine ⟨z', a_p, pairs', S_used', hz'_K, ha_p, hmap' ▸ hw_C'_sub, hmem', hSu'_sub, ?_, rfl,
      hpairs'_len⟩
    have hSu'_len : S_used'.length + 1 = (S_pre ++ s₀ :: S_post).length := by
      simp [S_used']
      omega
    omega
  have hle := hmax (pairs.length + 1) hvalid'
  omega

@[to_additive]
lemma mulStabilizer_subset_of_subset_smul {P K : Finset G} {z : G}
    (hP : P.Nonempty) (hsub : P ⊆ z • K) (hinv : ∀ y ∈ K, y⁻¹ ∈ K)
    (hmul : ∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) :
    P.mulStabilizer ⊆ K := by
  intro k hk
  have hP_eq : k • P = P := (Finset.mem_mulStabilizer_iff hP).mp hk
  obtain ⟨p, hp⟩ := hP
  have hpk : k • p ∈ P := by
    rw [← hP_eq]
    exact Finset.smul_mem_smul_finset hp
  obtain ⟨y₁, hy₁, hpy₁⟩ := Finset.mem_smul_finset.mp (hsub hp)
  obtain ⟨y₂, hy₂, hpky₂⟩ := Finset.mem_smul_finset.mp (hsub hpk)
  have heq : k = y₂ * y₁⁻¹ := by
    simp only [smul_eq_mul] at hpy₁ hpky₂
    have hzk : z * (k * y₁) = z * y₂ := by
      calc z * (k * y₁) = k * (z * y₁) := by ac_rfl
        _ = k * p := by rw [hpy₁]
        _ = z * y₂ := hpky₂.symm
    have hky : k * y₁ = y₂ := mul_left_cancel hzk
    calc k = k * y₁ * y₁⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
      _ = y₂ * y₁⁻¹ := by rw [hky]
  rw [heq]
  exact hmul y₂ hy₂ y₁⁻¹ (hinv y₁ hy₁)

@[to_additive]
lemma mulStabilizer_image_quotient_eq_one {X : Finset G} (hX : X.Nonempty)
    [DecidableEq (G ⧸ MulAction.stabilizer G X)] :
    let H := MulAction.stabilizer G X
    let π := QuotientGroup.mk' H
    (X.image π).mulStabilizer = {1} ∧ #(X.image π).mulStabilizer = 1 ∧
      #X = #(X.image π) * #X.mulStabilizer := by
  intro H π
  have hK : ∀ g : G, g ∈ X.mulStabilizer ↔ g ∈ H :=
    fun g ↦ Finset.mem_mulStabilizer_iff_mem_stabilizer hX
  have hcard : #X = #(X.image π) * #X.mulStabilizer := by
    have hc := Finset.card_mul_subgroup_eq_card_image_mul_card H hK X
    rwa [Finset.mul_mulStabilizer_eq_self hX] at hc
  have hstab : (X.image π).mulStabilizer = {1} := by
    apply Finset.Subset.antisymm
    · intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
      rw [Finset.mem_singleton]
      change (g : G ⧸ H) = 1
      rw [QuotientGroup.eq_one_iff, ← hK]
      rw [Finset.mem_mulStabilizer_iff (hX.image π)] at hq
      rw [Finset.mem_mulStabilizer_iff hX]
      apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_smul_finset])
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hw
      have hmem : π (g • x) ∈ X.image π := by
        rw [← hq, Finset.mem_smul_finset]
        exact ⟨π x, Finset.mem_image_of_mem π hx, (map_mul π g x).symm⟩
      obtain ⟨x', hx', hpx⟩ := Finset.mem_image.mp hmem
      have hdiff : x'⁻¹ * (g • x) ∈ X.mulStabilizer :=
        (hK _).mpr (QuotientGroup.eq.mp hpx)
      have hin : x' * (x'⁻¹ * (g • x)) ∈ X * X.mulStabilizer :=
        Finset.mul_mem_mul hx' hdiff
      rw [Finset.mul_mulStabilizer_eq_self hX, mul_inv_cancel_left] at hin
      exact hin
    · exact Finset.singleton_subset_iff.mpr (Finset.one_mem_mulStabilizer (hX.image π))
  exact ⟨hstab, by rw [hstab, Finset.card_singleton], hcard⟩

@[to_additive]
lemma mulStabilizer_list_prod_eq_one :
    ∀ {xs : List (Finset G)}, (∀ A ∈ xs, A.Nonempty) →
      (xs.prod).mulStabilizer = {1} → ∀ A ∈ xs, #A.mulStabilizer = 1
  | [], _, _, _, hA => absurd hA List.not_mem_nil
  | A :: xs, hne, hstab, B, hB => by
    have hA_ne : A.Nonempty := hne A List.mem_cons_self
    have hxs_ne : xs.prod.Nonempty :=
      list_prod_nonempty fun C hC ↦ hne C (List.mem_cons_of_mem A hC)
    rw [List.prod_cons] at hstab
    rcases List.mem_cons.mp hB with rfl | hB'
    · have hsub := (Finset.mulStabilizer_subset_mulStabilizer_mul_right hA_ne hxs_ne).trans
        hstab.subset
      have h1 : (1 : G) ∈ B.mulStabilizer := Finset.one_mem_mulStabilizer hA_ne
      have heq : B.mulStabilizer = {1} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h1)
      rw [heq, Finset.card_singleton]
    · have hsub := (Finset.mulStabilizer_subset_mulStabilizer_mul_left hA_ne hxs_ne).trans
        hstab.subset
      have h1 : (1 : G) ∈ xs.prod.mulStabilizer := Finset.one_mem_mulStabilizer hxs_ne
      have heq : xs.prod.mulStabilizer = {1} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h1)
      exact mulStabilizer_list_prod_eq_one
        (fun C hC ↦ hne C (List.mem_cons_of_mem A hC)) heq B hB'

@[to_additive]
lemma mulStabilizer_singleton_mul (a : G) {B : Finset G} (hB : B.Nonempty) :
    ({a} * B).mulStabilizer = B.mulStabilizer := by
  ext g
  rw [Finset.mem_mulStabilizer_iff ((Finset.singleton_nonempty a).mul hB),
    Finset.mem_mulStabilizer_iff hB]
  constructor
  · intro h
    ext y
    simp only [Finset.mem_smul_finset, smul_eq_mul]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hmem : a * (g * w) ∈ ({a} * B : Finset G) := by
        rw [← h]
        refine Finset.mem_smul_finset.mpr ⟨a * w, Finset.mul_mem_mul
          (Finset.mem_singleton_self a) hw, by simp only [smul_eq_mul]; ac_rfl⟩
      obtain ⟨a', ha', z, hz, hza⟩ := Finset.mem_mul.mp hmem
      obtain rfl := (Finset.mem_singleton.mp ha').symm
      exact mul_left_cancel hza ▸ hz
    · intro hy
      have hmem : a * y ∈ g • ({a} * B : Finset G) := by
        rw [h]
        exact Finset.mul_mem_mul (Finset.mem_singleton_self a) hy
      obtain ⟨_, hw, hgw⟩ := Finset.mem_smul_finset.mp hmem
      obtain ⟨a', ha', z, hz, rfl⟩ := Finset.mem_mul.mp hw
      obtain rfl := (Finset.mem_singleton.mp ha').symm
      simp only [smul_eq_mul] at hgw
      refine ⟨z, hz, mul_left_cancel (a := a) ?_⟩
      simpa [mul_left_comm] using hgw
  · intro h
    ext y
    simp only [Finset.mem_smul_finset, Finset.mem_mul, Finset.mem_singleton, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨a', rfl, z, hz, rfl⟩, rfl⟩
      have hmem : g * z ∈ g • B := Finset.mem_smul_finset.mpr ⟨z, hz, rfl⟩
      rw [h] at hmem
      exact ⟨a', rfl, g * z, hmem, by ac_rfl⟩
    · rintro ⟨a', rfl, z, hz, rfl⟩
      have hmem : z ∈ g • B := h.symm ▸ hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_smul_finset.mp hmem
      exact ⟨a' * w, ⟨a', rfl, w, hw, rfl⟩, by simp only [smul_eq_mul]; ac_rfl⟩

@[to_additive]
lemma image_list_prod {H : Type*} [CommGroup H] [DecidableEq H]
    (f : G →* H) (fs : List (Finset G)) :
    (fs.prod).image f = (fs.map (Finset.image f)).prod := by
  induction fs with
  | nil => simp [Finset.singleton_one]
  | cons A fs ih => simp only [List.prod_cons, List.map_cons, Finset.image_mul, ih]

@[to_additive]
lemma mulTuplePsi_chain_k_one (C : List (Finset G)) (S_rem : List G) :
    mulTuplePsi (C ++ S_rem.map fun x ↦ ({x} : Finset G)) 1 {1} ≤
      #(tupleProd (C ++ S_rem.map fun x ↦ ({x} : Finset G)) 1) + (1 - 1) := by
  set L := C ++ S_rem.map fun x ↦ ({x} : Finset G)
  rw [mulTuplePsi_singleton_one, tupleProd_one_eq_tupleSupp, Nat.sub_self, add_zero]
  have hsum : ∑ g ∈ tupleSupp L, min 1 (tupleMu L g) = #(tupleSupp L) := by
    calc ∑ g ∈ tupleSupp L, min 1 (tupleMu L g)
        = ∑ _g ∈ tupleSupp L, 1 := by
          refine Finset.sum_congr rfl fun g hg ↦ Nat.min_eq_left ?_
          exact tupleMu_pos_iff.mpr hg
      _ = #(tupleSupp L) := by simp
  exact hsum.le

@[to_additive]
private lemma list_sublist_mul_singletons_subset_prod {C U : List (Finset G)} (hUC : U.Sublist C) :
    ∀ {V : List G}, V.length + U.length = C.length → (∀ y ∈ V, ∀ A ∈ C, y ∈ A) →
      U.prod * (V.map fun y ↦ ({y} : Finset G)).prod ⊆ C.prod := by
  induction hUC with
  | slnil =>
    intro V hlen _
    obtain rfl := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simp
  | @cons U C A h' ih =>
    intro V hlen hallV
    cases V with
    | nil => simp at hlen; have := h'.length_le; omega
    | cons y V' =>
      have hyA : y ∈ A := hallV y List.mem_cons_self A List.mem_cons_self
      have hV' : V'.length + U.length = C.length := by simp at hlen ⊢; omega
      have hsub := ih hV' fun z hz B hBC ↦
        hallV z (List.mem_cons_of_mem y hz) B (List.mem_cons_of_mem A hBC)
      rw [List.map_cons, List.prod_cons, List.prod_cons]
      intro w hw
      obtain ⟨u, hu, z, hz, rfl⟩ := Finset.mem_mul.mp hw
      obtain ⟨y', hy', v, hv, rfl⟩ := Finset.mem_mul.mp hz
      obtain rfl := (Finset.mem_singleton.mp hy').symm
      have huv : u * v ∈ C.prod := hsub (Finset.mul_mem_mul hu hv)
      simpa [mul_left_comm] using Finset.mul_mem_mul hyA huv
  | @cons_cons U C A h' ih =>
    intro V hlen hallV
    have hV : V.length + U.length = C.length := by simp at hlen ⊢; omega
    have hsub := ih hV fun z hz B hBC ↦ hallV z hz B (List.mem_cons_of_mem A hBC)
    rw [List.prod_cons, List.prod_cons, mul_assoc]
    exact Finset.mul_subset_mul_left hsub

@[to_additive]
lemma mulTuplePsi_chain_all_mem {C : List (Finset G)} {S_rem : List G} {k : ℕ}
    (hk1 : 1 ≤ k) (hC_ne : ∀ A ∈ C, A.Nonempty)
    (hC_len : C.length = k) (hall : ∀ y ∈ S_rem, ∀ A ∈ C, y ∈ A)
    (htriv : #(tupleProd (C ++ S_rem.map fun x ↦ ({x} : Finset G)) k).mulStabilizer = 1) :
    mulTuplePsi (C ++ S_rem.map fun x ↦ ({x} : Finset G)) k {1} ≤
      #(tupleProd (C ++ S_rem.map fun x ↦ ({x} : Finset G)) k) + (k - 1) := by
  set L := C ++ S_rem.map fun x ↦ ({x} : Finset G)
  have hX_eq : tupleProd L k = tupleProd C k := by
    apply Finset.Subset.antisymm _ (tupleProd_sublist (List.sublist_append_left C _) k)
    intro g hg
    obtain ⟨T, hTL, hT_len, hgT⟩ := mem_tupleProd_iff.mp hg
    rw [← hC_len, tupleProd_length]
    obtain ⟨T_C, T_S, rfl, hTC, hTS⟩ := List.sublist_append_iff.mp hTL
    obtain ⟨V, hVS, rfl⟩ := List.sublist_map_iff.mp hTS
    rw [List.prod_append] at hgT
    have hlen : V.length + T_C.length = C.length := by
      rw [List.length_append, List.length_map] at hT_len
      omega
    exact list_sublist_mul_singletons_subset_prod hTC hlen
      (fun y hy A hA ↦ hall y (hVS.subset hy) A hA) hgT
  have hC_triv : #(tupleProd C k).mulStabilizer = 1 := hX_eq ▸ htriv
  have hbound := tupleProd_full_length_bound hk1 hC_len hC_ne hC_triv
  have hsupp_eq : tupleSupp L = tupleSupp C := by
    ext g
    simp only [L, mem_tupleSupp_iff, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨B, hB | ⟨y, hy, rfl⟩, hgB⟩
      · exact ⟨B, hB, hgB⟩
      · obtain rfl := Finset.mem_singleton.mp hgB
        have hC_ne_list : C ≠ [] := by rintro rfl; simp at hC_len; omega
        obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil C hC_ne_list
        exact ⟨A, hA, hall g hy A hA⟩
    · rintro ⟨A, hA, hgA⟩
      exact ⟨A, Or.inl hA, hgA⟩
  have hmin_le : ∀ g ∈ tupleSupp C,
      min k (tupleMu L g) ≤ min k (tupleMu C g) := by
    intro g _
    by_cases hgS : g ∈ S_rem
    · have hmuC : tupleMu C g = C.length := by
        rw [tupleMu, List.countP_eq_length]
        intro A hA
        exact decide_eq_true (hall g hgS A hA)
      rw [hmuC, hC_len, Nat.min_self]
      exact Nat.min_le_left _ _
    · have hmu_eq : tupleMu L g = tupleMu C g := by
        simp only [L, tupleMu, List.countP_append, List.countP_map]
        have hzero : (S_rem.countP (fun x ↦ decide (g ∈ ({x} : Finset G)))) = 0 := by
          rw [List.countP_eq_zero]
          intro y hy
          simp only [decide_eq_true_eq, Finset.mem_singleton]
          rintro rfl
          exact hgS hy
        change C.countP (fun A ↦ decide (g ∈ A)) +
          S_rem.countP (fun x ↦ decide (g ∈ ({x} : Finset G))) = _
        rw [hzero, add_zero]
      rw [hmu_eq]
  rw [mulTuplePsi_singleton_one, hsupp_eq, hX_eq]
  exact (Finset.sum_le_sum hmin_le).trans hbound

end TupleSubprod

/-! ### Non-vacuity and sharpness witness -/

/-- Non-vacuity and sharpness witness for `Finset.list_sum_card_add_stabilizer_le` and
`Finset.tupleSum` in `ZMod 6`: the `3`-element finset list `L = [{0, 1, 3, 4}, {0, 3}, {0, 3}]`
has `tupleSum L 3 = L.sum = {0, 1, 3, 4}` with nontrivial stabilizer `K = {0, 3}` of cardinality
`2`, and achieves exact equality `(L.map fun A ↦ #(A + K)).sum = #L.sum + (L.length - 1) * #K = 8`
and `addTuplePsi L 3 K = #L.sum + 2 * #K = 8`. -/
theorem exists_list_sum_tight_nontrivial_stabilizer :
    ∃ L : List (Finset (ZMod 6)),
      L.length = 3 ∧ (∀ A ∈ L, A.Nonempty) ∧
      tupleSum L 3 = L.sum ∧
      #L.sum.addStabilizer = 2 ∧
      (L.map fun A ↦ #(A + L.sum.addStabilizer)).sum =
        #L.sum + (L.length - 1) * #L.sum.addStabilizer ∧
      addTuplePsi L 3 L.sum.addStabilizer = #L.sum + 2 * #L.sum.addStabilizer := by
  refine ⟨[{0, 1, 3, 4}, {0, 3}, {0, 3}], ?_⟩
  decide

end Finset
