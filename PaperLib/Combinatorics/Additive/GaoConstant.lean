module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv

/-!
# Non-Abelian Product-One Sequences and Gao's Constant

This module develops the general multiplicative theory of unordered product sets `π(S)`,
product-one sequences, `k`-product-one subsequences, and Gao's constant `E(G)` for finite groups,
together with the direct Erdős–Ginzburg–Ziv theorem and two-subsequence corollary for finite cyclic
groups. (The companion inverse theorems characterizing extremal product-one-free sequences of
lengths `2 * |G| - 2` and `3 * |G| - 2` over finite cyclic groups are proved in
`PaperLib.Combinatorics.Additive.CyclicGaoInverse`.)

For a multiset `S` over a monoid `G`, its product set `S.prodSet` consists of all products of list
orderings of `S`; `S.IsProdOne` asserts `1 ∈ S.prodSet`, and `S.HasProdOneSubseq k` asserts the
existence of a product-one submultiset of cardinality `k`. For a finite group `G`, Gao's constant
`Group.gaoConstant G` is the least positive integer `ℓ` such that every multiset over `G` of
cardinality at least `ℓ` contains a product-one submultiset of cardinality `Nat.card G`.

## Main declarations

- `List.prod_rotate_eq_one_iff`: cyclic shift invariance `(l.rotate i).prod = 1 ↔ l.prod = 1` in a
  group.
- `Multiset.prodSet`, `Multiset.prodSet_def`, `Multiset.mem_prodSet`, `Multiset.prodSet_zero`,
  `Multiset.prodSet_singleton`, `Multiset.prodSet_replicate`, `Multiset.prodSet_nonempty`,
  `Multiset.prodSet_eq_singleton`, `Multiset.mul_mem_prodSet_add`, `Multiset.prodSet_map`,
  `Multiset.map_mem_prodSet`, `Multiset.prodSet_map_mulEquiv`
- `Multiset.IsProdOne`, `Multiset.isProdOne_def`, `Multiset.isProdOne_iff`,
  `Multiset.isProdOne_iff_prod_eq_one`, `Multiset.IsProdOne.add`, `Multiset.IsProdOne.rotate`,
  `Multiset.isProdOne_cons_iff`, `Multiset.IsProdOne.exists_cons_of_mem`,
  `Multiset.IsProdOne.map`, `Multiset.isProdOne_map_mulEquiv_iff`,
  `Multiset.isProdOne_map_quotient_mk_iff`
- `Multiset.HasProdOneSubseq`, `Multiset.hasProdOneSubseq_def`, `Multiset.hasProdOneSubseq_iff`,
  `Multiset.hasProdOneSubseq_iff_exists_prod_eq_one`, `Multiset.HasProdOneSubseq.mono`,
  `Multiset.HasProdOneSubseq.map`, `Multiset.HasProdOneSubseq.of_map_injective`,
  `Multiset.hasProdOneSubseq_map_mulEquiv_iff`, `Multiset.hasProdOneSubseq_map_quotient_mk_iff`
- `Group.gaoConstant`, `Group.gaoConstant_def`, `Group.gaoConstant_pos`,
  `Group.card_le_gaoConstant`, `Group.gaoConstant_le_card_mul_pred_add_one`,
  `Group.hasProdOneSubseq_of_gaoConstant_le`, `Group.gaoConstant_le_iff`,
  `Group.lt_gaoConstant_iff`, `Group.gaoConstant_eq_iff`,
  `Group.exists_not_hasProdOneSubseq_gaoConstant_sub_one`, `Group.gaoConstant_congr`
- `Multiset.exists_disjoint_prodOne_subseq_list`, `Multiset.hasProdOneSubseq_mul_card_of_le_card`,
  `Group.gaoConstant_eq_two_mul_card_sub_one`, `Multiset.exists_disjoint_prodOne_of_isCyclic`,
  `Multiset.hasProdOneSubseq_two_mul_card_of_isCyclic`
- `Multiset.exists_isProdOne_zmod3`, `Multiset.exists_not_isProdOne_zmod3`,
  `Multiset.exists_hasProdOneSubseq_zmod3`, `Multiset.exists_not_hasProdOneSubseq_zmod3`,
  `Group.gaoConstant_multiplicative_zmod3`

## References

* Jun Seok Oh, Sávio Ribas, Kevin Zhao, Qinghai Zhong, *On zero-sum problems over metacyclic
  groups $C_n \rtimes_s C_2$*, arXiv:2511.18246 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace List

/-- In any group, the product of a cyclic rotation of a list equals `1` if and only if the product
of the original list equals `1`. -/
@[simp]
theorem prod_rotate_eq_one_iff {G : Type*} [Group G] (l : List G) (i : ℕ) :
    (l.rotate i).prod = 1 ↔ l.prod = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ List.prod_rotate_eq_one_of_prod_eq_one h i⟩
  rcases eq_or_ne l [] with rfl | hl
  · simp
  · have hmod : i % l.length < l.length := Nat.mod_lt i (List.length_pos_iff.mpr hl)
    have hrot : (l.rotate (i % l.length)).rotate (l.length - i % l.length) = l := by
      rw [List.rotate_rotate, Nat.add_sub_of_le hmod.le, List.rotate_length]
    rw [← List.rotate_mod] at h
    have h' := List.prod_rotate_eq_one_of_prod_eq_one h (l.length - i % l.length)
    rwa [hrot] at h'

end List

namespace Multiset

section Helpers

private lemma exists_list_of_coe_eq_map {α β : Type*} (f : α → β) {l' : List β} {S : Multiset α}
    (h : (l' : Multiset β) = S.map f) : ∃ l : List α, (l : Multiset α) = S ∧ l.map f = l' := by
  induction l' generalizing S with
  | nil =>
    have hS : S = 0 := map_eq_zero.mp h.symm
    exact ⟨[], by simp [hS], rfl⟩
  | cons b tl ih =>
    have hb : b ∈ S.map f := h ▸ mem_cons_self b tl
    rcases mem_map.mp hb with ⟨a, ha, rfl⟩
    rcases exists_cons_of_mem ha with ⟨S', rfl⟩
    rw [map_cons, ← cons_coe, cons_inj_right] at h
    rcases ih h with ⟨l₁, rfl, hl₁⟩
    exact ⟨a :: l₁, rfl, by simp [hl₁]⟩

private lemma exists_le_of_le_map {α β : Type*} (f : α → β) {S : Multiset α} {T' : Multiset β}
    (h : T' ≤ S.map f) : ∃ T ≤ S, T.map f = T' := by
  classical
  induction T' using Multiset.induction_on generalizing S with
  | empty => exact ⟨0, zero_le S, map_zero f⟩
  | cons b T' ih =>
    rcases mem_map.mp (mem_of_le h (mem_cons_self b T')) with ⟨a, ha, rfl⟩
    rcases exists_cons_of_mem ha with ⟨S₁, rfl⟩
    rw [map_cons, cons_le_cons_iff] at h
    rcases ih h with ⟨T₁, hT₁, hmap⟩
    exact ⟨a ::ₘ T₁, cons_le_cons a hT₁, by simp [hmap]⟩

private lemma exists_submultiset_card_eq {α : Type*} {S : Multiset α} {k : ℕ} (hk : k ≤ S.card) :
    ∃ T ≤ S, T.card = k := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep S
  have hkl : k ≤ l.length := hk
  exact ⟨(l.take k : List α), coe_le.mpr ((List.take_sublist k l).subperm),
    by simp [List.length_take, Nat.min_eq_left hkl]⟩

end Helpers

section Monoid

variable {G H F : Type*} [Monoid G] [Monoid H]

/-- The set `π(S)` of all products obtained by ordering the elements of a multiset `S` in a
monoid `G`. -/
def prodSet (S : Multiset G) : Set G :=
  { g | ∃ l : List G, (l : Multiset G) = S ∧ l.prod = g }

theorem prodSet_def (S : Multiset G) :
    S.prodSet = { g | ∃ l : List G, (l : Multiset G) = S ∧ l.prod = g } :=
  rfl

@[simp, grind =]
theorem mem_prodSet {S : Multiset G} {g : G} :
    g ∈ S.prodSet ↔ ∃ l : List G, (l : Multiset G) = S ∧ l.prod = g :=
  Iff.rfl

theorem list_prod_mem_prodSet (l : List G) : l.prod ∈ (l : Multiset G).prodSet :=
  ⟨l, rfl, rfl⟩

@[simp]
theorem prodSet_zero : (0 : Multiset G).prodSet = {1} := by
  ext g
  simp only [mem_prodSet, coe_eq_zero, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨_, rfl, rfl⟩; simp, fun hg ↦ ⟨[], rfl, hg.symm⟩⟩

@[simp]
theorem prodSet_replicate (n : ℕ) (a : G) : (replicate n a).prodSet = {a ^ n} := by
  ext g
  simp only [mem_prodSet, Set.mem_singleton_iff]
  refine ⟨?_, by rintro rfl; exact ⟨List.replicate n a, coe_replicate n a, List.prod_replicate n a⟩⟩
  rintro ⟨l, hl, rfl⟩
  have hl' : l = List.replicate n a := by
    rw [List.eq_replicate_iff]
    exact ⟨by simpa using congrArg Multiset.card hl,
      fun x hx ↦ eq_of_mem_replicate (by rw [← hl]; exact hx)⟩
  simp [hl']

@[simp]
theorem prodSet_singleton (a : G) : ({a} : Multiset G).prodSet = {a} := by
  simpa using prodSet_replicate 1 a

/-- Every multiset over a monoid has at least one list ordering, so its product set is nonempty. -/
theorem prodSet_nonempty (S : Multiset G) : S.prodSet.Nonempty := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep S
  exact ⟨l.prod, l, rfl, rfl⟩

/-- Concatenating orderings shows `π(S) * π(T) ⊆ π(S + T)`. -/
theorem mul_mem_prodSet_add {S T : Multiset G} {g h : G}
    (hg : g ∈ S.prodSet) (hh : h ∈ T.prodSet) : g * h ∈ (S + T).prodSet := by
  rcases hg with ⟨l₁, rfl, rfl⟩
  rcases hh with ⟨l₂, rfl, rfl⟩
  exact ⟨l₁ ++ l₂, coe_add l₁ l₂, List.prod_append⟩

/-- A multiset `S` over a monoid `G` is a **product-one sequence** if its elements admit an
ordering whose product equals `1`. -/
def IsProdOne (S : Multiset G) : Prop :=
  (1 : G) ∈ S.prodSet

theorem isProdOne_def (S : Multiset G) : S.IsProdOne = ((1 : G) ∈ S.prodSet) :=
  rfl

theorem isProdOne_iff_mem_prodSet {S : Multiset G} : S.IsProdOne ↔ (1 : G) ∈ S.prodSet :=
  Iff.rfl

theorem isProdOne_iff {S : Multiset G} :
    S.IsProdOne ↔ ∃ l : List G, (l : Multiset G) = S ∧ l.prod = 1 :=
  Iff.rfl

@[simp]
theorem isProdOne_zero : (0 : Multiset G).IsProdOne := by
  simp [isProdOne_def]

@[simp]
theorem isProdOne_singleton {a : G} : ({a} : Multiset G).IsProdOne ↔ a = 1 := by
  simp [isProdOne_def, eq_comm]

@[simp]
theorem isProdOne_replicate {n : ℕ} {a : G} : (replicate n a).IsProdOne ↔ a ^ n = 1 := by
  simp [isProdOne_def, eq_comm]

/-- The sum of two product-one multisets is a product-one multiset. -/
theorem IsProdOne.add {S T : Multiset G} (hS : S.IsProdOne) (hT : T.IsProdOne) :
    (S + T).IsProdOne := by
  rw [isProdOne_def]
  simpa using mul_mem_prodSet_add hS hT

/-- A multiset `S` over a monoid `G` has a **`k`-product-one subsequence** if some submultiset
`T ≤ S` of cardinality `k` is a product-one sequence. -/
def HasProdOneSubseq (k : ℕ) (S : Multiset G) : Prop :=
  ∃ T ≤ S, T.card = k ∧ T.IsProdOne

theorem hasProdOneSubseq_def (k : ℕ) (S : Multiset G) :
    S.HasProdOneSubseq k = (∃ T ≤ S, T.card = k ∧ T.IsProdOne) :=
  rfl

theorem hasProdOneSubseq_iff {k : ℕ} {S : Multiset G} :
    S.HasProdOneSubseq k ↔ ∃ T ≤ S, T.card = k ∧ T.IsProdOne :=
  Iff.rfl

@[simp]
theorem hasProdOneSubseq_zero (S : Multiset G) : S.HasProdOneSubseq 0 :=
  ⟨0, zero_le S, card_zero, isProdOne_zero⟩

@[simp]
theorem zero_hasProdOneSubseq_iff {k : ℕ} : (0 : Multiset G).HasProdOneSubseq k ↔ k = 0 := by
  refine ⟨?_, by rintro rfl; exact hasProdOneSubseq_zero 0⟩
  rintro ⟨T, hT, rfl, -⟩
  simpa using hT

/-- Monotonicity of `HasProdOneSubseq` with respect to multiset inclusion. -/
theorem HasProdOneSubseq.mono {k : ℕ} {S₁ S₂ : Multiset G}
    (h : S₁ ≤ S₂) (hS₁ : S₁.HasProdOneSubseq k) : S₂.HasProdOneSubseq k := by
  rcases hS₁ with ⟨T, hT, hcard, h1⟩
  exact ⟨T, hT.trans h, hcard, h1⟩

theorem HasProdOneSubseq.le_card {k : ℕ} {S : Multiset G} (h : S.HasProdOneSubseq k) :
    k ≤ S.card := by
  rcases h with ⟨T, hTS, rfl, -⟩
  exact card_le_card hTS

theorem HasProdOneSubseq.add {k₁ k₂ : ℕ} {S T : Multiset G}
    (hS : S.HasProdOneSubseq k₁) (hT : T.HasProdOneSubseq k₂) :
    (S + T).HasProdOneSubseq (k₁ + k₂) := by
  rcases hS with ⟨U, hUS, rfl, hU⟩
  rcases hT with ⟨V, hVT, rfl, hV⟩
  exact ⟨U + V, add_le_add hUS hVT, card_add U V, hU.add hV⟩

section Hom

variable [FunLike F G H] [MonoidHomClass F G H]

/-- Any monoid homomorphism maps the product set of `S` onto the image of `S.prodSet`. -/
theorem prodSet_map (f : F) (S : Multiset G) : (S.map f).prodSet = f '' S.prodSet := by
  ext h
  simp only [mem_prodSet, Set.mem_image]
  constructor
  · rintro ⟨l', hl', rfl⟩
    rcases exists_list_of_coe_eq_map f hl' with ⟨l, rfl, rfl⟩
    exact ⟨l.prod, ⟨l, rfl, rfl⟩, map_list_prod f l⟩
  · rintro ⟨g, ⟨l, rfl, rfl⟩, rfl⟩
    exact ⟨l.map f, by simp, (map_list_prod f l).symm⟩

theorem map_mem_prodSet (f : F) {S : Multiset G} {g : G} (hg : g ∈ S.prodSet) :
    f g ∈ (S.map f).prodSet := by
  rw [prodSet_map]
  exact Set.mem_image_of_mem f hg

theorem IsProdOne.map {S : Multiset G} (hS : S.IsProdOne) (f : F) : (S.map f).IsProdOne := by
  rw [isProdOne_def, ← map_one f]
  exact map_mem_prodSet f hS

theorem isProdOne_map_iff_of_injective {f : F} (hf : Function.Injective f) {S : Multiset G} :
    (S.map f).IsProdOne ↔ S.IsProdOne := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  rw [isProdOne_def, prodSet_map] at h
  rcases h with ⟨g, hg, hfg⟩
  have hg1 : g = 1 := hf (hfg.trans (map_one f).symm)
  rw [isProdOne_def, ← hg1]
  exact hg

theorem HasProdOneSubseq.map {k : ℕ} {S : Multiset G}
    (hS : S.HasProdOneSubseq k) (f : F) : (S.map f).HasProdOneSubseq k := by
  rcases hS with ⟨T, hTS, hcard, hT⟩
  exact ⟨T.map f, map_le_map hTS, by simp [hcard], hT.map f⟩

theorem HasProdOneSubseq.of_map_injective {f : F} (hf : Function.Injective f) {k : ℕ}
    {S : Multiset G} (h : (S.map f).HasProdOneSubseq k) : S.HasProdOneSubseq k := by
  rcases h with ⟨T', hT'S, hcard, h1⟩
  rcases exists_le_of_le_map f hT'S with ⟨T, hTS, rfl⟩
  exact ⟨T, hTS, by simpa using hcard, (isProdOne_map_iff_of_injective hf).mp h1⟩

theorem hasProdOneSubseq_map_iff_of_injective {f : F} (hf : Function.Injective f) {k : ℕ}
    {S : Multiset G} : (S.map f).HasProdOneSubseq k ↔ S.HasProdOneSubseq k :=
  ⟨HasProdOneSubseq.of_map_injective hf, fun h ↦ h.map f⟩

end Hom

@[simp]
theorem prodSet_map_mulEquiv (e : G ≃* H) (S : Multiset G) :
    (S.map e).prodSet = e '' S.prodSet :=
  prodSet_map e S

@[simp]
theorem isProdOne_map_mulEquiv_iff (e : G ≃* H) {S : Multiset G} :
    (S.map e).IsProdOne ↔ S.IsProdOne :=
  isProdOne_map_iff_of_injective e.injective

@[simp]
theorem hasProdOneSubseq_map_mulEquiv_iff (e : G ≃* H) {k : ℕ} {S : Multiset G} :
    (S.map e).HasProdOneSubseq k ↔ S.HasProdOneSubseq k :=
  hasProdOneSubseq_map_iff_of_injective e.injective

end Monoid

section CommMonoid

variable {G : Type*} [CommMonoid G]

/-- In a commutative monoid, all orderings of `S` have the same product `S.prod`, so
`S.prodSet = {S.prod}`. -/
theorem prodSet_eq_singleton (S : Multiset G) : S.prodSet = {S.prod} := by
  ext g
  simp only [mem_prodSet, Set.mem_singleton_iff]
  refine ⟨by rintro ⟨l, rfl, rfl⟩; exact (prod_coe l).symm, ?_⟩
  rintro rfl
  obtain ⟨l, rfl⟩ := Quot.exists_rep S
  exact ⟨l, rfl, prod_coe l⟩

/-- In a commutative monoid, `S` is a product-one sequence if and only if `S.prod = 1`. -/
theorem isProdOne_iff_prod_eq_one {S : Multiset G} : S.IsProdOne ↔ S.prod = 1 := by
  rw [isProdOne_def, prodSet_eq_singleton, Set.mem_singleton_iff, eq_comm]

theorem hasProdOneSubseq_iff_exists_prod_eq_one {k : ℕ} {S : Multiset G} :
    S.HasProdOneSubseq k ↔ ∃ T ≤ S, T.card = k ∧ T.prod = 1 := by
  simp_rw [hasProdOneSubseq_iff, isProdOne_iff_prod_eq_one]

end CommMonoid

section Group

variable {G : Type*} [Group G]

/-- Cyclic shift invariance for product-one list orderings in a group. -/
theorem IsProdOne.rotate {l : List G} (h : l.prod = 1) (i : ℕ) : (l.rotate i).prod = 1 :=
  List.prod_rotate_eq_one_of_prod_eq_one h i

/-- By cyclically shifting a product-one ordering so that `x` comes first, `x ::ₘ T` is product-one
if and only if `x⁻¹ ∈ T.prodSet`. -/
theorem isProdOne_cons_iff (x : G) (T : Multiset G) :
    (x ::ₘ T).IsProdOne ↔ x⁻¹ ∈ T.prodSet := by
  constructor
  · rintro ⟨l₀, hl₀, hprod⟩
    have hx : x ∈ l₀ := by rw [← mem_coe, hl₀]; exact mem_cons_self x T
    rcases List.append_of_mem hx with ⟨l₁, l₂, rfl⟩
    have hlen : l₁.length ≤ (l₁ ++ x :: l₂).length := by simp
    have hrot := List.prod_rotate_eq_one_of_prod_eq_one hprod l₁.length
    rw [List.rotate_eq_drop_append_take hlen, List.drop_left, List.take_left] at hrot
    have hl : ((l₂ ++ l₁ : List G) : Multiset G) = T := by
      have hperm : ((x :: (l₂ ++ l₁) : List G) : Multiset G) = x ::ₘ T := by
        rw [← hl₀, ← List.cons_append]
        exact Quot.sound List.perm_append_comm
      exact (cons_inj_right x).mp hperm
    exact ⟨l₂ ++ l₁, hl, (mul_eq_one_iff_inv_eq.mp hrot).symm⟩
  · rintro ⟨l, rfl, hl⟩
    exact ⟨x :: l, rfl, by simp [hl]⟩

/-- Any element `x` of a product-one multiset `S` over a group can be placed first in a product-one
ordering of `S`. -/
theorem IsProdOne.exists_cons_of_mem {S : Multiset G} (hS : S.IsProdOne) {x : G} (hx : x ∈ S) :
    ∃ l : List G, ((x :: l : List G) : Multiset G) = S ∧ (x :: l).prod = 1 := by
  rcases Multiset.exists_cons_of_mem hx with ⟨T, rfl⟩
  rcases (isProdOne_cons_iff x T).mp hS with ⟨l, rfl, hl⟩
  exact ⟨l, rfl, by simp [hl]⟩

/-- Quotient characterization of product-one sequences: projecting `S` to `G ⧸ H` yields a
product-one sequence if and only if `S.prodSet` meets the normal subgroup `H`. -/
theorem isProdOne_map_quotient_mk_iff (H : Subgroup G) [H.Normal] {S : Multiset G} :
    (S.map (QuotientGroup.mk' H)).IsProdOne ↔ (S.prodSet ∩ (H : Set G)).Nonempty := by
  rw [isProdOne_def, prodSet_map]
  exact ⟨fun ⟨g, hg, hg1⟩ ↦ ⟨g, hg, (QuotientGroup.eq_one_iff g).mp hg1⟩,
    fun ⟨g, hg, hgH⟩ ↦ ⟨g, hg, (QuotientGroup.eq_one_iff g).mpr hgH⟩⟩

/-- Quotient characterization of `k`-product-one subsequences modulo a normal subgroup `H`. -/
theorem hasProdOneSubseq_map_quotient_mk_iff (H : Subgroup G) [H.Normal] {k : ℕ}
    {S : Multiset G} :
    (S.map (QuotientGroup.mk' H)).HasProdOneSubseq k ↔
      ∃ T ≤ S, T.card = k ∧ (T.prodSet ∩ (H : Set G)).Nonempty := by
  constructor
  · rintro ⟨T', hT'S, hcard, h1⟩
    rcases exists_le_of_le_map (QuotientGroup.mk' H) hT'S with ⟨T, hTS, rfl⟩
    exact ⟨T, hTS, by simpa using hcard, (isProdOne_map_quotient_mk_iff H).mp h1⟩
  · rintro ⟨T, hTS, hcard, hTH⟩
    exact ⟨T.map (QuotientGroup.mk' H), map_le_map hTS, by simp [hcard],
      (isProdOne_map_quotient_mk_iff H).mpr hTH⟩

end Group

end Multiset

namespace Group

/-- **Gao's constant** `E(G)` of a finite group `G`: the smallest positive integer `ℓ` such that
every multiset over `G` of cardinality at least `ℓ` contains a product-one subsequence of
cardinality `Nat.card G`. -/
noncomputable def gaoConstant (G : Type*) [Group G] [Finite G] : ℕ :=
  let _ : Fintype G := Fintype.ofFinite G
  sInf { ℓ : ℕ | 0 < ℓ ∧ ∀ S : Multiset G, ℓ ≤ S.card → S.HasProdOneSubseq (Fintype.card G) }

theorem gaoConstant_def (G : Type*) [Group G] [Finite G] :
    gaoConstant G =
      sInf { ℓ : ℕ | 0 < ℓ ∧ ∀ S : Multiset G, ℓ ≤ S.card → S.HasProdOneSubseq (Nat.card G) } := by
  let _ : Fintype G := Fintype.ofFinite G
  simp only [gaoConstant, Nat.card_eq_fintype_card]

section FiniteGroup

variable (G : Type*) [Group G] [Finite G]

private lemma gaoConstant_mem_set :
    (Nat.card G * (Nat.card G - 1) + 1) ∈
      { ℓ : ℕ | 0 < ℓ ∧ ∀ S : Multiset G, ℓ ≤ S.card → S.HasProdOneSubseq (Nat.card G) } := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  refine ⟨Nat.succ_pos _, fun S hS ↦ ?_⟩
  by_contra hnot
  have hcnt : ∀ g : G, S.count g ≤ Nat.card G - 1 := by
    intro g
    by_contra hlt
    have hrep : Multiset.replicate (Nat.card G) g ≤ S :=
      Multiset.le_count_iff_replicate_le.mp (by omega)
    exact hnot ⟨Multiset.replicate (Nat.card G) g, hrep, Multiset.card_replicate _ _,
      Multiset.isProdOne_replicate.mpr pow_card_eq_one'⟩
  have hsum : S.card ≤ Nat.card G * (Nat.card G - 1) := by
    calc
      S.card = ∑ g : G, S.count g := by simp
      _ ≤ ∑ _ : G, (Nat.card G - 1) := Finset.sum_le_sum fun g _ ↦ hcnt g
      _ = Fintype.card G * (Nat.card G - 1) := by simp
      _ = Nat.card G * (Nat.card G - 1) := by rw [Nat.card_eq_fintype_card]
  omega

private lemma gaoConstant_spec :
    0 < gaoConstant G ∧
      ∀ S : Multiset G, gaoConstant G ≤ S.card → S.HasProdOneSubseq (Nat.card G) := by
  rw [gaoConstant_def]
  exact Nat.sInf_mem ⟨_, gaoConstant_mem_set G⟩

theorem gaoConstant_pos : 0 < gaoConstant G :=
  (gaoConstant_spec G).1

/-- Pigeonhole upper bound `E(G) ≤ |G|(|G| - 1) + 1` for every finite group `G`. -/
theorem gaoConstant_le_card_mul_pred_add_one :
    gaoConstant G ≤ Nat.card G * (Nat.card G - 1) + 1 := by
  rw [gaoConstant_def]
  exact Nat.sInf_le (gaoConstant_mem_set G)

variable {G}

theorem hasProdOneSubseq_of_gaoConstant_le {S : Multiset G} (h : gaoConstant G ≤ S.card) :
    S.HasProdOneSubseq (Nat.card G) :=
  (gaoConstant_spec G).2 S h

variable (G) in
/-- Every sequence of length `< |G|` cannot have a subsequence of length `|G|`, so
`|G| ≤ E(G)`. -/
theorem card_le_gaoConstant : Nat.card G ≤ gaoConstant G := by
  by_contra hlt
  have hpos : 0 < gaoConstant G := gaoConstant_pos G
  let S : Multiset G := Multiset.replicate (Nat.card G - 1) 1
  have hS : gaoConstant G ≤ S.card := by simp [S]; omega
  have hcard := (hasProdOneSubseq_of_gaoConstant_le hS).le_card
  have hGpos : 0 < Nat.card G := Nat.card_pos
  simp only [S, Multiset.card_replicate] at hcard
  omega

theorem gaoConstant_le_iff {ℓ : ℕ} :
    gaoConstant G ≤ ℓ ↔
      0 < ℓ ∧ ∀ S : Multiset G, ℓ ≤ S.card → S.HasProdOneSubseq (Nat.card G) :=
  ⟨fun h ↦ ⟨(gaoConstant_pos G).trans_le h, fun _ hS ↦
    hasProdOneSubseq_of_gaoConstant_le (h.trans hS)⟩, fun h ↦ gaoConstant_def G ▸ Nat.sInf_le h⟩

theorem lt_gaoConstant_iff {ℓ : ℕ} :
    ℓ < gaoConstant G ↔
      ∃ S : Multiset G, S.card = ℓ ∧ ¬ S.HasProdOneSubseq (Nat.card G) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · refine ⟨fun _ ↦ ⟨0, Multiset.card_zero, ?_⟩, fun _ ↦ gaoConstant_pos G⟩
    rw [Multiset.zero_hasProdOneSubseq_iff]
    exact Nat.card_pos.ne'
  · rw [← not_le, gaoConstant_le_iff]
    push Not
    refine ⟨fun h ↦ ?_, fun ⟨S, hcard, hnot⟩ _ ↦ ⟨S, hcard.ge, hnot⟩⟩
    rcases h (Nat.pos_of_ne_zero hℓ) with ⟨S₀, hS₀, hnot⟩
    rcases Multiset.exists_submultiset_card_eq hS₀ with ⟨S, hSS₀, hcard⟩
    exact ⟨S, hcard, fun hsub ↦ hnot (hsub.mono hSS₀)⟩

theorem gaoConstant_eq_iff {ℓ : ℕ} :
    gaoConstant G = ℓ ↔
      0 < ℓ ∧
        (∀ S : Multiset G, ℓ ≤ S.card → S.HasProdOneSubseq (Nat.card G)) ∧
        (∃ S : Multiset G, S.card = ℓ - 1 ∧ ¬ S.HasProdOneSubseq (Nat.card G)) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨gaoConstant_pos G, fun _ ↦ hasProdOneSubseq_of_gaoConstant_le, ?_⟩
    rw [← lt_gaoConstant_iff]
    have hpos := gaoConstant_pos G
    omega
  · rintro ⟨hpos, hall, hex⟩
    have hle : gaoConstant G ≤ ℓ := gaoConstant_le_iff.mpr ⟨hpos, hall⟩
    have hlt : ℓ - 1 < gaoConstant G := lt_gaoConstant_iff.mpr hex
    omega

variable (G) in
/-- Extremal witness below Gao's constant: there exists a multiset over `G` of cardinality
`gaoConstant G - 1` with no `|G|`-product-one subsequence. -/
theorem exists_not_hasProdOneSubseq_gaoConstant_sub_one :
    ∃ S : Multiset G, S.card = gaoConstant G - 1 ∧ ¬ S.HasProdOneSubseq (Nat.card G) :=
  ((gaoConstant_eq_iff (G := G)).mp rfl).2.2

/-- Isomorphic finite groups have equal Gao constants. -/
theorem gaoConstant_congr {H : Type*} [Group H] [Finite H] (e : G ≃* H) :
    gaoConstant G = gaoConstant H := by
  have hcard : Nat.card G = Nat.card H := Nat.card_congr e.toEquiv
  apply le_antisymm
  · rw [gaoConstant_le_iff]
    refine ⟨gaoConstant_pos H, fun S hS ↦ ?_⟩
    rw [← Multiset.hasProdOneSubseq_map_mulEquiv_iff e, hcard]
    exact hasProdOneSubseq_of_gaoConstant_le (by simpa using hS)
  · rw [gaoConstant_le_iff]
    refine ⟨gaoConstant_pos G, fun S hS ↦ ?_⟩
    rw [← Multiset.hasProdOneSubseq_map_mulEquiv_iff e.symm, ← hcard]
    exact hasProdOneSubseq_of_gaoConstant_le (by simpa using hS)

end FiniteGroup

end Group

namespace Multiset

/-- Greedy extraction of `m` pairwise disjoint `|G|`-product-one subsequences from any multiset `S`
of cardinality at least `m * |G| + (E(G) - |G|)`. -/
theorem exists_disjoint_prodOne_subseq_list {G : Type*} [Group G] [Finite G] {S : Multiset G}
    {m : ℕ} (hS : m * Nat.card G + (Group.gaoConstant G - Nat.card G) ≤ S.card) :
    ∃ L : List (Multiset G),
      L.length = m ∧ L.sum ≤ S ∧ ∀ T ∈ L, T.card = Nat.card G ∧ T.IsProdOne := by
  induction m generalizing S with
  | zero => exact ⟨[], rfl, zero_le S, by simp⟩
  | succ m ih =>
    have hle : Nat.card G ≤ Group.gaoConstant G := Group.card_le_gaoConstant G
    have hgao : Group.gaoConstant G ≤ S.card := by
      rw [add_mul, one_mul] at hS
      omega
    rcases Group.hasProdOneSubseq_of_gaoConstant_le hgao with ⟨T, hTS, hTcard, hT1⟩
    rcases Multiset.le_iff_exists_add.mp hTS with ⟨R, rfl⟩
    have hR : m * Nat.card G + (Group.gaoConstant G - Nat.card G) ≤ R.card := by
      rw [card_add, hTcard, add_mul, one_mul] at hS
      omega
    rcases ih hR with ⟨L, hlen, hLsum, hL⟩
    refine ⟨T :: L, by simp [hlen], by rw [List.sum_cons]; exact add_le_add le_rfl hLsum, ?_⟩
    intro U hU
    rcases List.mem_cons.mp hU with rfl | hU
    · exact ⟨hTcard, hT1⟩
    · exact hL U hU

/-- Any multiset of cardinality at least `m * |G| + (E(G) - |G|)` contains a product-one
subsequence of cardinality `m * |G|`. -/
theorem hasProdOneSubseq_mul_card_of_le_card {G : Type*} [Group G] [Finite G] {S : Multiset G}
    {m : ℕ} (hS : m * Nat.card G + (Group.gaoConstant G - Nat.card G) ≤ S.card) :
    S.HasProdOneSubseq (m * Nat.card G) := by
  rcases exists_disjoint_prodOne_subseq_list hS with ⟨L, rfl, hLsum, hL⟩
  refine ⟨L.sum, hLsum, ?_, ?_⟩
  · clear hS hLsum
    induction L with
    | nil => simp
    | cons T tl ih =>
      rw [List.sum_cons, card_add, (hL T List.mem_cons_self).1, List.length_cons, add_mul,
        one_mul, add_comm, ih fun U hU ↦ hL U (List.mem_cons_of_mem T hU)]
  · clear hS hLsum
    induction L with
    | nil => exact isProdOne_zero
    | cons T tl ih =>
      rw [List.sum_cons]
      exact (hL T List.mem_cons_self).2.add (ih fun U hU ↦ hL U (List.mem_cons_of_mem T hU))

end Multiset

section CyclicDirect

private lemma multiset_prod_map_ofAdd {n : ℕ} (t : Multiset (ZMod n)) :
    (t.map Multiplicative.ofAdd).prod = Multiplicative.ofAdd t.sum := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons x tl ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.sum_cons, ofAdd_add]

private lemma le_replicate_zero_add_one {α : Type*} {k₁ k₂ : ℕ} {a b : α} {t : Multiset α}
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

private lemma zmod_not_zero_sum_zero_one {n : ℕ} (hn : 2 ≤ n) {t : Multiset (ZMod n)}
    (ht : t ≤ Multiset.replicate (n - 1) 0 + Multiset.replicate (n - 1) 1) (htc : t.card = n) :
    t.sum ≠ 0 := by
  rcases le_replicate_zero_add_one ht with ⟨i, hi, j, hj, rfl⟩
  simp only [Multiset.card_add, Multiset.card_replicate] at htc
  intro hsum0
  simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_zero, zero_add, nsmul_one] at hsum0
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    ((ZMod.natCast_eq_zero_iff j n).mp hsum0)

end CyclicDirect

namespace Group

/-- **Erdős–Ginzburg–Ziv theorem (Gao's constant of a finite cyclic group)**: for every finite
cyclic group `G`, `Group.gaoConstant G = 2 * Nat.card G - 1`. -/
theorem gaoConstant_eq_two_mul_card_sub_one (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Group.gaoConstant G = 2 * Nat.card G - 1 := by
  set n := Nat.card G
  have hn_pos : 0 < n := Nat.card_pos
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  let e : Multiplicative (ZMod n) ≃* G := zmodCyclicMulEquiv ‹IsCyclic G›
  rw [← Group.gaoConstant_congr e]
  have hcard_zmod : Nat.card (Multiplicative (ZMod n)) = n := by simp
  apply le_antisymm
  · rw [Group.gaoConstant_le_iff]
    refine ⟨by omega, fun S hS ↦ ?_⟩
    rw [hcard_zmod]
    let s : Multiset (ZMod n) := S.map Multiplicative.toAdd
    rcases ZMod.erdos_ginzburg_ziv_multiset s (by simpa [s] using hS) with ⟨t, hts, htc, htsum⟩
    refine ⟨t.map Multiplicative.ofAdd, ?_, by simpa using htc, ?_⟩
    · simpa [s] using Multiset.map_le_map (f := Multiplicative.ofAdd) hts
    · rw [Multiset.isProdOne_iff_prod_eq_one, multiset_prod_map_ofAdd, htsum, ofAdd_zero]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with h1 | hn2
    · have h2n1 : 2 * n - 1 = 1 := by omega
      rw [h2n1]
      exact Group.gaoConstant_pos _
    · suffices 2 * n - 2 < Group.gaoConstant (Multiplicative (ZMod n)) by omega
      rw [Group.lt_gaoConstant_iff, hcard_zmod]
      let s : Multiset (ZMod n) := Multiset.replicate (n - 1) 0 + Multiset.replicate (n - 1) 1
      refine ⟨s.map Multiplicative.ofAdd, by simp [s]; omega, ?_⟩
      rintro ⟨T, hTS, hTc, hT1⟩
      rcases Multiset.exists_le_of_le_map Multiplicative.ofAdd hTS with ⟨t, hts, rfl⟩
      rw [Multiset.isProdOne_iff_prod_eq_one, multiset_prod_map_ofAdd] at hT1
      exact zmod_not_zero_sum_zero_one hn2 hts (by simpa using hTc)
        (Multiplicative.ofAdd.injective hT1)

end Group

namespace Multiset

/-- Every multiset of cardinality at least `3 * |G| - 1` over a finite cyclic group `G` contains
two disjoint `|G|`-product-one subsequences. -/
theorem exists_disjoint_prodOne_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {S : Multiset G} (hS : 3 * Nat.card G - 1 ≤ S.card) :
    ∃ T₁ T₂ : Multiset G,
      T₁ + T₂ ≤ S ∧ T₁.card = Nat.card G ∧ T₂.card = Nat.card G ∧ T₁.IsProdOne ∧ T₂.IsProdOne := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hgao : 2 * Nat.card G + (Group.gaoConstant G - Nat.card G) ≤ S.card := by
    rw [Group.gaoConstant_eq_two_mul_card_sub_one]
    omega
  rcases exists_disjoint_prodOne_subseq_list (m := 2) hgao with ⟨L, hlen, hsum, hL⟩
  rcases L with _ | ⟨T₁, _ | ⟨T₂, _ | _⟩⟩ <;> simp at hlen
  obtain ⟨hc1, h1⟩ := hL T₁ List.mem_cons_self
  obtain ⟨hc2, h2⟩ := hL T₂ (List.mem_cons_of_mem T₁ List.mem_cons_self)
  exact ⟨T₁, T₂, by simpa using hsum, hc1, hc2, h1, h2⟩

/-- Every multiset of cardinality at least `3 * |G| - 1` over a finite cyclic group `G` contains a
product-one subsequence of cardinality `2 * |G|`. -/
theorem hasProdOneSubseq_two_mul_card_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {S : Multiset G} (hS : 3 * Nat.card G - 1 ≤ S.card) :
    S.HasProdOneSubseq (2 * Nat.card G) := by
  rcases exists_disjoint_prodOne_of_isCyclic hS with ⟨T₁, T₂, hle, hc1, hc2, h1, h2⟩
  exact ⟨T₁ + T₂, hle, by rw [card_add, hc1, hc2]; ring, h1.add h2⟩

/-- Non-vacuity positive witness for `IsProdOne` on the nontrivial carrier
`Multiplicative (ZMod 3)`. -/
theorem exists_isProdOne_zmod3 :
    ∃ S : Multiset (Multiplicative (ZMod 3)), S ≠ 0 ∧ S.IsProdOne :=
  ⟨replicate 3 (Multiplicative.ofAdd 1), by simp,
    isProdOne_replicate.mpr (by rw [← ofAdd_nsmul]; decide)⟩

/-- Non-vacuity negative witness for `IsProdOne` on `Multiplicative (ZMod 3)`. -/
theorem exists_not_isProdOne_zmod3 :
    ∃ S : Multiset (Multiplicative (ZMod 3)), ¬ S.IsProdOne :=
  ⟨{Multiplicative.ofAdd 1}, by rw [isProdOne_singleton]; decide⟩

/-- Non-vacuity positive witness for `HasProdOneSubseq` on `Multiplicative (ZMod 3)`. -/
theorem exists_hasProdOneSubseq_zmod3 :
    ∃ S : Multiset (Multiplicative (ZMod 3)), S.card = 4 ∧ S.HasProdOneSubseq 3 :=
  ⟨replicate 3 (Multiplicative.ofAdd 1) + {Multiplicative.ofAdd 0}, by simp,
    replicate 3 (Multiplicative.ofAdd 1), le_self_add, by simp,
    isProdOne_replicate.mpr (by rw [← ofAdd_nsmul]; decide)⟩

/-- Non-vacuity negative witness for `HasProdOneSubseq` of length `3` at extremal length `4` on
`Multiplicative (ZMod 3)`. -/
theorem exists_not_hasProdOneSubseq_zmod3 :
    ∃ S : Multiset (Multiplicative (ZMod 3)), S.card = 4 ∧ ¬ S.HasProdOneSubseq 3 := by
  let s : Multiset (ZMod 3) := replicate 2 0 + replicate 2 1
  refine ⟨s.map Multiplicative.ofAdd, by simp [s], ?_⟩
  rintro ⟨T, hTS, hTc, hT1⟩
  rcases exists_le_of_le_map Multiplicative.ofAdd hTS with ⟨t, hts, rfl⟩
  rw [isProdOne_iff_prod_eq_one, multiset_prod_map_ofAdd] at hT1
  exact zmod_not_zero_sum_zero_one (by decide) hts (by simpa using hTc)
    (Multiplicative.ofAdd.injective hT1)

end Multiset

namespace Group

/-- Concrete evaluation `E(C₃) = 5` on `Multiplicative (ZMod 3)`. -/
theorem gaoConstant_multiplicative_zmod3 :
    Group.gaoConstant (Multiplicative (ZMod 3)) = 5 := by
  rw [Group.gaoConstant_eq_two_mul_card_sub_one]
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by simp
  omega

end Group
