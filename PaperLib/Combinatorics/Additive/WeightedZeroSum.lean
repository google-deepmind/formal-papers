module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Weighted Zero-Sum Sequences and Consecutive Subsequence Constants

This module develops the ordered sequence theory of product-one subsequences in arbitrary (not
necessarily commutative) groups and weighted zero-sum subsequences in modules, together with the
weighted Davenport constant `D_A(M)` (`Module.weightedDavenport`) and consecutive zero-sum
constant `C_A(M)` (`Module.weightedConsecZeroSum`). Passing from unordered multisets to `List`
is essential because `List.prod` depends on order in non-abelian groups and contiguous infix
containment `T <:+: S` depends on order even in abelian groups.

## Main declarations

- **Ordered product-one sequences & `Group.seqDavenport`**: `List.IsProdOne`,
  `List.HasProdOneSubseq`, `List.HasConsecProdOneSubseq` (`_def`/`_iff`/`@[simp]`/permanence/hom/
  equiv APIs), `List.prefix_prod_pigeonhole`, and `Group.seqDavenport` (`_def`, `_congr`, `_pos`,
  `_le_card`, `hasProdOneSubseq_of_seqDavenport_le`, `_le_iff`, `lt_seqDavenport_iff`, `_eq_iff`,
  `exists_not_hasProdOneSubseq_seqDavenport_sub_one`, `_eq_one_iff`).
- **Weighted zero-sum sequences over modules**: `List.IsWeightedZeroSum`,
  `List.HasWeightedZeroSumSubseq`, `List.HasWeightedConsecZeroSum` (`_def`/`_iff`/`@[simp]`/
  monotonicity/`zero_mem`/`append`/`infix_split` APIs), semilinear/linear/additive/ring transfer,
  unit-scaling invariance (`List.hasWeightedConsecZeroSum_map_mul_unit_iff`), and additive
  consecutive pigeonhole (`List.hasWeightedConsecZeroSum_of_card_le`).
- **Weighted constants & cyclic evaluation**: `Module.weightedDavenport`,
  `Module.weightedConsecZeroSum`, empty-weight/positivity/card/threshold/antitonicity/congruence
  APIs, `AddCommGroup.consecZeroSum_eq_card_of_isAddCyclic`, `ZMod.isWeightedZeroSum_one_int_iff`,
  `ZMod.hasWeightedConsecZeroSum_one_int_iff`, and `ZMod.weightedConsecZeroSum_one`.
- **Non-vacuity & sharpness witnesses**: `Equiv.Perm.fin_three_consecProdOne_witnesses`,
  `ZMod.seven_signed_weightedConsecZeroSum_witnesses`,
  `ZMod.not_hasWeightedConsecZeroSum_kleinFour`, `ZMod.kleinFour_weightedConsecZeroSum`,
  `ZMod.kleinFour_weightedDavenport_le`, and
  `ZMod.kleinFour_weightedDavenport_lt_weightedConsecZeroSum`.

## References

* Santanu Mondal, Krishnendu Paul, Shameek Paul, *On a different weighted zero-sum constant*,
  arXiv:2110.02539 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace List

section Helpers

private lemma exists_sublist_of_sublist_map {α β : Type*} (f : α → β) :
    ∀ {S : List α} {T' : List β}, T' <+ S.map f → ∃ T, T <+ S ∧ T.map f = T'
  | [], _, h => by obtain rfl := List.sublist_nil.mp h; exact ⟨[], List.Sublist.refl [], rfl⟩
  | _ :: _, [], _ => ⟨[], List.nil_sublist _, rfl⟩
  | a :: S, _ :: _, h => by
    rw [List.map_cons] at h
    cases h with
    | cons _ h_drop =>
      rcases exists_sublist_of_sublist_map f h_drop with ⟨T, hTS, hmap⟩
      exact ⟨T, List.Sublist.cons a hTS, hmap⟩
    | cons_cons _ h_keep =>
      rcases exists_sublist_of_sublist_map f h_keep with ⟨T, hTS, hmap⟩
      exact ⟨a :: T, List.Sublist.cons_cons a hTS, by simp [hmap]⟩

private lemma exists_infix_of_infix_map {α β : Type*} (f : α → β) {S : List α} {T' : List β}
    (h : T' <:+: S.map f) : ∃ T, T <:+: S ∧ T.map f = T' := by
  rcases h with ⟨L', R', hLR⟩
  refine ⟨(S.drop L'.length).take T'.length, ?_, ?_⟩
  · exact List.infix_iff_prefix_suffix.mpr
      ⟨S.drop L'.length, List.take_prefix _ _, List.drop_suffix _ _⟩
  · rw [List.map_take, List.map_drop, ← hLR, List.append_assoc, List.drop_left, List.take_left]

private lemma eq_of_infix_pair {α : Type*} {x y : α} {T : List α}
    (hne : T ≠ []) (hinf : T <:+: [x, y]) : T = [x] ∨ T = [y] ∨ T = [x, y] := by
  rcases hinf with ⟨L, R, hLR⟩
  have hlen : L.length + T.length ≤ 2 := by
    have := congrArg List.length hLR
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hT : T = (([x, y] : List α).drop L.length).take T.length := by
    rw [← hLR, List.append_assoc, List.drop_left, List.take_left]
  have hpos : 0 < T.length := List.length_pos_iff.mpr hne
  have hL : L.length = 0 ∨ L.length = 1 := by omega
  have hTl : T.length = 1 ∨ T.length = 2 := by omega
  rcases hL with hL | hL <;> rcases hTl with hTl | hTl
  · left; rw [hT, hL, hTl]; rfl
  · right; right; rw [hT, hL, hTl]; rfl
  · right; left; rw [hT, hL, hTl]; rfl
  · omega

private lemma prod_map_ofAdd {M : Type*} [AddCommMonoid M] (T : List M) :
    (T.map Multiplicative.ofAdd).prod = Multiplicative.ofAdd T.sum := by
  induction T with
  | nil => rfl
  | cons x tl ih => rw [List.map_cons, List.prod_cons, ih, List.sum_cons, ofAdd_add]

end Helpers

/-! ### 1. Ordered Multiplicative Product-Identity Sequences & Consecutive Pigeonhole -/

section Monoid

variable {G H F : Type*} [Monoid G] [Monoid H]

/-- An ordered list `S` over a monoid `G` is a **product-one sequence** if `S.prod = 1`. -/
def IsProdOne (S : List G) : Prop :=
  S.prod = 1

theorem isProdOne_def (S : List G) : S.IsProdOne = (S.prod = 1) := rfl

@[grind =]
theorem isProdOne_iff {S : List G} : S.IsProdOne ↔ S.prod = 1 := Iff.rfl

@[simp]
theorem isProdOne_nil : ([] : List G).IsProdOne := List.prod_nil

@[simp]
theorem isProdOne_singleton {a : G} : ([a] : List G).IsProdOne ↔ a = 1 := by simp [IsProdOne]

@[simp]
theorem isProdOne_replicate {n : ℕ} {a : G} : (List.replicate n a).IsProdOne ↔ a ^ n = 1 := by
  simp [IsProdOne]

theorem IsProdOne.append {S T : List G} (hS : S.IsProdOne) (hT : T.IsProdOne) :
    (S ++ T).IsProdOne := by
  rw [isProdOne_iff] at hS hT ⊢; simp [hS, hT]

/-- A list `S` over a monoid `G` **has a product-one subsequence** if some nonempty order-preserving
sublist `T <+ S` satisfies `T.IsProdOne`. -/
def HasProdOneSubseq (S : List G) : Prop :=
  ∃ T : List G, T ≠ [] ∧ T <+ S ∧ T.IsProdOne

theorem hasProdOneSubseq_def (S : List G) :
    S.HasProdOneSubseq = ∃ T : List G, T ≠ [] ∧ T <+ S ∧ T.IsProdOne := rfl

@[grind =]
theorem hasProdOneSubseq_iff {S : List G} :
    S.HasProdOneSubseq ↔ ∃ T : List G, T ≠ [] ∧ T <+ S ∧ T.IsProdOne := Iff.rfl

@[simp]
theorem not_hasProdOneSubseq_nil : ¬ ([] : List G).HasProdOneSubseq :=
  fun ⟨_, hne, hsub, _⟩ ↦ hne (List.sublist_nil.mp hsub)

@[simp]
theorem hasProdOneSubseq_singleton {a : G} : ([a] : List G).HasProdOneSubseq ↔ a = 1 := by
  constructor
  · rintro ⟨T, hne, hsub, hT⟩
    rcases List.sublist_singleton.mp hsub with rfl | rfl
    · exact (hne rfl).elim
    · exact isProdOne_singleton.mp hT
  · rintro rfl; exact ⟨[1], by simp, List.Sublist.refl _, by simp⟩

theorem HasProdOneSubseq.of_isProdOne {S : List G} (hne : S ≠ []) (hS : S.IsProdOne) :
    S.HasProdOneSubseq := ⟨S, hne, List.Sublist.refl S, hS⟩

theorem HasProdOneSubseq.one_mem {S : List G} (h : (1 : G) ∈ S) : S.HasProdOneSubseq :=
  ⟨[1], by simp, List.singleton_sublist.mpr h, by simp⟩

theorem HasProdOneSubseq.mono {S₁ S₂ : List G} (h : S₁ <+ S₂) (hS₁ : S₁.HasProdOneSubseq) :
    S₂.HasProdOneSubseq :=
  let ⟨T, hne, hsub, hT⟩ := hS₁; ⟨T, hne, hsub.trans h, hT⟩

theorem HasProdOneSubseq.append_left {S₁ : List G} (h : S₁.HasProdOneSubseq) (S₂ : List G) :
    (S₁ ++ S₂).HasProdOneSubseq := h.mono (List.sublist_append_left S₁ S₂)

theorem HasProdOneSubseq.append_right (S₁ : List G) {S₂ : List G} (h : S₂.HasProdOneSubseq) :
    (S₁ ++ S₂).HasProdOneSubseq := h.mono (List.sublist_append_right S₁ S₂)

/-- A list `S` over a monoid `G` **has a consecutive product-one subsequence** if some nonempty
contiguous block (infix) `T <:+: S` satisfies `T.IsProdOne`. -/
def HasConsecProdOneSubseq (S : List G) : Prop :=
  ∃ T : List G, T ≠ [] ∧ T <:+: S ∧ T.IsProdOne

theorem hasConsecProdOneSubseq_def (S : List G) :
    S.HasConsecProdOneSubseq = ∃ T : List G, T ≠ [] ∧ T <:+: S ∧ T.IsProdOne := rfl

@[grind =]
theorem hasConsecProdOneSubseq_iff {S : List G} :
    S.HasConsecProdOneSubseq ↔ ∃ T : List G, T ≠ [] ∧ T <:+: S ∧ T.IsProdOne := Iff.rfl

@[simp]
theorem not_hasConsecProdOneSubseq_nil : ¬ ([] : List G).HasConsecProdOneSubseq :=
  fun ⟨_, hne, hinf, _⟩ ↦ hne (List.sublist_nil.mp hinf.sublist)

@[simp]
theorem hasConsecProdOneSubseq_singleton {a : G} :
    ([a] : List G).HasConsecProdOneSubseq ↔ a = 1 := by
  constructor
  · rintro ⟨T, hne, hinf, hT⟩
    rcases (List.infix_singleton_iff T a).mp hinf with rfl | rfl
    · exact (hne rfl).elim
    · exact isProdOne_singleton.mp hT
  · rintro rfl; exact ⟨[1], by simp, List.infix_refl _, by simp⟩

theorem HasConsecProdOneSubseq.hasProdOneSubseq {S : List G} (h : S.HasConsecProdOneSubseq) :
    S.HasProdOneSubseq :=
  let ⟨T, hne, hinf, hT⟩ := h; ⟨T, hne, hinf.sublist, hT⟩

theorem HasConsecProdOneSubseq.of_isProdOne {S : List G} (hne : S ≠ []) (hS : S.IsProdOne) :
    S.HasConsecProdOneSubseq := ⟨S, hne, List.infix_refl S, hS⟩

theorem HasConsecProdOneSubseq.one_mem {S : List G} (h : (1 : G) ∈ S) :
    S.HasConsecProdOneSubseq :=
  ⟨[1], by simp, (List.singleton_infix_iff 1 S).mpr h, by simp⟩

theorem HasConsecProdOneSubseq.mono {S₁ S₂ : List G} (h : S₁ <:+: S₂)
    (hS₁ : S₁.HasConsecProdOneSubseq) : S₂.HasConsecProdOneSubseq :=
  let ⟨T, hne, hinf, hT⟩ := hS₁; ⟨T, hne, hinf.trans h, hT⟩

theorem HasConsecProdOneSubseq.append_left {S₁ : List G} (h : S₁.HasConsecProdOneSubseq)
    (S₂ : List G) : (S₁ ++ S₂).HasConsecProdOneSubseq := h.mono (List.prefix_append S₁ S₂).isInfix

theorem HasConsecProdOneSubseq.append_right (S₁ : List G) {S₂ : List G}
    (h : S₂.HasConsecProdOneSubseq) : (S₁ ++ S₂).HasConsecProdOneSubseq :=
  h.mono (List.suffix_append S₁ S₂).isInfix

section Hom

variable [FunLike F G H] [MonoidHomClass F G H]

theorem IsProdOne.map {S : List G} (hS : S.IsProdOne) (f : F) : (S.map f).IsProdOne := by
  rw [isProdOne_iff, List.prod_hom]; rw [isProdOne_iff] at hS; rw [hS, map_one]

theorem isProdOne_map_iff_of_injective {f : F} (hf : Function.Injective f) {S : List G} :
    (S.map f).IsProdOne ↔ S.IsProdOne := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  rw [isProdOne_iff, List.prod_hom] at h
  exact hf (h.trans (map_one f).symm)

theorem HasProdOneSubseq.map {S : List G} (hS : S.HasProdOneSubseq) (f : F) :
    (S.map f).HasProdOneSubseq :=
  let ⟨T, hne, hsub, hT⟩ := hS; ⟨T.map f, by simpa using hne, hsub.map f, hT.map f⟩

theorem HasProdOneSubseq.of_map_injective {f : F} (hf : Function.Injective f) {S : List G}
    (h : (S.map f).HasProdOneSubseq) : S.HasProdOneSubseq := by
  rcases h with ⟨T', hne, hsub, hT'⟩
  rcases exists_sublist_of_sublist_map f hsub with ⟨T, hTS, rfl⟩
  exact ⟨T, by simpa using hne, hTS, (isProdOne_map_iff_of_injective hf).mp hT'⟩

theorem hasProdOneSubseq_map_iff_of_injective {f : F} (hf : Function.Injective f) {S : List G} :
    (S.map f).HasProdOneSubseq ↔ S.HasProdOneSubseq :=
  ⟨HasProdOneSubseq.of_map_injective hf, fun h ↦ h.map f⟩

theorem HasConsecProdOneSubseq.map {S : List G} (hS : S.HasConsecProdOneSubseq) (f : F) :
    (S.map f).HasConsecProdOneSubseq :=
  let ⟨T, hne, hinf, hT⟩ := hS; ⟨T.map f, by simpa using hne, hinf.map f, hT.map f⟩

theorem HasConsecProdOneSubseq.of_map_injective {f : F} (hf : Function.Injective f) {S : List G}
    (h : (S.map f).HasConsecProdOneSubseq) : S.HasConsecProdOneSubseq := by
  rcases h with ⟨T', hne, hinf, hT'⟩
  rcases exists_infix_of_infix_map f hinf with ⟨T, hTS, rfl⟩
  exact ⟨T, by simpa using hne, hTS, (isProdOne_map_iff_of_injective hf).mp hT'⟩

theorem hasConsecProdOneSubseq_map_iff_of_injective {f : F} (hf : Function.Injective f)
    {S : List G} : (S.map f).HasConsecProdOneSubseq ↔ S.HasConsecProdOneSubseq :=
  ⟨HasConsecProdOneSubseq.of_map_injective hf, fun h ↦ h.map f⟩

end Hom

@[simp]
theorem isProdOne_map_mulEquiv_iff (e : G ≃* H) {S : List G} :
    (S.map e).IsProdOne ↔ S.IsProdOne := isProdOne_map_iff_of_injective e.injective

@[simp]
theorem hasProdOneSubseq_map_mulEquiv_iff (e : G ≃* H) {S : List G} :
    (S.map e).HasProdOneSubseq ↔ S.HasProdOneSubseq :=
  hasProdOneSubseq_map_iff_of_injective e.injective

@[simp]
theorem hasConsecProdOneSubseq_map_mulEquiv_iff (e : G ≃* H) {S : List G} :
    (S.map e).HasConsecProdOneSubseq ↔ S.HasConsecProdOneSubseq :=
  hasConsecProdOneSubseq_map_iff_of_injective e.injective

end Monoid

section Group

theorem isProdOne_rotate_iff {G : Type*} [Group G] (S : List G) (i : ℕ) :
    (S.rotate i).IsProdOne ↔ S.IsProdOne := by
  refine ⟨fun h ↦ ?_, fun h ↦ List.prod_rotate_eq_one_of_prod_eq_one h i⟩
  rcases eq_or_ne S [] with rfl | hS
  · simp
  · have hmod : i % S.length < S.length := Nat.mod_lt i (List.length_pos_iff.mpr hS)
    have hrot : (S.rotate (i % S.length)).rotate (S.length - i % S.length) = S := by
      rw [List.rotate_rotate, Nat.add_sub_of_le hmod.le, List.rotate_length]
    rw [isProdOne_iff, ← List.rotate_mod] at h
    have h' := List.prod_rotate_eq_one_of_prod_eq_one h (S.length - i % S.length)
    rwa [hrot] at h'

/-- **Non-abelian consecutive prefix-product pigeonhole**: in any finite group `G` (without
commutativity), every sequence `S` of length at least `|G|` contains a nonempty consecutive
product-one subsequence. -/
theorem prefix_prod_pigeonhole {G : Type*} [Group G] [Finite G] {S : List G}
    (hS : Nat.card G ≤ S.length) : S.HasConsecProdOneSubseq := by
  have instF : Fintype G := Fintype.ofFinite G
  let pref : Fin (S.length + 1) → G := fun i ↦ (S.take i.val).prod
  have hcard : Fintype.card G < Fintype.card (Fin (S.length + 1)) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hpref⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  suffices ∀ x y : Fin (S.length + 1), x < y → pref x = pref y → S.HasConsecProdOneSubseq by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact this a b hlt hpref
    · exact (hab rfl).elim
    · exact this b a hgt hpref.symm
  intro x y hxy heq
  have hxle : x.val ≤ y.val := hxy.le
  have hyle : y.val ≤ S.length := Nat.le_of_lt_succ y.isLt
  let T : List G := (S.take y.val).drop x.val
  have hne : T ≠ [] := by
    rw [← List.length_pos_iff]; simp [T, List.length_take_of_le hyle]; omega
  have htake_split : S.take x.val ++ T = S.take y.val := by
    have h1 : (S.take y.val).take x.val = S.take x.val := by
      rw [List.take_take, Nat.min_eq_left hxle]
    rw [← h1]; exact List.take_append_drop x.val (S.take y.val)
  have hS_split : S.take x.val ++ T ++ S.drop y.val = S := by
    rw [htake_split, List.take_append_drop]
  have hprod : T.prod = 1 := by
    have hmul : (S.take x.val).prod * T.prod = (S.take y.val).prod := by
      rw [← List.prod_append, htake_split]
    exact mul_left_cancel (by rw [mul_one, hmul]; exact heq.symm)
  exact ⟨T, hne, ⟨S.take x.val, S.drop y.val, hS_split⟩, hprod⟩

end Group

end List

namespace Group

variable (G : Type*) [Group G]

/-- The **ordered sequence Davenport constant** `D_seq(G)` of a group `G`. -/
noncomputable def seqDavenport : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∀ S : List G, S.length = k → S.HasProdOneSubseq}

theorem seqDavenport_def :
    seqDavenport G = sInf {k : ℕ | 0 < k ∧ ∀ S : List G, S.length = k → S.HasProdOneSubseq} :=
  rfl

variable {G}

theorem seqDavenport_congr {H : Type*} [Group H] (e : G ≃* H) :
    seqDavenport G = seqDavenport H := by
  have hset :
      {k : ℕ | 0 < k ∧ ∀ S : List G, S.length = k → S.HasProdOneSubseq} =
        {k : ℕ | 0 < k ∧ ∀ S : List H, S.length = k → S.HasProdOneSubseq} := by
    ext k
    refine and_congr_right fun _ ↦ ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
    · rw [← List.hasProdOneSubseq_map_mulEquiv_iff e.symm]
      exact h (S.map e.symm) (by simpa using hS)
    · rw [← List.hasProdOneSubseq_map_mulEquiv_iff e]
      exact h (S.map e) (by simpa using hS)
  simp only [seqDavenport_def, hset]

section Finite

variable [Finite G]

private lemma seqDavenportSet_nonempty :
    {k : ℕ | 0 < k ∧ ∀ S : List G, S.length = k → S.HasProdOneSubseq}.Nonempty :=
  ⟨Nat.card G, Nat.card_pos, fun _ hS ↦ (List.prefix_prod_pigeonhole hS.ge).hasProdOneSubseq⟩

private lemma seqDavenport_spec :
    0 < seqDavenport G ∧ ∀ S : List G, S.length = seqDavenport G → S.HasProdOneSubseq :=
  seqDavenport_def G ▸ Nat.sInf_mem (seqDavenportSet_nonempty (G := G))

variable (G) in
theorem seqDavenport_pos : 0 < seqDavenport G := (seqDavenport_spec (G := G)).1

variable (G) in
theorem one_le_seqDavenport : 1 ≤ seqDavenport G := seqDavenport_pos G

variable (G) in
theorem seqDavenport_le_card : seqDavenport G ≤ Nat.card G :=
  seqDavenport_def G ▸
    Nat.sInf_le ⟨Nat.card_pos, fun _ hS ↦ (List.prefix_prod_pigeonhole hS.ge).hasProdOneSubseq⟩

theorem hasProdOneSubseq_of_seqDavenport_le {S : List G} (h : seqDavenport G ≤ S.length) :
    S.HasProdOneSubseq :=
  ((seqDavenport_spec (G := G)).2 _ (List.length_take_of_le h)).mono (List.take_sublist _ _)

theorem seqDavenport_le_iff {k : ℕ} :
    seqDavenport G ≤ k ↔ 0 < k ∧ ∀ S : List G, S.length = k → S.HasProdOneSubseq :=
  ⟨fun h ↦ ⟨(seqDavenport_pos G).trans_le h, fun _ hS ↦
    hasProdOneSubseq_of_seqDavenport_le (h.trans_eq hS.symm)⟩,
   fun h ↦ seqDavenport_def G ▸ Nat.sInf_le h⟩

theorem lt_seqDavenport_iff {k : ℕ} :
    k < seqDavenport G ↔ ∃ S : List G, S.length = k ∧ ¬ S.HasProdOneSubseq := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨fun _ ↦ ⟨[], rfl, List.not_hasProdOneSubseq_nil⟩, fun _ ↦ seqDavenport_pos G⟩
  · rw [← not_le, seqDavenport_le_iff]; push Not
    exact ⟨fun h ↦ h (Nat.pos_of_ne_zero hk), fun h _ ↦ h⟩

theorem seqDavenport_eq_iff {k : ℕ} :
    seqDavenport G = k ↔
      0 < k ∧ (∀ S : List G, S.length = k → S.HasProdOneSubseq) ∧
        (∃ S : List G, S.length = k - 1 ∧ ¬ S.HasProdOneSubseq) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨seqDavenport_pos G, fun _ hS ↦ hasProdOneSubseq_of_seqDavenport_le hS.ge, ?_⟩
    rw [← lt_seqDavenport_iff]; have hpos := seqDavenport_pos G; omega
  · rintro ⟨hk, hall, hex⟩
    have hle := seqDavenport_le_iff.mpr ⟨hk, hall⟩
    have hlt := lt_seqDavenport_iff.mpr hex
    omega

variable (G) in
theorem exists_not_hasProdOneSubseq_seqDavenport_sub_one :
    ∃ S : List G, S.length = seqDavenport G - 1 ∧ ¬ S.HasProdOneSubseq :=
  ((seqDavenport_eq_iff (G := G)).mp rfl).2.2

@[simp]
theorem seqDavenport_eq_one_iff : seqDavenport G = 1 ↔ Subsingleton G := by
  have hpos := one_le_seqDavenport G
  have hle : seqDavenport G = 1 ↔ seqDavenport G ≤ 1 := ⟨by omega, by omega⟩
  rw [hle, seqDavenport_le_iff]
  refine ⟨fun h ↦ subsingleton_of_forall_eq 1 fun g ↦ by simpa using h.2 [g] rfl,
    fun _ ↦ ⟨Nat.zero_lt_one, fun S hS ↦ ?_⟩⟩
  rcases List.length_eq_one_iff.mp hS with ⟨a, rfl⟩
  rw [List.hasProdOneSubseq_singleton]
  exact Subsingleton.elim a 1

end Finite

end Group

/-! ### 2. Weighted Zero-Sum Sequences over Modules -/

namespace List

section WeightedDefs

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A list `S` over an `R`-module `M` is an **`A`-weighted zero-sum sequence** if there exist
weights `a i ∈ A` with `∑ i : Fin S.length, a i • S[i] = 0`. -/
def IsWeightedZeroSum (A : Set R) (S : List M) : Prop :=
  ∃ a : Fin S.length → R, (∀ i, a i ∈ A) ∧ ∑ i : Fin S.length, a i • S[i] = 0

/-- A list `S` over an `R`-module `M` **has an `A`-weighted zero-sum subsequence** if some
nonempty sublist `T <+ S` is `A`-weighted zero-sum. -/
def HasWeightedZeroSumSubseq (A : Set R) (S : List M) : Prop :=
  ∃ T : List M, T ≠ [] ∧ T <+ S ∧ T.IsWeightedZeroSum A

/-- A list `S` over an `R`-module `M` **has a consecutive `A`-weighted zero-sum subsequence** if
some nonempty contiguous block `T <:+: S` is `A`-weighted zero-sum. -/
def HasWeightedConsecZeroSum (A : Set R) (S : List M) : Prop :=
  ∃ T : List M, T ≠ [] ∧ T <:+: S ∧ T.IsWeightedZeroSum A

theorem isWeightedZeroSum_def (A : Set R) (S : List M) :
    S.IsWeightedZeroSum A =
      (∃ a : Fin S.length → R, (∀ i, a i ∈ A) ∧ ∑ i : Fin S.length, a i • S[i] = 0) := rfl

@[grind =]
theorem isWeightedZeroSum_iff {A : Set R} {S : List M} :
    S.IsWeightedZeroSum A ↔
      ∃ a : Fin S.length → R, (∀ i, a i ∈ A) ∧ ∑ i : Fin S.length, a i • S[i] = 0 := Iff.rfl

theorem hasWeightedZeroSumSubseq_def (A : Set R) (S : List M) :
    S.HasWeightedZeroSumSubseq A = (∃ T : List M, T ≠ [] ∧ T <+ S ∧ T.IsWeightedZeroSum A) :=
  rfl

@[grind =]
theorem hasWeightedZeroSumSubseq_iff {A : Set R} {S : List M} :
    S.HasWeightedZeroSumSubseq A ↔ ∃ T : List M, T ≠ [] ∧ T <+ S ∧ T.IsWeightedZeroSum A :=
  Iff.rfl

theorem hasWeightedConsecZeroSum_def (A : Set R) (S : List M) :
    S.HasWeightedConsecZeroSum A = (∃ T : List M, T ≠ [] ∧ T <:+: S ∧ T.IsWeightedZeroSum A) :=
  rfl

@[grind =]
theorem hasWeightedConsecZeroSum_iff {A : Set R} {S : List M} :
    S.HasWeightedConsecZeroSum A ↔ ∃ T : List M, T ≠ [] ∧ T <:+: S ∧ T.IsWeightedZeroSum A :=
  Iff.rfl

@[simp]
theorem isWeightedZeroSum_nil (A : Set R) : ([] : List M).IsWeightedZeroSum A :=
  ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩

@[simp]
theorem isWeightedZeroSum_empty {S : List M} :
    S.IsWeightedZeroSum (∅ : Set R) ↔ S = [] := by
  rcases eq_or_ne S [] with rfl | hne
  · simp
  · exact ⟨fun ⟨_, ha, _⟩ ↦ (ha ⟨0, List.length_pos_iff.mpr hne⟩).elim, fun h ↦ (hne h).elim⟩

@[simp]
theorem isWeightedZeroSum_singleton {A : Set R} {x : M} :
    ([x] : List M).IsWeightedZeroSum A ↔ ∃ a ∈ A, a • x = 0 :=
  ⟨fun ⟨a, ha, hsum⟩ ↦ ⟨a 0, ha 0, by simpa using hsum⟩,
   fun ⟨a, ha, hax⟩ ↦ ⟨fun _ ↦ a, fun _ ↦ ha, by simpa using hax⟩⟩

@[simp]
theorem isWeightedZeroSum_singleton_one {S : List M} :
    S.IsWeightedZeroSum ({1} : Set R) ↔ S.sum = 0 := by
  constructor
  · rintro ⟨a, ha, hsum⟩
    have ha1 : ∀ i, a i = 1 := fun i ↦ Set.mem_singleton_iff.mp (ha i)
    simpa [ha1, Fin.sum_univ_getElem] using hsum
  · intro hsum
    exact ⟨fun _ ↦ 1, fun _ ↦ Set.mem_singleton 1, by simpa [Fin.sum_univ_getElem] using hsum⟩

@[simp]
theorem isWeightedZeroSum_pair {A : Set R} {x y : M} :
    ([x, y] : List M).IsWeightedZeroSum A ↔ ∃ a ∈ A, ∃ b ∈ A, a • x + b • y = 0 := by
  constructor
  · rintro ⟨w, hw, hsum⟩; exact ⟨w 0, hw 0, w 1, hw 1, by simpa [Fin.sum_univ_two] using hsum⟩
  · rintro ⟨a, ha, b, hb, hsum⟩
    refine ⟨![a, b], fun ⟨i, hi⟩ ↦ ?_, by simpa [Fin.sum_univ_two] using hsum⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | i <;> [exact ha; exact hb; omega]

@[simp]
theorem isWeightedZeroSum_triple {A : Set R} {x y z : M} :
    ([x, y, z] : List M).IsWeightedZeroSum A ↔
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a • x + b • y + c • z = 0 := by
  constructor
  · rintro ⟨w, hw, hsum⟩
    exact ⟨w 0, hw 0, w 1, hw 1, w 2, hw 2, by simpa [Fin.sum_univ_three] using hsum⟩
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    refine ⟨![a, b, c], fun ⟨i, hi⟩ ↦ ?_, by simpa [Fin.sum_univ_three] using hsum⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | i <;> [exact ha; exact hb; exact hc; omega]

@[simp]
theorem not_hasWeightedZeroSumSubseq_nil (A : Set R) :
    ¬ ([] : List M).HasWeightedZeroSumSubseq A :=
  fun ⟨_, hne, hsub, _⟩ ↦ hne (List.sublist_nil.mp hsub)

@[simp]
theorem not_hasWeightedZeroSumSubseq_empty (S : List M) :
    ¬ S.HasWeightedZeroSumSubseq (∅ : Set R) :=
  fun ⟨_, hne, _, hT⟩ ↦ hne (isWeightedZeroSum_empty.mp hT)

@[simp]
theorem hasWeightedZeroSumSubseq_singleton {A : Set R} {x : M} :
    ([x] : List M).HasWeightedZeroSumSubseq A ↔ ∃ a ∈ A, a • x = 0 := by
  constructor
  · rintro ⟨T, hne, hsub, hT⟩
    rcases List.sublist_singleton.mp hsub with rfl | rfl
    · exact (hne rfl).elim
    · exact isWeightedZeroSum_singleton.mp hT
  · rintro h; exact ⟨[x], by simp, List.Sublist.refl _, isWeightedZeroSum_singleton.mpr h⟩

theorem hasWeightedZeroSumSubseq_singleton_one {S : List M} :
    S.HasWeightedZeroSumSubseq ({1} : Set R) ↔ ∃ T : List M, T ≠ [] ∧ T <+ S ∧ T.sum = 0 := by
  simp only [hasWeightedZeroSumSubseq_iff, isWeightedZeroSum_singleton_one]

@[simp]
theorem not_hasWeightedConsecZeroSum_nil (A : Set R) :
    ¬ ([] : List M).HasWeightedConsecZeroSum A :=
  fun ⟨_, hne, hinf, _⟩ ↦ hne (List.sublist_nil.mp hinf.sublist)

@[simp]
theorem not_hasWeightedConsecZeroSum_empty (S : List M) :
    ¬ S.HasWeightedConsecZeroSum (∅ : Set R) :=
  fun ⟨_, hne, _, hT⟩ ↦ hne (isWeightedZeroSum_empty.mp hT)

@[simp]
theorem hasWeightedConsecZeroSum_singleton {A : Set R} {x : M} :
    ([x] : List M).HasWeightedConsecZeroSum A ↔ ∃ a ∈ A, a • x = 0 := by
  constructor
  · rintro ⟨T, hne, hinf, hT⟩
    rcases (List.infix_singleton_iff T x).mp hinf with rfl | rfl
    · exact (hne rfl).elim
    · exact isWeightedZeroSum_singleton.mp hT
  · rintro h; exact ⟨[x], by simp, List.infix_refl _, isWeightedZeroSum_singleton.mpr h⟩

theorem hasWeightedConsecZeroSum_singleton_one {S : List M} :
    S.HasWeightedConsecZeroSum ({1} : Set R) ↔ ∃ T : List M, T ≠ [] ∧ T <:+: S ∧ T.sum = 0 := by
  simp only [hasWeightedConsecZeroSum_iff, isWeightedZeroSum_singleton_one]

@[simp]
theorem hasWeightedConsecZeroSum_pair {A : Set R} {x y : M} :
    ([x, y] : List M).HasWeightedConsecZeroSum A ↔
      (∃ a ∈ A, a • x = 0) ∨ (∃ b ∈ A, b • y = 0) ∨
        (∃ a ∈ A, ∃ b ∈ A, a • x + b • y = 0) := by
  constructor
  · rintro ⟨T, hne, hinf, hT⟩
    rcases eq_of_infix_pair hne hinf with rfl | rfl | rfl
    · exact Or.inl (isWeightedZeroSum_singleton.mp hT)
    · exact Or.inr (Or.inl (isWeightedZeroSum_singleton.mp hT))
    · exact Or.inr (Or.inr (isWeightedZeroSum_pair.mp hT))
  · rintro (hx | hy | hxy)
    · exact ⟨[x], by simp, ⟨[], [y], rfl⟩, isWeightedZeroSum_singleton.mpr hx⟩
    · exact ⟨[y], by simp, ⟨[x], [], rfl⟩, isWeightedZeroSum_singleton.mpr hy⟩
    · exact ⟨[x, y], by simp, List.infix_refl _, isWeightedZeroSum_pair.mpr hxy⟩

theorem IsWeightedZeroSum.mono {A₁ A₂ : Set R} (hA : A₁ ⊆ A₂) {S : List M}
    (hS : S.IsWeightedZeroSum A₁) : S.IsWeightedZeroSum A₂ :=
  let ⟨a, ha, hsum⟩ := hS; ⟨a, fun i ↦ hA (ha i), hsum⟩

theorem HasWeightedZeroSumSubseq.mono_weights {A₁ A₂ : Set R} (hA : A₁ ⊆ A₂) {S : List M}
    (hS : S.HasWeightedZeroSumSubseq A₁) : S.HasWeightedZeroSumSubseq A₂ :=
  let ⟨T, hne, hsub, hT⟩ := hS; ⟨T, hne, hsub, hT.mono hA⟩

theorem HasWeightedConsecZeroSum.mono_weights {A₁ A₂ : Set R} (hA : A₁ ⊆ A₂) {S : List M}
    (hS : S.HasWeightedConsecZeroSum A₁) : S.HasWeightedConsecZeroSum A₂ :=
  let ⟨T, hne, hinf, hT⟩ := hS; ⟨T, hne, hinf, hT.mono hA⟩

theorem HasWeightedZeroSumSubseq.mono {A : Set R} {S₁ S₂ : List M} (h : S₁ <+ S₂)
    (hS₁ : S₁.HasWeightedZeroSumSubseq A) : S₂.HasWeightedZeroSumSubseq A :=
  let ⟨T, hne, hsub, hT⟩ := hS₁; ⟨T, hne, hsub.trans h, hT⟩

theorem HasWeightedConsecZeroSum.mono {A : Set R} {S₁ S₂ : List M} (h : S₁ <:+: S₂)
    (hS₁ : S₁.HasWeightedConsecZeroSum A) : S₂.HasWeightedConsecZeroSum A :=
  let ⟨T, hne, hinf, hT⟩ := hS₁; ⟨T, hne, hinf.trans h, hT⟩

theorem HasWeightedConsecZeroSum.hasWeightedZeroSumSubseq {A : Set R} {S : List M}
    (h : S.HasWeightedConsecZeroSum A) : S.HasWeightedZeroSumSubseq A :=
  let ⟨T, hne, hinf, hT⟩ := h; ⟨T, hne, hinf.sublist, hT⟩

theorem HasWeightedZeroSumSubseq.of_isWeightedZeroSum {A : Set R} {S : List M} (hne : S ≠ [])
    (hS : S.IsWeightedZeroSum A) : S.HasWeightedZeroSumSubseq A :=
  ⟨S, hne, List.Sublist.refl S, hS⟩

theorem HasWeightedConsecZeroSum.of_isWeightedZeroSum {A : Set R} {S : List M} (hne : S ≠ [])
    (hS : S.IsWeightedZeroSum A) : S.HasWeightedConsecZeroSum A :=
  ⟨S, hne, List.infix_refl S, hS⟩

theorem isWeightedZeroSum_of_zero_mem {A : Set R} (h0 : (0 : R) ∈ A) (S : List M) :
    S.IsWeightedZeroSum A := ⟨fun _ ↦ 0, fun _ ↦ h0, by simp⟩

theorem hasWeightedConsecZeroSum_of_zero_mem {A : Set R} (hA : A.Nonempty) {S : List M}
    (h0 : (0 : M) ∈ S) : S.HasWeightedConsecZeroSum A :=
  let ⟨a, ha⟩ := hA
  ⟨[0], by simp, (List.singleton_infix_iff 0 S).mpr h0,
    isWeightedZeroSum_singleton.mpr ⟨a, ha, smul_zero a⟩⟩

theorem hasWeightedZeroSumSubseq_of_zero_mem {A : Set R} (hA : A.Nonempty) {S : List M}
    (h0 : (0 : M) ∈ S) : S.HasWeightedZeroSumSubseq A :=
  (hasWeightedConsecZeroSum_of_zero_mem hA h0).hasWeightedZeroSumSubseq

theorem IsWeightedZeroSum.append {A : Set R} {S₁ S₂ : List M}
    (h₁ : S₁.IsWeightedZeroSum A) (h₂ : S₂.IsWeightedZeroSum A) :
    (S₁ ++ S₂).IsWeightedZeroSum A := by
  rcases h₁ with ⟨a₁, ha₁, hsum₁⟩
  rcases h₂ with ⟨a₂, ha₂, hsum₂⟩
  have hlen : ∀ i : Fin (S₁ ++ S₂).length, i.val < S₁.length + S₂.length := fun i ↦
    by simpa [List.length_append] using i.isLt
  let a : Fin (S₁ ++ S₂).length → R := fun i ↦
    if h : i.val < S₁.length then a₁ ⟨i.val, h⟩
    else a₂ ⟨i.val - S₁.length, by have := hlen i; omega⟩
  refine ⟨a, fun i ↦ by by_cases hi : i.val < S₁.length <;> simp [a, hi, ha₁, ha₂], ?_⟩
  refine (Fintype.sum_equiv (finCongr List.length_append) _
    (fun i : Fin (S₁.length + S₂.length) ↦
      a (i.cast List.length_append.symm) • (S₁ ++ S₂)[i.val]) fun _ ↦ rfl).trans ?_
  rw [Fin.sum_univ_add]
  have hl : ∑ i : Fin S₁.length, a ((Fin.castAdd S₂.length i).cast List.length_append.symm) •
      (S₁ ++ S₂)[(Fin.castAdd S₂.length i).val] = ∑ i : Fin S₁.length, a₁ i • S₁[i] :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi : i.val < S₁.length := i.isLt; simp [a, hi, List.getElem_append_left]
  have hr : ∑ j : Fin S₂.length, a ((Fin.natAdd S₁.length j).cast List.length_append.symm) •
      (S₁ ++ S₂)[(Fin.natAdd S₁.length j).val] = ∑ j : Fin S₂.length, a₂ j • S₂[j] :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hn : ¬ (S₁.length + j.val < S₁.length) := by omega
      simp [a, hn, List.getElem_append_right]
  rw [hl, hr, hsum₁, hsum₂, add_zero]

theorem HasWeightedZeroSumSubseq.append_left {A : Set R} {S₁ : List M}
    (h : S₁.HasWeightedZeroSumSubseq A) (S₂ : List M) : (S₁ ++ S₂).HasWeightedZeroSumSubseq A :=
  h.mono (List.sublist_append_left S₁ S₂)

theorem HasWeightedZeroSumSubseq.append_right {A : Set R} (S₁ : List M) {S₂ : List M}
    (h : S₂.HasWeightedZeroSumSubseq A) : (S₁ ++ S₂).HasWeightedZeroSumSubseq A :=
  h.mono (List.sublist_append_right S₁ S₂)

theorem HasWeightedConsecZeroSum.append_left {A : Set R} {S₁ : List M}
    (h : S₁.HasWeightedConsecZeroSum A) (S₂ : List M) : (S₁ ++ S₂).HasWeightedConsecZeroSum A :=
  h.mono (List.prefix_append S₁ S₂).isInfix

theorem HasWeightedConsecZeroSum.append_right {A : Set R} (S₁ : List M) {S₂ : List M}
    (h : S₂.HasWeightedConsecZeroSum A) : (S₁ ++ S₂).HasWeightedConsecZeroSum A :=
  h.mono (List.suffix_append S₁ S₂).isInfix

/-- **Block-splitting lemma**: any consecutive `A`-weighted zero-sum subsequence of
`S₁ ++ [y] ++ S₂` either lies inside `S₁`, lies inside `S₂`, or straddles `y` as `U ++ [y] ++ V`
with `U <:+ S₁` and `V <+: S₂`. -/
theorem HasWeightedConsecZeroSum.infix_split {A : Set R} {S₁ S₂ : List M} {y : M}
    (h : (S₁ ++ [y] ++ S₂).HasWeightedConsecZeroSum A) :
    S₁.HasWeightedConsecZeroSum A ∨ S₂.HasWeightedConsecZeroSum A ∨
      ∃ U V : List M, U <:+ S₁ ∧ V <+: S₂ ∧ (U ++ [y] ++ V).IsWeightedZeroSum A := by
  rcases h with ⟨T, hne, ⟨L, R, hLR⟩, hT⟩
  by_cases h1 : L.length + T.length ≤ S₁.length
  · refine Or.inl ⟨T, hne, ⟨L, R.take (S₁.length - (L.length + T.length)), ?_⟩, hT⟩
    have hs : (S₁ ++ [y] ++ S₂).take S₁.length = S₁ := by rw [List.append_assoc, List.take_left]
    have hlt : (L ++ T).length ≤ S₁.length := by simpa [List.length_append] using h1
    conv_rhs => rw [← hs, ← hLR, List.take_append, List.take_of_length_le hlt, List.length_append]
  · by_cases h2 : S₁.length + 1 ≤ L.length
    · refine Or.inr (Or.inl ⟨T, hne, ⟨L.drop (S₁.length + 1), R, ?_⟩, hT⟩)
      have hs : (S₁ ++ [y] ++ S₂).drop (S₁.length + 1) = S₂ := by
        have hlen : (S₁ ++ [y]).length = S₁.length + 1 := by simp
        rw [← hlen, List.drop_left]
      rw [← hs, ← hLR, List.append_assoc L T R, List.drop_append_of_le_length h2, List.append_assoc]
    · have hLle : L.length ≤ S₁.length := by omega
      have hSlt : S₁.length + 1 ≤ L.length + T.length := by omega
      let U := S₁.drop L.length
      let V := S₂.take (L.length + T.length - S₁.length - 1)
      refine Or.inr (Or.inr ⟨U, V, List.drop_suffix _ _, List.take_prefix _ _, ?_⟩)
      have hT_eq : T = U ++ [y] ++ V := by
        have hdrop : (S₁ ++ [y] ++ S₂).drop L.length = T ++ R := by
          rw [← hLR, List.append_assoc L T R, List.drop_left]
        have hdrop' : (S₁ ++ [y] ++ S₂).drop L.length = U ++ [y] ++ S₂ := by
          rw [List.append_assoc S₁ [y] S₂, List.drop_append_of_le_length hLle, List.append_assoc]
        have htake : (U ++ [y] ++ S₂).take T.length = T := by rw [← hdrop', hdrop, List.take_left]
        have hUlen : (U ++ [y]).length ≤ T.length := by
          simp only [U, List.length_append, List.length_drop, List.length_singleton]; omega
        rw [← htake, List.take_append, List.take_of_length_le hUlen]
        simp [V, U]; omega
      rwa [← hT_eq]

end WeightedDefs

section Transfer

section Semilinear

variable {R R' M N : Type*} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R' N] {σ : R →+* R'}

theorem IsWeightedZeroSum.map (f : M →ₛₗ[σ] N) {A : Set R} {A' : Set R'} (hA : σ '' A ⊆ A')
    {S : List M} (hS : S.IsWeightedZeroSum A) : (S.map f).IsWeightedZeroSum A' := by
  rcases hS with ⟨a, ha, hsum⟩
  refine ⟨fun i ↦ σ (a (i.cast (List.length_map f))), fun i ↦ hA ⟨_, ha _, rfl⟩, ?_⟩
  refine (Fintype.sum_equiv (finCongr (List.length_map f)) _
    (fun i : Fin S.length ↦ σ (a i) • f S[i]) fun i ↦ by simp).trans ?_
  have hmap : ∑ i : Fin S.length, σ (a i) • f S[i] = f (∑ i : Fin S.length, a i • S[i]) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (f.map_smulₛₗ (a i) S[i]).symm
  rw [hmap, hsum, map_zero]

theorem HasWeightedZeroSumSubseq.map (f : M →ₛₗ[σ] N) {A : Set R} {A' : Set R'}
    (hA : σ '' A ⊆ A') {S : List M} (hS : S.HasWeightedZeroSumSubseq A) :
    (S.map f).HasWeightedZeroSumSubseq A' :=
  let ⟨T, hne, hsub, hT⟩ := hS; ⟨T.map f, by simpa using hne, hsub.map f, hT.map f hA⟩

theorem HasWeightedConsecZeroSum.map (f : M →ₛₗ[σ] N) {A : Set R} {A' : Set R'}
    (hA : σ '' A ⊆ A') {S : List M} (hS : S.HasWeightedConsecZeroSum A) :
    (S.map f).HasWeightedConsecZeroSum A' :=
  let ⟨T, hne, hinf, hT⟩ := hS; ⟨T.map f, by simpa using hne, hinf.map f, hT.map f hA⟩

theorem IsWeightedZeroSum.of_map_injective {f : M →ₛₗ[σ] N} (hf : Function.Injective f)
    {A : Set R} {S : List M} (h : (S.map f).IsWeightedZeroSum (σ '' A)) :
    S.IsWeightedZeroSum A := by
  classical
  rcases h with ⟨a', ha', hsum⟩
  choose a ha hσ using fun i : Fin S.length ↦ ha' (i.cast (List.length_map f).symm)
  refine ⟨a, ha, hf ?_⟩
  rw [map_zero, map_sum]
  have hterm : ∑ i : Fin S.length, f (a i • S[i]) =
      ∑ i : Fin (S.map f).length, a' i • (S.map f)[i] :=
    Fintype.sum_equiv (finCongr (List.length_map f).symm) _ _ fun i ↦ by
      rw [f.map_smulₛₗ, hσ]; simp
  exact hterm.trans hsum

theorem isWeightedZeroSum_map_iff_of_injective {f : M →ₛₗ[σ] N} (hf : Function.Injective f)
    {A : Set R} {S : List M} : (S.map f).IsWeightedZeroSum (σ '' A) ↔ S.IsWeightedZeroSum A :=
  ⟨IsWeightedZeroSum.of_map_injective hf, fun h ↦ h.map f Set.Subset.rfl⟩

theorem HasWeightedZeroSumSubseq.of_map_injective {f : M →ₛₗ[σ] N} (hf : Function.Injective f)
    {A : Set R} {S : List M} (h : (S.map f).HasWeightedZeroSumSubseq (σ '' A)) :
    S.HasWeightedZeroSumSubseq A := by
  rcases h with ⟨T', hne, hsub, hT'⟩
  rcases exists_sublist_of_sublist_map f hsub with ⟨T, hTS, rfl⟩
  exact ⟨T, by simpa using hne, hTS, IsWeightedZeroSum.of_map_injective hf hT'⟩

theorem hasWeightedZeroSumSubseq_map_iff_of_injective {f : M →ₛₗ[σ] N} (hf : Function.Injective f)
    {A : Set R} {S : List M} :
    (S.map f).HasWeightedZeroSumSubseq (σ '' A) ↔ S.HasWeightedZeroSumSubseq A :=
  ⟨HasWeightedZeroSumSubseq.of_map_injective hf, fun h ↦ h.map f Set.Subset.rfl⟩

theorem HasWeightedConsecZeroSum.of_map_injective {f : M →ₛₗ[σ] N} (hf : Function.Injective f)
    {A : Set R} {S : List M} (h : (S.map f).HasWeightedConsecZeroSum (σ '' A)) :
    S.HasWeightedConsecZeroSum A := by
  rcases h with ⟨T', hne, hinf, hT'⟩
  rcases exists_infix_of_infix_map f hinf with ⟨T, hTS, rfl⟩
  exact ⟨T, by simpa using hne, hTS, IsWeightedZeroSum.of_map_injective hf hT'⟩

theorem hasWeightedConsecZeroSum_map_iff_of_injective {f : M →ₛₗ[σ] N} (hf : Function.Injective f)
    {A : Set R} {S : List M} :
    (S.map f).HasWeightedConsecZeroSum (σ '' A) ↔ S.HasWeightedConsecZeroSum A :=
  ⟨HasWeightedConsecZeroSum.of_map_injective hf, fun h ↦ h.map f Set.Subset.rfl⟩

end Semilinear

section SemilinearEquiv

variable {R R' M N : Type*} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R' N] {σ : R →+* R'} {σ' : R' →+* R}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

theorem isWeightedZeroSum_map_semilinearEquiv_iff (e : M ≃ₛₗ[σ] N) {A : Set R} {S : List M} :
    (S.map e).IsWeightedZeroSum (σ '' A) ↔ S.IsWeightedZeroSum A :=
  isWeightedZeroSum_map_iff_of_injective (f := e.toLinearMap) e.injective

theorem hasWeightedZeroSumSubseq_map_semilinearEquiv_iff (e : M ≃ₛₗ[σ] N) {A : Set R}
    {S : List M} :
    (S.map e).HasWeightedZeroSumSubseq (σ '' A) ↔ S.HasWeightedZeroSumSubseq A :=
  hasWeightedZeroSumSubseq_map_iff_of_injective (f := e.toLinearMap) e.injective

theorem hasWeightedConsecZeroSum_map_semilinearEquiv_iff (e : M ≃ₛₗ[σ] N) {A : Set R}
    {S : List M} :
    (S.map e).HasWeightedConsecZeroSum (σ '' A) ↔ S.HasWeightedConsecZeroSum A :=
  hasWeightedConsecZeroSum_map_iff_of_injective (f := e.toLinearMap) e.injective

end SemilinearEquiv

section LinearEquiv

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

@[simp]
theorem isWeightedZeroSum_map_linearEquiv_iff (e : M ≃ₗ[R] N) {A : Set R} {S : List M} :
    (S.map e).IsWeightedZeroSum A ↔ S.IsWeightedZeroSum A := by
  simpa using isWeightedZeroSum_map_semilinearEquiv_iff e (A := A) (S := S)

@[simp]
theorem hasWeightedZeroSumSubseq_map_linearEquiv_iff (e : M ≃ₗ[R] N) {A : Set R} {S : List M} :
    (S.map e).HasWeightedZeroSumSubseq A ↔ S.HasWeightedZeroSumSubseq A := by
  simpa using hasWeightedZeroSumSubseq_map_semilinearEquiv_iff e (A := A) (S := S)

@[simp]
theorem hasWeightedConsecZeroSum_map_linearEquiv_iff (e : M ≃ₗ[R] N) {A : Set R} {S : List M} :
    (S.map e).HasWeightedConsecZeroSum A ↔ S.HasWeightedConsecZeroSum A := by
  simpa using hasWeightedConsecZeroSum_map_semilinearEquiv_iff e (A := A) (S := S)

end LinearEquiv

section Add

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

theorem IsWeightedZeroSum.map_addMonoidHom (f : M →+ N) {A : Set ℤ} {S : List M}
    (hS : S.IsWeightedZeroSum A) : (S.map f).IsWeightedZeroSum A :=
  hS.map f.toIntLinearMap (by simp)

theorem HasWeightedZeroSumSubseq.map_addMonoidHom (f : M →+ N) {A : Set ℤ} {S : List M}
    (hS : S.HasWeightedZeroSumSubseq A) : (S.map f).HasWeightedZeroSumSubseq A :=
  hS.map f.toIntLinearMap (by simp)

theorem HasWeightedConsecZeroSum.map_addMonoidHom (f : M →+ N) {A : Set ℤ} {S : List M}
    (hS : S.HasWeightedConsecZeroSum A) : (S.map f).HasWeightedConsecZeroSum A :=
  hS.map f.toIntLinearMap (by simp)

@[simp]
theorem isWeightedZeroSum_map_addEquiv_iff (e : M ≃+ N) {A : Set ℤ} {S : List M} :
    (S.map e).IsWeightedZeroSum A ↔ S.IsWeightedZeroSum A :=
  isWeightedZeroSum_map_linearEquiv_iff e.toIntLinearEquiv

@[simp]
theorem hasWeightedZeroSumSubseq_map_addEquiv_iff (e : M ≃+ N) {A : Set ℤ} {S : List M} :
    (S.map e).HasWeightedZeroSumSubseq A ↔ S.HasWeightedZeroSumSubseq A :=
  hasWeightedZeroSumSubseq_map_linearEquiv_iff e.toIntLinearEquiv

@[simp]
theorem hasWeightedConsecZeroSum_map_addEquiv_iff (e : M ≃+ N) {A : Set ℤ} {S : List M} :
    (S.map e).HasWeightedConsecZeroSum A ↔ S.HasWeightedConsecZeroSum A :=
  hasWeightedConsecZeroSum_map_linearEquiv_iff e.toIntLinearEquiv

end Add

section Ring

variable {R R' : Type*} [Semiring R] [Semiring R']

private def ringHomSemilinearMap (σ : R →+* R') : R →ₛₗ[σ] R' where
  toFun := σ
  map_add' := σ.map_add
  map_smul' _ _ := σ.map_mul _ _

theorem IsWeightedZeroSum.map_ringHom (σ : R →+* R') {A : Set R} {A' : Set R'}
    (hA : σ '' A ⊆ A') {S : List R} (hS : S.IsWeightedZeroSum A) :
    (S.map σ).IsWeightedZeroSum A' := hS.map (ringHomSemilinearMap σ) hA

theorem HasWeightedZeroSumSubseq.map_ringHom (σ : R →+* R') {A : Set R} {A' : Set R'}
    (hA : σ '' A ⊆ A') {S : List R} (hS : S.HasWeightedZeroSumSubseq A) :
    (S.map σ).HasWeightedZeroSumSubseq A' := hS.map (ringHomSemilinearMap σ) hA

theorem HasWeightedConsecZeroSum.map_ringHom (σ : R →+* R') {A : Set R} {A' : Set R'}
    (hA : σ '' A ⊆ A') {S : List R} (hS : S.HasWeightedConsecZeroSum A) :
    (S.map σ).HasWeightedConsecZeroSum A' := hS.map (ringHomSemilinearMap σ) hA

theorem isWeightedZeroSum_map_ringEquiv_iff (e : R ≃+* R') {A : Set R} {S : List R} :
    (S.map e).IsWeightedZeroSum (e '' A) ↔ S.IsWeightedZeroSum A :=
  isWeightedZeroSum_map_iff_of_injective (f := ringHomSemilinearMap e.toRingHom) e.injective

theorem hasWeightedZeroSumSubseq_map_ringEquiv_iff (e : R ≃+* R') {A : Set R} {S : List R} :
    (S.map e).HasWeightedZeroSumSubseq (e '' A) ↔ S.HasWeightedZeroSumSubseq A :=
  hasWeightedZeroSumSubseq_map_iff_of_injective (f := ringHomSemilinearMap e.toRingHom) e.injective

theorem hasWeightedConsecZeroSum_map_ringEquiv_iff (e : R ≃+* R') {A : Set R} {S : List R} :
    (S.map e).HasWeightedConsecZeroSum (e '' A) ↔ S.HasWeightedConsecZeroSum A :=
  hasWeightedConsecZeroSum_map_iff_of_injective (f := ringHomSemilinearMap e.toRingHom) e.injective

end Ring

section UnitScaling

theorem isWeightedZeroSum_map_mul_unit_iff {R : Type*} [CommSemiring R] (u : Rˣ) {A : Set R}
    {S : List R} :
    (S.map fun x ↦ (u : R) * x).IsWeightedZeroSum A ↔ S.IsWeightedZeroSum A := by
  have hsum (a : Fin S.length → R) :
      ∑ i : Fin (S.map fun x ↦ (u : R) * x).length,
          a (i.cast (List.length_map _)) • (S.map fun x ↦ (u : R) * x)[i] =
        (u : R) * ∑ i : Fin S.length, a i • S[i] := by
    refine (Fintype.sum_equiv (finCongr (List.length_map _)) _
      (fun i : Fin S.length ↦ a i • ((u : R) * S[i])) fun i ↦ by simp).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_eq_mul]; ring
  constructor
  · rintro ⟨a, ha, hzero⟩
    refine ⟨fun i ↦ a (i.cast (List.length_map _).symm), fun i ↦ ha _, ?_⟩
    have h' := hsum (fun i ↦ a (i.cast (List.length_map _).symm))
    have hzero' : (u : R) * ∑ i : Fin S.length,
        a (i.cast (List.length_map _).symm) • S[i] = 0 := by
      simpa using h'.symm.trans hzero
    exact (Units.mul_right_eq_zero u).mp hzero'
  · rintro ⟨a, ha, hzero⟩
    refine ⟨fun i ↦ a (i.cast (List.length_map _)), fun i ↦ ha _, ?_⟩
    dsimp only; rw [hsum a, hzero, mul_zero]

theorem hasWeightedZeroSumSubseq_map_mul_unit_iff {R : Type*} [CommSemiring R] (u : Rˣ)
    {A : Set R} {S : List R} :
    (S.map fun x ↦ (u : R) * x).HasWeightedZeroSumSubseq A ↔ S.HasWeightedZeroSumSubseq A :=
  ⟨fun ⟨T', hne, hsub, hT'⟩ ↦
    let ⟨T, hTS, hmap⟩ := exists_sublist_of_sublist_map (fun x ↦ (u : R) * x) hsub
    ⟨T, by simpa [← hmap] using hne, hTS, (isWeightedZeroSum_map_mul_unit_iff u).mp (hmap ▸ hT')⟩,
   fun ⟨T, hne, hsub, hT⟩ ↦ ⟨T.map fun x ↦ (u : R) * x, by simpa using hne, hsub.map _,
    (isWeightedZeroSum_map_mul_unit_iff u).mpr hT⟩⟩

theorem hasWeightedConsecZeroSum_map_mul_unit_iff {R : Type*} [CommSemiring R] (u : Rˣ)
    {A : Set R} {S : List R} :
    (S.map fun x ↦ (u : R) * x).HasWeightedConsecZeroSum A ↔ S.HasWeightedConsecZeroSum A :=
  ⟨fun ⟨T', hne, hinf, hT'⟩ ↦
    let ⟨T, hTS, hmap⟩ := exists_infix_of_infix_map (fun x ↦ (u : R) * x) hinf
    ⟨T, by simpa [← hmap] using hne, hTS, (isWeightedZeroSum_map_mul_unit_iff u).mp (hmap ▸ hT')⟩,
   fun ⟨T, hne, hinf, hT⟩ ↦ ⟨T.map fun x ↦ (u : R) * x, by simpa using hne, hinf.map _,
    (isWeightedZeroSum_map_mul_unit_iff u).mpr hT⟩⟩

end UnitScaling

end Transfer

section AdditivePigeonhole

/-- **Additive consecutive weighted pigeonhole**: if `M` is a finite `R`-module (with additive
group structure) and `A ⊆ R` is nonempty, every sequence `S` over `M` of length at least `|M|`
contains a nonempty consecutive `A`-weighted zero-sum subsequence. -/
theorem hasWeightedConsecZeroSum_of_card_le {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [Finite M] {A : Set R} (hA : A.Nonempty) {S : List M}
    (hS : Nat.card M ≤ S.length) : S.HasWeightedConsecZeroSum A := by
  have hcard : Nat.card (Multiplicative M) ≤ (S.map Multiplicative.ofAdd).length := by
    rw [List.length_map, Nat.card_congr Multiplicative.toAdd]; exact hS
  rcases prefix_prod_pigeonhole hcard with ⟨T', hne, hinf, hT'⟩
  rcases exists_infix_of_infix_map Multiplicative.ofAdd hinf with ⟨T, hTS, rfl⟩
  have hsum : T.sum = 0 := by
    rw [isProdOne_iff, prod_map_ofAdd] at hT'
    exact Multiplicative.ofAdd.injective hT'
  rcases hA with ⟨a, ha⟩
  refine ⟨T, by simpa using hne, hTS, fun _ ↦ a, fun _ ↦ ha, ?_⟩
  have hsum' : ∑ i : Fin T.length, T[i] = 0 := by simpa [Fin.sum_univ_getElem] using hsum
  rw [← Finset.smul_sum, hsum', smul_zero]

theorem hasWeightedZeroSumSubseq_of_card_le {R M : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [Finite M] {A : Set R} (hA : A.Nonempty) {S : List M}
    (hS : Nat.card M ≤ S.length) : S.HasWeightedZeroSumSubseq A :=
  (hasWeightedConsecZeroSum_of_card_le hA hS).hasWeightedZeroSumSubseq

end AdditivePigeonhole

end List

/-! ### 3. Weighted Zero-Sum Constants `D_A(M)` and `C_A(M)` -/

namespace Module

section Defs

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- The **`A`-weighted Davenport constant** `D_A(M)` of an `R`-module `M`. -/
noncomputable def weightedDavenport (A : Set R) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedZeroSumSubseq A}

/-- The **`A`-weighted consecutive zero-sum constant** `C_A(M)` of an `R`-module `M`. -/
noncomputable def weightedConsecZeroSum (A : Set R) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedConsecZeroSum A}

theorem weightedDavenport_def (A : Set R) :
    weightedDavenport R M A =
      sInf {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedZeroSumSubseq A} := rfl

theorem weightedConsecZeroSum_def (A : Set R) :
    weightedConsecZeroSum R M A =
      sInf {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedConsecZeroSum A} := rfl

@[simp]
theorem weightedDavenport_empty : weightedDavenport R M (∅ : Set R) = 0 := by
  have hempty :
      {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedZeroSumSubseq (∅ : Set R)} =
        ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
    exact fun _ ↦
      ⟨List.replicate k 0, List.length_replicate, List.not_hasWeightedZeroSumSubseq_empty _⟩
  rw [weightedDavenport_def, hempty, Nat.sInf_empty]

@[simp]
theorem weightedConsecZeroSum_empty : weightedConsecZeroSum R M (∅ : Set R) = 0 := by
  have hempty :
      {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedConsecZeroSum (∅ : Set R)} =
        ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
    exact fun _ ↦
      ⟨List.replicate k 0, List.length_replicate, List.not_hasWeightedConsecZeroSum_empty _⟩
  rw [weightedConsecZeroSum_def, hempty, Nat.sInf_empty]

end Defs

section Congr

theorem weightedDavenport_congr_semilinearEquiv {R R' M N : Type*} [Semiring R] [Semiring R']
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R' N] {σ : R →+* R'}
    {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : M ≃ₛₗ[σ] N)
    (A : Set R) :
    weightedDavenport R M A = weightedDavenport R' N (σ '' A) := by
  have hset :
      {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedZeroSumSubseq A} =
        {k : ℕ | 0 < k ∧ ∀ S : List N, S.length = k → S.HasWeightedZeroSumSubseq (σ '' A)} := by
    ext k
    refine and_congr_right fun _ ↦ ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
    · have hfwd := (List.hasWeightedZeroSumSubseq_map_semilinearEquiv_iff e).mpr
        (h (S.map e.symm) (by simpa using hS))
      simpa [List.map_map, Function.comp_def] using hfwd
    · rw [← List.hasWeightedZeroSumSubseq_map_semilinearEquiv_iff e]
      exact h (S.map e) (by simpa using hS)
  simp only [weightedDavenport_def, hset]

theorem weightedConsecZeroSum_congr_semilinearEquiv {R R' M N : Type*} [Semiring R] [Semiring R']
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R' N] {σ : R →+* R'}
    {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : M ≃ₛₗ[σ] N)
    (A : Set R) :
    weightedConsecZeroSum R M A = weightedConsecZeroSum R' N (σ '' A) := by
  have hset :
      {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedConsecZeroSum A} =
        {k : ℕ | 0 < k ∧ ∀ S : List N, S.length = k → S.HasWeightedConsecZeroSum (σ '' A)} := by
    ext k
    refine and_congr_right fun _ ↦ ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
    · have hfwd := (List.hasWeightedConsecZeroSum_map_semilinearEquiv_iff e).mpr
        (h (S.map e.symm) (by simpa using hS))
      simpa [List.map_map, Function.comp_def] using hfwd
    · rw [← List.hasWeightedConsecZeroSum_map_semilinearEquiv_iff e]
      exact h (S.map e) (by simpa using hS)
  simp only [weightedConsecZeroSum_def, hset]

theorem weightedDavenport_congr_linearEquiv {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (e : M ≃ₗ[R] N) (A : Set R) :
    weightedDavenport R M A = weightedDavenport R N A := by
  simpa using weightedDavenport_congr_semilinearEquiv e A

theorem weightedConsecZeroSum_congr_linearEquiv {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (e : M ≃ₗ[R] N) (A : Set R) :
    weightedConsecZeroSum R M A = weightedConsecZeroSum R N A := by
  simpa using weightedConsecZeroSum_congr_semilinearEquiv e A

theorem weightedDavenport_congr_addEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (A : Set ℤ) : weightedDavenport ℤ M A = weightedDavenport ℤ N A :=
  weightedDavenport_congr_linearEquiv e.toIntLinearEquiv A

theorem weightedConsecZeroSum_congr_addEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (A : Set ℤ) : weightedConsecZeroSum ℤ M A = weightedConsecZeroSum ℤ N A :=
  weightedConsecZeroSum_congr_linearEquiv e.toIntLinearEquiv A

end Congr

section Finite

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] [Finite M]

private lemma weightedConsecZeroSum_spec {A : Set R} (hA : A.Nonempty) :
    0 < weightedConsecZeroSum R M A ∧
      ∀ S : List M, S.length = weightedConsecZeroSum R M A → S.HasWeightedConsecZeroSum A := by
  have hne : {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedConsecZeroSum A}.Nonempty :=
    ⟨Nat.card M, Nat.card_pos, fun _ hS ↦ List.hasWeightedConsecZeroSum_of_card_le hA hS.ge⟩
  rw [weightedConsecZeroSum_def]
  exact Nat.sInf_mem hne

private lemma weightedDavenport_spec {A : Set R} (hA : A.Nonempty) :
    0 < weightedDavenport R M A ∧
      ∀ S : List M, S.length = weightedDavenport R M A → S.HasWeightedZeroSumSubseq A := by
  have hne : {k : ℕ | 0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedZeroSumSubseq A}.Nonempty :=
    ⟨Nat.card M, Nat.card_pos, fun _ hS ↦ List.hasWeightedZeroSumSubseq_of_card_le hA hS.ge⟩
  rw [weightedDavenport_def]
  exact Nat.sInf_mem hne

variable (R M) in
theorem weightedConsecZeroSum_pos {A : Set R} (hA : A.Nonempty) :
    0 < weightedConsecZeroSum R M A := (weightedConsecZeroSum_spec (R := R) (M := M) hA).1

variable (R M) in
theorem one_le_weightedConsecZeroSum {A : Set R} (hA : A.Nonempty) :
    1 ≤ weightedConsecZeroSum R M A := weightedConsecZeroSum_pos R M hA

variable (R M) in
theorem weightedConsecZeroSum_le_card {A : Set R} (hA : A.Nonempty) :
    weightedConsecZeroSum R M A ≤ Nat.card M :=
  weightedConsecZeroSum_def R M A ▸
    Nat.sInf_le ⟨Nat.card_pos, fun _ hS ↦ List.hasWeightedConsecZeroSum_of_card_le hA hS.ge⟩

variable (R M) in
theorem weightedDavenport_pos {A : Set R} (hA : A.Nonempty) :
    0 < weightedDavenport R M A := (weightedDavenport_spec (R := R) (M := M) hA).1

variable (R M) in
theorem one_le_weightedDavenport {A : Set R} (hA : A.Nonempty) :
    1 ≤ weightedDavenport R M A := weightedDavenport_pos R M hA

variable (R M) in
theorem weightedDavenport_le_weightedConsecZeroSum {A : Set R} (hA : A.Nonempty) :
    weightedDavenport R M A ≤ weightedConsecZeroSum R M A :=
  weightedDavenport_def R M A ▸ Nat.sInf_le ⟨weightedConsecZeroSum_pos R M hA, fun _ hS ↦
    ((weightedConsecZeroSum_spec (R := R) (M := M) hA).2 _ hS).hasWeightedZeroSumSubseq⟩

variable (R M) in
theorem weightedDavenport_le_card {A : Set R} (hA : A.Nonempty) :
    weightedDavenport R M A ≤ Nat.card M :=
  (weightedDavenport_le_weightedConsecZeroSum R M hA).trans (weightedConsecZeroSum_le_card R M hA)

theorem hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le {A : Set R} (hA : A.Nonempty)
    {S : List M} (h : weightedConsecZeroSum R M A ≤ S.length) : S.HasWeightedConsecZeroSum A :=
  ((weightedConsecZeroSum_spec (R := R) (M := M) hA).2 _ (List.length_take_of_le h)).mono
    (List.take_prefix _ _).isInfix

theorem weightedConsecZeroSum_le_iff {A : Set R} (hA : A.Nonempty) {k : ℕ} :
    weightedConsecZeroSum R M A ≤ k ↔
      0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedConsecZeroSum A :=
  ⟨fun h ↦ ⟨(weightedConsecZeroSum_pos R M hA).trans_le h, fun _ hS ↦
    hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le hA (h.trans_eq hS.symm)⟩,
   fun h ↦ weightedConsecZeroSum_def R M A ▸ Nat.sInf_le h⟩

theorem lt_weightedConsecZeroSum_iff {A : Set R} (hA : A.Nonempty) {k : ℕ} :
    k < weightedConsecZeroSum R M A ↔
      ∃ S : List M, S.length = k ∧ ¬ S.HasWeightedConsecZeroSum A := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨fun _ ↦ ⟨[], rfl, List.not_hasWeightedConsecZeroSum_nil A⟩,
      fun _ ↦ weightedConsecZeroSum_pos R M hA⟩
  · rw [← not_le, weightedConsecZeroSum_le_iff hA]; push Not
    exact ⟨fun h ↦ h (Nat.pos_of_ne_zero hk), fun h _ ↦ h⟩

theorem weightedConsecZeroSum_eq_iff {A : Set R} (hA : A.Nonempty) {k : ℕ} :
    weightedConsecZeroSum R M A = k ↔
      0 < k ∧ (∀ S : List M, S.length = k → S.HasWeightedConsecZeroSum A) ∧
        (∃ S : List M, S.length = k - 1 ∧ ¬ S.HasWeightedConsecZeroSum A) := by
  refine ⟨?_, fun ⟨hk, hall, hex⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨weightedConsecZeroSum_pos R M hA,
      fun _ hS ↦ hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le hA hS.ge, ?_⟩
    rw [← lt_weightedConsecZeroSum_iff hA]; have hpos := weightedConsecZeroSum_pos R M hA; omega
  · have hle := (weightedConsecZeroSum_le_iff hA).mpr ⟨hk, hall⟩
    have hlt := (lt_weightedConsecZeroSum_iff hA).mpr hex
    omega

variable (R M) in
theorem exists_not_hasWeightedConsecZeroSum_sub_one {A : Set R} (hA : A.Nonempty) :
    ∃ S : List M, S.length = weightedConsecZeroSum R M A - 1 ∧ ¬ S.HasWeightedConsecZeroSum A :=
  ((weightedConsecZeroSum_eq_iff (R := R) (M := M) hA).mp rfl).2.2

theorem hasWeightedZeroSumSubseq_of_weightedDavenport_le {A : Set R} (hA : A.Nonempty)
    {S : List M} (h : weightedDavenport R M A ≤ S.length) : S.HasWeightedZeroSumSubseq A :=
  ((weightedDavenport_spec (R := R) (M := M) hA).2 _ (List.length_take_of_le h)).mono
    (List.take_sublist _ _)

theorem weightedDavenport_le_iff {A : Set R} (hA : A.Nonempty) {k : ℕ} :
    weightedDavenport R M A ≤ k ↔
      0 < k ∧ ∀ S : List M, S.length = k → S.HasWeightedZeroSumSubseq A :=
  ⟨fun h ↦ ⟨(weightedDavenport_pos R M hA).trans_le h, fun _ hS ↦
    hasWeightedZeroSumSubseq_of_weightedDavenport_le hA (h.trans_eq hS.symm)⟩,
   fun h ↦ weightedDavenport_def R M A ▸ Nat.sInf_le h⟩

theorem lt_weightedDavenport_iff {A : Set R} (hA : A.Nonempty) {k : ℕ} :
    k < weightedDavenport R M A ↔
      ∃ S : List M, S.length = k ∧ ¬ S.HasWeightedZeroSumSubseq A := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨fun _ ↦ ⟨[], rfl, List.not_hasWeightedZeroSumSubseq_nil A⟩,
      fun _ ↦ weightedDavenport_pos R M hA⟩
  · rw [← not_le, weightedDavenport_le_iff hA]; push Not
    exact ⟨fun h ↦ h (Nat.pos_of_ne_zero hk), fun h _ ↦ h⟩

theorem weightedDavenport_eq_iff {A : Set R} (hA : A.Nonempty) {k : ℕ} :
    weightedDavenport R M A = k ↔
      0 < k ∧ (∀ S : List M, S.length = k → S.HasWeightedZeroSumSubseq A) ∧
        (∃ S : List M, S.length = k - 1 ∧ ¬ S.HasWeightedZeroSumSubseq A) := by
  refine ⟨?_, fun ⟨hk, hall, hex⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨weightedDavenport_pos R M hA,
      fun _ hS ↦ hasWeightedZeroSumSubseq_of_weightedDavenport_le hA hS.ge, ?_⟩
    rw [← lt_weightedDavenport_iff hA]; have hpos := weightedDavenport_pos R M hA; omega
  · have hle := (weightedDavenport_le_iff hA).mpr ⟨hk, hall⟩
    have hlt := (lt_weightedDavenport_iff hA).mpr hex
    omega

variable (R M) in
theorem exists_not_hasWeightedZeroSumSubseq_sub_one {A : Set R} (hA : A.Nonempty) :
    ∃ S : List M, S.length = weightedDavenport R M A - 1 ∧ ¬ S.HasWeightedZeroSumSubseq A :=
  ((weightedDavenport_eq_iff (R := R) (M := M) hA).mp rfl).2.2

variable (R M) in
theorem weightedConsecZeroSum_antitone {A₁ A₂ : Set R} (hA₁ : A₁.Nonempty) (hsub : A₁ ⊆ A₂) :
    weightedConsecZeroSum R M A₂ ≤ weightedConsecZeroSum R M A₁ := by
  rw [weightedConsecZeroSum_le_iff (hA₁.mono hsub)]
  exact ⟨weightedConsecZeroSum_pos R M hA₁, fun S hS ↦
    ((weightedConsecZeroSum_spec (R := R) (M := M) hA₁).2 S hS).mono_weights hsub⟩

variable (R M) in
theorem weightedDavenport_antitone {A₁ A₂ : Set R} (hA₁ : A₁.Nonempty) (hsub : A₁ ⊆ A₂) :
    weightedDavenport R M A₂ ≤ weightedDavenport R M A₁ := by
  rw [weightedDavenport_le_iff (hA₁.mono hsub)]
  exact ⟨weightedDavenport_pos R M hA₁, fun S hS ↦
    ((weightedDavenport_spec (R := R) (M := M) hA₁).2 S hS).mono_weights hsub⟩

end Finite

end Module

namespace AddCommGroup

/-- For every finite cyclic additive group `G`, the unweighted (`{1}`-weighted) consecutive
zero-sum constant equals `|G|`. -/
theorem consecZeroSum_eq_card_of_isAddCyclic (G : Type*) [AddCommGroup G] [Finite G]
    [IsAddCyclic G] :
    Module.weightedConsecZeroSum ℤ G ({1} : Set ℤ) = Nat.card G := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hne : NeZero (Nat.card G) := ⟨hpos.ne'⟩
  let e : ZMod (Nat.card G) ≃+ G := zmodAddCyclicAddEquiv ‹IsAddCyclic G›
  rw [← Module.weightedConsecZeroSum_congr_addEquiv e]
  apply le_antisymm
  · exact (Module.weightedConsecZeroSum_le_card ℤ (ZMod (Nat.card G))
      (Set.singleton_nonempty 1)).trans_eq (Nat.card_zmod (Nat.card G))
  · suffices Nat.card G - 1 < Module.weightedConsecZeroSum ℤ (ZMod (Nat.card G)) {1} by omega
    rw [Module.lt_weightedConsecZeroSum_iff (Set.singleton_nonempty 1)]
    refine ⟨List.replicate (Nat.card G - 1) (1 : ZMod (Nat.card G)), List.length_replicate, ?_⟩
    rw [List.hasWeightedConsecZeroSum_singleton_one]
    rintro ⟨T, hTne, hTinf, hTsum⟩
    have hTsub : T.Sublist (List.replicate (Nat.card G - 1) (1 : ZMod (Nat.card G))) :=
      hTinf.sublist
    have hTpos : 0 < T.length := List.length_pos_iff.mpr hTne
    have hTle : T.length ≤ Nat.card G - 1 := by simpa using hTsub.length_le
    have hTrep : T = List.replicate T.length (1 : ZMod (Nat.card G)) :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ List.eq_of_mem_replicate (hTsub.subset hx)⟩
    rw [hTrep, List.sum_replicate, nsmul_one] at hTsum
    exact Nat.not_dvd_of_pos_of_lt hTpos (by omega)
      ((ZMod.natCast_eq_zero_iff T.length (Nat.card G)).mp hTsum)

end AddCommGroup

namespace ZMod

theorem isWeightedZeroSum_one_int_iff {n : ℕ} {S : List (ZMod n)} :
    S.IsWeightedZeroSum ({1} : Set ℤ) ↔ S.IsWeightedZeroSum ({1} : Set (ZMod n)) := by
  rw [List.isWeightedZeroSum_singleton_one, List.isWeightedZeroSum_singleton_one]

theorem hasWeightedConsecZeroSum_one_int_iff {n : ℕ} {S : List (ZMod n)} :
    S.HasWeightedConsecZeroSum ({1} : Set ℤ) ↔ S.HasWeightedConsecZeroSum ({1} : Set (ZMod n)) := by
  simp only [List.hasWeightedConsecZeroSum_iff, isWeightedZeroSum_one_int_iff]

@[simp]
theorem weightedConsecZeroSum_one (n : ℕ) [NeZero n] :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) ({1} : Set (ZMod n)) = n := by
  have heq :
      Module.weightedConsecZeroSum (ZMod n) (ZMod n) ({1} : Set (ZMod n)) =
        Module.weightedConsecZeroSum ℤ (ZMod n) ({1} : Set ℤ) := by
    simp only [Module.weightedConsecZeroSum_def, hasWeightedConsecZeroSum_one_int_iff]
  rw [heq, AddCommGroup.consecZeroSum_eq_card_of_isAddCyclic, Nat.card_zmod]

end ZMod

/-! ### 4. Genuine Non-Vacuity & Sharpness Witnesses -/

section Witnesses

namespace Equiv.Perm

/-- Non-abelian non-vacuity and sharpness witnesses on `Equiv.Perm (Fin 3)`:
`τ = swap 0 1` and `σ = swap 1 2` do not commute, `[τ, σ, τ, σ, τ]` of length `5 = |S₃| - 1`
has a non-consecutive product-one subsequence yet no consecutive product-one subsequence, while
`[τ, σ, τ, σ, τ, σ]` of length `6 = |S₃|` has a consecutive product-one subsequence. -/
theorem fin_three_consecProdOne_witnesses :
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    τ * σ ≠ σ * τ ∧
      ¬ ([τ, σ, τ, σ, τ] : List (Equiv.Perm (Fin 3))).HasConsecProdOneSubseq ∧
      ([τ, σ, τ, σ, τ] : List (Equiv.Perm (Fin 3))).HasProdOneSubseq ∧
      ([τ, σ, τ, σ, τ, σ] : List (Equiv.Perm (Fin 3))).HasConsecProdOneSubseq := by
  intro τ σ
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rintro ⟨T, hne, ⟨L, R, hLR⟩, hT⟩
    rw [List.isProdOne_iff] at hT
    have hlen : L.length + T.length ≤ 5 := by
      have := congrArg List.length hLR
      simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
    have hTpos : 0 < T.length := List.length_pos_iff.mpr hne
    have hT_eq :
        T = (([τ, σ, τ, σ, τ] : List (Equiv.Perm (Fin 3))).drop L.length).take T.length := by
      rw [← hLR, List.append_assoc, List.drop_left, List.take_left]
    let i : Fin 5 := ⟨L.length, by omega⟩
    let j : Fin 5 := ⟨T.length - 1, by omega⟩
    have hcheck : ∀ a b : Fin 5, a.val + b.val + 1 ≤ 5 →
        ((([τ, σ, τ, σ, τ] : List (Equiv.Perm (Fin 3))).drop a.val).take (b.val + 1)).prod ≠ 1 := by
      decide
    have hprod1 :
        ((([τ, σ, τ, σ, τ] : List (Equiv.Perm (Fin 3))).drop i.val).take (j.val + 1)).prod = 1 := by
      simpa [i, j, Nat.sub_add_cancel hTpos, ← hT_eq] using hT
    exact hcheck i j (by simp [i, j]; omega) hprod1
  · refine ⟨[τ, τ], by simp, ?_, by rw [List.isProdOne_iff]; decide⟩
    exact List.Sublist.cons_cons τ
      (List.Sublist.cons σ (List.Sublist.cons_cons τ (List.nil_sublist _)))
  · exact List.HasConsecProdOneSubseq.of_isProdOne (by simp) (by rw [List.isProdOne_iff]; decide)

end Equiv.Perm

namespace ZMod

private lemma eq_of_infix_triple {α : Type*} {a b c : α} {T : List α}
    (hne : T ≠ []) (hinf : T <:+: [a, b, c]) :
    T = [a] ∨ T = [b] ∨ T = [c] ∨ T = [a, b] ∨ T = [b, c] ∨ T = [a, b, c] := by
  rcases hinf with ⟨L, R, hLR⟩
  have hlen : L.length + T.length ≤ 3 := by
    have := congrArg List.length hLR
    simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
  have hT : T = (([a, b, c] : List α).drop L.length).take T.length := by
    rw [← hLR, List.append_assoc, List.drop_left, List.take_left]
  have hpos : 0 < T.length := List.length_pos_iff.mpr hne
  have hL : L.length = 0 ∨ L.length = 1 ∨ L.length = 2 := by omega
  have hTl : T.length = 1 ∨ T.length = 2 ∨ T.length = 3 := by omega
  rcases hL with hL | hL | hL <;> rcases hTl with hTl | hTl | hTl
  · left; rw [hT, hL, hTl]; rfl
  · right; right; right; left; rw [hT, hL, hTl]; rfl
  · right; right; right; right; right; rw [hT, hL, hTl]; rfl
  · right; left; rw [hT, hL, hTl]; rfl
  · right; right; right; right; left; rw [hT, hL, hTl]; rfl
  · omega
  · right; right; left; rw [hT, hL, hTl]; rfl
  · omega
  · omega

/-- Positive and negative witnesses for `HasWeightedConsecZeroSum` on `ZMod 7` with signed
weights `{1, -1}`: `[1, 3, 1]` has no consecutive `{1, -1}`-weighted zero-sum subsequence,
yet admits the non-consecutive subsequence `[1, 1]`, while `[1, 2, 3]` and `[1, 3, 1, 2]` do. -/
theorem seven_signed_weightedConsecZeroSum_witnesses :
    let A : Set (ZMod 7) := {1, -1}
    ¬ ([1, 3, 1] : List (ZMod 7)).HasWeightedConsecZeroSum A ∧
      ([1, 3, 1] : List (ZMod 7)).HasWeightedZeroSumSubseq A ∧
      ([1, 2, 3] : List (ZMod 7)).HasWeightedConsecZeroSum A ∧
      ([1, 3, 1, 2] : List (ZMod 7)).HasWeightedConsecZeroSum A := by
  intro A
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨T, hne, hinf, hT⟩
    rcases eq_of_infix_triple hne hinf with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.isWeightedZeroSum_singleton, A, Set.mem_insert_iff, Set.mem_singleton_iff,
        smul_eq_mul] at hT; rcases hT with ⟨a, rfl | rfl, hz⟩ <;> revert hz <;> decide
    · simp only [List.isWeightedZeroSum_singleton, A, Set.mem_insert_iff, Set.mem_singleton_iff,
        smul_eq_mul] at hT; rcases hT with ⟨a, rfl | rfl, hz⟩ <;> revert hz <;> decide
    · simp only [List.isWeightedZeroSum_singleton, A, Set.mem_insert_iff, Set.mem_singleton_iff,
        smul_eq_mul] at hT; rcases hT with ⟨a, rfl | rfl, hz⟩ <;> revert hz <;> decide
    · simp only [List.isWeightedZeroSum_pair, A, Set.mem_insert_iff, Set.mem_singleton_iff,
        smul_eq_mul] at hT; rcases hT with ⟨a, rfl | rfl, b, rfl | rfl, hz⟩ <;> revert hz <;> decide
    · simp only [List.isWeightedZeroSum_pair, A, Set.mem_insert_iff, Set.mem_singleton_iff,
        smul_eq_mul] at hT; rcases hT with ⟨a, rfl | rfl, b, rfl | rfl, hz⟩ <;> revert hz <;> decide
    · simp only [List.isWeightedZeroSum_triple, A, Set.mem_insert_iff, Set.mem_singleton_iff,
        smul_eq_mul] at hT
      rcases hT with ⟨a, rfl | rfl, b, rfl | rfl, c, rfl | rfl, hz⟩ <;> revert hz <;> decide
  · refine ⟨[1, 1], by simp, ?_, ?_⟩
    · exact List.Sublist.cons_cons 1
        (List.Sublist.cons 3 (List.Sublist.cons_cons 1 (List.Sublist.refl [])))
    · rw [List.isWeightedZeroSum_pair]; exact ⟨1, by simp [A], -1, by simp [A], by decide⟩
  · refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp) ?_
    rw [List.isWeightedZeroSum_triple]
    exact ⟨1, by simp [A], 1, by simp [A], -1, by simp [A], by decide⟩
  · exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp)
      ⟨fun _ ↦ 1, fun _ ↦ by simp [A], by decide⟩

/-- Lower bound witness for `C_{{1}}(ZMod 2 × ZMod 2)`. -/
theorem not_hasWeightedConsecZeroSum_kleinFour :
    ¬ ([(1, 0), (0, 1), (1, 0)] : List (ZMod 2 × ZMod 2)).HasWeightedConsecZeroSum
        ({1} : Set ℤ) := by
  rintro ⟨T, hne, hinf, hT⟩
  rw [List.isWeightedZeroSum_singleton_one] at hT
  rcases eq_of_infix_triple hne hinf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hT <;> decide

/-- Exact evaluation `C_{{1}}(ZMod 2 × ZMod 2) = 4`. -/
theorem kleinFour_weightedConsecZeroSum :
    Module.weightedConsecZeroSum ℤ (ZMod 2 × ZMod 2) ({1} : Set ℤ) = 4 := by
  apply le_antisymm
  · exact (Module.weightedConsecZeroSum_le_card ℤ (ZMod 2 × ZMod 2)
      (Set.singleton_nonempty 1)).trans_eq (by rw [Nat.card_prod, Nat.card_zmod])
  · suffices 3 < Module.weightedConsecZeroSum ℤ (ZMod 2 × ZMod 2) ({1} : Set ℤ) by omega
    exact (Module.lt_weightedConsecZeroSum_iff (Set.singleton_nonempty 1)).mpr
      ⟨[(1, 0), (0, 1), (1, 0)], rfl, not_hasWeightedConsecZeroSum_kleinFour⟩

/-- Upper bound `D_{{1}}(ZMod 2 × ZMod 2) ≤ 3`. -/
theorem kleinFour_weightedDavenport_le :
    Module.weightedDavenport ℤ (ZMod 2 × ZMod 2) ({1} : Set ℤ) ≤ 3 := by
  rw [Module.weightedDavenport_le_iff (Set.singleton_nonempty 1)]
  refine ⟨by omega, fun S hS ↦ ?_⟩
  rcases S with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hS
  have hcases :
      x = 0 ∨ y = 0 ∨ z = 0 ∨ x + y = 0 ∨ x + z = 0 ∨ y + z = 0 ∨ x + y + z = 0 := by
    revert x y z; decide
  rw [List.hasWeightedZeroSumSubseq_singleton_one]
  rcases hcases with hx | hy | hz | hxy | hxz | hyz | hxyz
  · exact ⟨[x], by simp, List.Sublist.cons_cons _ (List.nil_sublist _), by simpa using hx⟩
  · exact ⟨[y], by simp,
      List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)), by simpa using hy⟩
  · exact ⟨[z], by simp, List.Sublist.cons _
      (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))), by simpa using hz⟩
  · exact ⟨[x, y], by simp,
      List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)), by simpa using hxy⟩
  · exact ⟨[x, z], by simp, List.Sublist.cons_cons _
      (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))), by simpa using hxz⟩
  · exact ⟨[y, z], by simp, List.Sublist.cons _
      (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))),
      by simpa using hyz⟩
  · exact ⟨[x, y, z], by simp, List.Sublist.refl _, by simpa [add_assoc] using hxyz⟩

/-- Strict separation `D_{{1}}(ZMod 2 × ZMod 2) = 3 < 4 = C_{{1}}(ZMod 2 × ZMod 2)`. -/
theorem kleinFour_weightedDavenport_lt_weightedConsecZeroSum :
    Module.weightedDavenport ℤ (ZMod 2 × ZMod 2) ({1} : Set ℤ) ≤ 3 ∧
      Module.weightedDavenport ℤ (ZMod 2 × ZMod 2) ({1} : Set ℤ) = 3 ∧
      Module.weightedConsecZeroSum ℤ (ZMod 2 × ZMod 2) ({1} : Set ℤ) = 4 ∧
      Module.weightedDavenport ℤ (ZMod 2 × ZMod 2) ({1} : Set ℤ) <
        Module.weightedConsecZeroSum ℤ (ZMod 2 × ZMod 2) ({1} : Set ℤ) := by
  have hle := kleinFour_weightedDavenport_le
  have hgt : 2 < Module.weightedDavenport ℤ (ZMod 2 × ZMod 2) ({1} : Set ℤ) := by
    rw [Module.lt_weightedDavenport_iff (Set.singleton_nonempty 1)]
    refine ⟨[(1, 0), (0, 1)], rfl, ?_⟩
    rintro ⟨T, hne, hsub, hT⟩
    rw [List.isWeightedZeroSum_singleton_one] at hT
    cases hsub with
    | cons _ hsub' =>
      rcases List.sublist_singleton.mp hsub' with rfl | rfl
      · exact hne rfl
      · revert hT; decide
    | cons_cons _ hsub' =>
      rcases List.sublist_singleton.mp hsub' with rfl | rfl <;> (revert hT; decide)
  have hD : Module.weightedDavenport ℤ (ZMod 2 × ZMod 2) ({1} : Set ℤ) = 3 := by omega
  have hC := kleinFour_weightedConsecZeroSum
  exact ⟨hle, hD, hC, by omega⟩

end ZMod

end Witnesses

end
