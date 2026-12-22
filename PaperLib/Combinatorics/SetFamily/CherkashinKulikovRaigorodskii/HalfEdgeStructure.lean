module

public import PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii.LinkStructure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Half-Edge Definitions and Capacity Bounds for Cherkashin–Kulikov–Raigorodskii Families

This module defines the structural predicates (`HasPairedCoord`, `IsTwinTwoCycle`,
`IsStdTwoCycle`, `IsDegTwoStd`, `HasStdCycle`), canonical literal and half-edge subfamilies
(`stdTwoCycles`, `degTwoStdVerts`, `twinPairs`, `deadHalfEdges`, `twoCycleVecs`, `starLits`,
`triLits`, `starHalfEdges`, `triHalfEdges`), and vector classification partitions (`tcPart`,
`remPart`), together with the core half-edge and capacity double-counting bounds for
Cherkashin–Kulikov–Raigorodskii families `V ⊆ {0, 1, -1}ⁿ`.
All results are proved under standard Lean axioms.
-/

namespace Combinatorics.CKR

open Finset

public section

variable {n : ℕ} {V : Finset (Fin n → ℤ)}

/-! ## Structural Predicates and Canonical Subfamilies -/

/-- Coordinate `a` is paired with `b` if both `(a, ±)` are stars at `b` and
`b ∈ vecSupp v → a ∈ vecSupp v`. -/
@[expose] def HasPairedCoord (V : Finset (Fin n → ℤ)) : Prop :=
  ∃ a b : Fin n, a ≠ b ∧ litKind V (a, true) = .star b ∧ litKind V (a, false) = .star b ∧
    ∀ v ∈ V, b ∈ vecSupp v → a ∈ vecSupp v

/-- Definitional unfolding of `HasPairedCoord`. -/
theorem hasPairedCoord_def (V : Finset (Fin n → ℤ)) : HasPairedCoord V =
    (∃ a b : Fin n, a ≠ b ∧ litKind V (a, true) = .star b ∧ litKind V (a, false) = .star b ∧
      ∀ v ∈ V, b ∈ vecSupp v → a ∈ vecSupp v) := by
  unfold HasPairedCoord; rfl

/-- Characterization of `HasPairedCoord`. -/
theorem hasPairedCoord_iff : HasPairedCoord V ↔
    ∃ a b : Fin n, a ≠ b ∧ litKind V (a, true) = .star b ∧ litKind V (a, false) = .star b ∧
      ∀ v ∈ V, b ∈ vecSupp v → a ∈ vecSupp v := by
  unfold HasPairedCoord; exact Iff.rfl

/-- Twin `2`-cycle `(a, b, sb)`: `a ≠ b`, both `(a, ±)` are stars at `b`, `(b, sb)` is a star at
`a`, and `(b, !sb)` is not. -/
@[expose] def IsTwinTwoCycle (V : Finset (Fin n → ℤ)) (a b : Fin n) (sb : Bool) : Prop :=
  a ≠ b ∧ litKind V (a, true) = .star b ∧ litKind V (a, false) = .star b ∧
    litKind V (b, sb) = .star a ∧ litKind V (b, !sb) ≠ .star a

/-- Definitional unfolding of `IsTwinTwoCycle`. -/
theorem isTwinTwoCycle_def (V : Finset (Fin n → ℤ)) (a b : Fin n) (sb : Bool) :
    IsTwinTwoCycle V a b sb = (a ≠ b ∧ litKind V (a, true) = .star b ∧
      litKind V (a, false) = .star b ∧ litKind V (b, sb) = .star a ∧
      litKind V (b, !sb) ≠ .star a) := by
  unfold IsTwinTwoCycle; rfl

/-- Characterization of `IsTwinTwoCycle`. -/
theorem isTwinTwoCycle_iff {a b : Fin n} {sb : Bool} : IsTwinTwoCycle V a b sb ↔
    a ≠ b ∧ litKind V (a, true) = .star b ∧ litKind V (a, false) = .star b ∧
      litKind V (b, sb) = .star a ∧ litKind V (b, !sb) ≠ .star a := by
  unfold IsTwinTwoCycle; exact Iff.rfl

/-- A standard `2`-cycle is a signed `2`-cycle whose opposite literals do not point back. -/
@[expose] def IsStdTwoCycle (V : Finset (Fin n → ℤ)) (l₁ l₂ : Lit n) : Prop :=
  IsTwoCycle V l₁ l₂ ∧ litKind V (litNeg l₁) ≠ .star l₂.1 ∧ litKind V (litNeg l₂) ≠ .star l₁.1

/-- Definitional unfolding of `IsStdTwoCycle`. -/
theorem isStdTwoCycle_def (V : Finset (Fin n → ℤ)) (l₁ l₂ : Lit n) : IsStdTwoCycle V l₁ l₂ =
    (IsTwoCycle V l₁ l₂ ∧ litKind V (litNeg l₁) ≠ .star l₂.1 ∧
      litKind V (litNeg l₂) ≠ .star l₁.1) := by
  unfold IsStdTwoCycle; rfl

/-- Characterization of `IsStdTwoCycle`. -/
theorem isStdTwoCycle_iff {l₁ l₂ : Lit n} : IsStdTwoCycle V l₁ l₂ ↔
    IsTwoCycle V l₁ l₂ ∧ litKind V (litNeg l₁) ≠ .star l₂.1 ∧
      litKind V (litNeg l₂) ≠ .star l₁.1 := by
  unfold IsStdTwoCycle; exact Iff.rfl

/-- Coordinate `b` has degree `2` in the standard `2`-cycle graph. -/
@[expose] def IsDegTwoStd (V : Finset (Fin n → ℤ)) (b : Fin n) : Prop :=
  (∃ l₁, IsStdTwoCycle V (b, true) l₁) ∧ (∃ l₂, IsStdTwoCycle V (b, false) l₂)

/-- Definitional unfolding of `IsDegTwoStd`. -/
theorem isDegTwoStd_def (V : Finset (Fin n → ℤ)) (b : Fin n) : IsDegTwoStd V b =
    ((∃ l₁, IsStdTwoCycle V (b, true) l₁) ∧ (∃ l₂, IsStdTwoCycle V (b, false) l₂)) := by
  unfold IsDegTwoStd; rfl

/-- Characterization of `IsDegTwoStd`. -/
theorem isDegTwoStd_iff {b : Fin n} : IsDegTwoStd V b ↔
    (∃ l₁, IsStdTwoCycle V (b, true) l₁) ∧ (∃ l₂, IsStdTwoCycle V (b, false) l₂) := by
  unfold IsDegTwoStd; exact Iff.rfl

/-- The family `V` contains a cycle of standard `2`-cycles on a nonempty coordinate set `C`. -/
@[expose] def HasStdCycle (V : Finset (Fin n → ℤ)) : Prop :=
  ∃ C : Finset (Fin n), C.Nonempty ∧ ∀ a ∈ C, ∃ c₁ c₂ : Fin n, ∃ s₁ s₂ : Bool,
    c₁ ∈ C ∧ c₂ ∈ C ∧ c₁ ≠ c₂ ∧
    IsStdTwoCycle V (a, true) (c₁, s₁) ∧ IsStdTwoCycle V (a, false) (c₂, s₂)

/-- Definitional unfolding of `HasStdCycle`. -/
theorem hasStdCycle_def (V : Finset (Fin n → ℤ)) : HasStdCycle V =
    (∃ C : Finset (Fin n), C.Nonempty ∧ ∀ a ∈ C, ∃ c₁ c₂ : Fin n, ∃ s₁ s₂ : Bool,
      c₁ ∈ C ∧ c₂ ∈ C ∧ c₁ ≠ c₂ ∧
      IsStdTwoCycle V (a, true) (c₁, s₁) ∧ IsStdTwoCycle V (a, false) (c₂, s₂)) := by
  unfold HasStdCycle; rfl

/-- Characterization of `HasStdCycle`. -/
theorem hasStdCycle_iff : HasStdCycle V ↔
    ∃ C : Finset (Fin n), C.Nonempty ∧ ∀ a ∈ C, ∃ c₁ c₂ : Fin n, ∃ s₁ s₂ : Bool,
      c₁ ∈ C ∧ c₂ ∈ C ∧ c₁ ≠ c₂ ∧
      IsStdTwoCycle V (a, true) (c₁, s₁) ∧ IsStdTwoCycle V (a, false) (c₂, s₂) := by
  unfold HasStdCycle; exact Iff.rfl

/-- Unordered pairs `{l₁, l₂}` forming standard `2`-cycles in `V`. -/
noncomputable def stdTwoCycles (V : Finset (Fin n → ℤ)) : Finset (Finset (Lit n)) := by
  classical
  exact (((univ : Finset (Lit n)) ×ˢ (univ : Finset (Lit n))).filter
    fun p ↦ IsStdTwoCycle V p.1 p.2).image fun p ↦ ({p.1, p.2} : Finset (Lit n))

/-- Membership characterization for `stdTwoCycles`. -/
@[simp] theorem mem_stdTwoCycles {e : Finset (Lit n)} :
    e ∈ stdTwoCycles V ↔ ∃ l₁ l₂ : Lit n, IsStdTwoCycle V l₁ l₂ ∧ e = {l₁, l₂} := by
  classical simp only [stdTwoCycles, mem_image, mem_filter, mem_product, mem_univ, true_and]
  exact ⟨fun ⟨p, h, he⟩ ↦ ⟨p.1, p.2, h, he.symm⟩, fun ⟨l₁, l₂, h, he⟩ ↦ ⟨(l₁, l₂), h, he.symm⟩⟩

/-- Coordinates of degree `2` in the standard `2`-cycle graph of `V`. -/
noncomputable def degTwoStdVerts (V : Finset (Fin n → ℤ)) : Finset (Fin n) := by
  classical exact univ.filter (IsDegTwoStd V)

/-- Membership characterization for `degTwoStdVerts`. -/
@[simp] theorem mem_degTwoStdVerts {b : Fin n} : b ∈ degTwoStdVerts V ↔ IsDegTwoStd V b := by
  classical simp [degTwoStdVerts]

/-- Twin `2`-cycle triples `(a, b, sb)` in `V`. -/
noncomputable def twinPairs (V : Finset (Fin n → ℤ)) : Finset (Fin n × Fin n × Bool) := by
  classical exact univ.filter fun p ↦ IsTwinTwoCycle V p.1 p.2.1 p.2.2

/-- Membership characterization for `twinPairs`. -/
@[simp] theorem mem_twinPairs {p : Fin n × Fin n × Bool} :
    p ∈ twinPairs V ↔ IsTwinTwoCycle V p.1 p.2.1 p.2.2 := by classical simp [twinPairs]

/-- Directed non-`2`-cycle half-edges `(l, l')` carrying no vector of `V`. -/
noncomputable def deadHalfEdges (V : Finset (Fin n → ℤ)) : Finset (Lit n × Lit n) := by
  classical
  exact univ.filter fun p : Lit n × Lit n ↦ litKind V p.1 = .star p.2.1 ∧
    ¬ IsTwoCycle V p.1 p.2 ∧
    V.filter (fun v ↦ v p.1.1 = litSign p.1.2 ∧ v p.2.1 = litSign p.2.2) = ∅

/-- Membership characterization for `deadHalfEdges`. -/
@[simp] theorem mem_deadHalfEdges {p : Lit n × Lit n} :
    p ∈ deadHalfEdges V ↔ litKind V p.1 = .star p.2.1 ∧ ¬ IsTwoCycle V p.1 p.2 ∧
      V.filter (fun v ↦ v p.1.1 = litSign p.1.2 ∧ v p.2.1 = litSign p.2.2) = ∅ := by
  classical simp [deadHalfEdges]

/-- Vectors in `V` matching both literals of some signed `2`-cycle. -/
noncomputable def twoCycleVecs (V : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) := by
  classical exact V.filter fun v ↦ ∃ l₁ l₂ : Lit n, v ∈ litVecs V l₁ ∧ v ∈ litVecs V l₂ ∧
    IsTwoCycle V l₁ l₂

/-- Membership characterization for `twoCycleVecs`. -/
@[simp] theorem mem_twoCycleVecs {v : Fin n → ℤ} : v ∈ twoCycleVecs V ↔ v ∈ V ∧
    ∃ l₁ l₂ : Lit n, v ∈ litVecs V l₁ ∧ v ∈ litVecs V l₂ ∧ IsTwoCycle V l₁ l₂ := by
  classical simp [twoCycleVecs]

/-! ## Combinatorial, Half-Edge, and `2`-Cycle Graph Structure -/

private theorem finset_pair_of_subset {α : Type*} [DecidableEq α] {s : Finset α} {x y : α}
    (hs : s.card = 2) (hxy : x ≠ y) (hx : x ∈ s) (hy : y ∈ s) : s = {x, y} :=
  (eq_of_subset_of_card_le (fun _ h ↦ by
    simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl <;> assumption)
    (by rw [hs, card_pair hxy])).symm

private theorem finset_pair_of_sub_triple {α : Type*} [DecidableEq α] {e : Finset α} {x y z : α}
    (he : e ⊆ {x, y, z}) (he2 : e.card = 2) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    e = {x, y} ∨ e = {x, z} ∨ e = {y, z} := by
  by_cases hz : z ∈ e
  · by_cases hx : x ∈ e
    · exact Or.inr (Or.inl (finset_pair_of_subset he2 hxz hx hz))
    · right; right; refine finset_pair_of_subset he2 hyz ?_ hz
      by_contra hy; have : e ⊆ {z} := fun w hw ↦ by
        have := he hw; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl <;> [exact absurd hw hx; exact absurd hw hy; rfl]
      have := card_le_card this; simp at this; omega
  · left; refine eq_of_subset_of_card_le (fun w hw ↦ ?_) (by rw [he2, card_pair hxy])
    have := he hw; simp only [mem_insert, mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd hw hz]

private theorem finset_eq_triple_aux {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (hc : S.card = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ S) (hb : b ∈ S) (hc' : c ∈ S) : S = {a, b, c} :=
  (eq_of_subset_of_card_le (fun _ hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (by rw [hc, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc])).symm

private theorem exists_third_aux {α : Type*} [DecidableEq α] {S : Finset α}
    (hc : S.card = 3) {i j : α} (hij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) :
    ∃ k : α, k ≠ i ∧ k ≠ j ∧ k ∈ S ∧ S = {i, j, k} := by
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  obtain ⟨k, hke⟩ := card_eq_one.mp (by rw [card_erase_of_mem hj', card_erase_of_mem hi, hc])
  obtain ⟨hkj, hker⟩ := mem_erase.mp (hke ▸ mem_singleton_self k); obtain ⟨hki, hk⟩ :=
    mem_erase.mp hker
  exact ⟨k, hki, hkj, hk, finset_eq_triple_aux hc hij hki.symm hkj.symm hi hj hk⟩

private theorem card_eq_mul_of_fiber {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) {k : ℕ} (hmap : ∀ a ∈ s, f a ∈ t)
    (hf : ∀ b ∈ t, (s.filter fun a ↦ f a = b).card = k) : s.card = k * t.card := by
  rw [card_eq_sum_card_fiberwise hmap, sum_congr rfl hf, sum_const, smul_eq_mul, mul_comm]

private theorem card_le_mul_aux {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) {k : ℕ} (hmap : ∀ a ∈ s, f a ∈ t)
    (hf : ∀ b ∈ t, (s.filter fun a ↦ f a = b).card ≤ k) : s.card ≤ t.card * k := by
  rw [card_eq_sum_card_fiberwise hmap]; exact (sum_le_sum hf).trans (by simp)

private theorem double_count {α β : Type*} (A : Finset α) (B : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ a ∈ A, (B.filter (P a)).card = ∑ b ∈ B, (A.filter fun a ↦ P a b).card := by
  simp only [card_eq_sum_ones, sum_filter]; rw [sum_comm]

/-- A vector belonging to `litVecs V l` has `l.1` in its support. -/
theorem mem_vecSupp_of_lit {v : Fin n → ℤ} {l : Lit n} (h : v ∈ litVecs V l) :
    l.1 ∈ vecSupp v := mem_vecSupp.mpr ((mem_litVecs.mp h).2 ▸ litSign_ne_zero _)

private theorem twoCycle_l {l₁ l₂ : Lit n} (h : IsTwoCycle V l₁ l₂) :
    litKind V l₁ = .star l₂.1 := (isTwoCycle_iff.mp h).1

private theorem twoCycle_r {l₁ l₂ : Lit n} (h : IsTwoCycle V l₁ l₂) :
    litKind V l₂ = .star l₁.1 := (isTwoCycle_iff.mp h).2

private theorem mkTwoCycle {l₁ l₂ : Lit n} (h1 : litKind V l₁ = .star l₂.1)
    (h2 : litKind V l₂ = .star l₁.1) : IsTwoCycle V l₁ l₂ := isTwoCycle_iff.mpr ⟨h1, h2⟩

private theorem star_at_bool_eq {a b : Fin n} (s : Bool)
    (ht : litKind V (a, true) = .star b) (hf : litKind V (a, false) = .star b) :
    litKind V (a, s) = .star b := by cases s <;> assumption

private theorem lit_eq_or_litNeg_of_fst_eq {l₁ l₂ : Lit n} (h : l₁.1 = l₂.1) :
    l₁ = l₂ ∨ l₁ = litNeg l₂ := by
  rcases l₁ with ⟨a, s₁⟩; rcases l₂ with ⟨b, s₂⟩; simp only at h; subst h
  cases s₁ <;> cases s₂ <;> simp [litNeg_def]

/-- If `(x, sx)` is a star at `y` and `v ∈ V` is supported at `x` but not `y`, then
`v x = litSign (!sx)`. -/
theorem coord_eq_neg_of_star_not_mem (hV : IsCKRFamily V) {v : Fin n → ℤ} (hv : v ∈ V)
    {x y : Fin n} {sx : Bool} (hx : x ∈ vecSupp v) (hst : litKind V (x, sx) = .star y)
    (hy : y ∉ vecSupp v) : v x = litSign (!sx) := by
  rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv) hx with h | h <;> cases sx <;>
    first | simpa |
      exact absurd ((litKind_star_mem_vecSupp hst).2 v (mem_litVecs.mpr ⟨hv, by simpa⟩)) hy

/-- `IsStdTwoCycle` is symmetric in its two literals. -/
theorem isStdTwoCycle_symm {l₁ l₂ : Lit n} (h : IsStdTwoCycle V l₁ l₂) :
    IsStdTwoCycle V l₂ l₁ := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Each literal belongs to at most one standard `2`-cycle partner. -/
theorem isStdTwoCycle_unique_right {l₁ l₂ l₂' : Lit n}
    (h : IsStdTwoCycle V l₁ l₂) (h' : IsStdTwoCycle V l₁ l₂') : l₂ = l₂' := by
  rcases lit_eq_or_litNeg_of_fst_eq (h.1.fst_eq_of_eq_left h'.1) with rfl | heq
  · rfl
  · exfalso; have h2 := twoCycle_r h'.1; rw [← litNeg_litNeg l₂', ← heq] at h2; exact h.2.2 h2

/-- Two standard `2`-cycles sharing a literal must coincide. -/
theorem stdTwoCycles_eq_of_mem {e₁ e₂ : Finset (Lit n)} {l : Lit n}
    (h₁ : e₁ ∈ stdTwoCycles V) (h₂ : e₂ ∈ stdTwoCycles V) (hl₁ : l ∈ e₁) (hl₂ : l ∈ e₂) :
    e₁ = e₂ := by
  obtain ⟨a₁, b₁, ha1, rfl⟩ := mem_stdTwoCycles.mp h₁
  obtain ⟨a₂, b₂, ha2, rfl⟩ := mem_stdTwoCycles.mp h₂
  simp only [mem_insert, mem_singleton] at hl₁ hl₂
  rcases hl₁ with rfl | rfl <;> rcases hl₂ with h | h <;> subst h
  · rw [isStdTwoCycle_unique_right ha1 ha2]
  · rw [isStdTwoCycle_unique_right ha1 (isStdTwoCycle_symm ha2), pair_comm]
  · rw [pair_comm, isStdTwoCycle_unique_right (isStdTwoCycle_symm ha1) ha2]
  · rw [pair_comm, isStdTwoCycle_unique_right (isStdTwoCycle_symm ha1)
      (isStdTwoCycle_symm ha2), pair_comm]

/-- The first coordinate of a twin `2`-cycle uniquely determines its partner coordinate and sign. -/
theorem isTwinTwoCycle_unique_of_fst {a b b' : Fin n} {sb sb' : Bool}
    (h : IsTwinTwoCycle V a b sb) (h' : IsTwinTwoCycle V a b' sb') : b = b' ∧ sb = sb' := by
  obtain rfl := LitKind.star.inj (h.2.1.symm.trans h'.2.1)
  exact ⟨rfl, by_contra fun hne ↦
    h.2.2.2.2 ((show sb' = !sb by cases sb <;> cases sb' <;> simp_all) ▸ h'.2.2.2.1)⟩

/-- No coordinate is simultaneously the first vertex of one twin `2`-cycle and the second vertex
of another. -/
theorem isTwinTwoCycle_fst_ne_snd {a b a' b' : Fin n} {sb sb' : Bool}
    (h : IsTwinTwoCycle V a b sb) (h' : IsTwinTwoCycle V a' b' sb') : a ≠ b' := by
  rintro rfl
  obtain rfl := LitKind.star.inj (h'.2.2.2.1.symm.trans (star_at_bool_eq sb' h.2.1 h.2.2.1))
  exact h'.2.2.2.2 (star_at_bool_eq (!sb') h.2.1 h.2.2.1)

/-- In a CKR family without paired coordinates, every signed `2`-cycle is either standard or part
of a twin `2`-cycle. -/
theorem twoCycle_cases (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V)
    {l₁ l₂ : Lit n} (h2 : IsTwoCycle V l₁ l₂) :
    IsStdTwoCycle V l₁ l₂ ∨ IsTwinTwoCycle V l₁.1 l₂.1 l₂.2 ∨ IsTwinTwoCycle V l₂.1 l₁.1 l₁.2 := by
  have hl1 := twoCycle_l h2; have hl2 := twoCycle_r h2
  have hb : ∀ (l : Lit n) (c : Fin n), litKind V l = .star c → litKind V (litNeg l) = .star c →
      litKind V (l.1, true) = .star c ∧ litKind V (l.1, false) = .star c := fun ⟨x, s⟩ c _ h2 ↦ by
    cases s <;> simp only [litNeg_def, Bool.not_false, Bool.not_true] at h2 <;> exact ⟨‹_›, ‹_›⟩
  by_cases h1 : litKind V (litNeg l₁) = .star l₂.1
  · right; left; obtain ⟨h1t, h1f⟩ := hb l₁ l₂.1 hl1 h1
    refine ⟨h2.fst_ne, h1t, h1f, by simpa using hl2, fun hc ↦ ?_⟩
    obtain ⟨h2t, h2f⟩ := hb l₂ l₁.1 hl2 (by simpa [litNeg_def] using hc)
    refine hNoPair ⟨l₁.1, l₂.1, h2.fst_ne, h1t, h1f, fun v hv hbv ↦ ?_⟩
    rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv) hbv with h | h <;>
      [exact (litKind_star_mem_vecSupp h2t).2 v (mem_litVecs.mpr ⟨hv, by simpa⟩);
       exact (litKind_star_mem_vecSupp h2f).2 v (mem_litVecs.mpr ⟨hv, by simpa⟩)]
  · by_cases h2' : litKind V (litNeg l₂) = .star l₁.1
    · right; right; obtain ⟨h2t, h2f⟩ := hb l₂ l₁.1 hl2 h2'
      exact ⟨h2.fst_ne.symm, h2t, h2f, by simpa using hl1, by simpa [litNeg_def] using h1⟩
    · exact Or.inl ⟨h2, h1, h2'⟩

/-- Neither literal on the first coordinate of a twin `2`-cycle belongs to a standard `2`-cycle. -/
theorem not_isStdTwoCycle_of_twin_fst {a b : Fin n} {sb sa : Bool} {l' : Lit n}
    (htw : IsTwinTwoCycle V a b sb) (hstd : IsStdTwoCycle V (a, sa) l') : False :=
  hstd.2.1 (by rw [litNeg_def, LitKind.star.inj ((twoCycle_l hstd.1).symm.trans
    (star_at_bool_eq sa htw.2.1 htw.2.2.1))]; exact star_at_bool_eq (!sa) htw.2.1 htw.2.2.1)

private theorem not_isStdTwoCycle_of_twin_snd {a b : Fin n} {sb : Bool} {l' : Lit n}
    (htw : IsTwinTwoCycle V a b sb) (hstd : IsStdTwoCycle V (b, sb) l') : False :=
  hstd.2.2 (by rw [litNeg_def, LitKind.star.inj ((twoCycle_l hstd.1).symm.trans htw.2.2.2.1)]
               exact star_at_bool_eq (!l'.2) htw.2.1 htw.2.2.1)

/-- Star literals in `V`. -/
noncomputable def starLits (V : Finset (Fin n → ℤ)) : Finset (Lit n) := by
  classical exact univ.filter fun l ↦ ∃ c : Fin n, litKind V l = .star c

/-- Membership characterization for `starLits`. -/
@[simp] theorem mem_starLits {l : Lit n} :
    l ∈ starLits V ↔ ∃ c : Fin n, litKind V l = .star c := by
  classical simp [starLits]

/-- Triangle literals in `V`. -/
noncomputable def triLits (V : Finset (Fin n → ℤ)) : Finset (Lit n) := by
  classical exact univ.filter fun l ↦ ∃ T : Finset (Fin n), litKind V l = .triangle T

/-- Membership characterization for `triLits`. -/
@[simp] theorem mem_triLits {l : Lit n} :
    l ∈ triLits V ↔ ∃ T : Finset (Fin n), litKind V l = .triangle T := by
  classical simp [triLits]

private noncomputable def allHalfEdges (V : Finset (Fin n → ℤ)) : Finset (Lit n × Lit n) := by
  classical exact univ.filter fun p : Lit n × Lit n ↦ litKind V p.1 = .star p.2.1

private noncomputable def twoCycleHalfEdges (V : Finset (Fin n → ℤ)) : Finset (Lit n × Lit n) := by
  classical exact univ.filter fun p : Lit n × Lit n ↦ IsTwoCycle V p.1 p.2

/-- Directed non-`2`-cycle half-edges `(l, l')` carrying a vector of `V` whose target `l'` is a
star literal. -/
noncomputable def starHalfEdges (V : Finset (Fin n → ℤ)) : Finset (Lit n × Lit n) := by
  classical exact univ.filter fun p : Lit n × Lit n ↦ litKind V p.1 = .star p.2.1 ∧
    ¬ IsTwoCycle V p.1 p.2 ∧ (V.filter (fun v ↦ v p.1.1 = litSign p.1.2 ∧
      v p.2.1 = litSign p.2.2)).Nonempty ∧ ∃ c : Fin n, litKind V p.2 = .star c

/-- Membership characterization for `starHalfEdges`. -/
@[simp] theorem mem_starHalfEdges {p : Lit n × Lit n} :
    p ∈ starHalfEdges V ↔ litKind V p.1 = .star p.2.1 ∧ ¬ IsTwoCycle V p.1 p.2 ∧
      (V.filter (fun v ↦ v p.1.1 = litSign p.1.2 ∧ v p.2.1 = litSign p.2.2)).Nonempty ∧
      ∃ c : Fin n, litKind V p.2 = .star c := by
  classical simp [starHalfEdges]

/-- Directed non-`2`-cycle half-edges `(l, l')` carrying a vector of `V` whose target `l'` is a
triangle literal. -/
noncomputable def triHalfEdges (V : Finset (Fin n → ℤ)) : Finset (Lit n × Lit n) := by
  classical exact univ.filter fun p : Lit n × Lit n ↦ litKind V p.1 = .star p.2.1 ∧
    ¬ IsTwoCycle V p.1 p.2 ∧ (V.filter (fun v ↦ v p.1.1 = litSign p.1.2 ∧
      v p.2.1 = litSign p.2.2)).Nonempty ∧ ∃ T : Finset (Fin n), litKind V p.2 = .triangle T

/-- Membership characterization for `triHalfEdges`. -/
@[simp] theorem mem_triHalfEdges {p : Lit n × Lit n} :
    p ∈ triHalfEdges V ↔ litKind V p.1 = .star p.2.1 ∧ ¬ IsTwoCycle V p.1 p.2 ∧
      (V.filter (fun v ↦ v p.1.1 = litSign p.1.2 ∧ v p.2.1 = litSign p.2.2)).Nonempty ∧
      ∃ T : Finset (Fin n), litKind V p.2 = .triangle T := by
  classical simp [triHalfEdges]

/-- The star and triangle literals partition the nonempty literals of a CKR family. -/
theorem card_starLits_add_triLits (hV : IsCKRFamily V) : (starLits V).card +
    (triLits V).card = (univ.filter fun l : Lit n ↦ (litVecs V l).Nonempty).card := by
  classical
  rw [← card_union_of_disjoint (disjoint_left.mpr fun l h1 h2 ↦ by
    obtain ⟨c, hc⟩ := mem_starLits.mp h1; obtain ⟨T, hT⟩ := mem_triLits.mp h2
    rw [hc] at hT; cases hT)]
  congr 1; ext l; simp only [mem_union, mem_starLits, mem_triLits, mem_filter, mem_univ, true_and]
  cases hk : litKind V l with
  | empty => simp [(litKind_empty_iff hV).mp hk]
  | star c => exact ⟨fun _ ↦ (litKind_star_spec hk).1, fun _ ↦ Or.inl ⟨c, rfl⟩⟩
  | triangle T => exact ⟨fun _ ↦ ne_empty_iff_nonempty.mp (fun he ↦ by
      rw [← litKind_empty_iff hV, hk] at he; cases he), fun _ ↦ Or.inr ⟨T, rfl⟩⟩

/-- Total number of star and triangle literals is at most `2n`. -/
theorem card_starLits_add_triLits_le (hV : IsCKRFamily V) :
    (starLits V).card + (triLits V).card ≤ 2 * n :=
  (card_starLits_add_triLits hV).symm ▸ (card_filter_le _ _).trans
    (by simp [Fintype.card_prod, Fintype.card_fin, mul_comm])

private theorem card_allHalfEdges_subset {S : Finset (Lit n)} (hS : S ⊆ starLits V) :
    ((allHalfEdges V).filter fun p ↦ p.1 ∈ S).card = 2 * S.card := by
  classical
  refine card_eq_mul_of_fiber Prod.fst (fun p hp ↦ (mem_filter.mp hp).2) fun l hl ↦ ?_
  obtain ⟨c, hc⟩ := mem_starLits.mp (hS hl)
  have heq : ((allHalfEdges V).filter fun p ↦ p.1 ∈ S).filter (fun p ↦ p.1 = l) =
      {(l, (c, true)), (l, (c, false))} := by
    ext ⟨l₁, ⟨c', s⟩⟩; simp only [allHalfEdges, mem_filter, mem_univ, true_and, mem_insert,
      mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨⟨hk, _⟩, h⟩ ↦ ?_, fun h ↦ by
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨⟨hc, hl⟩, rfl⟩⟩
    subst h; obtain rfl := LitKind.star.inj (hk.symm.trans hc); cases s <;> simp
  rw [heq, card_pair (fun h ↦ Bool.noConfusion (congrArg (fun p : Lit n × Lit n ↦ p.2.2) h))]

/-- Partition inequality for the `2 |starLits V|` directed half-edges emanating from star
literals. -/
theorem halfEdge_partition_le : (starHalfEdges V).card + (triHalfEdges V).card +
    (deadHalfEdges V).card + 2 * (stdTwoCycles V).card + 4 * (twinPairs V).card ≤
    2 * (starLits V).card := by
  classical
  set S_he : Finset (Lit n × Lit n) := (twoCycleHalfEdges V).filter fun p ↦ IsStdTwoCycle V p.1 p.2
  set T_he : Finset (Lit n × Lit n) := (twinPairs V).biUnion fun t ↦
    {((t.1, true), (t.2.1, t.2.2)), ((t.1, false), (t.2.1, t.2.2)),
     ((t.2.1, t.2.2), (t.1, true)), ((t.2.1, t.2.2), (t.1, false))}
  have hSc : S_he.card = 2 * (stdTwoCycles V).card := by
    refine card_eq_mul_of_fiber (fun p : Lit n × Lit n ↦ ({p.1, p.2} : Finset (Lit n)))
      (fun p hp ↦ mem_stdTwoCycles.mpr ⟨p.1, p.2, (mem_filter.mp hp).2, rfl⟩) fun e he ↦ ?_
    obtain ⟨l₁, l₂, hstd, rfl⟩ := mem_stdTwoCycles.mp he
    have heq : S_he.filter (fun p ↦ ({p.1, p.2} : Finset (Lit n)) = {l₁, l₂}) =
        {(l₁, l₂), (l₂, l₁)} := by
      ext ⟨x, y⟩; simp only [S_he, twoCycleHalfEdges, mem_filter, mem_univ, true_and, mem_insert,
        mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨⟨h2, _⟩, hp⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hx : x ∈ ({l₁, l₂} : Finset (Lit n)) := hp ▸ by simp
        have hy : y ∈ ({l₁, l₂} : Finset (Lit n)) := hp ▸ by simp
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl h2.fst_ne | simp
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨hstd.1, hstd⟩, rfl⟩
        · exact ⟨⟨hstd.1.symm, isStdTwoCycle_symm hstd⟩, pair_comm _ _⟩
    rw [heq, card_pair (fun h ↦ hstd.1.fst_ne (congrArg (fun p : Lit n × Lit n ↦ p.1.1) h))]
  have hTc : T_he.card = 4 * (twinPairs V).card := by
    rw [card_biUnion]
    · rw [sum_congr rfl (g := fun _ ↦ 4) fun ⟨a, b, sb⟩ ht ↦ by
        have hab := (mem_twinPairs.mp ht).1
        rw [card_insert_of_notMem (by simp [hab, hab.symm]), card_insert_of_notMem
          (by simp [hab, hab.symm]), card_pair (fun h ↦ Bool.noConfusion
            (congrArg (fun p : Lit n × Lit n ↦ p.2.2) h))], sum_const, smul_eq_mul, mul_comm]
    · rintro ⟨a₁, b₁, s₁⟩ h₁ ⟨a₂, b₂, s₂⟩ h₂ hne
      have hw1 := mem_twinPairs.mp h₁; have hw2 := mem_twinPairs.mp h₂
      refine disjoint_left.mpr fun p hp1 hp2 ↦ ?_; simp only [mem_insert, mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl | rfl <;> rcases hp2 with h | h | h | h <;>
        simp only [Prod.mk.injEq] at h
      all_goals first | exact Bool.noConfusion h.1.2 | exact Bool.noConfusion h.2.2 |
        exact isTwinTwoCycle_fst_ne_snd hw1 hw2 h.1.1 |
        exact isTwinTwoCycle_fst_ne_snd hw2 hw1 h.1.1.symm |
        (rcases h with ⟨⟨rfl, _⟩, ⟨rfl, rfl⟩⟩; exact hne rfl) |
        (rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩⟩; exact hne rfl)
  have hTsub : T_he ⊆ twoCycleHalfEdges V := fun p hp ↦ by
    obtain ⟨⟨a, b, sb⟩, ht, hm⟩ := mem_biUnion.mp hp; have htw := mem_twinPairs.mp ht
    simp only [mem_insert, mem_singleton] at hm; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases hm with rfl | rfl | rfl | rfl <;>
      [exact mkTwoCycle htw.2.1 htw.2.2.2.1; exact mkTwoCycle htw.2.2.1 htw.2.2.2.1;
       exact mkTwoCycle htw.2.2.2.1 htw.2.1; exact mkTwoCycle htw.2.2.2.1 htw.2.2.1]
  have hST : Disjoint S_he T_he := disjoint_left.mpr fun p h1 h2 ↦ by
    have hstd := (mem_filter.mp h1).2; obtain ⟨⟨a, b, sb⟩, ht, hm⟩ := mem_biUnion.mp h2
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      [exact not_isStdTwoCycle_of_twin_fst (mem_twinPairs.mp ht) hstd;
       exact not_isStdTwoCycle_of_twin_fst (mem_twinPairs.mp ht) hstd;
       exact not_isStdTwoCycle_of_twin_snd (mem_twinPairs.mp ht) hstd;
       exact not_isStdTwoCycle_of_twin_snd (mem_twinPairs.mp ht) hstd]
  have h2c : 2 * (stdTwoCycles V).card + 4 * (twinPairs V).card ≤ (twoCycleHalfEdges V).card := by
    rw [← hSc, ← hTc, ← card_union_of_disjoint hST]
    exact card_le_card (union_subset (filter_subset _ _) hTsub)
  have hall : (allHalfEdges V).card = 2 * (starLits V).card := by
    have h := card_allHalfEdges_subset (V := V) (subset_refl (starLits V))
    rwa [filter_true_of_mem (s := allHalfEdges V) (p := fun p ↦ p.1 ∈ starLits V)
      fun p hp ↦ mem_starLits.mpr ⟨p.2.1, (mem_filter.mp hp).2⟩] at h
  have hsub : starHalfEdges V ∪ triHalfEdges V ∪ deadHalfEdges V ∪ twoCycleHalfEdges V ⊆
      allHalfEdges V := fun p hp ↦ mem_filter.mpr ⟨mem_univ _, by
    simp only [starHalfEdges, triHalfEdges, deadHalfEdges, twoCycleHalfEdges, mem_union,
      mem_filter, mem_univ, true_and] at hp
    rcases hp with ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) | h2 <;>
      [exact hk; exact hk; exact hk; exact twoCycle_l h2]⟩
  have hd1 : Disjoint (starHalfEdges V) (triHalfEdges V) := disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨c, hc⟩ := (mem_starHalfEdges.mp h1).2.2.2; obtain ⟨T, hT⟩ :=
      (mem_triHalfEdges.mp h2).2.2.2
    rw [hc] at hT; cases hT
  have hd2 : Disjoint (starHalfEdges V ∪ triHalfEdges V) (deadHalfEdges V) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by rcases mem_union.mp h1 with h | h <;>
      exact (ne_empty_iff_nonempty.mpr (mem_filter.mp h).2.2.2.1) (mem_deadHalfEdges.mp h2).2.2
  have hd3 : Disjoint (starHalfEdges V ∪ triHalfEdges V ∪ deadHalfEdges V)
      (twoCycleHalfEdges V) := disjoint_left.mpr fun _ h1 h2 ↦ by
    have h2' := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h
    · rcases mem_union.mp h with h | h <;> exact (mem_filter.mp h).2.2.1 h2'
    · exact (mem_deadHalfEdges.mp h).2.1 h2'
  have hc := card_le_card hsub
  rw [hall, card_union_of_disjoint hd3, card_union_of_disjoint hd2,
    card_union_of_disjoint hd1] at hc; omega

/-- Literals participating in some standard `2`-cycle of `V`. -/
noncomputable def stdTwoCycleLits (V : Finset (Fin n → ℤ)) : Finset (Lit n) := by
  classical exact (stdTwoCycles V).biUnion id

/-- Literals participating in some twin `2`-cycle of `V`. -/
noncomputable def twinTwoCycleLits (V : Finset (Fin n → ℤ)) : Finset (Lit n) := by
  classical exact (twinPairs V).biUnion fun t ↦ {(t.1, true), (t.1, false), (t.2.1, t.2.2)}

/-- Membership characterization for `stdTwoCycleLits`. -/
@[simp] theorem mem_stdTwoCycleLits {l : Lit n} :
    l ∈ stdTwoCycleLits V ↔ ∃ l', IsStdTwoCycle V l l' := by
  classical simp only [stdTwoCycleLits, mem_biUnion, mem_stdTwoCycles, id_eq]
  refine ⟨fun ⟨_, ⟨l₁, l₂, h, rfl⟩, hl⟩ ↦ ?_, fun ⟨l', h⟩ ↦ ⟨{l, l'}, ⟨l, l', h, rfl⟩, by simp⟩⟩
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl <;> [exact ⟨l₂, h⟩; exact ⟨l₁, isStdTwoCycle_symm h⟩]

/-- Membership characterization for `twinTwoCycleLits`. -/
@[simp] theorem mem_twinTwoCycleLits {l : Lit n} :
    l ∈ twinTwoCycleLits V ↔ ∃ a b : Fin n, ∃ sb : Bool, IsTwinTwoCycle V a b sb ∧
      (l = (a, true) ∨ l = (a, false) ∨ l = (b, sb)) := by
  classical simp only [twinTwoCycleLits, mem_biUnion, mem_twinPairs, mem_insert, mem_singleton]
  exact ⟨fun ⟨⟨a, b, sb⟩, h, hm⟩ ↦ ⟨a, b, sb, h, hm⟩,
    fun ⟨a, b, sb, h, hm⟩ ↦ ⟨(a, b, sb), h, hm⟩⟩

/-- Exact cardinality of `stdTwoCycleLits`. -/
theorem card_stdTwoCycleLits : (stdTwoCycleLits V).card = 2 * (stdTwoCycles V).card := by
  classical rw [stdTwoCycleLits, card_biUnion]
  · rw [sum_congr rfl (g := fun _ ↦ 2) fun e he ↦ by
      obtain ⟨_, _, h, rfl⟩ := mem_stdTwoCycles.mp he
      exact card_pair (fun h' ↦ h.1.fst_ne (congrArg Prod.fst h')),
      sum_const, smul_eq_mul, mul_comm]
  · intro e₁ h₁ e₂ h₂ hne
    exact disjoint_left.mpr fun l hl1 hl2 ↦ hne (stdTwoCycles_eq_of_mem h₁ h₂ hl1 hl2)

/-- Exact cardinality of `twinTwoCycleLits`. -/
theorem card_twinTwoCycleLits : (twinTwoCycleLits V).card = 3 * (twinPairs V).card := by
  classical rw [twinTwoCycleLits, card_biUnion]
  · rw [sum_congr rfl (g := fun _ ↦ 3) fun ⟨a, b, sb⟩ ht ↦ by
      have hab := (mem_twinPairs.mp ht).1
      rw [card_insert_of_notMem (by simp [hab]), card_pair (fun h ↦ hab (congrArg Prod.fst h))],
      sum_const, smul_eq_mul, mul_comm]
  · rintro ⟨a₁, b₁, s₁⟩ ht₁ ⟨a₂, b₂, s₂⟩ ht₂ hne
    have hw1 : IsTwinTwoCycle V a₁ b₁ s₁ := mem_twinPairs.mp ht₁
    have hw2 : IsTwinTwoCycle V a₂ b₂ s₂ := mem_twinPairs.mp ht₂
    exact disjoint_left.mpr fun l h1 h2 ↦ by
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;> simp only [Prod.mk.injEq] at h
      all_goals first | exact Bool.noConfusion h.2 | exact isTwinTwoCycle_fst_ne_snd hw1 hw2 h.1 |
        exact isTwinTwoCycle_fst_ne_snd hw2 hw1 h.1.symm |
        (obtain ⟨rfl, rfl⟩ :=
          isTwinTwoCycle_unique_of_fst hw1 (h.1 ▸ hw2); exact hne (by simp [h.1])) |
        (rcases h with ⟨rfl, rfl⟩
         exact hne (by rw [LitKind.star.inj (hw1.2.2.2.1.symm.trans hw2.2.2.2.1)]))

/-- Standard and twin `2`-cycle literals are disjoint. -/
theorem disjoint_std_twin_lits : Disjoint (stdTwoCycleLits V) (twinTwoCycleLits V) := by
  classical refine disjoint_left.mpr fun l h1 h2 ↦ ?_
  obtain ⟨_, hstd⟩ := mem_stdTwoCycleLits.mp h1
  obtain ⟨a, b, sb, htw, hm⟩ := mem_twinTwoCycleLits.mp h2
  rcases hm with rfl | rfl | rfl <;>
    [exact not_isStdTwoCycle_of_twin_fst htw hstd;
     exact not_isStdTwoCycle_of_twin_fst htw hstd;
     exact not_isStdTwoCycle_of_twin_snd htw hstd]

/-- Every standard or twin `2`-cycle literal is a star literal. -/
theorem twoCycleLits_subset_starLits :
    stdTwoCycleLits V ∪ twinTwoCycleLits V ⊆ starLits V := fun l hl ↦ by
  classical refine mem_starLits.mpr ?_
  rcases mem_union.mp hl with h1 | h2
  · obtain ⟨l', hstd⟩ := mem_stdTwoCycleLits.mp h1; exact ⟨l'.1, twoCycle_l hstd.1⟩
  · obtain ⟨a, b, sb, htw, hm⟩ := mem_twinTwoCycleLits.mp h2
    rcases hm with rfl | rfl | rfl <;>
      [exact ⟨b, htw.2.1⟩; exact ⟨b, htw.2.2.1⟩; exact ⟨a, htw.2.2.2.1⟩]

/-- Star literal budget consumed by standard and twin `2`-cycles. -/
theorem two_mul_c2_add_three_mul_ptw_le_s :
    2 * (stdTwoCycles V).card + 3 * (twinPairs V).card ≤ (starLits V).card := by
  rw [← card_stdTwoCycleLits, ← card_twinTwoCycleLits,
    ← card_union_of_disjoint disjoint_std_twin_lits]
  exact card_le_card twoCycleLits_subset_starLits

private noncomputable def stdVerts (V : Finset (Fin n → ℤ)) : Finset (Fin n) :=
  (stdTwoCycleLits V).image Prod.fst

private theorem stdVerts_card_add_degTwo :
    (stdVerts V).card + (degTwoStdVerts V).card = 2 * (stdTwoCycles V).card := by
  classical
  have hsub : degTwoStdVerts V ⊆ stdVerts V := fun b hb ↦
    mem_image.mpr ⟨(b, true), mem_stdTwoCycleLits.mpr (mem_degTwoStdVerts.mp hb).1, rfl⟩
  have hcard := card_eq_sum_card_fiberwise (s := stdTwoCycleLits V) (t := stdVerts V)
    (f := Prod.fst) (fun _ hl ↦ mem_image_of_mem Prod.fst hl)
  have hfib : ∀ b ∈ stdVerts V, ((stdTwoCycleLits V).filter fun l ↦ l.1 = b).card =
      1 + if b ∈ degTwoStdVerts V then 1 else 0 := fun b hb ↦ by
    obtain ⟨⟨a, s⟩, hl, rfl⟩ := mem_image.mp hb; have h1 := mem_stdTwoCycleLits.mp hl
    by_cases hdeg : a ∈ degTwoStdVerts V
    · simp only [hdeg, ↓reduceIte]; obtain ⟨ht, hf⟩ := mem_degTwoStdVerts.mp hdeg
      have heq : (stdTwoCycleLits V).filter (fun l ↦ l.1 = a) = {(a, true), (a, false)} := by
        ext ⟨x, sx⟩
        simp only [mem_filter, mem_stdTwoCycleLits, mem_insert, mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨_, rfl⟩ ↦ by cases sx <;> simp, fun h ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, rfl⟩⟩
      rw [heq, card_pair (fun h ↦ Bool.noConfusion (congrArg Prod.snd h))]
    · simp only [hdeg, ↓reduceIte, add_zero]
      have hneg : ¬ ∃ l', IsStdTwoCycle V (a, !s) l' := fun h2 ↦ hdeg (by
        rw [mem_degTwoStdVerts, isDegTwoStd_iff]; cases s <;> exact ⟨‹_›, ‹_›⟩)
      have heq : (stdTwoCycleLits V).filter (fun l ↦ l.1 = a) = {(a, s)} := by
        ext ⟨x, sx⟩; simp only [mem_filter, mem_stdTwoCycleLits, mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨hx, rfl⟩ ↦ ⟨rfl, by_contra fun hne ↦
          hneg ((show sx = !s by cases s <;> cases sx <;> simp_all) ▸ hx)⟩,
          fun ⟨rfl, rfl⟩ ↦ ⟨h1, rfl⟩⟩
      rw [heq, card_singleton]
  rw [card_stdTwoCycleLits] at hcard
  rw [hcard, sum_congr rfl hfib, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub, Nat.cast_id]

/-- The number of degree-`2` standard vertices is at most the number of standard `2`-cycles. -/
theorem degTwoStdVerts_card_le : (degTwoStdVerts V).card ≤ (stdTwoCycles V).card := by
  classical
  have h1 := card_le_card (show degTwoStdVerts V ⊆ stdVerts V from fun b hb ↦
    mem_image.mpr ⟨(b, true), mem_stdTwoCycleLits.mpr (mem_degTwoStdVerts.mp hb).1, rfl⟩)
  have h2 := stdVerts_card_add_degTwo (V := V); omega

/-- Without a standard `2`-cycle cycle, the degree-`2` count is strictly less than the edge count
whenever standard `2`-cycles exist. -/
theorem degTwoStdVerts_card_lt_of_acyclic (hAcyc : ¬ HasStdCycle V) :
    if (stdTwoCycles V).card = 0 then (degTwoStdVerts V).card = 0
    else (degTwoStdVerts V).card < (stdTwoCycles V).card := by
  classical
  have hle := degTwoStdVerts_card_le (V := V); split_ifs with hc0; · omega
  by_contra hge; have hst := stdVerts_card_add_degTwo (V := V)
  have hset : degTwoStdVerts V = stdVerts V := eq_of_subset_of_card_le (fun b hb ↦
    mem_image.mpr ⟨(b, true), mem_stdTwoCycleLits.mpr (mem_degTwoStdVerts.mp hb).1, rfl⟩) (by omega)
  refine hAcyc ⟨degTwoStdVerts V, card_pos.mp (by omega), fun a ha ↦ ?_⟩
  obtain ⟨⟨⟨c₁, s₁⟩, h1⟩, ⟨⟨c₂, s₂⟩, h2⟩⟩ := mem_degTwoStdVerts.mp ha
  exact ⟨c₁, c₂, s₁, s₂, hset ▸ mem_image.mpr ⟨(c₁, s₁), mem_stdTwoCycleLits.mpr
    ⟨(a, true), isStdTwoCycle_symm h1⟩, rfl⟩, hset ▸ mem_image.mpr ⟨(c₂, s₂),
    mem_stdTwoCycleLits.mpr ⟨(a, false), isStdTwoCycle_symm h2⟩, rfl⟩,
    fun h ↦ by subst h; exact h1.2.1 (by simpa [litNeg_def] using twoCycle_l h2.1), h1, h2⟩

private theorem card_twinPairs_fst : ((twinPairs V).image Prod.fst).card = (twinPairs V).card := by
  rw [card_image_iff]; rintro ⟨a₁, b₁, s₁⟩ hp₁ ⟨a₂, b₂, s₂⟩ hp₂ heq; simp only at heq; subst heq
  have h1 : IsTwinTwoCycle V a₁ b₁ s₁ := mem_twinPairs.mp hp₁
  have h2 : IsTwinTwoCycle V a₁ b₂ s₂ := mem_twinPairs.mp hp₂
  obtain ⟨rfl, rfl⟩ := isTwinTwoCycle_unique_of_fst h1 h2; rfl

/-- Vertex count bound `2 c₂ - d₂ + p_tw ≤ n` for standard and twin `2`-cycles. -/
theorem vert_count_bound :
    2 * (stdTwoCycles V).card - (degTwoStdVerts V).card + (twinPairs V).card ≤ n := by
  classical
  have hdisj : Disjoint (stdVerts V) ((twinPairs V).image Prod.fst) :=
    disjoint_left.mpr fun a h1 h2 ↦ by
      obtain ⟨⟨x, sx⟩, hl, rfl⟩ := mem_image.mp h1
      obtain ⟨⟨a', b', sb'⟩, ht, heq⟩ := mem_image.mp h2; simp only at heq; subst heq
      obtain ⟨_, hstd⟩ := mem_stdTwoCycleLits.mp hl
      exact not_isStdTwoCycle_of_twin_fst (mem_twinPairs.mp ht) hstd
  have hle : (stdVerts V).card + ((twinPairs V).image Prod.fst).card ≤ n := by
    rw [← card_union_of_disjoint hdisj]; exact (card_le_univ _).trans (by simp)
  rw [card_twinPairs_fst] at hle; have hs := stdVerts_card_add_degTwo (V := V); omega

/-- Any family with at least one twin `2`-cycle satisfies `|twinPairs V| + 1 ≤ n`. -/
theorem twinPairs_card_add_one_le (htw : (twinPairs V).Nonempty) :
    (twinPairs V).card + 1 ≤ n := by
  obtain ⟨⟨a₀, b₀, s₀⟩, ht₀⟩ := htw
  have hb0 : b₀ ∉ (twinPairs V).image Prod.fst := fun hm ↦ by
    obtain ⟨⟨a₁, b₁, s₁⟩, ht₁, heq⟩ := mem_image.mp hm; simp only at heq; subst heq
    exact isTwinTwoCycle_fst_ne_snd (mem_twinPairs.mp ht₁) (mem_twinPairs.mp ht₀) rfl
  have hle : (insert b₀ ((twinPairs V).image Prod.fst)).card ≤ n := (card_le_univ _).trans (by simp)
  rw [card_insert_of_notMem hb0, card_twinPairs_fst] at hle; omega

/-! ## Half-Edge Capacities and Vector Classification -/

private theorem card_starHalfEdge_vecs_le_one (hV : IsCKRFamily V) {p : Lit n × Lit n}
    (hp : p ∈ starHalfEdges V) :
    (V.filter fun v ↦ v ∈ litVecs V p.1 ∧ v ∈ litVecs V p.2).card ≤ 1 := by
  classical
  obtain ⟨hk1, hnot2, _, c, hk2⟩ := (mem_filter.mp hp).2
  have h12 : p.1.1 ≠ p.2.1 := (litKind_star_mem_vecSupp hk1).1.symm
  have hc1 : c ≠ p.1.1 := fun h ↦ hnot2 (mkTwoCycle hk1 (h ▸ hk2))
  refine (card_le_card fun v hv ↦ ?_).trans
    (card_filter_vecSupp_eq_and_two_coords_le_one hV {p.1.1, p.2.1, c} h12
      (by simp) (by simp) (litSign p.1.2) (litSign p.2.2))
  simp only [mem_filter, mem_litVecs] at hv ⊢
  exact ⟨hv.1, finset_eq_triple_aux (card_vecSupp_eq_three hV hv.1) h12 hc1.symm
    (litKind_star_mem_vecSupp hk2).1.symm (mem_vecSupp.mpr (hv.2.1.2 ▸ litSign_ne_zero _))
    (mem_vecSupp.mpr (hv.2.2.2 ▸ litSign_ne_zero _))
    ((litKind_star_mem_vecSupp hk2).2 v (mem_litVecs.mpr hv.2.2)), hv.2.1.2, hv.2.2.2⟩

private theorem card_triHalfEdge_vecs_le_two (hV : IsCKRFamily V) {p : Lit n × Lit n}
    (hp : p ∈ triHalfEdges V) :
    (V.filter fun v ↦ v ∈ litVecs V p.1 ∧ v ∈ litVecs V p.2).card ≤ 2 := by
  classical
  obtain ⟨hk1, _, ⟨v₀, hv₀⟩, T, hk2⟩ := (mem_filter.mp hp).2
  rw [mem_filter] at hv₀; obtain ⟨hT3, _, hTeq, _, _⟩ := litKind_triangle_spec hV hk2
  have h12 : p.1.1 ≠ p.2.1 := (litKind_star_mem_vecSupp hk1).1.symm
  have hp1T : p.1.1 ∈ T := (mem_powersetCard.mp (hTeq ▸ mem_litEdges.mpr
    ⟨v₀, mem_litVecs.mpr ⟨hv₀.1, hv₀.2.2⟩, rfl⟩)).1
    (mem_erase.mpr ⟨h12, mem_vecSupp.mpr (hv₀.2.1 ▸ litSign_ne_zero _)⟩)
  let g : Fin n → Finset (Fin n) := fun x ↦ {p.1.1, p.2.1, x}
  have h := card_le_mul_aux (s := V.filter fun v ↦ v ∈ litVecs V p.1 ∧ v ∈ litVecs V p.2)
    (t := (T.erase p.1.1).image g) vecSupp (k := 1)
    (fun v hv ↦ by
      simp only [mem_filter, mem_litVecs] at hv
      obtain ⟨x, hx1, hx2, hxv, hsupp⟩ := exists_third_aux (card_vecSupp_eq_three hV hv.1) h12
        (mem_vecSupp.mpr (hv.2.1.2 ▸ litSign_ne_zero _))
        (mem_vecSupp.mpr (hv.2.2.2 ▸ litSign_ne_zero _))
      exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hx1, (mem_powersetCard.mp (hTeq ▸ mem_litEdges.mpr
        ⟨v, mem_litVecs.mpr hv.2.2, rfl⟩)).1 (mem_erase.mpr ⟨hx2, hxv⟩)⟩, hsupp.symm⟩)
    (fun S hS ↦ by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hS
      exact (card_le_card fun v hv ↦ by
        simp only [mem_filter, mem_litVecs] at hv ⊢
        exact ⟨hv.1.1, hv.2, hv.1.2.1.2, hv.1.2.2.2⟩).trans
        (card_filter_vecSupp_eq_and_two_coords_le_one hV (g x) h12
          (by simp [g]) (by simp [g]) (litSign p.1.2) (litSign p.2.2)))
  exact h.trans (by simpa using card_image_le.trans (by rw [card_erase_of_mem hp1T, hT3] :
    (T.erase p.1.1).card ≤ 2))

/-- The finset of signed literals appearing in a vector `v`. -/
def vecLits (v : Fin n → ℤ) : Finset (Lit n) :=
  (vecSupp v).image fun i ↦ (i, decide (v i = 1))

/-- For a vector `v ∈ V` in a CKR family, `l ∈ vecLits v` iff `v ∈ litVecs V l`. -/
theorem mem_vecLits_iff (hV : IsCKRFamily V) {v : Fin n → ℤ} (hv : v ∈ V) {l : Lit n} :
    l ∈ vecLits v ↔ v ∈ litVecs V l := by
  simp only [vecLits, mem_image, mem_vecSupp, mem_litVecs]
  exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ ⟨hv, by
    rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv) (mem_vecSupp.mpr hi) with
      h | h <;> simp [h]⟩, fun ⟨_, hvl⟩ ↦ ⟨l.1, hvl ▸ litSign_ne_zero l.2, by
    rcases l with ⟨i, b⟩; cases b <;> simp [hvl]⟩⟩

/-- Every vector in a CKR family contains exactly `3` signed literals. -/
theorem card_vecLits_eq_three (hV : IsCKRFamily V) {v : Fin n → ℤ} (hv : v ∈ V) :
    (vecLits v).card = 3 := by
  rw [vecLits, card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
    card_vecSupp_eq_three hV hv]

/-- Every support coordinate of a vector in a CKR family yields a signed literal containing it. -/
theorem exists_lit_of_mem_vecSupp (hV : IsCKRFamily V) {v : Fin n → ℤ} (hv : v ∈ V)
    {i : Fin n} (hi : i ∈ vecSupp v) : ∃ s : Bool, v ∈ litVecs V (i, s) := by
  rcases val_eq_one_or_neg_one_of_mem_vecSupp (hV.isTernarySeq hv) hi with h | h
  · exact ⟨true, mem_litVecs.mpr ⟨hv, by simpa⟩⟩
  · exact ⟨false, mem_litVecs.mpr ⟨hv, by simpa⟩⟩

/-- Two literals on the same coordinate containing the same vector must be equal. -/
theorem lit_eq_of_mem_litVecs_fst_eq {v : Fin n → ℤ} {l₁ l₂ : Lit n}
    (h1 : v ∈ litVecs V l₁) (h2 : v ∈ litVecs V l₂) (hfst : l₁.1 = l₂.1) : l₁ = l₂ := by
  rcases l₁ with ⟨a, s₁⟩; rcases l₂ with ⟨b, s₂⟩; simp only at hfst; subst hfst
  exact Prod.ext rfl (litSign_inj.mp ((mem_litVecs.mp h1).2.symm.trans (mem_litVecs.mp h2).2))

/-- Literal `l₃` is the unique non-`2`-cycle third literal of a `2`-cycle vector `v`. -/
@[expose] def IsThirdLit (V : Finset (Fin n → ℤ)) (v : Fin n → ℤ) (l₃ : Lit n) : Prop :=
  v ∈ litVecs V l₃ ∧ ¬ ∃ l', v ∈ litVecs V l' ∧ IsTwoCycle V l₃ l'

/-- Characterization of `IsThirdLit`. -/
theorem isThirdLit_iff {v : Fin n → ℤ} {l₃ : Lit n} :
    IsThirdLit V v l₃ ↔ v ∈ litVecs V l₃ ∧ ¬ ∃ l', v ∈ litVecs V l' ∧ IsTwoCycle V l₃ l' := by
  unfold IsThirdLit; exact Iff.rfl

/-- Every `2`-cycle vector has literal set `{l₁, l₂, l₃}` where `(l₁, l₂)` is a `2`-cycle and `l₃`
is its unique third literal. -/
theorem twoCycleVec_spec (hV : IsCKRFamily V) {v : Fin n → ℤ} (hv : v ∈ twoCycleVecs V) :
    ∃ l₁ l₂ l₃ : Lit n, IsTwoCycle V l₁ l₂ ∧ l₃ ≠ l₁ ∧ l₃ ≠ l₂ ∧ vecLits v = {l₁, l₂, l₃} ∧
      (∀ l, IsThirdLit V v l ↔ l = l₃) := by
  obtain ⟨hvV, l₁, l₂, h1, h2, hcyc⟩ := mem_twoCycleVecs.mp hv
  obtain ⟨l₃, h31, h32, h3v, htri⟩ := exists_third_aux (card_vecLits_eq_three hV hvV)
    (fun h ↦ hcyc.fst_ne (congrArg Prod.fst h))
    ((mem_vecLits_iff hV hvV).mpr h1) ((mem_vecLits_iff hV hvV).mpr h2)
  have h3m : v ∈ litVecs V l₃ := (mem_vecLits_iff hV hvV).mp h3v
  refine ⟨l₁, l₂, l₃, hcyc, h31, h32, htri, fun l ↦ ⟨fun ⟨hl, hnot⟩ ↦ ?_, ?_⟩⟩
  · have hl' := (mem_vecLits_iff hV hvV).mpr hl; rw [htri] at hl'
    simp only [mem_insert, mem_singleton] at hl'
    rcases hl' with rfl | rfl | rfl
    · exact absurd ⟨l₂, h2, hcyc⟩ hnot
    · exact absurd ⟨l₁, h1, hcyc.symm⟩ hnot
    · rfl
  · rintro rfl; refine ⟨h3m, fun ⟨l', hl', h2'⟩ ↦ ?_⟩
    have hl'' := (mem_vecLits_iff hV hvV).mpr hl'; rw [htri] at hl''
    simp only [mem_insert, mem_singleton] at hl''
    rcases hl'' with rfl | rfl | rfl
    · exact h32 (lit_eq_of_mem_litVecs_fst_eq h3m h2
        (LitKind.star.inj ((twoCycle_r h2').symm.trans (twoCycle_l hcyc))))
    · exact h31 (lit_eq_of_mem_litVecs_fst_eq h3m h1
        (LitKind.star.inj ((twoCycle_r h2').symm.trans (twoCycle_r hcyc))))
    · exact h2'.fst_ne rfl

/-- Three-way classification of `2`-cycle vectors according to their third literal:
`2` for triangle (`y₃`), `0` for a `2`-cycle star (`x₁_in`), `1` for an external star (`x₁_out`). -/
noncomputable def twoCycClass (V : Finset (Fin n → ℤ)) (v : Fin n → ℤ) : Fin 3 := by
  classical
  exact if ∃ l₃, IsThirdLit V v l₃ ∧ ∃ T, litKind V l₃ = .triangle T then 2
    else if ∃ l₃, IsThirdLit V v l₃ ∧ ∃ l', IsTwoCycle V l₃ l' then 0 else 1

/-- Characterization of class `2` (`y₃`-vectors) under `twoCycClass`. -/
@[simp] theorem twoCycClass_eq_two_iff {v : Fin n → ℤ} :
    twoCycClass V v = 2 ↔ ∃ l₃, IsThirdLit V v l₃ ∧ ∃ T, litKind V l₃ = .triangle T := by
  classical
  simp only [twoCycClass]
  split_ifs with h1 h2
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1
  · exact iff_of_false (by decide) h1

/-- Five-way classification of non-`2`-cycle vectors by their star-literal count and internal
star half-edges (`x₃`, `y₁`, `y₂`, `z₂`, `z₃`). -/
noncomputable def remClass (V : Finset (Fin n → ℤ)) (v : Fin n → ℤ) : Fin 5 := by
  classical
  let k := ((vecLits v).filter (· ∈ starLits V)).card
  exact if k = 3 then 0 else if k = 2 then
    if ∃ l₁ ∈ vecLits v, ∃ l₂ ∈ vecLits v, (l₁, l₂) ∈ starHalfEdges V then 1 else 2
  else if k = 1 then 3 else 4

/-- The `i`-th part of `twoCycleVecs V` under `twoCycClass`. -/
noncomputable def tcPart (V : Finset (Fin n → ℤ)) (i : Fin 3) : Finset (Fin n → ℤ) := by
  classical exact (twoCycleVecs V).filter fun v ↦ twoCycClass V v = i

/-- Membership characterization for `tcPart`. -/
@[simp] theorem mem_tcPart {i : Fin 3} {v : Fin n → ℤ} :
    v ∈ tcPart V i ↔ v ∈ twoCycleVecs V ∧ twoCycClass V v = i := by
  classical simp [tcPart]

/-- The `i`-th part of `V \ twoCycleVecs V` under `remClass`. -/
noncomputable def remPart (V : Finset (Fin n → ℤ)) (i : Fin 5) : Finset (Fin n → ℤ) := by
  classical exact (V \ twoCycleVecs V).filter fun v ↦ remClass V v = i

/-- Membership characterization for `remPart`. -/
@[simp] theorem mem_remPart {i : Fin 5} {v : Fin n → ℤ} :
    v ∈ remPart V i ↔ v ∈ V \ twoCycleVecs V ∧ remClass V v = i := by
  classical simp [remPart]

/-- Specification of the five non-`2`-cycle vector classes defined by `remClass`. -/
theorem remClass_spec (hV : IsCKRFamily V) {v : Fin n → ℤ} (hv : v ∈ V) :
    (remClass V v = 0 → ((vecLits v).filter (· ∈ starLits V)).card = 3) ∧
    (remClass V v = 1 → ((vecLits v).filter (· ∈ starLits V)).card = 2 ∧
      ∃ l₁ ∈ vecLits v, ∃ l₂ ∈ vecLits v, (l₁, l₂) ∈ starHalfEdges V) ∧
    (remClass V v = 2 → ((vecLits v).filter (· ∈ starLits V)).card = 2 ∧
      ¬ ∃ l₁ ∈ vecLits v, ∃ l₂ ∈ vecLits v, (l₁, l₂) ∈ starHalfEdges V) ∧
    (remClass V v = 3 → ((vecLits v).filter (· ∈ starLits V)).card = 1) ∧
    (remClass V v = 4 → ((vecLits v).filter (· ∈ starLits V)).card = 0) := by
  classical
  have hle : ((vecLits v).filter (· ∈ starLits V)).card ≤ 3 :=
    (card_filter_le _ _).trans (le_of_eq (card_vecLits_eq_three hV hv))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; simp only [remClass] at h; split_ifs at h) <;>
    first | exact absurd h (by decide) | exact ⟨‹_›, ‹_›⟩ | assumption | omega

/-- Partition of `|twoCycleVecs V|` into the three `tcPart` classes. -/
theorem card_twoCycleVecs_eq :
    (twoCycleVecs V).card = (tcPart V 0).card + (tcPart V 1).card + (tcPart V 2).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := twoCycClass V) (t := univ) (fun _ _ ↦ mem_univ _),
    Fin.sum_univ_three]; rfl

/-- Partition of `|V|` into the three `tcPart` and five `remPart` classes. -/
theorem card_V_eq :
    V.card = (tcPart V 0).card + (tcPart V 1).card + (tcPart V 2).card +
      (remPart V 0).card + (remPart V 1).card + (remPart V 2).card +
      (remPart V 3).card + (remPart V 4).card := by
  classical
  have h1 := card_sdiff_add_card_eq_card (show twoCycleVecs V ⊆ V from
    fun v hv ↦ (mem_twoCycleVecs.mp hv).1)
  have h2 : (V \ twoCycleVecs V).card = (remPart V 0).card + (remPart V 1).card +
      (remPart V 2).card + (remPart V 3).card + (remPart V 4).card := by
    rw [card_eq_sum_card_fiberwise (f := remClass V) (t := univ) (fun _ _ ↦ mem_univ _),
      Fin.sum_univ_five]; rfl
  rw [h2, card_twoCycleVecs_eq] at h1; omega

/-- Weighted lower bound on a sum over `V \ twoCycleVecs V` split across the five `remPart`
classes. -/
theorem sum_weighted_remPart (f : (Fin n → ℤ) → ℕ) (b0 b1 b2 b3 b4 : ℕ)
    (hr0 : ∀ v ∈ remPart V 0, b0 ≤ f v) (hr1 : ∀ v ∈ remPart V 1, b1 ≤ f v)
    (hr2 : ∀ v ∈ remPart V 2, b2 ≤ f v) (hr3 : ∀ v ∈ remPart V 3, b3 ≤ f v)
    (hr4 : ∀ v ∈ remPart V 4, b4 ≤ f v) :
    b0 * (remPart V 0).card + b1 * (remPart V 1).card + b2 * (remPart V 2).card +
      b3 * (remPart V 3).card + b4 * (remPart V 4).card ≤ ∑ v ∈ V \ twoCycleVecs V, f v := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := remClass V) (t := (univ : Finset (Fin 5)))
    (fun _ _ ↦ mem_univ _), Fin.sum_univ_five]
  have hb : ∀ (i : Fin 5) (c : ℕ), (∀ v ∈ remPart V i, c ≤ f v) →
      c * (remPart V i).card ≤ ∑ v ∈ remPart V i, f v := fun i c hc ↦
    (by simp [mul_comm] : c * (remPart V i).card = ∑ _v ∈ remPart V i, c) ▸ sum_le_sum hc
  have s0 := hb 0 b0 hr0; have s1 := hb 1 b1 hr1; have s2 := hb 2 b2 hr2
  have s3 := hb 3 b3 hr3; have s4 := hb 4 b4 hr4
  change _ ≤ ∑ v ∈ remPart V 0, f v + ∑ v ∈ remPart V 1, f v + ∑ v ∈ remPart V 2, f v +
    ∑ v ∈ remPart V 3, f v + ∑ v ∈ remPart V 4, f v; omega

private theorem sum_weighted_V (f : (Fin n → ℤ) → ℕ) (a0 a1 b0 b1 b2 b3 b4 : ℕ)
    (ht0 : ∀ v ∈ tcPart V 0, a0 ≤ f v) (ht1 : ∀ v ∈ tcPart V 1, a1 ≤ f v)
    (hr0 : ∀ v ∈ remPart V 0, b0 ≤ f v) (hr1 : ∀ v ∈ remPart V 1, b1 ≤ f v)
    (hr2 : ∀ v ∈ remPart V 2, b2 ≤ f v) (hr3 : ∀ v ∈ remPart V 3, b3 ≤ f v)
    (hr4 : ∀ v ∈ remPart V 4, b4 ≤ f v) :
    a0 * (tcPart V 0).card + a1 * (tcPart V 1).card + b0 * (remPart V 0).card +
      b1 * (remPart V 1).card + b2 * (remPart V 2).card + b3 * (remPart V 3).card +
      b4 * (remPart V 4).card ≤ ∑ v ∈ V, f v := by
  classical
  have hsub : twoCycleVecs V ⊆ V := fun v hv ↦ (mem_twoCycleVecs.mp hv).1
  rw [← sum_sdiff hsub]
  have htc : a0 * (tcPart V 0).card + a1 * (tcPart V 1).card ≤ ∑ v ∈ twoCycleVecs V, f v := by
    rw [← sum_fiberwise_of_maps_to (g := twoCycClass V) (t := (univ : Finset (Fin 3)))
      (fun _ _ ↦ mem_univ _), Fin.sum_univ_three]
    have s0 : a0 * (tcPart V 0).card ≤ ∑ v ∈ tcPart V 0, f v :=
      (by simp [mul_comm] : a0 * (tcPart V 0).card = ∑ _v ∈ tcPart V 0, a0) ▸ sum_le_sum ht0
    have s1 : a1 * (tcPart V 1).card ≤ ∑ v ∈ tcPart V 1, f v :=
      (by simp [mul_comm] : a1 * (tcPart V 1).card = ∑ _v ∈ tcPart V 1, a1) ▸ sum_le_sum ht1
    change _ ≤ ∑ v ∈ tcPart V 0, f v + ∑ v ∈ tcPart V 1, f v + ∑ v ∈ tcPart V 2, f v; omega
  have hrm := sum_weighted_remPart f b0 b1 b2 b3 b4 hr0 hr1 hr2 hr3 hr4
  omega

private theorem halfEdge_of_star_in_vec (hV : IsCKRFamily V) {v : Fin n → ℤ} (hv : v ∈ V)
    {l : Lit n} (hl : v ∈ litVecs V l) {c : Fin n} (hk : litKind V l = .star c) :
    ∃ l' ∈ vecLits v, l'.1 = c ∧ litKind V l = .star l'.1 := by
  obtain ⟨s, hs⟩ := exists_lit_of_mem_vecSupp hV hv ((litKind_star_mem_vecSupp hk).2 v hl)
  exact ⟨(c, s), (mem_vecLits_iff hV hv).mpr hs, rfl, hk⟩

private theorem tcPart_starHE (hV : IsCKRFamily V) {i : Fin 3} (hi : i ≠ 2) {v : Fin n → ℤ}
    (hv : v ∈ tcPart V i) : ∃ l₃ l' : Lit n, IsThirdLit V v l₃ ∧ v ∈ litVecs V l' ∧
      (l₃, l') ∈ starHalfEdges V := by
  classical
  obtain ⟨hv2, hcl⟩ := mem_filter.mp hv; have hvV := (mem_twoCycleVecs.mp hv2).1
  obtain ⟨l₁, l₂, l₃, hcyc, _, _, htri, huniq⟩ := twoCycleVec_spec hV hv2
  have h3t : IsThirdLit V v l₃ := (huniq l₃).mpr rfl
  have hstar : ∃ c, litKind V l₃ = .star c := by
    cases hk : litKind V l₃ with
    | empty => exact absurd ((litKind_empty_iff hV).mp hk) (ne_empty_iff_nonempty.mpr ⟨v, h3t.1⟩)
    | star c => exact ⟨c, rfl⟩
    | triangle T => exact absurd (by
        simp only [twoCycClass, show ∃ l, IsThirdLit V v l ∧ ∃ T', litKind V l = .triangle T' from
          ⟨l₃, h3t, T, hk⟩, ↓reduceIte] at hcl; exact hcl.symm) hi
  obtain ⟨c, hc⟩ := hstar; obtain ⟨l', hl', rfl, hk⟩ := halfEdge_of_star_in_vec hV hvV h3t.1 hc
  have hl'm := (mem_vecLits_iff hV hvV).mp hl'
  have hl's : ∃ c', litKind V l' = .star c' := by
    rw [htri] at hl'; simp only [mem_insert, mem_singleton] at hl'
    rcases hl' with rfl | rfl | rfl
    · exact ⟨l₂.1, twoCycle_l hcyc⟩
    · exact ⟨l₁.1, twoCycle_r hcyc⟩
    · exact absurd rfl (litKind_star_mem_vecSupp hk).1
  exact ⟨l₃, l', h3t, hl'm, mem_filter.mpr ⟨mem_univ _, hk, fun h2 ↦ h3t.2 ⟨l', hl'm, h2⟩,
    ⟨v, mem_filter.mpr ⟨hvV, (mem_litVecs.mp h3t.1).2, (mem_litVecs.mp hl'm).2⟩⟩, hl's⟩⟩

/-- Star-target half-edge capacity bound `x₁_in + x₁_out + 3 x₃ + y₁ ≤ G`. -/
theorem bound_G (hV : IsCKRFamily V) :
    (tcPart V 0).card + (tcPart V 1).card + 3 * (remPart V 0).card + (remPart V 1).card ≤
      (starHalfEdges V).card := by
  classical
  let P : (Fin n → ℤ) → Lit n × Lit n → Prop := fun v p ↦ v ∈ litVecs V p.1 ∧ v ∈ litVecs V p.2
  have htop : ∑ v ∈ V, ((starHalfEdges V).filter (P v)).card ≤ (starHalfEdges V).card := by
    rw [double_count]
    exact (sum_le_sum fun p hp ↦ card_starHalfEdge_vecs_le_one hV hp).trans (by simp)
  have hsum := sum_weighted_V (V := V) (fun v ↦ ((starHalfEdges V).filter (P v)).card)
    1 1 3 1 0 0 0
    (fun v hv ↦ by obtain ⟨l₃, l', h3, h', hhe⟩ := tcPart_starHE hV (by decide) hv
                   exact card_pos.mpr ⟨(l₃, l'), mem_filter.mpr ⟨hhe, h3.1, h'⟩⟩)
    (fun v hv ↦ by obtain ⟨l₃, l', h3, h', hhe⟩ := tcPart_starHE hV (by decide) hv
                   exact card_pos.mpr ⟨(l₃, l'), mem_filter.mpr ⟨hhe, h3.1, h'⟩⟩)
    (fun v hv ↦ by
      obtain ⟨hvr, hcl⟩ := mem_filter.mp hv; obtain ⟨hvV, hnot2v⟩ := mem_sdiff.mp hvr
      have hk3 := (remClass_spec hV hvV).1 hcl
      have hall : ∀ l ∈ vecLits v, l ∈ starLits V := fun l hl ↦ (mem_filter.mp
        ((eq_of_subset_of_card_le (filter_subset (· ∈ starLits V) (vecLits v))
          (by rw [hk3, card_vecLits_eq_three hV hvV])) ▸ hl)).2
      have hsub : vecLits v ⊆ ((starHalfEdges V).filter (P v)).image Prod.fst := fun l hl ↦ by
        obtain ⟨c, hc⟩ := (mem_filter.mp (hall l hl)).2; have hlm := (mem_vecLits_iff hV hvV).mp hl
        obtain ⟨l', hl', rfl, hk⟩ := halfEdge_of_star_in_vec hV hvV hlm hc
        have hl'm := (mem_vecLits_iff hV hvV).mp hl'
        exact mem_image.mpr ⟨(l, l'), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hk,
          fun h2 ↦ hnot2v (mem_twoCycleVecs.mpr ⟨hvV, l, l', hlm, hl'm, h2⟩),
          ⟨v, mem_filter.mpr ⟨hvV, (mem_litVecs.mp hlm).2, (mem_litVecs.mp hl'm).2⟩⟩,
          (mem_filter.mp (hall l' hl')).2⟩, hlm, hl'm⟩, rfl⟩
      calc 3 = (vecLits v).card := (card_vecLits_eq_three hV hvV).symm
        _ ≤ _ := (card_le_card hsub).trans card_image_le)
    (fun v hv ↦ by
      obtain ⟨hvr, hcl⟩ := mem_filter.mp hv; have hvV := (mem_sdiff.mp hvr).1
      obtain ⟨_, l₁, h1, l₂, h2, hhe⟩ := (remClass_spec hV hvV).2.1 hcl
      exact card_pos.mpr ⟨(l₁, l₂), mem_filter.mpr
        ⟨hhe, (mem_vecLits_iff hV hvV).mp h1, (mem_vecLits_iff hV hvV).mp h2⟩⟩)
    (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ Nat.zero_le _)
  omega

/-- Triangle-target half-edge capacity bound `z₂ + 2 y₂ ≤ 2 H`. -/
theorem bound_H (hV : IsCKRFamily V) :
    (remPart V 3).card + 2 * (remPart V 2).card ≤ 2 * (triHalfEdges V).card := by
  classical
  let P : (Fin n → ℤ) → Lit n × Lit n → Prop := fun v p ↦ v ∈ litVecs V p.1 ∧ v ∈ litVecs V p.2
  have htop : ∑ v ∈ V, ((triHalfEdges V).filter (P v)).card ≤ 2 * (triHalfEdges V).card := by
    rw [double_count]
    exact (sum_le_sum fun p hp ↦ card_triHalfEdge_vecs_le_two hV hp).trans (by simp [mul_comm])
  have hstar_tri : ∀ v ∈ V \ twoCycleVecs V,
      (¬ ∃ l₁ ∈ vecLits v, ∃ l₂ ∈ vecLits v, (l₁, l₂) ∈ starHalfEdges V) →
      ((vecLits v).filter (· ∈ starLits V)).card ≤ ((triHalfEdges V).filter (P v)).card := by
    intro v hv hno; obtain ⟨hvV, hnot2v⟩ := mem_sdiff.mp hv
    have hsub : (vecLits v).filter (· ∈ starLits V) ⊆
        ((triHalfEdges V).filter (P v)).image Prod.fst := fun l hl ↦ by
      obtain ⟨hlv, hls⟩ := mem_filter.mp hl; obtain ⟨c, hc⟩ := (mem_filter.mp hls).2
      have hlm := (mem_vecLits_iff hV hvV).mp hlv
      obtain ⟨l', hl', rfl, hk⟩ := halfEdge_of_star_in_vec hV hvV hlm hc
      have hl'm := (mem_vecLits_iff hV hvV).mp hl'
      have hnot2 : ¬ IsTwoCycle V l l' := fun h2 ↦
        hnot2v (mem_twoCycleVecs.mpr ⟨hvV, l, l', hlm, hl'm, h2⟩)
      have hne : (V.filter fun w ↦ w l.1 = litSign l.2 ∧ w l'.1 = litSign l'.2).Nonempty :=
        ⟨v, mem_filter.mpr ⟨hvV, (mem_litVecs.mp hlm).2, (mem_litVecs.mp hl'm).2⟩⟩
      cases hk' : litKind V l' with
      | empty => exact absurd ((litKind_empty_iff hV).mp hk') (ne_empty_iff_nonempty.mpr ⟨v, hl'm⟩)
      | star c' => exact absurd ⟨l, hlv, l', hl',
          mem_filter.mpr ⟨mem_univ _, hk, hnot2, hne, c', hk'⟩⟩ hno
      | triangle T => exact mem_image.mpr ⟨(l, l'), mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hk, hnot2, hne, T, hk'⟩, hlm, hl'm⟩, rfl⟩
    exact (card_le_card hsub).trans card_image_le
  have hsum := sum_weighted_V (V := V) (fun v ↦ ((triHalfEdges V).filter (P v)).card)
    0 0 0 0 2 1 0 (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ Nat.zero_le _)
    (fun _ _ ↦ Nat.zero_le _)
    (fun v hv ↦ by
      obtain ⟨hvr, hcl⟩ := mem_filter.mp hv
      obtain ⟨hk2, hno⟩ := (remClass_spec hV (mem_sdiff.mp hvr).1).2.2.1 hcl
      exact hk2 ▸ hstar_tri v hvr hno)
    (fun v hv ↦ by
      obtain ⟨hvr, hcl⟩ := mem_filter.mp hv
      have hk1 := (remClass_spec hV (mem_sdiff.mp hvr).1).2.2.2.1 hcl
      refine hk1 ▸ hstar_tri v hvr fun ⟨l₁, h1, l₂, h2, hhe⟩ ↦ ?_
      obtain ⟨hk, _, _, c, hc⟩ := (mem_filter.mp hhe).2
      have hne : l₁ ≠ l₂ := fun h ↦ (litKind_star_mem_vecSupp hk).1 (congrArg Prod.fst h).symm
      have h2le := (card_pair hne).symm.trans_le (card_le_card (show ({l₁, l₂} : Finset (Lit n)) ⊆
          (vecLits v).filter (· ∈ starLits V) from fun x hx ↦ by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨h1, mem_filter.mpr ⟨mem_univ _, l₂.1, hk⟩⟩
        · exact mem_filter.mpr ⟨h2, mem_filter.mpr ⟨mem_univ _, c, hc⟩⟩))
      omega)
    (fun _ _ ↦ Nat.zero_le _)
  omega

/-- Capacity bound on `2`-cycle vectors: `|twoCycleVecs V| ≤ (c₂ + 2 p_tw) (n - 2)`. -/
theorem bound_twoCycleVecs_cap (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V) :
    (twoCycleVecs V).card ≤ ((stdTwoCycles V).card + 2 * (twinPairs V).card) * (n - 2) := by
  classical
  set U := stdTwoCycles V ∪ (twinPairs V).biUnion fun t ↦
    ({{(t.1, true), (t.2.1, t.2.2)}, {(t.1, false), (t.2.1, t.2.2)}} : Finset (Finset (Lit n)))
  have hUcard : U.card ≤ (stdTwoCycles V).card + 2 * (twinPairs V).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans
      ((sum_le_sum fun _ _ ↦ card_le_two).trans (by simp [mul_comm]))) _)
  have hcov : twoCycleVecs V ⊆ U.biUnion fun e ↦ V.filter fun v ↦ ∀ l ∈ e, v ∈ litVecs V l :=
    fun v hv ↦ by
      obtain ⟨hvV, l₁, l₂, h1, h2, hcyc⟩ := mem_twoCycleVecs.mp hv
      refine mem_biUnion.mpr ⟨{l₁, l₂}, ?_, mem_filter.mpr ⟨hvV, fun l hl ↦ by
        simp only [mem_insert, mem_singleton] at hl; rcases hl with rfl | rfl <;> assumption⟩⟩
      simp only [U, mem_union, mem_stdTwoCycles, mem_biUnion, mem_twinPairs, mem_insert,
        mem_singleton]
      rcases twoCycle_cases hV hNoPair hcyc with hstd | htw1 | htw2
      · exact Or.inl ⟨l₁, l₂, hstd, rfl⟩
      · right; refine ⟨(l₁.1, l₂.1, l₂.2), htw1, ?_⟩; rcases l₁ with ⟨a, s⟩; cases s <;> simp
      · right; refine ⟨(l₂.1, l₁.1, l₁.2), htw2, ?_⟩
        rcases l₂ with ⟨b, s⟩; cases s <;> simp [pair_comm]
  have hfib : ∀ e ∈ U, (V.filter fun v ↦ ∀ l ∈ e, v ∈ litVecs V l).card ≤ n - 2 := fun e he ↦ by
    have hex : ∃ l₁ l₂, IsTwoCycle V l₁ l₂ ∧ e = {l₁, l₂} := by
      simp only [U, mem_union, mem_stdTwoCycles, mem_biUnion, mem_twinPairs, mem_insert,
        mem_singleton] at he
      rcases he with ⟨l₁, l₂, hstd, rfl⟩ | ⟨⟨a, b, sb⟩, htw, rfl | rfl⟩
      · exact ⟨l₁, l₂, hstd.1, rfl⟩
      · exact ⟨(a, true), (b, sb), mkTwoCycle htw.2.1 htw.2.2.2.1, rfl⟩
      · exact ⟨(a, false), (b, sb), mkTwoCycle htw.2.2.1 htw.2.2.2.1, rfl⟩
    obtain ⟨l₁, l₂, hcyc, rfl⟩ := hex
    exact (card_le_card fun v hv ↦ by simp only [mem_filter] at hv ⊢; exact ⟨hv.1,
      (mem_litVecs.mp (hv.2 l₁ (by simp))).2, (mem_litVecs.mp (hv.2 l₂ (by simp))).2⟩).trans
      (card_filter_twoCycle_le hV hcyc)
  exact ((card_le_card hcov).trans card_biUnion_le).trans
    ((sum_le_sum hfib).trans (by simpa using Nat.mul_le_mul_right (n - 2) hUcard))

/-- External-star `2`-cycle vector bound `x₁_out + 4 c₂ + 6 p_tw ≤ 2 s`. -/
theorem bound_x1Out (hV : IsCKRFamily V) :
    (tcPart V 1).card + 4 * (stdTwoCycles V).card + 6 * (twinPairs V).card ≤
      2 * (starLits V).card := by
  classical
  set R := starLits V \ (stdTwoCycleLits V ∪ twinTwoCycleLits V)
  have hR : R.card + 2 * (stdTwoCycles V).card + 3 * (twinPairs V).card = (starLits V).card := by
    have h := card_sdiff_add_card_eq_card (twoCycleLits_subset_starLits (V := V))
    change R.card + (stdTwoCycleLits V ∪ twinTwoCycleLits V).card = (starLits V).card at h
    rw [card_union_of_disjoint disjoint_std_twin_lits, card_stdTwoCycleLits,
      card_twinTwoCycleLits] at h; omega
  set E := (starHalfEdges V).filter fun p ↦ p.1 ∈ R
  have hEc : E.card ≤ 2 * R.card := (card_le_card fun p hp ↦ mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hp).1).2.1⟩,
      (mem_filter.mp hp).2⟩).trans (le_of_eq (card_allHalfEdges_subset sdiff_subset))
  have hdc := double_count (tcPart V 1) E fun v p ↦ v ∈ litVecs V p.1 ∧ v ∈ litVecs V p.2
  have hlhs : (tcPart V 1).card ≤ ∑ v ∈ tcPart V 1,
      (E.filter fun p ↦ v ∈ litVecs V p.1 ∧ v ∈ litVecs V p.2).card :=
    (by simp : (tcPart V 1).card = ∑ _v ∈ tcPart V 1, 1) ▸ sum_le_sum fun v hv ↦ by
      obtain ⟨l₃, l', h3, h', hhe⟩ := tcPart_starHE hV (by decide) hv
      have hcl := (mem_filter.mp hv).2
      have hno2 : ¬ ∃ l'', IsTwoCycle V l₃ l'' := fun h2 ↦ by
        have hnt : ¬ ∃ l, IsThirdLit V v l ∧ ∃ T, litKind V l = .triangle T := by
          rintro ⟨l, hl, T, hT⟩
          obtain ⟨_, _, _, _, _, _, _, hu⟩ := twoCycleVec_spec hV (mem_filter.mp hv).1
          rw [((hu l).mp hl).trans ((hu l₃).mp h3).symm, (mem_filter.mp hhe).2.1] at hT; cases hT
        simp only [twoCycClass, hnt, ↓reduceIte,
          show ∃ l, IsThirdLit V v l ∧ ∃ l'', IsTwoCycle V l l'' from ⟨l₃, h3, h2⟩] at hcl
        exact absurd hcl (by decide)
      have h3R : l₃ ∈ R := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, l'.1,
        (mem_filter.mp hhe).2.1⟩, fun hm ↦ by
        simp only [mem_union, mem_stdTwoCycleLits, twinTwoCycleLits, mem_biUnion, mem_twinPairs,
          mem_insert, mem_singleton] at hm
        rcases hm with ⟨l'', hstd⟩ | ⟨⟨a, b, sb⟩, htw, rfl | rfl | rfl⟩
        · exact hno2 ⟨l'', hstd.1⟩
        · exact hno2 ⟨(b, sb), mkTwoCycle htw.2.1 htw.2.2.2.1⟩
        · exact hno2 ⟨(b, sb), mkTwoCycle htw.2.2.1 htw.2.2.2.1⟩
        · exact hno2 ⟨(a, true), mkTwoCycle htw.2.2.2.1 htw.2.1⟩⟩
      exact card_pos.mpr ⟨(l₃, l'), mem_filter.mpr ⟨mem_filter.mpr ⟨hhe, h3R⟩, h3.1, h'⟩⟩
  have hrhs : ∑ p ∈ E, ((tcPart V 1).filter fun v ↦ v ∈ litVecs V p.1 ∧ v ∈ litVecs V p.2).card ≤
      E.card := (sum_le_sum fun p hp ↦ (card_le_card fun v hv ↦ mem_filter.mpr
    ⟨(mem_twoCycleVecs.mp (mem_filter.mp (mem_filter.mp hv).1).1).1, (mem_filter.mp hv).2⟩).trans
    (card_starHalfEdge_vecs_le_one hV (mem_filter.mp hp).1)).trans (by simp [E])
  omega

private theorem x1In_spec (hV : IsCKRFamily V) {v : Fin n → ℤ} (hv : v ∈ tcPart V 0) :
    ∃ b c₁ c₂ : Fin n, ∃ s₁ s₂ : Bool, c₁ ≠ c₂ ∧ IsTwoCycle V (b, true) (c₁, s₁) ∧
      IsTwoCycle V (b, false) (c₂, s₂) ∧ vecSupp v = {b, c₁, c₂} ∧
      v ∈ litVecs V (c₁, s₁) ∧ v ∈ litVecs V (c₂, s₂) := by
  classical
  obtain ⟨hv2, hcl⟩ := mem_filter.mp hv; have hvV := (mem_twoCycleVecs.mp hv2).1
  obtain ⟨l₁, l₂, l₃, hcyc, h31, h32, htri, huniq⟩ := twoCycleVec_spec hV hv2
  have h3t : IsThirdLit V v l₃ := (huniq l₃).mpr rfl
  obtain ⟨l₄, h34⟩ : ∃ l₄, IsTwoCycle V l₃ l₄ := by
    simp only [twoCycClass] at hcl; split_ifs at hcl with _ h2
    · exact absurd hcl (by decide)
    · obtain ⟨l, hl, h2'⟩ := h2; exact ((huniq l).mp hl) ▸ h2'
    · exact absurd hcl (by decide)
  obtain ⟨s₄, hs₄⟩ := exists_lit_of_mem_vecSupp hV hvV
    ((litKind_star_mem_vecSupp (twoCycle_l h34)).2 v h3t.1)
  have h4m : (l₄.1, s₄) ∈ vecLits v := (mem_vecLits_iff hV hvV).mpr hs₄
  rw [htri] at h4m; simp only [mem_insert, mem_singleton] at h4m
  have hmk : ∀ a b_l : Lit n, IsTwoCycle V a b_l → v ∈ litVecs V a → v ∈ litVecs V b_l →
      b_l ≠ l₃ → (l₄.1, s₄) = a → ∃ b c₁ c₂ : Fin n, ∃ s₁ s₂ : Bool, c₁ ≠ c₂ ∧
      IsTwoCycle V (b, true) (c₁, s₁) ∧ IsTwoCycle V (b, false) (c₂, s₂) ∧
      vecSupp v = {b, c₁, c₂} ∧ v ∈ litVecs V (c₁, s₁) ∧ v ∈ litVecs V (c₂, s₂) := by
    intro a b_l hab ham hbm hbne ha
    have hne_c : b_l.1 ≠ l₃.1 := fun h ↦ hbne (lit_eq_of_mem_litVecs_fst_eq hbm h3t.1 h)
    have h4neg : l₄ = litNeg a := by
      rcases lit_eq_or_litNeg_of_fst_eq (by simpa using congrArg Prod.fst ha) with rfl | hneg
      · exact absurd (LitKind.star.inj ((twoCycle_l hab).symm.trans (twoCycle_r h34))) hne_c
      · exact hneg
    have hneg3 : IsTwoCycle V (litNeg a) l₃ := h4neg ▸ h34.symm
    have haV := mem_vecSupp_of_lit ham; have hbV := mem_vecSupp_of_lit hbm
    have h3V := mem_vecSupp_of_lit h3t.1
    rcases a with ⟨x, sa⟩; cases sa
    · have h1 : IsTwoCycle V (x, true) l₃ := by simpa [litNeg_def] using hneg3
      exact ⟨x, l₃.1, b_l.1, l₃.2, b_l.2, hne_c.symm, h1, hab,
        finset_eq_triple_aux (card_vecSupp_eq_three hV hvV) h1.fst_ne hab.fst_ne hne_c.symm
          haV h3V hbV, h3t.1, hbm⟩
    · have h2 : IsTwoCycle V (x, false) l₃ := by simpa [litNeg_def] using hneg3
      exact ⟨x, b_l.1, l₃.1, b_l.2, l₃.2, hne_c, hab, h2,
        finset_eq_triple_aux (card_vecSupp_eq_three hV hvV) hab.fst_ne h2.fst_ne hne_c haV hbV h3V,
        hbm, h3t.1⟩
  have h1m : v ∈ litVecs V l₁ := (mem_vecLits_iff hV hvV).mp (by rw [htri]; simp)
  have h2m : v ∈ litVecs V l₂ := (mem_vecLits_iff hV hvV).mp (by rw [htri]; simp)
  rcases h4m with h | h | h
  · exact hmk l₁ l₂ hcyc h1m h2m h32.symm h
  · exact hmk l₂ l₁ hcyc.symm h2m h1m h31.symm h
  · exact absurd h (fun he ↦ h34.fst_ne (congrArg Prod.fst he).symm)

/-- Internal-star `2`-cycle vector bound `x₁_in ≤ d₂ + 2 p_tw`. -/
theorem bound_x1In (hV : IsCKRFamily V) (hNoPair : ¬ HasPairedCoord V) :
    (tcPart V 0).card ≤ (degTwoStdVerts V).card + 2 * (twinPairs V).card := by
  classical
  set P := univ.filter fun b : Fin n ↦ ∃ c₁ c₂ : Fin n, ∃ s₁ s₂ : Bool, c₁ ≠ c₂ ∧
    IsTwoCycle V (b, true) (c₁, s₁) ∧ IsTwoCycle V (b, false) (c₂, s₂)
  let F : Fin n → Finset (Fin n → ℤ) := fun b ↦ (tcPart V 0).filter fun v ↦
    ∃ c₁ c₂ : Fin n, ∃ s₁ s₂ : Bool, c₁ ≠ c₂ ∧ IsTwoCycle V (b, true) (c₁, s₁) ∧
      IsTwoCycle V (b, false) (c₂, s₂) ∧ vecSupp v = {b, c₁, c₂} ∧
      v ∈ litVecs V (c₁, s₁) ∧ v ∈ litVecs V (c₂, s₂)
  have hcov : tcPart V 0 ⊆ P.biUnion F := fun v hv ↦ by
    obtain ⟨b, c₁, c₂, s₁, s₂, hc, h1, h2, hs, hm1, hm2⟩ := x1In_spec hV hv
    exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, c₁, c₂, s₁, s₂, hc, h1, h2⟩,
      mem_filter.mpr ⟨hv, c₁, c₂, s₁, s₂, hc, h1, h2, hs, hm1, hm2⟩⟩
  have hfib : ∀ b ∈ P, (F b).card ≤ (if b ∈ degTwoStdVerts V then 1 else 0) +
      2 * ((twinPairs V).filter fun t ↦ t.2.1 = b).card := fun b hb ↦ by
    obtain ⟨c₁, c₂, s₁, s₂, hc12, h1, h2⟩ := (mem_filter.mp hb).2
    have hnot_tw : ∀ c sc, ¬ IsTwinTwoCycle V b c sc := fun c sc htw ↦
      hc12 ((LitKind.star.inj ((twoCycle_l h1).symm.trans htw.2.1)).trans
        (LitKind.star.inj ((twoCycle_l h2).symm.trans htw.2.2.1)).symm)
    have hcase1 : IsStdTwoCycle V (b, true) (c₁, s₁) ∨ (c₁, b, true) ∈ twinPairs V :=
      (twoCycle_cases hV hNoPair h1).imp_right fun h ↦
        h.elim (fun hw ↦ absurd hw (hnot_tw c₁ s₁)) (mem_twinPairs (p := (c₁, b, true))).mpr
    have hcase2 : IsStdTwoCycle V (b, false) (c₂, s₂) ∨ (c₂, b, false) ∈ twinPairs V :=
      (twoCycle_cases hV hNoPair h2).imp_right fun h ↦
        h.elim (fun hw ↦ absurd hw (hnot_tw c₂ s₂)) (mem_twinPairs (p := (c₂, b, false))).mpr
    have hvs : ∀ v ∈ F b, vecSupp v = {b, c₁, c₂} ∧
        (IsStdTwoCycle V (b, true) (c₁, s₁) → v c₁ = litSign s₁) ∧
        (IsStdTwoCycle V (b, false) (c₂, s₂) → v c₂ = litSign s₂) := fun v hv ↦ by
      obtain ⟨_, c₁', c₂', s₁', s₂', _, h1', h2', hsupp, hm1, hm2⟩ := mem_filter.mp hv
      obtain rfl := LitKind.star.inj ((twoCycle_l h1').symm.trans (twoCycle_l h1))
      obtain rfl := LitKind.star.inj ((twoCycle_l h2').symm.trans (twoCycle_l h2))
      refine ⟨hsupp, fun hst1 ↦ ?_, fun hst2 ↦ ?_⟩
      · rcases lit_eq_or_litNeg_of_fst_eq (l₁ := (c₁', s₁')) (l₂ := (c₁', s₁)) rfl with h | h
        · exact (mem_litVecs.mp (h ▸ hm1)).2
        · exact absurd (h ▸ twoCycle_r h1') hst1.2.2
      · rcases lit_eq_or_litNeg_of_fst_eq (l₁ := (c₂', s₂')) (l₂ := (c₂', s₂)) rfl with h | h
        · exact (mem_litVecs.mp (h ▸ hm2)).2
        · exact absurd (h ▸ twoCycle_r h2') hst2.2.2
    have hVmem : ∀ v ∈ F b, v ∈ V := fun v hv ↦
      (mem_twoCycleVecs.mp (mem_filter.mp (mem_filter.mp hv).1).1).1
    rcases hcase1 with hst1 | htw1 <;> rcases hcase2 with hst2 | htw2
    · have hdeg : b ∈ degTwoStdVerts V :=
        mem_degTwoStdVerts.mpr ⟨⟨(c₁, s₁), hst1⟩, ⟨(c₂, s₂), hst2⟩⟩
      simp only [hdeg, ↓reduceIte]
      have h1' := (card_le_card fun v hv ↦ mem_filter.mpr
        ⟨hVmem v hv, (hvs v hv).1, (hvs v hv).2.1 hst1, (hvs v hv).2.2 hst2⟩).trans
        (card_filter_vecSupp_eq_and_two_coords_le_one hV {b, c₁, c₂} hc12
          (by simp) (by simp) (litSign s₁) (litSign s₂)); omega
    · have h2' := (card_le_card fun v hv ↦ mem_filter.mpr
        ⟨hVmem v hv, (hvs v hv).1, (hvs v hv).2.1 hst1⟩).trans
        (card_filter_vecSupp_eq_and_coord_le_two hV {b, c₁, c₂} (by simp) (litSign s₁))
      have h1t : 1 ≤ ((twinPairs V).filter fun t ↦ t.2.1 = b).card :=
        card_pos.mpr ⟨(c₂, b, false), mem_filter.mpr ⟨htw2, rfl⟩⟩; omega
    · have h2' := (card_le_card fun v hv ↦ mem_filter.mpr
        ⟨hVmem v hv, (hvs v hv).1, (hvs v hv).2.2 hst2⟩).trans
        (card_filter_vecSupp_eq_and_coord_le_two hV {b, c₁, c₂} (by simp) (litSign s₂))
      have h1t : 1 ≤ ((twinPairs V).filter fun t ↦ t.2.1 = b).card :=
        card_pos.mpr ⟨(c₁, b, true), mem_filter.mpr ⟨htw1, rfl⟩⟩; omega
    · have h4' := (card_le_card fun v hv ↦ mem_filter.mpr ⟨hVmem v hv, (hvs v hv).1⟩).trans
        (card_filter_vecSupp_eq_le_four hV {b, c₁, c₂})
      have h2t : 2 ≤ ((twinPairs V).filter fun t ↦ t.2.1 = b).card :=
        (card_pair (a := (c₁, b, true)) (b := (c₂, b, false)) fun h ↦ Bool.noConfusion
          (congrArg (fun p : Fin n × Fin n × Bool ↦ p.2.2) h)).symm.trans_le
        (card_le_card fun x hx ↦ by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, rfl⟩); omega
  have hsum1 : ∑ b ∈ P, (if b ∈ degTwoStdVerts V then 1 else 0) ≤ (degTwoStdVerts V).card := by
    rw [sum_boole, Nat.cast_id]; exact card_le_card fun b hb ↦ (mem_filter.mp hb).2
  have hsum2 : ∑ b ∈ P, ((twinPairs V).filter fun t ↦ t.2.1 = b).card ≤ (twinPairs V).card :=
    (sum_le_sum_of_subset (subset_univ P)).trans (card_eq_sum_card_fiberwise
      (f := fun t : Fin n × Fin n × Bool ↦ t.2.1) (fun _ _ ↦ mem_univ _)).symm.le
  calc (tcPart V 0).card ≤ ∑ b ∈ P, (F b).card := (card_le_card hcov).trans card_biUnion_le
    _ ≤ ∑ b ∈ P, ((if b ∈ degTwoStdVerts V then 1 else 0) +
          2 * ((twinPairs V).filter fun t ↦ t.2.1 = b).card) := sum_le_sum hfib
    _ = _ := by rw [sum_add_distrib, ← mul_sum]
    _ ≤ _ := Nat.add_le_add hsum1 (Nat.mul_le_mul_left 2 hsum2)


end

end Combinatorics.CKR
