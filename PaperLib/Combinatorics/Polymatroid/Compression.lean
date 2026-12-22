/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polymatroid.Basic

/-!
# Polymatroid Compression, Decompression, and Minimal Excluded Minors

Elementary `l`-compression `Polymatroid.lCompress` of a finite integer polymatroid by a ground
element, its boundary identities (deletion at `l = 0` or rank `0`, contraction at rank `≤ l` or
rank `1`), commutation with deletion, contraction, and isomorphism, the compression/decompression
relations (`IsLCompression`, `IsCompression`, `IsLDecompression`, `IsDecompression`,
`IsHighRankCompression`), compression-minimal excluded minors
(`IsCompressionMinimalExcludedMinor`), and the well-founded compression descent / decompression
induction principle.

## Main declarations

- `Polymatroid.lCompress`: elementary `l`-compression on `P.E \ {e}` with rank
  `min (P.rk X + l) (P.rk (insert e X)) - min (P.rk {e}) l`.
- `Polymatroid.lCompress_zero`, `Polymatroid.lCompress_of_rk_le`,
  `Polymatroid.lCompress_of_rk_eq_zero`, `Polymatroid.lCompress_of_rk_eq_one`,
  `Polymatroid.lCompress_of_notMem`: boundary specializations.
- `Polymatroid.lCompress_delete_comm`, `Polymatroid.lCompress_contract_comm`,
  `Polymatroid.Iso.lCompress`: commutation with minors and isomorphisms.
- `Polymatroid.IsLCompression`, `Polymatroid.IsCompression`, `Polymatroid.IsLDecompression`,
  `Polymatroid.IsDecompression`, `Polymatroid.IsHighRankCompression`: compression relations.
- `Polymatroid.IsCompressionMinimalExcludedMinor`, `Polymatroid.IsExcludedMinorCompressionStep`,
  `Polymatroid.isExcludedMinor_compression_induction`,
  `Polymatroid.exists_reflTransGen_isCompressionMinimalExcludedMinor`: compression-minimal
  excluded minors and well-founded descent/induction.
-/

@[expose] public section

open Set Set.Notation

namespace Polymatroid

/-! ### 1. Elementary `l`-Compression -/

section Elementary
variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β}

/-- Elementary `l`-compression `P.lCompress e l` of a polymatroid `P` by `e : α`, with ground set
`P.E \ {e}` and rank `X ↦ min (P.rk X + l) (P.rk (insert e X)) - min (P.rk {e}) l` on
`X ⊆ P.E \ {e}`. -/
def lCompress (P : Polymatroid α) (e : α) (l : ℕ) : Polymatroid α :=
  ofSetRank (P.E \ {e}) P.finite_ground.sdiff
    (fun X ↦ min (P.rk X + l) (P.rk (insert e X)) - min (P.rk {e}) l)
    (by simp [min_comm])
    (fun _ _ hXY _ ↦ Nat.sub_le_sub_right
      (min_le_min (Nat.add_le_add_right (P.rk_mono hXY) l)
        (P.rk_mono (insert_subset_insert hXY))) _)
    (fun X Y hXE hYE ↦ by
      have heX : e ∉ X := fun h ↦ (hXE h).2 rfl
      have heY : e ∉ Y := fun h ↦ (hYE h).2 rfl
      have h1 : insert e (X ∩ Y) = insert e X ∩ insert e Y := insert_inter_distrib e X Y
      have h2 : insert e (X ∪ Y) = insert e X ∪ insert e Y := by
        ext x; simp only [mem_insert_iff, mem_union]; tauto
      have h3 : X ∩ insert e Y = X ∩ Y := inter_insert_of_notMem heX
      have h4 : X ∪ insert e Y = insert e (X ∪ Y) := union_insert
      have h5 : insert e X ∩ Y = X ∩ Y := insert_inter_of_notMem heY
      have h6 : insert e X ∪ Y = insert e (X ∪ Y) := insert_union
      have := P.rk_mono (singleton_subset_iff.mpr (mem_insert e (X ∩ Y)))
      have := P.rk_mono (singleton_subset_iff.mpr (mem_insert e (X ∪ Y)))
      have := P.rk_mono (singleton_subset_iff.mpr (mem_insert e X))
      have := P.rk_mono (singleton_subset_iff.mpr (mem_insert e Y))
      have := P.rk_submod X Y
      have := h1 ▸ h2 ▸ P.rk_submod (insert e X) (insert e Y)
      have := h3 ▸ h4 ▸ P.rk_submod X (insert e Y)
      have := h5 ▸ h6 ▸ P.rk_submod (insert e X) Y
      omega)

/-- Ground set of `P.lCompress e l`. -/
@[simp] lemma lCompress_ground (P : Polymatroid α) (e : α) (l : ℕ) :
    (P.lCompress e l).E = P.E \ {e} := rfl

/-- Definition-level rank formula for `P.lCompress e l`. -/
lemma lCompress_rk (P : Polymatroid α) (e : α) (l : ℕ) (X : Set α) :
    (P.lCompress e l).rk X =
      min (P.rk (X ∩ (P.E \ {e})) + l) (P.rk (insert e (X ∩ (P.E \ {e})))) -
        min (P.rk {e}) l := rfl

/-- Unconditional rank formula for `P.lCompress e l` in terms of `X \ {e}` and `insert e X`. -/
lemma lCompress_rk_eq_sdiff (P : Polymatroid α) (e : α) (l : ℕ) (X : Set α) :
    (P.lCompress e l).rk X =
      min (P.rk (X \ {e}) + l) (P.rk (insert e X)) - min (P.rk {e}) l := by
  have h1 : X ∩ (P.E \ {e}) = (X \ {e}) ∩ P.E := by
    ext x; simp only [mem_inter_iff, mem_sdiff]; tauto
  have h2 : insert e (X ∩ (P.E \ {e})) ∩ P.E = insert e X ∩ P.E := by
    ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; tauto
  rw [lCompress_rk, ← P.rk_inter_ground (insert e (X ∩ (P.E \ {e}))), h2, P.rk_inter_ground,
    h1, P.rk_inter_ground]

/-- Rank formula for `P.lCompress e l` on subsets of `P.E \ {e}`. -/
lemma lCompress_rk_of_subset (P : Polymatroid α) (e : α) (l : ℕ) {X : Set α}
    (hX : X ⊆ P.E \ {e}) :
    (P.lCompress e l).rk X =
      min (P.rk X + l) (P.rk (insert e X)) - min (P.rk {e}) l := by
  rw [lCompress_rk, inter_eq_self_of_subset_left hX]

/-- Simplified rank formula for `P.lCompress e l` on `X ⊆ P.E \ {e}` when `l ≤ P.rk {e}`. -/
lemma lCompress_rk_of_le (P : Polymatroid α) (e : α) (l : ℕ) {X : Set α}
    (hX : X ⊆ P.E \ {e}) (hl : l ≤ P.rk {e}) :
    (P.lCompress e l).rk X = min (P.rk X) (P.rk (insert e X) - l) := by
  rw [lCompress_rk_of_subset P e l hX]
  have := P.rk_mono (singleton_subset_iff.mpr (mem_insert e X)); omega

/-- Elementary `l`-compression never increases the rank of any set. -/
lemma lCompress_rk_le (P : Polymatroid α) (e : α) (l : ℕ) (X : Set α) :
    (P.lCompress e l).rk X ≤ P.rk X := by
  rw [lCompress_rk_eq_sdiff]
  have h1 : P.rk (X \ {e}) ≤ P.rk X := P.rk_sdiff_le X {e}
  have h2 : P.rk (insert e X) = P.rk (insert e (X \ {e})) := by rw [insert_sdiff_singleton]
  have h3 : P.rk (insert e (X \ {e})) ≤ P.rk {e} + P.rk (X \ {e}) :=
    singleton_union ▸ P.rk_union_le_add {e} (X \ {e})
  omega

/-- Total rank formula for `P.lCompress e l`. -/
lemma lCompress_r (P : Polymatroid α) (e : α) (l : ℕ) :
    (P.lCompress e l).r = min (P.rk (P.E \ {e}) + l) P.r - min (P.rk {e}) l := by
  rw [r_def, lCompress_ground, lCompress_rk_of_subset P e l Subset.rfl,
    ← P.rk_inter_ground (insert e (P.E \ {e}))]
  have h : insert e (P.E \ {e}) ∩ P.E = P.E := by
    ext x; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; tauto
  rw [h, rk_ground]

/-- Simplified total rank of `P.lCompress e l` when `l ≤ P.rk {e}`. -/
lemma lCompress_r_of_le (P : Polymatroid α) (e : α) {l : ℕ} (hl : l ≤ P.rk {e}) :
    (P.lCompress e l).r = min (P.rk (P.E \ {e})) (P.r - l) := by
  rw [lCompress_r]; have := P.rk_le_r {e}; omega

/-- Elementary `l`-compression cannot increase total rank. -/
lemma lCompress_r_le (P : Polymatroid α) (e : α) (l : ℕ) : (P.lCompress e l).r ≤ P.r :=
  (P.lCompress_rk_le e l (P.E \ {e})).trans (P.rk_le_r _)

/-- Elementary `l`-compression preserves `IsKPolymatroid k`. -/
lemma lCompress_isKPolymatroid (P : Polymatroid α) (e : α) (l : ℕ) {k : ℕ}
    (hP : P.IsKPolymatroid k) : (P.lCompress e l).IsKPolymatroid k :=
  fun x hx ↦ (P.lCompress_rk_le e l {x}).trans (hP x hx.1)

/-- `0`-compression coincides with deletion of `{e}`. -/
lemma lCompress_zero (P : Polymatroid α) (e : α) : P.lCompress e 0 = P.delete {e} := by
  refine ext (by simp) fun X hX ↦ ?_
  rw [lCompress_ground] at hX
  rw [lCompress_rk_of_subset P e 0 hX, delete_rk_of_subset P hX]
  have := P.rk_mono (subset_insert e X); omega

/-- When `P.rk {e} ≤ l`, `l`-compression coincides with contraction of `{e}`. -/
lemma lCompress_of_rk_le (P : Polymatroid α) (e : α) {l : ℕ} (hl : P.rk {e} ≤ l) :
    P.lCompress e l = P.contract {e} := by
  refine ext (by simp) fun X hX ↦ ?_
  rw [lCompress_ground] at hX
  rw [lCompress_rk_of_subset P e l hX, contract_rk, union_singleton]
  have := singleton_union ▸ P.rk_union_le_add {e} X; omega

/-- Compressing a loop (`P.rk {e} = 0`) coincides with deleting `{e}`. -/
lemma lCompress_of_rk_eq_zero (P : Polymatroid α) (e : α) (l : ℕ) (h0 : P.rk {e} = 0) :
    P.lCompress e l = P.delete {e} := by
  refine ext (by simp) fun X hX ↦ ?_
  rw [lCompress_ground] at hX
  rw [lCompress_rk_of_subset P e l hX, delete_rk_of_subset P hX]
  have := P.rk_mono (subset_insert e X)
  have := singleton_union ▸ P.rk_union_le_add {e} X; omega

/-- Compressing a point (`P.rk {e} = 1`) with `1 ≤ l` coincides with contracting `{e}`. -/
lemma lCompress_of_rk_eq_one (P : Polymatroid α) (e : α) {l : ℕ} (h1 : P.rk {e} = 1) (hl : 1 ≤ l) :
    P.lCompress e l = P.contract {e} :=
  P.lCompress_of_rk_le e (h1 ▸ hl)

/-- Compressing an element outside the ground set leaves `P` unchanged. -/
lemma lCompress_of_notMem (P : Polymatroid α) {e : α} (he : e ∉ P.E) (l : ℕ) :
    P.lCompress e l = P := by
  rw [P.lCompress_of_rk_eq_zero e l (P.rk_singleton_eq_zero_of_notMem he),
    ← P.delete_inter_ground {e}, (disjoint_singleton_left.mpr he).inter_eq, P.delete_empty]

/-- Elementary `l`-compression by `e` commutes with deleting any set `D` not containing `e`. -/
theorem lCompress_delete_comm (P : Polymatroid α) {e : α} {D : Set α} (he : e ∉ D) (l : ℕ) :
    (P.lCompress e l).delete D = (P.delete D).lCompress e l := by
  refine ext (by simp [sdiff_right_comm]) fun X hX ↦ ?_
  rw [delete_ground, lCompress_ground] at hX
  have hX1 : X ⊆ P.E \ {e} := hX.trans sdiff_subset
  have hX2 : X ⊆ (P.delete D).E \ {e} := by rw [delete_ground, sdiff_right_comm]; exact hX
  have hXD : Disjoint X D := disjoint_sdiff_left.mono_left hX
  rw [delete_rk_of_subset (P.lCompress e l) (by simpa [lCompress_ground] using hX),
    lCompress_rk_of_subset P e l hX1, lCompress_rk_of_subset (P.delete D) e l hX2,
    delete_rk_eq_sdiff, delete_rk_eq_sdiff, delete_rk_eq_sdiff,
    sdiff_eq_left.mpr hXD, sdiff_eq_left.mpr (disjoint_singleton_left.mpr he),
    sdiff_eq_left.mpr (disjoint_insert_left.mpr ⟨he, hXD⟩)]

/-- Elementary `l`-compression by `e` commutes with contracting any set `C` not containing `e`. -/
theorem lCompress_contract_comm (P : Polymatroid α) {e : α} {C : Set α} (he : e ∉ C) (l : ℕ) :
    (P.lCompress e l).contract C = (P.contract C).lCompress e l := by
  refine ext (by simp [sdiff_right_comm]) fun X hX ↦ ?_
  rw [contract_ground, lCompress_ground] at hX
  have hX2 : X ⊆ (P.contract C).E \ {e} := by rw [contract_ground, sdiff_right_comm]; exact hX
  have heX : e ∉ X := fun h ↦ (hX h).1.2 rfl
  have hXC : (X ∪ C) \ {e} = X ∪ C :=
    sdiff_eq_left.mpr (disjoint_singleton_right.mpr fun h ↦ h.elim heX he)
  have hCe : C \ {e} = C := sdiff_eq_left.mpr (disjoint_singleton_right.mpr he)
  have hiu : insert e (X ∪ C) = insert e X ∪ C := insert_union.symm
  have hic : insert e C = {e} ∪ C := rfl
  rw [contract_rk, lCompress_rk_eq_sdiff, lCompress_rk_eq_sdiff,
    lCompress_rk_of_subset (P.contract C) e l hX2, contract_rk, contract_rk, contract_rk,
    hXC, hCe, hiu, hic]
  have := P.rk_mono (subset_union_right : C ⊆ X ∪ C)
  have := P.rk_mono (union_subset_union_left C (subset_insert e X))
  have := P.rk_mono (subset_union_right : C ⊆ {e} ∪ C)
  have := P.rk_mono (union_subset_union_right C (singleton_subset_iff.mpr (mem_insert e X)))
  have := P.rk_mono (subset_union_left : {e} ⊆ {e} ∪ C)
  have := P.rk_mono (singleton_subset_iff.mpr (Or.inl (mem_insert e X)) : {e} ⊆ insert e X ∪ C)
  omega

namespace Iso

private lemma subtypeEquiv_image_eq (f : P.Iso Q) {e : α} (he : e ∈ P.E) (l : ℕ)
    {X : Set α} (hX : X ⊆ P.E \ {e})
    (hP : ∀ x, x ∈ (P.lCompress e l).E ↔ x ∈ (P.delete {e}).E)
    (hQ : ∀ y, y ∈ (Q.delete (f.image {e})).E ↔
      y ∈ (Q.lCompress (f.toEquiv ⟨e, he⟩).val l).E) :
    ((↑) '' (((Equiv.subtypeEquivRight hP).trans <|
      (f.delete {e}).toEquiv.trans <| Equiv.subtypeEquivRight hQ) ''
      ((P.lCompress e l).E ↓∩ X)) : Set β) = f.image X := by
  refine Eq.trans ?_ (f.delete_image {e} hX)
  rw [(f.delete {e}).image_def X]
  ext y; constructor
  · rintro ⟨_, ⟨⟨a, ha⟩, haX, rfl⟩, rfl⟩
    exact ⟨(f.delete {e}).toEquiv ⟨a, (hP a).mp ha⟩, ⟨⟨a, (hP a).mp ha⟩, haX, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨a, ha⟩, haX, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨a, (hP a).mpr ha⟩, haX, rfl⟩, rfl⟩

/-- Induced isomorphism between elementary `l`-compressions along `f : P.Iso Q`. -/
def lCompress (f : P.Iso Q) {e : α} (he : e ∈ P.E) (l : ℕ) :
    (P.lCompress e l).Iso (Q.lCompress (f.toEquiv ⟨e, he⟩).val l) where
  toEquiv :=
    (Equiv.subtypeEquivRight (fun x ↦ by rw [lCompress_ground, delete_ground])).trans <|
      (f.delete {e}).toEquiv.trans <|
      Equiv.subtypeEquivRight
        (fun y ↦ by rw [delete_ground, f.image_singleton he, lCompress_ground])
  rk_image' := fun X hX ↦ by
    have hX' : X ⊆ P.E \ {e} := hX
    have himg := subtypeEquiv_image_eq f he l hX'
      (fun x ↦ by rw [lCompress_ground, delete_ground])
      (fun y ↦ by rw [delete_ground, f.image_singleton he, lCompress_ground])
    have hsub : f.image X ⊆ Q.E \ {(f.toEquiv ⟨e, he⟩).val} := by
      have h := f.image_mono hX'
      rwa [f.image_sdiff, f.image_ground, f.image_singleton he] at h
    have hins : insert (f.toEquiv ⟨e, he⟩).val (f.image X) = f.image (insert e X) := by
      rw [← singleton_union, ← singleton_union, ← f.image_singleton he, ← f.image_union]
    rw [himg, lCompress_rk_of_subset Q _ l hsub, lCompress_rk_of_subset P e l hX',
      hins, ← f.image_singleton he, f.rk_image, f.rk_image, f.rk_image]

/-- Image of `X ⊆ P.E \ {e}` under `f.lCompress he l` agrees with `f.image X`. -/
@[simp] lemma lCompress_image (f : P.Iso Q) {e : α} (he : e ∈ P.E) (l : ℕ) {X : Set α}
    (hX : X ⊆ P.E \ {e}) : (f.lCompress he l).image X = f.image X :=
  subtypeEquiv_image_eq f he l hX _ _

end Iso
end Elementary

/-! ### 2. Compression and Decompression Relations -/

section Relations
variable {α β : Type*} {P Q : Polymatroid α} {P' : Polymatroid β} {k l : ℕ}

/-- `Q` is an `l`-compression of `P` (at parameter `k`) if `1 ≤ l ≤ k - 1` and
`Q = P.lCompress e l` for some `e ∈ P.E`. -/
def IsLCompression (k l : ℕ) (Q P : Polymatroid α) : Prop :=
  1 ≤ l ∧ l ≤ k - 1 ∧ ∃ e ∈ P.E, Q = P.lCompress e l

/-- Unfolded definition of `Polymatroid.IsLCompression`. -/
lemma isLCompression_def (k l : ℕ) (Q P : Polymatroid α) :
    IsLCompression k l Q P ↔ 1 ≤ l ∧ l ≤ k - 1 ∧ ∃ e ∈ P.E, Q = P.lCompress e l := Iff.rfl

/-- `Q` is a compression of `P` (at parameter `k`) if it is an `l`-compression for some `l`. -/
def IsCompression (k : ℕ) (Q P : Polymatroid α) : Prop := ∃ l, IsLCompression k l Q P

/-- Unfolded definition of `Polymatroid.IsCompression`. -/
lemma isCompression_def (k : ℕ) (Q P : Polymatroid α) :
    IsCompression k Q P ↔ ∃ l, IsLCompression k l Q P := Iff.rfl

/-- Expanded characterization of `Polymatroid.IsCompression`. -/
lemma isCompression_iff (k : ℕ) (Q P : Polymatroid α) :
    IsCompression k Q P ↔ ∃ l, 1 ≤ l ∧ l ≤ k - 1 ∧ ∃ e ∈ P.E, Q = P.lCompress e l := Iff.rfl

/-- `P` is an `l`-decompression of `Q` (at parameter `k`) iff `Q` is an `l`-compression of `P`. -/
def IsLDecompression (k l : ℕ) (P Q : Polymatroid α) : Prop := IsLCompression k l Q P

/-- Unfolded definition of `Polymatroid.IsLDecompression`. -/
lemma isLDecompression_def (k l : ℕ) (P Q : Polymatroid α) :
    IsLDecompression k l P Q ↔ IsLCompression k l Q P := Iff.rfl

@[simp] lemma isLDecompression_iff (k l : ℕ) (P Q : Polymatroid α) :
    IsLDecompression k l P Q ↔ IsLCompression k l Q P := Iff.rfl

/-- `P` is a decompression of `Q` (at parameter `k`) iff `Q` is a compression of `P`. -/
def IsDecompression (k : ℕ) (P Q : Polymatroid α) : Prop := IsCompression k Q P

/-- Unfolded definition of `Polymatroid.IsDecompression`. -/
lemma isDecompression_def (k : ℕ) (P Q : Polymatroid α) :
    IsDecompression k P Q ↔ IsCompression k Q P := Iff.rfl

@[simp] lemma isDecompression_iff (k : ℕ) (P Q : Polymatroid α) :
    IsDecompression k P Q ↔ IsCompression k Q P := Iff.rfl

/-- `Q` is a high-rank compression of `P` (at parameter `k`) if `Q = P.lCompress e l` for some
`1 ≤ l ≤ k - 1` and some `e ∈ P.E` with `2 ≤ P.rk {e}`. -/
def IsHighRankCompression (k : ℕ) (Q P : Polymatroid α) : Prop :=
  ∃ l, 1 ≤ l ∧ l ≤ k - 1 ∧ ∃ e ∈ P.E, 2 ≤ P.rk {e} ∧ Q = P.lCompress e l

/-- Unfolded definition of `Polymatroid.IsHighRankCompression`. -/
lemma isHighRankCompression_def (k : ℕ) (Q P : Polymatroid α) :
    IsHighRankCompression k Q P ↔
      ∃ l, 1 ≤ l ∧ l ≤ k - 1 ∧ ∃ e ∈ P.E, 2 ≤ P.rk {e} ∧ Q = P.lCompress e l := Iff.rfl

lemma IsLCompression.isCompression (h : IsLCompression k l Q P) : IsCompression k Q P := ⟨l, h⟩

lemma IsHighRankCompression.isCompression (h : IsHighRankCompression k Q P) :
    IsCompression k Q P := by
  obtain ⟨l, hl1, hlk, e, he, _, rfl⟩ := h; exact ⟨l, hl1, hlk, e, he, rfl⟩

lemma IsLCompression.subset_ground (h : IsLCompression k l Q P) : Q.E ⊆ P.E := by
  obtain ⟨_, _, e, _, rfl⟩ := h; exact sdiff_subset

/-- An `l`-compression drops the ground-set cardinality by exactly `1`. -/
lemma IsLCompression.ncard_ground_add_one (h : IsLCompression k l Q P) :
    Q.E.ncard + 1 = P.E.ncard := by
  obtain ⟨_, _, e, he, rfl⟩ := h
  rw [lCompress_ground, ← ncard_insert_of_notMem (notMem_sdiff_of_mem (mem_singleton e))
    P.finite_ground.sdiff, insert_sdiff_singleton, insert_eq_of_mem he]

lemma IsLCompression.ncard_ground_lt (h : IsLCompression k l Q P) : Q.E.ncard < P.E.ncard := by
  have := h.ncard_ground_add_one; omega

lemma IsLCompression.ne (h : IsLCompression k l Q P) : Q ≠ P := fun heq ↦ by
  have := h.ncard_ground_lt; rw [heq] at this; exact lt_irrefl _ this

lemma IsLCompression.isKPolymatroid (h : IsLCompression k l Q P) (hP : P.IsKPolymatroid k) :
    Q.IsKPolymatroid k := by
  obtain ⟨_, _, e, _, rfl⟩ := h; exact P.lCompress_isKPolymatroid e l hP

lemma IsLCompression.r_le (h : IsLCompression k l Q P) : Q.r ≤ P.r := by
  obtain ⟨_, _, e, _, rfl⟩ := h; exact P.lCompress_r_le e l

lemma IsCompression.subset_ground (h : IsCompression k Q P) : Q.E ⊆ P.E :=
  let ⟨_, hl⟩ := h; hl.subset_ground

lemma IsCompression.ncard_ground_add_one (h : IsCompression k Q P) :
    Q.E.ncard + 1 = P.E.ncard := let ⟨_, hl⟩ := h; hl.ncard_ground_add_one

lemma IsCompression.ncard_ground_lt (h : IsCompression k Q P) : Q.E.ncard < P.E.ncard :=
  let ⟨_, hl⟩ := h; hl.ncard_ground_lt

lemma IsCompression.ne (h : IsCompression k Q P) : Q ≠ P := let ⟨_, hl⟩ := h; hl.ne

/-- Compression preserves `IsKPolymatroid k`. -/
lemma IsCompression.isKPolymatroid (h : IsCompression k Q P) (hP : P.IsKPolymatroid k) :
    Q.IsKPolymatroid k := let ⟨_, hl⟩ := h; hl.isKPolymatroid hP

lemma IsCompression.r_le (h : IsCompression k Q P) : Q.r ≤ P.r := let ⟨_, hl⟩ := h; hl.r_le

lemma IsHighRankCompression.ncard_ground_add_one (h : IsHighRankCompression k Q P) :
    Q.E.ncard + 1 = P.E.ncard := h.isCompression.ncard_ground_add_one

lemma IsHighRankCompression.ncard_ground_lt (h : IsHighRankCompression k Q P) :
    Q.E.ncard < P.E.ncard := h.isCompression.ncard_ground_lt

lemma IsHighRankCompression.isKPolymatroid (h : IsHighRankCompression k Q P)
    (hP : P.IsKPolymatroid k) : Q.IsKPolymatroid k := h.isCompression.isKPolymatroid hP

/-- Transfer an `l`-compression across a polymatroid isomorphism `f : P.Iso P'`. -/
lemma IsLCompression.exists_isLCompression_isIso (h : IsLCompression k l Q P) (f : P.Iso P') :
    ∃ Q' : Polymatroid β, IsLCompression k l Q' P' ∧ Q.IsIso Q' := by
  obtain ⟨hl1, hlk, e, he, rfl⟩ := h
  exact ⟨P'.lCompress (f.toEquiv ⟨e, he⟩).val l,
    ⟨hl1, hlk, (f.toEquiv ⟨e, he⟩).val, (f.toEquiv ⟨e, he⟩).property, rfl⟩, ⟨f.lCompress he l⟩⟩

/-- Transfer a compression across a polymatroid isomorphism `f : P.Iso P'`. -/
lemma IsCompression.exists_isCompression_isIso (h : IsCompression k Q P) (f : P.Iso P') :
    ∃ Q' : Polymatroid β, IsCompression k Q' P' ∧ Q.IsIso Q' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨Q', hQ', hiso⟩ := hl.exists_isLCompression_isIso f
  exact ⟨Q', hQ'.isCompression, hiso⟩

/-- Transfer a high-rank compression across a polymatroid isomorphism `f : P.Iso P'`. -/
lemma IsHighRankCompression.exists_isHighRankCompression_isIso (h : IsHighRankCompression k Q P)
    (f : P.Iso P') :
    ∃ Q' : Polymatroid β, IsHighRankCompression k Q' P' ∧ Q.IsIso Q' := by
  obtain ⟨l, hl1, hlk, e, he, hrk, rfl⟩ := h
  refine ⟨P'.lCompress (f.toEquiv ⟨e, he⟩).val l,
    ⟨l, hl1, hlk, (f.toEquiv ⟨e, he⟩).val,
        (f.toEquiv ⟨e, he⟩).property, ?_, rfl⟩, ⟨f.lCompress he l⟩⟩
  rw [← f.image_singleton he, f.rk_image]; exact hrk

lemma IsIso.exists_isLCompression_isIso (hPP' : P.IsIso P') (h : IsLCompression k l Q P) :
    ∃ Q' : Polymatroid β, IsLCompression k l Q' P' ∧ Q.IsIso Q' :=
  let ⟨f⟩ := hPP'; h.exists_isLCompression_isIso f

/-- Transfer a compression across `P.IsIso P'`. -/
lemma IsIso.exists_isCompression_isIso (hPP' : P.IsIso P') (h : IsCompression k Q P) :
    ∃ Q' : Polymatroid β, IsCompression k Q' P' ∧ Q.IsIso Q' :=
  let ⟨f⟩ := hPP'; h.exists_isCompression_isIso f

lemma IsIso.exists_isHighRankCompression_isIso (hPP' : P.IsIso P')
    (h : IsHighRankCompression k Q P) :
    ∃ Q' : Polymatroid β, IsHighRankCompression k Q' P' ∧ Q.IsIso Q' :=
  let ⟨f⟩ := hPP'; h.exists_isHighRankCompression_isIso f

end Relations

/-! ### 3. Compression-Minimal Excluded Minors and Descent Principle -/

section Descent
variable {α : Type*} {C : Polymatroid α → Prop} {P Q : Polymatroid α} {k : ℕ}

/-- `P` is a compression-minimal excluded minor for `C` (at parameter `k`) if `P` is an excluded
minor for `C` and every compression of `P` belongs to `C`. -/
def IsCompressionMinimalExcludedMinor (k : ℕ) (C : Polymatroid α → Prop)
    (P : Polymatroid α) : Prop :=
  IsExcludedMinor C P ∧ ∀ Q, IsCompression k Q P → C Q

/-- Unfolded definition of `Polymatroid.IsCompressionMinimalExcludedMinor`. -/
lemma isCompressionMinimalExcludedMinor_def (k : ℕ) (C : Polymatroid α → Prop)
    (P : Polymatroid α) :
    IsCompressionMinimalExcludedMinor k C P ↔
      IsExcludedMinor C P ∧ ∀ Q, IsCompression k Q P → C Q := Iff.rfl

/-- Any compression of an excluded minor `P` that escapes `C` must compress an element of rank at
least `2` (since loops compress to deletions and points compress to contractions). -/
lemma IsExcludedMinor.isHighRankCompression_of_not_mem (hP : IsExcludedMinor C P)
    (hcomp : IsCompression k Q P) (hnot : ¬ C Q) : IsHighRankCompression k Q P := by
  obtain ⟨l, hl1, hlk, e, he, rfl⟩ := hcomp
  refine ⟨l, hl1, hlk, e, he, ?_, rfl⟩
  by_contra hlt
  have hdel : C (P.delete {e}) := hP.2 (P.delete_isMinor {e}) fun heq ↦
    (delete_ground P {e} ▸ heq.symm ▸ he : e ∈ P.E \ {e}).2 rfl
  have hcon : C (P.contract {e}) := hP.2 (P.contract_isMinor {e}) fun heq ↦
    (contract_ground P {e} ▸ heq.symm ▸ he : e ∈ P.E \ {e}).2 rfl
  have hle1 : P.rk {e} = 0 ∨ P.rk {e} = 1 := by omega
  rcases hle1 with h0 | h1
  · exact hnot (P.lCompress_of_rk_eq_zero e l h0 ▸ hdel)
  · exact hnot (P.lCompress_of_rk_eq_one e h1 hl1 ▸ hcon)

/-- An excluded minor is compression-minimal iff all of its high-rank compressions lie in `C`. -/
theorem isCompressionMinimalExcludedMinor_iff_forall_highRank (k : ℕ)
    (C : Polymatroid α → Prop) (P : Polymatroid α) :
    IsCompressionMinimalExcludedMinor k C P ↔
      IsExcludedMinor C P ∧ ∀ Q, IsHighRankCompression k Q P → C Q :=
  ⟨fun ⟨hP, hall⟩ ↦ ⟨hP, fun Q hQ ↦ hall Q hQ.isCompression⟩,
    fun ⟨hP, hall⟩ ↦ ⟨hP, fun Q hQ ↦ by
      by_contra hnot
      exact hnot (hall Q (hP.isHighRankCompression_of_not_mem hQ hnot))⟩⟩

/-- Isomorphism transfer of `IsCompressionMinimalExcludedMinor` across types for
isomorphism-invariant classes. -/
theorem IsIso.isCompressionMinimalExcludedMinor_iff.{u} {α β : Type u}
    {C : ∀ {γ : Type u}, Polymatroid γ → Prop}
    (hIso : ∀ {γ δ : Type u} {R : Polymatroid γ} {S : Polymatroid δ},
      R.IsIso S → (C R ↔ C S))
    {k : ℕ} {P : Polymatroid α} {Q : Polymatroid β} (hPQ : P.IsIso Q) :
    IsCompressionMinimalExcludedMinor k C P ↔ IsCompressionMinimalExcludedMinor k C Q := by
  suffices ∀ {γ δ : Type u} {R : Polymatroid γ} {S : Polymatroid δ},
      R.IsIso S → IsCompressionMinimalExcludedMinor k C R →
        IsCompressionMinimalExcludedMinor k C S from ⟨this hPQ, this hPQ.symm⟩
  intro γ δ R S hRS ⟨hR, hall⟩
  refine ⟨(hRS.isExcludedMinor_iff hIso).mp hR, fun S' hS' ↦ ?_⟩
  obtain ⟨R', hR', hS'R'⟩ := hRS.symm.exists_isCompression_isIso hS'
  exact (hIso hS'R').mpr (hall R' hR')

/-- Single high-rank excluded-minor compression step from `P` to `Q`. -/
def IsExcludedMinorCompressionStep (k : ℕ) (C : Polymatroid α → Prop)
    (P Q : Polymatroid α) : Prop :=
  IsExcludedMinor C P ∧ IsExcludedMinor C Q ∧ IsHighRankCompression k Q P

/-- Unfolded definition of `Polymatroid.IsExcludedMinorCompressionStep`. -/
lemma isExcludedMinorCompressionStep_def (k : ℕ) (C : Polymatroid α → Prop)
    (P Q : Polymatroid α) :
    IsExcludedMinorCompressionStep k C P Q ↔
      IsExcludedMinor C P ∧ IsExcludedMinor C Q ∧ IsHighRankCompression k Q P := Iff.rfl

lemma IsExcludedMinorCompressionStep.ncard_ground_lt
    (h : IsExcludedMinorCompressionStep k C P Q) : Q.E.ncard < P.E.ncard :=
  h.2.2.ncard_ground_lt

/-- Well-founded decompression induction principle for excluded minors: if `C` satisfies the
compression lemma property (every high-rank compression of an excluded minor outside `C` remains
an excluded minor), then a property `Motive` holding on all compression-minimal excluded minors
and preserved under high-rank excluded-minor decompression holds for every excluded minor. -/
theorem isExcludedMinor_compression_induction {k : ℕ} {C Motive : Polymatroid α → Prop}
    (hcomp : ∀ ⦃P : Polymatroid α⦄ ⦃e : α⦄ ⦃l : ℕ⦄,
      IsExcludedMinor C P → e ∈ P.E → 2 ≤ P.rk {e} → 1 ≤ l → l ≤ k - 1 →
      ¬ C (P.lCompress e l) → IsExcludedMinor C (P.lCompress e l))
    (hbase : ∀ ⦃Q : Polymatroid α⦄, IsCompressionMinimalExcludedMinor k C Q → Motive Q)
    (hstep : ∀ ⦃P Q : Polymatroid α⦄,
      IsExcludedMinor C P → IsExcludedMinor C Q → IsHighRankCompression k Q P →
      Motive Q → Motive P)
    {P : Polymatroid α} (hP : IsExcludedMinor C P) : Motive P := by
  suffices ∀ n, ∀ P : Polymatroid α, P.E.ncard = n → IsExcludedMinor C P → Motive P from
    this P.E.ncard P rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hn hP
    by_cases hmin : ∀ Q, IsCompression k Q P → C Q
    · exact hbase ⟨hP, hmin⟩
    · push Not at hmin
      obtain ⟨Q, hQcomp, hQnot⟩ := hmin
      have hQhr : IsHighRankCompression k Q P := hP.isHighRankCompression_of_not_mem hQcomp hQnot
      obtain ⟨l, hl1, hlk, e, he, hrk, rfl⟩ := hQhr
      have hQex : IsExcludedMinor C (P.lCompress e l) := hcomp hP he hrk hl1 hlk hQnot
      have hlt : (P.lCompress e l).E.ncard < n := hn ▸ hQcomp.ncard_ground_lt
      exact hstep hP hQex ⟨l, hl1, hlk, e, he, hrk, rfl⟩ (ih _ hlt _ rfl hQex)

/-- Compression descent theorem: if `C` satisfies the compression lemma property, then every
excluded minor `P` for `C` reduces via a finite sequence of high-rank excluded-minor compressions
to a compression-minimal excluded minor `Q`. -/
theorem exists_reflTransGen_isCompressionMinimalExcludedMinor {k : ℕ} {C : Polymatroid α → Prop}
    (hcomp : ∀ ⦃P : Polymatroid α⦄ ⦃e : α⦄ ⦃l : ℕ⦄,
      IsExcludedMinor C P → e ∈ P.E → 2 ≤ P.rk {e} → 1 ≤ l → l ≤ k - 1 →
      ¬ C (P.lCompress e l) → IsExcludedMinor C (P.lCompress e l))
    {P : Polymatroid α} (hP : IsExcludedMinor C P) :
    ∃ Q : Polymatroid α,
      Relation.ReflTransGen (IsExcludedMinorCompressionStep k C) P Q ∧
        IsCompressionMinimalExcludedMinor k C Q :=
  isExcludedMinor_compression_induction
    (Motive := fun P ↦ ∃ Q : Polymatroid α,
      Relation.ReflTransGen (IsExcludedMinorCompressionStep k C) P Q ∧
        IsCompressionMinimalExcludedMinor k C Q)
    hcomp (fun _ hmin ↦ ⟨_, Relation.ReflTransGen.refl, hmin⟩)
    (fun _ _ hP' hQ' hhr ⟨R, hchain, hRmin⟩ ↦
      ⟨R, Relation.ReflTransGen.head ⟨hP', hQ', hhr⟩ hchain, hRmin⟩)
    hP

end Descent

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity witness for `IsHighRankCompression` (and `IsCompression`) on any nontrivial
carrier `α` whenever `2 ≤ k`. -/
theorem exists_isHighRankCompression (α : Type*) [Nontrivial α] {k : ℕ} (hk : 2 ≤ k) :
    ∃ Q P : Polymatroid α, Q.E.Nonempty ∧ P.IsKPolymatroid k ∧ IsHighRankCompression k Q P := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let P : Polymatroid α := uniformOn {a, b} ((finite_singleton b).insert a) 2 3
  refine ⟨P.lCompress a 1, P, ⟨b, lCompress_ground P a 1 ▸
      ⟨mem_insert_of_mem a (mem_singleton b), hab.symm⟩⟩,
    (uniformOn_isKPolymatroid _ _ 2 3).mono hk, 1, le_rfl, by omega, a, mem_insert a {b}, ?_, rfl⟩
  rw [uniformOn_rk_of_subset _ 2 3 (singleton_subset_iff.mpr (mem_insert a {b})), ncard_singleton]
  omega

/-- Non-vacuity witness for `IsCompression` on any nontrivial carrier `α` whenever `2 ≤ k`. -/
theorem exists_isCompression (α : Type*) [Nontrivial α] {k : ℕ} (hk : 2 ≤ k) :
    ∃ Q P : Polymatroid α, Q.E.Nonempty ∧ P.IsKPolymatroid k ∧ IsCompression k Q P := by
  obtain ⟨Q, P, hne, hP, hhr⟩ := exists_isHighRankCompression α hk
  exact ⟨Q, P, hne, hP, hhr.isCompression⟩

/-- Non-tautology witness for `IsCompression` on any nontrivial carrier `α`. -/
theorem exists_not_isCompression (α : Type*) [Nontrivial α] (k : ℕ) :
    ∃ Q P : Polymatroid α, Q.E = P.E ∧ Q.E.Nonempty ∧ ¬ IsCompression k Q P := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  exact ⟨singleton a 2, singleton a 2, rfl, ⟨a, mem_singleton a⟩, fun h ↦ h.ne rfl⟩

/-- Non-vacuity witness for `IsCompressionMinimalExcludedMinor`: `singleton a (k + 1)` is a
compression-minimal excluded minor for `IsKPolymatroid k`. -/
theorem exists_isCompressionMinimalExcludedMinor (α : Type*) [Nontrivial α] (k : ℕ) :
    ∃ P : Polymatroid α,
      P.E.Nonempty ∧ IsCompressionMinimalExcludedMinor k (IsKPolymatroid k) P := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  refine ⟨singleton a (k + 1), ⟨a, mem_singleton a⟩, ?_, fun Q hQ ↦ ?_⟩
  · rw [isExcludedMinor_iff_forall_elem (isMinorClosed_isKPolymatroid k)]
    refine ⟨by rw [isKPolymatroid_singleton_iff]; omega, fun e he ↦ ?_⟩
    obtain rfl : e = a := mem_singleton_iff.mp he
    exact ⟨fun _ hx ↦ by simp at hx, fun _ hx ↦ by simp at hx⟩
  · obtain ⟨l, _, _, e, he, rfl⟩ := hQ
    obtain rfl : e = a := mem_singleton_iff.mp he
    exact fun _ hx ↦ by simp at hx

/-- Non-tautology witness for `IsCompressionMinimalExcludedMinor` on any nontrivial carrier `α`. -/
theorem exists_not_isCompressionMinimalExcludedMinor (α : Type*) [Nontrivial α] (k : ℕ) :
    ∃ P : Polymatroid α,
      P.E.Nonempty ∧ ¬ IsCompressionMinimalExcludedMinor k (IsKPolymatroid k) P := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  exact ⟨singleton a k, ⟨a, mem_singleton a⟩,
    fun h ↦ h.1.1 (by rw [isKPolymatroid_singleton_iff])⟩

/-- Active separation witness for `3 ≤ k`: there exist a minor-closed class `C` and an excluded
minor `P` for `C` that is not compression-minimal (two planes spanning rank `4` compressing to a
line). -/
theorem exists_isExcludedMinor_not_isCompressionMinimal (α : Type*) [Nontrivial α] {k : ℕ}
    (hk : 3 ≤ k) :
    ∃ (C : Polymatroid α → Prop) (P : Polymatroid α),
      IsMinorClosed C ∧ IsExcludedMinor C P ∧ ¬ IsCompressionMinimalExcludedMinor k C P := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let C : Polymatroid α → Prop := fun R ↦
    ∀ Q : Polymatroid α, Q.IsMinor R → ¬ (Q.E.ncard = 1 ∧ Q.r = 2) ∧ ¬ (Q.E.ncard = 2 ∧ Q.r = 4)
  let hfin : ({a, b} : Set α).Finite := (finite_singleton b).insert a
  let P : Polymatroid α := uniformOn {a, b} hfin 3 4
  have hC : IsMinorClosed C := fun _ _ hQP hP R hRQ ↦ hP R (hRQ.trans hQP)
  have hcardP : P.E.ncard = 2 := by rw [uniformOn_ground, ncard_pair hab]
  have hrP : P.r = 4 := by rw [uniformOn_r, ncard_pair hab]; rfl
  have hnotP : ¬ C P := fun h ↦ (h P (isMinor_refl P)).2 ⟨hcardP, hrP⟩
  have hC_of_singleton : ∀ (R : Polymatroid α) (y : α), R.E = {y} → R.r ≠ 2 → C R :=
    fun R y hRE hRr Q hQ ↦ by
      have hle : Q.E.ncard ≤ 1 :=
        (ncard_le_ncard hQ.subset_ground R.finite_ground).trans_eq (by rw [hRE, ncard_singleton])
      refine ⟨fun ⟨hc, hr⟩ ↦ ?_, fun ⟨hc, _⟩ ↦ by omega⟩
      have hEq : Q.E = R.E :=
        eq_of_subset_of_ncard_le hQ.subset_ground (by rw [hRE, ncard_singleton, hc]) R.finite_ground
      exact hRr (hQ.eq_of_ground_eq hEq ▸ hr)
  have hpair_sdiff : ∀ x y : α, x ≠ y → ({x, y} : Set α) \ {x} = {y} := fun x y hxy ↦ by
    ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hxy.symm⟩⟩
  have hr_sing : ∀ z ∈ P.E, P.rk {z} = 3 := fun z hz ↦ by
    rw [uniformOn_rk_of_subset hfin 3 4 (singleton_subset_iff.mpr hz), ncard_singleton]; rfl
  have hdel_contract : ∀ x y : α, x ≠ y → P.E = {x, y} →
      C (P.delete {x}) ∧ C (P.contract {x}) := fun x y hxy hxyE ↦ by
    have hEdel : (P.delete {x}).E = {y} := by rw [delete_ground, hxyE, hpair_sdiff x y hxy]
    have hEcon : (P.contract {x}).E = {y} := by rw [contract_ground, hxyE, hpair_sdiff x y hxy]
    have hyE : y ∈ P.E := hxyE ▸ mem_insert_of_mem x (mem_singleton y)
    have hxE : x ∈ P.E := hxyE ▸ mem_insert x {y}
    have hr_del : (P.delete {x}).r = 3 := by
      rw [r_def, hEdel, delete_rk_of_subset P (by rw [hxyE, hpair_sdiff x y hxy]), hr_sing y hyE]
    have hr_con : (P.contract {x}).r = 1 := by
      rw [r_def, hEcon, contract_rk, show ({y} ∪ {x} : Set α) = P.E by rw [hxyE, union_comm]; rfl,
        rk_ground, hrP, hr_sing x hxE]
    exact ⟨hC_of_singleton _ y hEdel (by omega), hC_of_singleton _ y hEcon (by omega)⟩
  have hExP : IsExcludedMinor C P := by
    rw [isExcludedMinor_iff_forall_elem hC]
    refine ⟨hnotP, fun e he ↦ ?_⟩
    rcases he with h | h
    · rw [h]; exact hdel_contract a b hab rfl
    · rw [h]; exact hdel_contract b a hab.symm (by rw [uniformOn_ground, pair_comm])
  refine ⟨C, P, hC, hExP, fun ⟨_, hall⟩ ↦ ?_⟩
  have hcomp : IsCompression k (P.lCompress a 2) P :=
    ⟨2, by omega, by omega, a, mem_insert a {b}, rfl⟩
  have hEcomp : (P.lCompress a 2).E = {b} := by
    rw [lCompress_ground, uniformOn_ground, hpair_sdiff a b hab]
  have hcardQ : (P.lCompress a 2).E.ncard = 1 := by rw [hEcomp, ncard_singleton]
  have hrQ : (P.lCompress a 2).r = 2 := by
    rw [lCompress_r, hrP, show P.E \ {a} = {b} from hEcomp,
      hr_sing b (mem_insert_of_mem a (mem_singleton b)), hr_sing a (mem_insert a {b})]; rfl
  exact (hall _ hcomp _ (isMinor_refl _)).1 ⟨hcardQ, hrQ⟩

end Witnesses

end Polymatroid
