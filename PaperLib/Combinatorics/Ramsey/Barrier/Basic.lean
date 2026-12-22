module

public import Mathlib.Data.Finset.Max
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Rank

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Fronts, Barriers, Nash-Williams' Theorem, and Ordinal Front Rank

Foundational combinatorial theory of fronts, barriers, and ordinal rank on finite subsets of `ℕ`:
1. Initial segments, tails, restrictions, trees, and extensions.
2. Ramsey, Nash-Williams (thin), and Sperner families, finite partitions, and Nash-Williams'
   theorem.
3. Fronts, barriers, well-foundedness of extensions, ordinal front rank, and the extensions lemma.
4. Uniform `n`-element barriers, exact finite-rank thinning, and a non-Sperner rank-2 sharpness
   counterexample.

## Main declarations

- `Combinatorics.IsInitSeg`, `Combinatorics.IsProperInitSeg`, `Combinatorics.IsSetInitSeg`,
  `Combinatorics.SetLt`, `Combinatorics.tailAbove`, `Combinatorics.tailAfter`,
  `Combinatorics.restrict`, `Combinatorics.treeOf`, `Combinatorics.extensions`
- `Combinatorics.IsRamsey`, `Combinatorics.IsThin`, `Combinatorics.IsSperner`,
  `Combinatorics.isRamsey_iff_finite_partition`, `Combinatorics.IsThin.isRamsey`
- `Combinatorics.IsFront`, `Combinatorics.IsBarrier`,
  `Combinatorics.IsFront.wellFounded_extensions`, `Combinatorics.frontRank`,
  `Combinatorics.rank`, `Combinatorics.IsFront.frontRank_eq_iSup`,
  `Combinatorics.frontRank_lt_omega1`, `Combinatorics.IsFront.extensions`,
  `Combinatorics.IsBarrier.extensions`, `Combinatorics.IsFront.frontRank_union_eq`,
  `Combinatorics.IsFront.rank_extensions_eq`, `Combinatorics.IsFront.rank_extensions_lt`
- `Combinatorics.uniformBarrier`, `Combinatorics.isBarrier_uniformBarrier`,
  `Combinatorics.rank_uniformBarrier`,
  `Combinatorics.IsBarrier.exists_restrict_eq_uniformBarrier_of_rank_natCast`,
  `Combinatorics.IsFront.exists_restrict_eq_uniformBarrier_of_rank_natCast`,
  `Combinatorics.exists_isFront_rank_two_not_restrict_uniformBarrier_two`

## References

* Vinicius de Oliveira Rodrigues, Paul Jan Szeptycki, Artur Hideyuki Tomita, *Countable
  compactness in powers of topological groups and Ramsey theoretic variations of compactness*,
  arXiv:2608.08943 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
namespace Combinatorics
section InitialSegmentsAndTails

/-- `a : Finset ℕ` is an **initial segment** of `b : Finset ℕ` (`a ⊑ b`). -/
def IsInitSeg (a b : Finset ℕ) : Prop :=
  a ⊆ b ∧ ∀ ⦃n m⦄, n ∈ b → m ∈ b → n < m → m ∈ a → n ∈ a
lemma isInitSeg_def (a b : Finset ℕ) :
    IsInitSeg a b = (a ⊆ b ∧ ∀ ⦃n m⦄, n ∈ b → m ∈ b → n < m → m ∈ a → n ∈ a) := rfl
@[grind =] lemma isInitSeg_iff {a b : Finset ℕ} :
    IsInitSeg a b ↔ a ⊆ b ∧ ∀ ⦃n m⦄, n ∈ b → m ∈ b → n < m → m ∈ a → n ∈ a := Iff.rfl
@[simp, grind .] lemma isInitSeg_refl (a : Finset ℕ) : IsInitSeg a a :=
  ⟨Finset.Subset.rfl, fun _ _ hn _ _ _ ↦ hn⟩
lemma IsInitSeg.subset {a b : Finset ℕ} (h : IsInitSeg a b) : a ⊆ b := h.1
lemma IsInitSeg.mem_of_lt {a b : Finset ℕ} (h : IsInitSeg a b) {n m : ℕ}
    (hn : n ∈ b) (hm : m ∈ a) (hnm : n < m) : n ∈ a := h.2 hn (h.subset hm) hnm hm
lemma IsInitSeg.lt_of_notMem {a b : Finset ℕ} (h : IsInitSeg a b) {n m : ℕ}
    (hn : n ∈ a) (hm : m ∈ b) (hma : m ∉ a) : n < m :=
  lt_of_not_ge fun hle ↦ hma (hle.eq_or_lt.elim (· ▸ hn) (h.mem_of_lt hm hn))
lemma IsInitSeg.antisymm {a b : Finset ℕ} (hab : IsInitSeg a b) (hba : IsInitSeg b a) :
    a = b := Finset.Subset.antisymm hab.subset hba.subset
lemma IsInitSeg.trans {a b c : Finset ℕ} (hab : IsInitSeg a b) (hbc : IsInitSeg b c) :
    IsInitSeg a c := ⟨hab.subset.trans hbc.subset, fun _ _ hn _ hnm hma ↦
  hab.mem_of_lt (hbc.mem_of_lt hn (hab.subset hma) hnm) hma hnm⟩
@[simp, grind .] lemma isInitSeg_empty (b : Finset ℕ) : IsInitSeg ∅ b :=
  ⟨Finset.empty_subset b, fun _ _ _ _ _ hm ↦ False.elim (Finset.notMem_empty _ hm)⟩
@[simp, grind =] lemma isInitSeg_empty_right {a : Finset ℕ} : IsInitSeg a ∅ ↔ a = ∅ :=
  ⟨fun h ↦ Finset.subset_empty.mp h.subset, fun h ↦ h ▸ isInitSeg_refl ∅⟩
lemma IsInitSeg.linear_of_isInitSeg {a b c : Finset ℕ}
    (ha : IsInitSeg a c) (hb : IsInitSeg b c) : IsInitSeg a b ∨ IsInitSeg b a := by
  by_cases hsub : a ⊆ b
  · exact Or.inl ⟨hsub, fun n _ hnb _ hnm hma ↦ ha.mem_of_lt (hb.subset hnb) hma hnm⟩
  · obtain ⟨x, hxa, hxb⟩ := Finset.not_subset.mp hsub
    exact Or.inr ⟨fun y hyb ↦ ha.mem_of_lt (hb.subset hyb) hxa
      (hb.lt_of_notMem hyb (ha.subset hxa) hxb),
      fun _ _ hna _ hnm hmb ↦ hb.mem_of_lt (ha.subset hna) hmb hnm⟩
/-- `a : Finset ℕ` is a **proper initial segment** of `b : Finset ℕ` (`a ⊏ b`). -/
def IsProperInitSeg (a b : Finset ℕ) : Prop := IsInitSeg a b ∧ a ≠ b
lemma isProperInitSeg_def (a b : Finset ℕ) :
    IsProperInitSeg a b = (IsInitSeg a b ∧ a ≠ b) := rfl
@[simp, grind =] lemma isProperInitSeg_iff {a b : Finset ℕ} :
    IsProperInitSeg a b ↔ IsInitSeg a b ∧ a ≠ b := Iff.rfl
lemma IsProperInitSeg.isInitSeg {a b : Finset ℕ} (h : IsProperInitSeg a b) : IsInitSeg a b := h.1
lemma IsProperInitSeg.ne {a b : Finset ℕ} (h : IsProperInitSeg a b) : a ≠ b := h.2
lemma IsProperInitSeg.ssubset {a b : Finset ℕ} (h : IsProperInitSeg a b) : a ⊂ b :=
  h.isInitSeg.subset.ssubset_of_ne h.ne
lemma IsProperInitSeg.card_lt {a b : Finset ℕ} (h : IsProperInitSeg a b) : a.card < b.card :=
  Finset.card_lt_card h.ssubset
lemma IsProperInitSeg.irrefl (a : Finset ℕ) : ¬ IsProperInitSeg a a := fun h ↦ h.ne rfl
lemma IsProperInitSeg.trans {a b c : Finset ℕ} (hab : IsProperInitSeg a b)
    (hbc : IsProperInitSeg b c) : IsProperInitSeg a c :=
  ⟨hab.isInitSeg.trans hbc.isInitSeg, fun h ↦ (hab.card_lt.trans hbc.card_lt).ne (congrArg _ h)⟩
lemma IsProperInitSeg.trans_isInitSeg {a b c : Finset ℕ} (hab : IsProperInitSeg a b)
    (hbc : IsInitSeg b c) : IsProperInitSeg a c := ⟨hab.isInitSeg.trans hbc,
  fun h ↦ (hab.card_lt.trans_le (Finset.card_le_card hbc.subset)).ne (congrArg Finset.card h)⟩
lemma IsInitSeg.trans_isProperInitSeg {a b c : Finset ℕ} (hab : IsInitSeg a b)
    (hbc : IsProperInitSeg b c) : IsProperInitSeg a c := ⟨hab.trans hbc.isInitSeg,
  fun h ↦ ((Finset.card_le_card hab.subset).trans_lt hbc.card_lt).ne (congrArg Finset.card h)⟩

/-- `a : Finset ℕ` is an **initial segment** of `M : Set ℕ` (`a ⊑ M`). -/
def IsSetInitSeg (a : Finset ℕ) (M : Set ℕ) : Prop :=
  (a : Set ℕ) ⊆ M ∧ ∀ ⦃n m⦄, n ∈ M → m ∈ M → n < m → m ∈ a → n ∈ a
lemma isSetInitSeg_def (a : Finset ℕ) (M : Set ℕ) :
    IsSetInitSeg a M =
      ((a : Set ℕ) ⊆ M ∧ ∀ ⦃n m⦄, n ∈ M → m ∈ M → n < m → m ∈ a → n ∈ a) := rfl
@[grind =] lemma isSetInitSeg_iff {a : Finset ℕ} {M : Set ℕ} :
    IsSetInitSeg a M ↔ (a : Set ℕ) ⊆ M ∧ ∀ ⦃n m⦄, n ∈ M → m ∈ M → n < m → m ∈ a → n ∈ a := Iff.rfl
@[simp, grind .] lemma isSetInitSeg_empty (M : Set ℕ) : IsSetInitSeg ∅ M :=
  ⟨by simp, fun _ _ _ _ _ hm ↦ False.elim (Finset.notMem_empty _ hm)⟩
lemma IsSetInitSeg.subset {a : Finset ℕ} {M : Set ℕ} (h : IsSetInitSeg a M) : (a : Set ℕ) ⊆ M := h.1
lemma IsSetInitSeg.mem_of_lt {a : Finset ℕ} {M : Set ℕ} (h : IsSetInitSeg a M) {n m : ℕ}
    (hn : n ∈ M) (hm : m ∈ a) (hnm : n < m) : n ∈ a := h.2 hn (h.subset hm) hnm hm
lemma IsSetInitSeg.lt_of_notMem {a : Finset ℕ} {M : Set ℕ} (h : IsSetInitSeg a M) {n m : ℕ}
    (hn : n ∈ a) (hm : m ∈ M) (hma : m ∉ a) : n < m :=
  lt_of_not_ge fun hle ↦ hma (hle.eq_or_lt.elim (· ▸ hn) (h.mem_of_lt hm hn))
@[simp, grind =] lemma isSetInitSeg_coe_iff {a b : Finset ℕ} :
    IsSetInitSeg a (b : Set ℕ) ↔ IsInitSeg a b :=
  ⟨fun ⟨hsub, h⟩ ↦ ⟨Finset.coe_subset.mp hsub, h⟩, fun ⟨hsub, h⟩ ↦ ⟨Finset.coe_subset.mpr hsub, h⟩⟩
lemma IsInitSeg.trans_isSetInitSeg {a b : Finset ℕ} {M : Set ℕ}
    (hab : IsInitSeg a b) (hbM : IsSetInitSeg b M) : IsSetInitSeg a M :=
  ⟨(Finset.coe_subset.mpr hab.subset).trans hbM.subset, fun _ _ hn _ hnm hma ↦
    hab.mem_of_lt (hbM.mem_of_lt hn (hab.subset hma) hnm) hma hnm⟩
lemma IsSetInitSeg.linear {a b : Finset ℕ} {M : Set ℕ}
    (ha : IsSetInitSeg a M) (hb : IsSetInitSeg b M) : IsInitSeg a b ∨ IsInitSeg b a := by
  by_cases hsub : a ⊆ b
  · exact Or.inl ⟨hsub, fun n _ hnb _ hnm hma ↦ ha.mem_of_lt (hb.subset hnb) hma hnm⟩
  · obtain ⟨x, hxa, hxb⟩ := Finset.not_subset.mp hsub
    exact Or.inr ⟨fun y hyb ↦ ha.mem_of_lt (hb.subset hyb) hxa
      (hb.lt_of_notMem hyb (ha.subset hxa) hxb), fun _ _ hna _ hnm hmb ↦
        hb.mem_of_lt (ha.subset hna) hmb hnm⟩
lemma IsSetInitSeg.eq_of_card_eq {a b : Finset ℕ} {M : Set ℕ}
    (ha : IsSetInitSeg a M) (hb : IsSetInitSeg b M) (hcard : a.card = b.card) : a = b :=
  (ha.linear hb).elim (fun h ↦ Finset.eq_of_subset_of_card_le h.subset hcard.ge)
    fun h ↦ (Finset.eq_of_subset_of_card_le h.subset hcard.le).symm
lemma exists_isSetInitSeg_card {M : Set ℕ} (hM : M.Infinite) (n : ℕ) :
    ∃ a : Finset ℕ, IsSetInitSeg a M ∧ a.card = n := by
  classical
  let a : Finset ℕ := (Finset.range n).image (Nat.nth (· ∈ M))
  have ha_inj : Set.InjOn (Nat.nth (· ∈ M)) (Finset.range n) := fun _ _ _ _ h ↦
    Nat.nth_injective hM h
  refine ⟨a, ⟨fun x hx ↦ ?_, fun x y hxM _ hxy hy ↦ ?_⟩, ?_⟩
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact Nat.nth_mem_of_infinite hM k
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, _, rfl⟩ := Nat.exists_lt_card_nth_eq hxM
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (((Nat.nth_lt_nth hM).mp hxy).trans (Finset.mem_range.mp hk)))
  · dsimp only [a]; rw [Finset.card_image_of_injOn ha_inj, Finset.card_range]

/-- Strict block ordering `a < b` on `Finset ℕ`. -/
def SetLt (a b : Finset ℕ) : Prop := ∀ n ∈ a, ∀ m ∈ b, n < m
lemma setLt_def (a b : Finset ℕ) : SetLt a b = ∀ n ∈ a, ∀ m ∈ b, n < m := rfl
@[grind =] lemma setLt_iff {a b : Finset ℕ} :
    SetLt a b ↔ ∀ n ∈ a, ∀ m ∈ b, n < m := Iff.rfl
@[simp, grind .] lemma setLt_empty_left (b : Finset ℕ) : SetLt ∅ b :=
  fun _ hn ↦ False.elim (Finset.notMem_empty _ hn)
@[simp, grind .] lemma setLt_empty_right (a : Finset ℕ) : SetLt a ∅ :=
  fun _ _ _ hm ↦ False.elim (Finset.notMem_empty _ hm)
lemma SetLt.disjoint {a b : Finset ℕ} (h : SetLt a b) : Disjoint a b :=
  Finset.disjoint_left.mpr fun n hna hnb ↦ (h n hna n hnb).false
lemma SetLt.mono_left {a₁ a₂ b : Finset ℕ} (h : SetLt a₂ b) (ha : a₁ ⊆ a₂) : SetLt a₁ b :=
  fun n hn ↦ h n (ha hn)
lemma SetLt.mono_right {a b₁ b₂ : Finset ℕ} (h : SetLt a b₂) (hb : b₁ ⊆ b₂) : SetLt a b₁ :=
  fun n hn m hm ↦ h n hn m (hb hm)
lemma SetLt.isInitSeg_union {a b : Finset ℕ} (h : SetLt a b) : IsInitSeg a (a ∪ b) :=
  ⟨Finset.subset_union_left, fun _ _ hn _ hnm hma ↦ (Finset.mem_union.mp hn).elim id
    fun hnb ↦ False.elim ((h _ hma _ hnb).asymm hnm)⟩
lemma IsInitSeg.setLt_sdiff {a b : Finset ℕ} (h : IsInitSeg a b) : SetLt a (b \ a) :=
  fun _ hna _ hm ↦ h.lt_of_notMem hna (Finset.mem_sdiff.mp hm).1 (Finset.mem_sdiff.mp hm).2
lemma SetLt.isInitSeg_union_left {a b c : Finset ℕ} (hac : SetLt a c)
    (hbc : IsInitSeg b c) : IsInitSeg (a ∪ b) (a ∪ c) := by
  refine ⟨Finset.union_subset_union_right hbc.subset, fun _ _ hn _ hnm hm ↦ ?_⟩
  rcases Finset.mem_union.mp hm with hma | hmb <;> rcases Finset.mem_union.mp hn with hna | hnc
  · exact Finset.mem_union_left b hna
  · exact False.elim ((hac _ hma _ hnc).asymm hnm)
  · exact Finset.mem_union_left b hna
  · exact Finset.mem_union_right a (hbc.mem_of_lt hnc hmb hnm)

/-- Tail `A ↾> n = {m ∈ A | n < m}` strictly above `n : ℕ`. -/
def tailAbove (A : Set ℕ) (n : ℕ) : Set ℕ := {m ∈ A | n < m}
lemma tailAbove_def (A : Set ℕ) (n : ℕ) : tailAbove A n = {m ∈ A | n < m} := rfl
@[simp, grind =] lemma mem_tailAbove_iff {A : Set ℕ} {n m : ℕ} :
    m ∈ tailAbove A n ↔ m ∈ A ∧ n < m := Iff.rfl
lemma tailAbove_subset (A : Set ℕ) (n : ℕ) : tailAbove A n ⊆ A := fun _ hm ↦ hm.1
lemma tailAbove_infinite {A : Set ℕ} (hA : A.Infinite) (n : ℕ) : (tailAbove A n).Infinite := by
  refine (hA.sdiff (Set.finite_Iic n)).mono ?_
  rintro _ ⟨hmA, hnm⟩; exact ⟨hmA, not_le.mp hnm⟩
lemma tailAbove_mono {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) : tailAbove A n ⊆ tailAbove B n :=
  fun _ ⟨hmA, hnm⟩ ↦ ⟨h hmA, hnm⟩
lemma tailAbove_anti_right (A : Set ℕ) {n m : ℕ} (h : n ≤ m) :
    tailAbove A m ⊆ tailAbove A n := fun _ ⟨hkA, hmk⟩ ↦ ⟨hkA, h.trans_lt hmk⟩

/-- Tail `A ↾_s` strictly above all elements of `s : Finset ℕ`. -/
def tailAfter (A : Set ℕ) (s : Finset ℕ) : Set ℕ :=
  if h : s.Nonempty then tailAbove A (s.max' h) else A
lemma tailAfter_def (A : Set ℕ) (s : Finset ℕ) :
    tailAfter A s = if h : s.Nonempty then tailAbove A (s.max' h) else A := rfl
@[simp, grind =] lemma tailAfter_empty (A : Set ℕ) : tailAfter A ∅ = A := by simp [tailAfter]
lemma tailAfter_of_nonempty {A : Set ℕ} {s : Finset ℕ} (h : s.Nonempty) :
    tailAfter A s = tailAbove A (s.max' h) := by simp [tailAfter, h]
@[simp, grind =] lemma mem_tailAfter_iff {A : Set ℕ} {s : Finset ℕ} {m : ℕ} :
    m ∈ tailAfter A s ↔ m ∈ A ∧ ∀ n ∈ s, n < m := by
  by_cases hs : s.Nonempty
  · rw [tailAfter_of_nonempty hs, mem_tailAbove_iff]
    exact and_congr_right fun _ ↦ ⟨fun hlt n hn ↦ (Finset.le_max' s n hn).trans_lt hlt,
      fun h ↦ h (s.max' hs) (Finset.max'_mem s hs)⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, tailAfter_empty]; simp
@[simp, grind =] lemma tailAfter_singleton (A : Set ℕ) (n : ℕ) :
    tailAfter A {n} = tailAbove A n := by ext m; simp
lemma tailAfter_subset (A : Set ℕ) (s : Finset ℕ) : tailAfter A s ⊆ A :=
  fun _ hm ↦ (mem_tailAfter_iff.mp hm).1
lemma tailAfter_infinite {A : Set ℕ} (hA : A.Infinite) (s : Finset ℕ) :
    (tailAfter A s).Infinite := by
  by_cases hs : s.Nonempty
  · rw [tailAfter_of_nonempty hs]; exact tailAbove_infinite hA (s.max' hs)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, tailAfter_empty]; exact hA
lemma tailAfter_mono {A B : Set ℕ} (h : A ⊆ B) (s : Finset ℕ) :
    tailAfter A s ⊆ tailAfter B s :=
  fun _ hm ↦ mem_tailAfter_iff.mpr ⟨h (mem_tailAfter_iff.mp hm).1, (mem_tailAfter_iff.mp hm).2⟩
lemma tailAfter_anti_right (A : Set ℕ) {s t : Finset ℕ} (h : s ⊆ t) :
    tailAfter A t ⊆ tailAfter A s := fun _ hm ↦ mem_tailAfter_iff.mpr
  ⟨(mem_tailAfter_iff.mp hm).1, fun _ hn ↦ (mem_tailAfter_iff.mp hm).2 _ (h hn)⟩
@[simp, grind =] lemma tailAfter_union (A : Set ℕ) (s t : Finset ℕ) :
    tailAfter (tailAfter A s) t = tailAfter A (s ∪ t) := by
  ext m; simp only [mem_tailAfter_iff, Finset.mem_union]
  exact ⟨fun ⟨⟨h, hs⟩, ht⟩ ↦ ⟨h, fun n hn ↦ hn.elim (hs n) (ht n)⟩,
    fun ⟨h, hn⟩ ↦ ⟨⟨h, fun n hns ↦ hn n (Or.inl hns)⟩, fun n hnt ↦ hn n (Or.inr hnt)⟩⟩
lemma tailAfter_insert (A : Set ℕ) (n : ℕ) (s : Finset ℕ) :
    tailAfter A (insert n s) = tailAbove (tailAfter A s) n := by
  ext m; simp [and_comm, and_left_comm]
lemma setLt_of_subset_tailAfter {A : Set ℕ} {s t : Finset ℕ}
    (ht : (t : Set ℕ) ⊆ tailAfter A s) : SetLt s t :=
  fun n hn _ hm ↦ (mem_tailAfter_iff.mp (ht hm)).2 n hn
lemma isSetInitSeg_union_of_subset_tailAfter {A : Set ℕ} {s : Finset ℕ} {B : Set ℕ}
    (hB : B ⊆ tailAfter A s) : IsSetInitSeg s ((s : Set ℕ) ∪ B) :=
  ⟨Set.subset_union_left, fun _ _ hn _ hnm hma ↦
    hn.elim id fun hnB ↦ False.elim (((mem_tailAfter_iff.mp (hB hnB)).2 _ hma).asymm hnm)⟩

/-- Restriction `ℱ ↾ M = {s ∈ ℱ | (s : Set ℕ) ⊆ M}`. -/
def restrict (ℱ : Set (Finset ℕ)) (M : Set ℕ) : Set (Finset ℕ) := {s ∈ ℱ | (s : Set ℕ) ⊆ M}
lemma restrict_def (ℱ : Set (Finset ℕ)) (M : Set ℕ) :
    restrict ℱ M = {s ∈ ℱ | (s : Set ℕ) ⊆ M} := rfl
@[simp, grind =] lemma mem_restrict_iff {ℱ : Set (Finset ℕ)} {M : Set ℕ} {s : Finset ℕ} :
    s ∈ restrict ℱ M ↔ s ∈ ℱ ∧ (s : Set ℕ) ⊆ M := Iff.rfl
lemma restrict_subset (ℱ : Set (Finset ℕ)) (M : Set ℕ) : restrict ℱ M ⊆ ℱ := fun _ hs ↦ hs.1
lemma restrict_mono_left {ℱ 𝒢 : Set (Finset ℕ)} (h : ℱ ⊆ 𝒢) (M : Set ℕ) :
    restrict ℱ M ⊆ restrict 𝒢 M := fun _ hs ↦ ⟨h hs.1, hs.2⟩
lemma restrict_mono_right (ℱ : Set (Finset ℕ)) {M N : Set ℕ} (h : M ⊆ N) :
    restrict ℱ M ⊆ restrict ℱ N := fun _ hs ↦ ⟨hs.1, hs.2.trans h⟩
@[simp, grind =] lemma restrict_restrict (ℱ : Set (Finset ℕ)) (M N : Set ℕ) :
    restrict (restrict ℱ M) N = restrict ℱ (M ∩ N) := by
  ext s; simp only [mem_restrict_iff, Set.subset_inter_iff, and_assoc]
lemma restrict_eq_self_of_subset {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (h : ∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) : restrict ℱ M = ℱ := by
  ext s; exact ⟨fun hs ↦ hs.1, fun hs ↦ ⟨hs, h s hs⟩⟩
@[simp, grind =] lemma restrict_univ (ℱ : Set (Finset ℕ)) : restrict ℱ Set.univ = ℱ :=
  restrict_eq_self_of_subset fun _ _ ↦ Set.subset_univ _
@[simp, grind =] lemma restrict_empty (M : Set ℕ) : restrict ∅ M = ∅ := by ext s; simp
@[simp, grind =] lemma restrict_union (ℱ 𝒢 : Set (Finset ℕ)) (M : Set ℕ) :
    restrict (ℱ ∪ 𝒢) M = restrict ℱ M ∪ restrict 𝒢 M := by
  ext s; simp only [mem_restrict_iff, Set.mem_union]; tauto
@[simp, grind =] lemma restrict_inter (ℱ 𝒢 : Set (Finset ℕ)) (M : Set ℕ) :
    restrict (ℱ ∩ 𝒢) M = restrict ℱ M ∩ restrict 𝒢 M := by
  ext s; simp only [mem_restrict_iff, Set.mem_inter_iff]; tauto

/-- The `⊑`-tree `T_ℱ = {s | ∃ t ∈ ℱ, IsInitSeg s t}` generated by `ℱ : Set (Finset ℕ)`. -/
def treeOf (ℱ : Set (Finset ℕ)) : Set (Finset ℕ) := {s | ∃ t ∈ ℱ, IsInitSeg s t}
lemma treeOf_def (ℱ : Set (Finset ℕ)) : treeOf ℱ = {s | ∃ t ∈ ℱ, IsInitSeg s t} := rfl
@[simp, grind =] lemma mem_treeOf_iff {ℱ : Set (Finset ℕ)} {s : Finset ℕ} :
    s ∈ treeOf ℱ ↔ ∃ t ∈ ℱ, IsInitSeg s t := Iff.rfl
lemma subset_treeOf (ℱ : Set (Finset ℕ)) : ℱ ⊆ treeOf ℱ := fun s hs ↦ ⟨s, hs, isInitSeg_refl s⟩
lemma treeOf_mono {ℱ 𝒢 : Set (Finset ℕ)} (h : ℱ ⊆ 𝒢) : treeOf ℱ ⊆ treeOf 𝒢 :=
  fun _ ⟨t, ht, hst⟩ ↦ ⟨t, h ht, hst⟩
lemma isInitSeg_closed_treeOf {ℱ : Set (Finset ℕ)} {r s : Finset ℕ}
    (hs : s ∈ treeOf ℱ) (hrs : IsInitSeg r s) : r ∈ treeOf ℱ :=
  let ⟨t, ht, hst⟩ := hs; ⟨t, ht, hrs.trans hst⟩
@[simp, grind =] lemma treeOf_empty : treeOf ∅ = ∅ := by ext s; simp
@[simp, grind =] lemma treeOf_treeOf (ℱ : Set (Finset ℕ)) : treeOf (treeOf ℱ) = treeOf ℱ :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨t, ht, hst⟩, hrs⟩ ↦ ⟨t, ht, hrs.trans hst⟩) (subset_treeOf _)
@[simp, grind =] lemma treeOf_union (ℱ 𝒢 : Set (Finset ℕ)) :
    treeOf (ℱ ∪ 𝒢) = treeOf ℱ ∪ treeOf 𝒢 := by
  ext s; simp only [mem_treeOf_iff, Set.mem_union]
  exact ⟨fun ⟨t, ht, hst⟩ ↦ ht.elim (fun h ↦ Or.inl ⟨t, h, hst⟩) (fun h ↦ Or.inr ⟨t, h, hst⟩),
    fun h ↦ h.elim (fun ⟨t, ht, hst⟩ ↦ ⟨t, Or.inl ht, hst⟩) fun ⟨t, ht, hst⟩ ↦ ⟨t, Or.inr ht, hst⟩⟩
lemma empty_mem_treeOf_iff (ℱ : Set (Finset ℕ)) : ∅ ∈ treeOf ℱ ↔ ℱ.Nonempty :=
  ⟨fun ⟨t, ht, _⟩ ↦ ⟨t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, ht, isInitSeg_empty t⟩⟩

/-- The collection of extensions `𝒯_s = {t \ s | s ⊑ t ∈ 𝒯}` of `s : Finset ℕ` in `𝒯`. -/
def extensions (𝒯 : Set (Finset ℕ)) (s : Finset ℕ) : Set (Finset ℕ) :=
  {u | ∃ t ∈ 𝒯, IsInitSeg s t ∧ u = t \ s}
lemma extensions_def (𝒯 : Set (Finset ℕ)) (s : Finset ℕ) :
    extensions 𝒯 s = {u | ∃ t ∈ 𝒯, IsInitSeg s t ∧ u = t \ s} := rfl
@[simp, grind =] lemma mem_extensions_iff {𝒯 : Set (Finset ℕ)} {s u : Finset ℕ} :
    u ∈ extensions 𝒯 s ↔ ∃ t ∈ 𝒯, IsInitSeg s t ∧ u = t \ s := Iff.rfl
lemma mem_extensions_iff_union {𝒯 : Set (Finset ℕ)} {s u : Finset ℕ} :
    u ∈ extensions 𝒯 s ↔ SetLt s u ∧ s ∪ u ∈ 𝒯 :=
  ⟨fun ⟨_, ht, hst, hu⟩ ↦ ⟨hu ▸ hst.setLt_sdiff,
      by subst hu; rwa [Finset.union_sdiff_of_subset hst.subset]⟩,
    fun ⟨hlt, hsu⟩ ↦ ⟨s ∪ u, hsu, hlt.isInitSeg_union,
      (Finset.union_sdiff_cancel_left hlt.disjoint).symm⟩⟩
@[simp, grind =] lemma extensions_empty (s : Finset ℕ) : extensions ∅ s = ∅ := by ext u; simp
@[simp, grind =] lemma extensions_zero (𝒯 : Set (Finset ℕ)) : extensions 𝒯 ∅ = 𝒯 := by
  ext u; simp [mem_extensions_iff]
@[simp, grind =] lemma extensions_union (𝒯₁ 𝒯₂ : Set (Finset ℕ)) (s : Finset ℕ) :
    extensions (𝒯₁ ∪ 𝒯₂) s = extensions 𝒯₁ s ∪ extensions 𝒯₂ s := by
  ext u; simp only [mem_extensions_iff_union, Set.mem_union]; tauto
@[simp, grind =] lemma extensions_inter (𝒯₁ 𝒯₂ : Set (Finset ℕ)) (s : Finset ℕ) :
    extensions (𝒯₁ ∩ 𝒯₂) s = extensions 𝒯₁ s ∩ extensions 𝒯₂ s := by
  ext u; simp only [mem_extensions_iff_union, Set.mem_inter_iff]; tauto
lemma extensions_mono {𝒯₁ 𝒯₂ : Set (Finset ℕ)} (h : 𝒯₁ ⊆ 𝒯₂) (s : Finset ℕ) :
    extensions 𝒯₁ s ⊆ extensions 𝒯₂ s := fun _ ⟨t, ht, hst, hu⟩ ↦ ⟨t, h ht, hst, hu⟩
lemma extensions_extensions (𝒯 : Set (Finset ℕ)) {s t : Finset ℕ} (h : SetLt s t) :
    extensions (extensions 𝒯 s) t = extensions 𝒯 (s ∪ t) := by
  ext u; simp only [mem_extensions_iff_union, Finset.union_assoc]
  exact ⟨fun ⟨htu, hsu, hstu⟩ ↦ ⟨fun n hn m hm ↦ (Finset.mem_union.mp hn).elim
      (fun hns ↦ hsu n hns m (Finset.mem_union_right t hm)) (fun hnt ↦ htu n hnt m hm), hstu⟩,
    fun ⟨hstu, hmem⟩ ↦ ⟨fun n hn m hm ↦ hstu n (Finset.mem_union_right s hn) m hm,
      fun n hn m hm ↦ (Finset.mem_union.mp hm).elim (h n hn m)
        (fun hmu ↦ hstu n (Finset.mem_union_left t hn) m hmu), hmem⟩⟩
@[simp, grind =] lemma treeOf_extensions (ℱ : Set (Finset ℕ)) (s : Finset ℕ) :
    treeOf (extensions ℱ s) = extensions (treeOf ℱ) s := by
  ext u; rw [mem_treeOf_iff, mem_extensions_iff_union]
  constructor
  · rintro ⟨v, hv, huv⟩
    rw [mem_extensions_iff_union] at hv
    exact ⟨hv.1.mono_right huv.subset, s ∪ v, hv.2, SetLt.isInitSeg_union_left hv.1 huv⟩
  · rintro ⟨hlt, ⟨t, ht, hst⟩⟩
    refine ⟨t \ s, mem_extensions_iff_union.mpr ⟨(hlt.isInitSeg_union.trans hst).setLt_sdiff,
      by rwa [Finset.union_sdiff_of_subset (hlt.isInitSeg_union.trans hst).subset]⟩,
      ⟨fun x hxu ↦ Finset.mem_sdiff.mpr ⟨hst.subset (Finset.mem_union_right s hxu),
        fun hxs ↦ (hlt x hxs x hxu).false⟩, fun n m hn _ hnm hmu ↦ ?_⟩⟩
    have hn' := Finset.mem_sdiff.mp hn
    exact (Finset.mem_union.mp
      (hst.mem_of_lt hn'.1 (Finset.mem_union_right s hmu) hnm)).resolve_left hn'.2

end InitialSegmentsAndTails

/-! ### 2. Ramsey, Nash-Williams (Thin), and Sperner Families -/

section RamseyThinSperner

/-- A family `ℱ : Set (Finset ℕ)` is **Ramsey** if every finite coloring `c : Finset ℕ → Fin r`
becomes monochromatic on `restrict ℱ M` for some infinite `M ⊆ N` inside any infinite `N`. -/
def IsRamsey (ℱ : Set (Finset ℕ)) : Prop :=
  ∀ ⦃r : ℕ⦄ (c : Finset ℕ → Fin r) ⦃N : Set ℕ⦄, N.Infinite →
    ∃ M ⊆ N, M.Infinite ∧ ∃ i : Fin r, ∀ s ∈ restrict ℱ M, c s = i
lemma isRamsey_def (ℱ : Set (Finset ℕ)) :
    IsRamsey ℱ = (∀ ⦃r : ℕ⦄ (c : Finset ℕ → Fin r) ⦃N : Set ℕ⦄, N.Infinite →
      ∃ M ⊆ N, M.Infinite ∧ ∃ i : Fin r, ∀ s ∈ restrict ℱ M, c s = i) := rfl
@[simp, grind =] lemma isRamsey_iff {ℱ : Set (Finset ℕ)} :
    IsRamsey ℱ ↔ ∀ ⦃r : ℕ⦄ (c : Finset ℕ → Fin r) ⦃N : Set ℕ⦄, N.Infinite →
      ∃ M ⊆ N, M.Infinite ∧ ∃ i : Fin r, ∀ s ∈ restrict ℱ M, c s = i := Iff.rfl
/-- Restriction permanence for `IsRamsey`. -/
theorem IsRamsey.restrict {ℱ : Set (Finset ℕ)} (hℱ : IsRamsey ℱ) (M : Set ℕ) :
    IsRamsey (restrict ℱ M) := fun _ c _ hN ↦
  let ⟨K, hKN, hKinf, i, hi⟩ := hℱ c hN
  ⟨K, hKN, hKinf, i, fun s hs ↦ hi s ⟨hs.1.1, hs.2⟩⟩

/-- Reduction of `IsRamsey` to two-colorings `Finset ℕ → Bool`. -/
theorem isRamsey_iff_two_coloring {ℱ : Set (Finset ℕ)} :
    IsRamsey ℱ ↔ ∀ (c : Finset ℕ → Bool) ⦃N : Set ℕ⦄, N.Infinite →
      ∃ M ⊆ N, M.Infinite ∧ ∃ b : Bool, ∀ s ∈ restrict ℱ M, c s = b := by
  constructor
  · intro hℱ c N hN
    obtain ⟨M, hMN, hMinf, i, hi⟩ := hℱ (fun s ↦ if c s then (0 : Fin 2) else 1) hN
    refine ⟨M, hMN, hMinf, decide (i = 0), fun s hs ↦ ?_⟩
    have hsi := hi s hs
    cases hcs : c s <;>
      simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hsi <;> subst hsi <;> decide
  · intro htwo r c N hN
    induction r generalizing N with
    | zero => exact Fin.elim0 (c ∅)
    | succ r ih =>
      cases r with
      | zero => exact ⟨N, Set.Subset.rfl, hN, 0, fun s _ ↦ Fin.eq_zero (c s)⟩
      | succ k =>
        let c' : Finset ℕ → Bool := fun s ↦ decide ((c s).val = k + 1)
        obtain ⟨M₁, hM₁N, hM₁inf, b, hb⟩ := htwo c' hN
        cases b
        · let c'' : Finset ℕ → Fin (k + 1) := fun s ↦
            if hlt : (c s).val < k + 1 then ⟨(c s).val, hlt⟩ else 0
          obtain ⟨M₂, hM₂M₁, hM₂inf, j, hj⟩ := ih c'' hM₁inf
          refine ⟨M₂, hM₂M₁.trans hM₁N, hM₂inf, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, fun s hs ↦ ?_⟩
          have hne : (c s).val ≠ k + 1 := by
            simpa [c'] using hb s (restrict_mono_right ℱ hM₂M₁ hs)
          have hlt : (c s).val < k + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (c s).isLt) hne
          have hval : c'' s = j := hj s hs
          simp only [c'', hlt, ↓reduceDIte] at hval
          exact Fin.ext (congrArg Fin.val hval : (c s).val = j.val)
        · exact ⟨M₁, hM₁N, hM₁inf, ⟨k + 1, Nat.lt_succ_self (k + 1)⟩,
            fun s hs ↦ Fin.ext (by simpa [c'] using hb s hs)⟩

/-- Finite-partition equivalence for `IsRamsey` (for nonempty finite partitions, valid for all
families `ℱ` including `∅`). -/
theorem isRamsey_iff_finite_partition {ℱ : Set (Finset ℕ)} :
    IsRamsey ℱ ↔
      ∀ ⦃𝒢 : Set (Set (Finset ℕ))⦄, 𝒢.Finite → 𝒢.Nonempty → 𝒢.PairwiseDisjoint id →
        ⋃₀ 𝒢 = ℱ → ∀ ⦃N : Set ℕ⦄, N.Infinite →
          ∃ M ⊆ N, M.Infinite ∧ ∃ G ∈ 𝒢, restrict ℱ M = restrict G M := by
  classical
  constructor
  · intro hℱ 𝒢 h𝒢fin ⟨G₀, hG₀⟩ _ h𝒢cov N hN
    have : Fintype 𝒢 := h𝒢fin.fintype
    let e : Fin (Fintype.card 𝒢) ≃ 𝒢 := (Fintype.equivFin 𝒢).symm
    let c : Finset ℕ → Fin (Fintype.card 𝒢) := fun s ↦
      if hs : s ∈ ℱ then (Fintype.equivFin 𝒢)
        ⟨Classical.choose (Set.mem_sUnion.mp (h𝒢cov.symm ▸ hs)),
          (Classical.choose_spec (Set.mem_sUnion.mp (h𝒢cov.symm ▸ hs))).1⟩
      else (Fintype.equivFin 𝒢) ⟨G₀, hG₀⟩
    obtain ⟨M, hMN, hMinf, i, hi⟩ := hℱ c hN
    refine ⟨M, hMN, hMinf, (e i).val, (e i).property, Set.Subset.antisymm (fun s hs ↦ ?_)
      (restrict_mono_left ((Set.subset_sUnion_of_mem (e i).property).trans h𝒢cov.subset) M)⟩
    have hci : c s = i := hi s hs
    simp only [c, hs.1, ↓reduceDIte] at hci
    have heq : (⟨Classical.choose (Set.mem_sUnion.mp (h𝒢cov.symm ▸ hs.1)),
        (Classical.choose_spec (Set.mem_sUnion.mp (h𝒢cov.symm ▸ hs.1))).1⟩ : 𝒢) = e i :=
      (Fintype.equivFin 𝒢).injective (hci.trans ((Fintype.equivFin 𝒢).apply_symm_apply i).symm)
    exact ⟨by
      have hspec := (Classical.choose_spec (Set.mem_sUnion.mp (h𝒢cov.symm ▸ hs.1))).2
      rwa [← congrArg Subtype.val heq], hs.2⟩
  · intro hpart r c N hN
    cases r with
    | zero => exact Fin.elim0 (c ∅)
    | succ r =>
      let piece : Fin (r + 1) → Set (Finset ℕ) := fun i ↦ {s ∈ ℱ | c s = i}
      have hdisj : (Set.range piece).PairwiseDisjoint id := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
        exact Set.disjoint_left.mpr fun s hsi hsj ↦ hij (congrArg piece (hsi.2.symm.trans hsj.2))
      have hcov : ⋃₀ Set.range piece = ℱ := by
        ext s
        simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, piece, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, hs, _⟩ ↦ hs, fun hs ↦ ⟨c s, hs, rfl⟩⟩
      obtain ⟨M, hMN, hMinf, _, ⟨i, rfl⟩, hMG⟩ :=
        hpart (Set.finite_range piece) ⟨piece 0, 0, rfl⟩ hdisj hcov hN
      exact ⟨M, hMN, hMinf, i, fun s hs ↦ (hMG ▸ hs).1.2⟩

/-- Finite-partition equivalence for `IsRamsey` on nonempty families `ℱ`. -/
theorem isRamsey_iff_finite_partition_of_nonempty {ℱ : Set (Finset ℕ)} (hℱne : ℱ.Nonempty) :
    IsRamsey ℱ ↔
      ∀ ⦃𝒢 : Set (Set (Finset ℕ))⦄, 𝒢.Finite → 𝒢.PairwiseDisjoint id →
        ⋃₀ 𝒢 = ℱ → ∀ ⦃N : Set ℕ⦄, N.Infinite →
          ∃ M ⊆ N, M.Infinite ∧ ∃ G ∈ 𝒢, restrict ℱ M = restrict G M := by
  rw [isRamsey_iff_finite_partition]
  refine ⟨fun h 𝒢 h𝒢fin h𝒢disj h𝒢cov N hN ↦ ?_,
    fun h 𝒢 h𝒢fin _ h𝒢disj h𝒢cov N hN ↦ h h𝒢fin h𝒢disj h𝒢cov hN⟩
  obtain ⟨s, hs⟩ := hℱne; obtain ⟨G, hG, _⟩ := Set.mem_sUnion.mp (h𝒢cov.symm ▸ hs)
  exact h h𝒢fin ⟨G, hG⟩ h𝒢disj h𝒢cov hN

/-- A family `ℱ : Set (Finset ℕ)` is **thin** (or **Nash-Williams**). -/
def IsThin (ℱ : Set (Finset ℕ)) : Prop :=
  ∀ ⦃s t : Finset ℕ⦄, s ∈ ℱ → t ∈ ℱ → IsInitSeg s t → s = t
lemma isThin_def (ℱ : Set (Finset ℕ)) :
    IsThin ℱ = (∀ ⦃s t : Finset ℕ⦄, s ∈ ℱ → t ∈ ℱ → IsInitSeg s t → s = t) := rfl
@[simp, grind =] lemma isThin_iff {ℱ : Set (Finset ℕ)} :
    IsThin ℱ ↔ ∀ ⦃s t : Finset ℕ⦄, s ∈ ℱ → t ∈ ℱ → IsInitSeg s t → s = t := Iff.rfl
lemma IsThin.not_isProperInitSeg {ℱ : Set (Finset ℕ)} (hℱ : IsThin ℱ) {s t : Finset ℕ}
    (hs : s ∈ ℱ) (ht : t ∈ ℱ) : ¬ IsProperInitSeg s t := fun hst ↦ hst.ne (hℱ hs ht hst.isInitSeg)
lemma IsThin.mono {ℱ 𝒢 : Set (Finset ℕ)} (h𝒢 : IsThin 𝒢) (h : ℱ ⊆ 𝒢) : IsThin ℱ :=
  fun _ _ hs ht hst ↦ h𝒢 (h hs) (h ht) hst
/-- Restriction permanence for `IsThin`. -/
theorem IsThin.restrict {ℱ : Set (Finset ℕ)} (hℱ : IsThin ℱ) (M : Set ℕ) :
    IsThin (restrict ℱ M) := hℱ.mono (restrict_subset ℱ M)
/-- Extensions of a thin family remain thin. -/
theorem IsThin.extensions {ℱ : Set (Finset ℕ)} (hℱ : IsThin ℱ) (s : Finset ℕ) :
    IsThin (extensions ℱ s) := fun _ _ hu hv huv ↦ by
  rw [mem_extensions_iff_union] at hu hv
  have heq : s ∪ _ = s ∪ _ := hℱ hu.2 hv.2 (hv.1.isInitSeg_union_left huv)
  rw [← Finset.union_sdiff_cancel_left hu.1.disjoint,
    ← Finset.union_sdiff_cancel_left hv.1.disjoint, heq]
lemma IsThin.eq_of_isSetInitSeg {ℱ : Set (Finset ℕ)} (hℱ : IsThin ℱ) {s t : Finset ℕ}
    {M : Set ℕ} (hs : s ∈ ℱ) (ht : t ∈ ℱ) (hsM : IsSetInitSeg s M) (htM : IsSetInitSeg t M) :
    s = t := (hsM.linear htM).elim (fun h ↦ hℱ hs ht h) (fun h ↦ (hℱ ht hs h).symm)

/-- A family `ℱ : Set (Finset ℕ)` is **Sperner** if no member is a subset of a distinct member. -/
def IsSperner (ℱ : Set (Finset ℕ)) : Prop :=
  ∀ ⦃s t : Finset ℕ⦄, s ∈ ℱ → t ∈ ℱ → s ⊆ t → s = t
lemma isSperner_def (ℱ : Set (Finset ℕ)) :
    IsSperner ℱ = (∀ ⦃s t : Finset ℕ⦄, s ∈ ℱ → t ∈ ℱ → s ⊆ t → s = t) := rfl
@[simp, grind =] lemma isSperner_iff {ℱ : Set (Finset ℕ)} :
    IsSperner ℱ ↔ ∀ ⦃s t : Finset ℕ⦄, s ∈ ℱ → t ∈ ℱ → s ⊆ t → s = t := Iff.rfl
theorem isSperner_iff_isAntichain {ℱ : Set (Finset ℕ)} :
    IsSperner ℱ ↔ IsAntichain (· ⊆ ·) ℱ :=
  ⟨fun h _ hs _ ht hne hst ↦ hne (h hs ht hst), fun h _ _ hs ht hst ↦
    by_contra fun hne ↦ h hs ht hne hst⟩
lemma IsSperner.mono {ℱ 𝒢 : Set (Finset ℕ)} (h𝒢 : IsSperner 𝒢) (h : ℱ ⊆ 𝒢) : IsSperner ℱ :=
  fun _ _ hs ht hst ↦ h𝒢 (h hs) (h ht) hst
/-- Restriction permanence for `IsSperner`. -/
theorem IsSperner.restrict {ℱ : Set (Finset ℕ)} (hℱ : IsSperner ℱ) (M : Set ℕ) :
    IsSperner (restrict ℱ M) := hℱ.mono (restrict_subset ℱ M)
/-- Every Sperner family is thin. -/
theorem IsSperner.isThin {ℱ : Set (Finset ℕ)} (hℱ : IsSperner ℱ) : IsThin ℱ :=
  fun _ _ hs ht hst ↦ hℱ hs ht hst.subset
/-- Extensions of a Sperner family remain Sperner. -/
theorem IsSperner.extensions {ℱ : Set (Finset ℕ)} (hℱ : IsSperner ℱ) (s : Finset ℕ) :
    IsSperner (extensions ℱ s) := fun _ _ hu hv huv ↦ by
  rw [mem_extensions_iff_union] at hu hv
  have heq : s ∪ _ = s ∪ _ := hℱ hu.2 hv.2 (Finset.union_subset_union_right huv)
  rw [← Finset.union_sdiff_cancel_left hu.1.disjoint,
    ← Finset.union_sdiff_cancel_left hv.1.disjoint, heq]

section NashWilliamsProof

private def NwAccepts (ℬ : Set (Finset ℕ)) (s : Finset ℕ) (A : Set ℕ) : Prop :=
  ∀ M ⊆ A, M.Infinite → ∃ t ∈ ℬ, IsSetInitSeg t ((s : Set ℕ) ∪ M)
private def NwRejects (ℬ : Set (Finset ℕ)) (s : Finset ℕ) (A : Set ℕ) : Prop :=
  ∀ M ⊆ A, M.Infinite → ¬ NwAccepts ℬ s M
private def NwDecides (ℬ : Set (Finset ℕ)) (s : Finset ℕ) (A : Set ℕ) : Prop :=
  NwAccepts ℬ s A ∨ NwRejects ℬ s A
private lemma nwDecides_mono {ℬ : Set (Finset ℕ)} {s : Finset ℕ} {A B : Set ℕ}
    (hB : B ⊆ A) (h : NwDecides ℬ s A) : NwDecides ℬ s B :=
  h.elim (fun hA ↦ Or.inl fun M hMB hM ↦ hA M (hMB.trans hB) hM)
    (fun hR ↦ Or.inr fun M hMB hM ↦ hR M (hMB.trans hB) hM)
private lemma exists_subset_nwDecides (ℬ : Set (Finset ℕ)) (s : Finset ℕ) {A : Set ℕ}
    (hA : A.Infinite) : ∃ B ⊆ A, B.Infinite ∧ NwDecides ℬ s B := by
  by_cases h : ∃ B ⊆ A, B.Infinite ∧ NwAccepts ℬ s B
  · obtain ⟨B, hBA, hBinf, hAcc⟩ := h; exact ⟨B, hBA, hBinf, Or.inl hAcc⟩
  · push Not at h; exact ⟨A, Set.Subset.rfl, hA, Or.inr h⟩
private lemma exists_subset_forall_list_nwDecides (ℬ : Set (Finset ℕ)) (L : List (Finset ℕ))
    {A : Set ℕ} (hA : A.Infinite) : ∃ B ⊆ A, B.Infinite ∧ ∀ s ∈ L, NwDecides ℬ s B := by
  induction L generalizing A with
  | nil => exact ⟨A, Set.Subset.rfl, hA, fun _ hs ↦ False.elim (List.not_mem_nil hs)⟩
  | cons s L ih =>
    obtain ⟨B₁, hB₁A, hB₁inf, hL⟩ := ih hA
    obtain ⟨B₂, hB₂B₁, hB₂inf, hs⟩ := exists_subset_nwDecides ℬ s hB₁inf
    exact ⟨B₂, hB₂B₁.trans hB₁A, hB₂inf, fun t ht ↦ (List.mem_cons.mp ht).elim (· ▸ hs)
      fun htL ↦ nwDecides_mono hB₂B₁ (hL t htL)⟩

private lemma exists_subset_forall_nwDecides (ℬ : Set (Finset ℕ)) {N : Set ℕ} (hN : N.Infinite) :
    ∃ A ⊆ N, A.Infinite ∧ ∀ t : Finset ℕ, (t : Set ℕ) ⊆ A → NwDecides ℬ t (tailAfter A t) := by
  classical
  obtain ⟨A₀, hA₀N, hA₀inf, hDec₀⟩ := exists_subset_nwDecides ℬ ∅ hN
  have hstep : ∀ (u : Finset ℕ) (p : {A : Set ℕ // A.Infinite}),
      ∃ A' : {A : Set ℕ // A.Infinite}, A'.val ⊆ tailAbove p.val (sInf p.val) ∧
        ∀ v ∈ (insert (sInf p.val) u).powerset, NwDecides ℬ v A'.val := fun u p ↦
    let ⟨B, hBA, hBinf, hLB⟩ := exists_subset_forall_list_nwDecides ℬ
      (insert (sInf p.val) u).powerset.toList (tailAbove_infinite p.property (sInf p.val))
    ⟨⟨B, hBinf⟩, hBA, fun v hv ↦ hLB v (Finset.mem_toList.mpr hv)⟩
  let state : ℕ → Finset ℕ × {A : Set ℕ // A.Infinite} :=
    Nat.rec (∅, ⟨A₀, hA₀inf⟩) fun _ q ↦ (insert (sInf q.2.val) q.1,
      Classical.choose (hstep q.1 q.2))
  let u : ℕ → Finset ℕ := fun n ↦ (state n).1
  let A : ℕ → Set ℕ := fun n ↦ (state n).2.val
  let a : ℕ → ℕ := fun n ↦ sInf (A n)
  have hA_sub_tail : ∀ n, A (n + 1) ⊆ tailAbove (A n) (a n) :=
    fun n ↦ (Classical.choose_spec (hstep (u n) (state n).2)).1
  have hA_dec : ∀ n, ∀ v ⊆ u (n + 1), NwDecides ℬ v (A (n + 1)) :=
    fun n v hv ↦ (Classical.choose_spec (hstep (u n) (state n).2)).2 v (Finset.mem_powerset.mpr hv)
  have hA_anti : Antitone A :=
    antitone_nat_of_succ_le fun n ↦ (hA_sub_tail n).trans (tailAbove_subset (A n) (a n))
  have ha_mem : ∀ n, a n ∈ A n := fun n ↦ Nat.sInf_mem (state n).2.property.nonempty
  have ha_strictMono : StrictMono a :=
    strictMono_nat_of_lt_succ fun n ↦ (mem_tailAbove_iff.mp (hA_sub_tail n (ha_mem (n + 1)))).2
  have hu_eq : ∀ n, u n = (Finset.range n).image a := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      change insert (a n) (u n) = (Finset.range (n + 1)).image a
      rw [ih, Finset.range_add_one, Finset.image_insert]
  let Z : Set ℕ := Set.range a
  have hZ_sub : Z ⊆ A₀ := by rintro _ ⟨n, rfl⟩; exact hA_anti (Nat.zero_le n) (ha_mem n)
  refine ⟨Z, hZ_sub.trans hA₀N, Set.infinite_range_of_injective ha_strictMono.injective,
    fun t htZ ↦ ?_⟩
  by_cases ht : t.Nonempty
  · obtain ⟨n, hn⟩ : ∃ n, a n = t.max' ht := htZ (Finset.max'_mem t ht)
    have htail_sub : tailAfter Z t ⊆ A (n + 1) := fun y hy ↦ by
      rw [mem_tailAfter_iff] at hy; obtain ⟨⟨j, rfl⟩, hygt⟩ := hy
      exact hA_anti (Nat.succ_le_of_lt (ha_strictMono.lt_iff_lt.mp
        (hn.symm ▸ hygt (t.max' ht) (Finset.max'_mem t ht)))) (ha_mem j)
    refine nwDecides_mono htail_sub (hA_dec n t fun x hxt ↦ ?_)
    obtain ⟨i, rfl⟩ := htZ hxt
    have hmem : a i ∈ (Finset.range (n + 1)).image a := Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le (ha_strictMono.le_iff_le.mp
        (hn.symm ▸ Finset.le_max' t (a i) hxt))), rfl⟩
    rwa [← hu_eq (n + 1)] at hmem
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht, tailAfter_empty]; exact nwDecides_mono hZ_sub hDec₀

private lemma nwAccepts_of_forall_insert {ℬ : Set (Finset ℕ)} {s : Finset ℕ} {B : Set ℕ}
    (h : ∀ b ∈ B, NwAccepts ℬ (insert b s) (tailAbove B b)) : NwAccepts ℬ s B := by
  intro M hMB hMinf
  let b : ℕ := sInf M; have hbM : b ∈ M := Nat.sInf_mem hMinf.nonempty
  obtain ⟨t, htℬ, hinit⟩ := h b (hMB hbM) (M \ {b})
    (fun y ⟨hyM, hyb⟩ ↦ ⟨hMB hyM, lt_of_le_of_ne (Nat.sInf_le hyM) (Ne.symm hyb)⟩)
    (hMinf.sdiff (Set.finite_singleton b))
  have hunion : ((insert b s : Finset ℕ) : Set ℕ) ∪ (M \ {b}) = (s : Set ℕ) ∪ M := by
    ext x; simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff, Finset.mem_coe,
      Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hxb : x = b <;> [exact ⟨fun _ ↦ Or.inr (hxb ▸ hbM), fun _ ↦ Or.inl (Or.inl hxb)⟩;
      tauto]
  exact ⟨t, htℬ, hunion ▸ hinit⟩

private lemma exists_subset_rejects_empty {ℬ : Set (Finset ℕ)} {A : Set ℕ} (hA : A.Infinite)
    (hDec : ∀ t : Finset ℕ, (t : Set ℕ) ⊆ A → NwDecides ℬ t (tailAfter A t))
    (hRej : NwRejects ℬ ∅ A) : ∃ M ⊆ A, M.Infinite ∧ restrict ℬ M = ∅ := by
  classical
  have hstep : ∀ (u : Finset ℕ), (u : Set ℕ) ⊆ A →
      (∀ v ⊆ u, NwRejects ℬ v (tailAfter A v)) →
      ∃ b ∈ tailAfter A u, ∀ v ⊆ u, NwRejects ℬ (insert b v) (tailAfter A (insert b v)) := by
    intro u huA huRej
    have hfin_bad : ∀ v ⊆ u,
        {b ∈ tailAfter A u | ¬ NwRejects ℬ (insert b v) (tailAfter A (insert b v))}.Finite := by
      intro v hv; by_contra hinf
      let B : Set ℕ := {b ∈ tailAfter A u | ¬ NwRejects ℬ (insert b v) (tailAfter A (insert b v))}
      refine huRej v hv B (fun _ hb ↦ tailAfter_anti_right A hv hb.1) hinf
        (nwAccepts_of_forall_insert fun b hbB M hM hMinf ↦ (hDec (insert b v) ?_).resolve_right
          hbB.2 M (fun y hy ↦ ?_) hMinf)
      · rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨(tailAfter_subset A u) hbB.1, (Finset.coe_subset.mpr hv).trans huA⟩
      · obtain ⟨hyB, hby⟩ := hM hy
        rw [mem_tailAfter_iff]
        exact ⟨(tailAfter_subset A u) hyB.1, fun a ha ↦ (Finset.mem_insert.mp ha).elim
          (· ▸ hby) fun hav ↦ ((mem_tailAfter_iff.mp hbB.1).2 a (hv hav)).trans hby⟩
    have hbad_fin : (⋃ v ∈ u.powerset,
        {b ∈ tailAfter A u | ¬ NwRejects ℬ (insert b v) (tailAfter A (insert b v))}).Finite :=
      u.powerset.finite_toSet.biUnion fun v hv ↦ hfin_bad v (Finset.mem_powerset.mp hv)
    obtain ⟨b, hb_tail, hb_notbad⟩ := ((tailAfter_infinite hA u).sdiff hbad_fin).nonempty
    exact ⟨b, hb_tail, fun v hv ↦ by_contra fun hnot ↦
      hb_notbad (Set.mem_biUnion (Finset.mem_powerset.mpr hv) ⟨hb_tail, hnot⟩)⟩
  let State := {u : Finset ℕ // (u : Set ℕ) ⊆ A ∧ ∀ v ⊆ u, NwRejects ℬ v (tailAfter A v)}
  let stepFn (u : Finset ℕ) (huA : (u : Set ℕ) ⊆ A)
      (huRej : ∀ v ⊆ u, NwRejects ℬ v (tailAfter A v)) :=
    (⟨Classical.choose (hstep u huA huRej), Classical.choose_spec (hstep u huA huRej)⟩ :
      Σ' b : ℕ, b ∈ tailAfter A u ∧
        ∀ v ⊆ u, NwRejects ℬ (insert b v) (tailAfter A (insert b v)))
  let seq : ℕ → ℕ × State := Nat.rec (0, ⟨∅, by simp, fun v hv ↦ by
    rw [Finset.subset_empty.mp hv, tailAfter_empty]; exact hRej⟩) fun _ p ↦
      let res := stepFn p.2.val p.2.property.1 p.2.property.2
      have hsub' : ((insert res.1 p.2.val : Finset ℕ) : Set ℕ) ⊆ A := by
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨(tailAfter_subset A p.2.val) res.2.1, p.2.property.1⟩
      have hrej' : ∀ v ⊆ insert res.1 p.2.val, NwRejects ℬ v (tailAfter A v) := fun v hv ↦ by
        by_cases hbv : res.1 ∈ v
        · exact (Finset.insert_erase hbv) ▸ res.2.2 (v.erase res.1) fun x hx ↦
            (Finset.mem_insert.mp (hv (Finset.mem_erase.mp hx).2)).resolve_left
              (Finset.mem_erase.mp hx).1
        · exact p.2.property.2 v fun x hx ↦ (Finset.mem_insert.mp (hv hx)).resolve_left
            (fun h ↦ hbv (h ▸ hx))
      (res.1, ⟨insert res.1 p.2.val, hsub', hrej'⟩)
  have hst_eq : ∀ n, (seq (n + 1)).1 ∈ tailAfter A (seq n).2.val ∧
      (seq (n + 1)).2.val = insert (seq (n + 1)).1 (seq n).2.val := fun n ↦
    ⟨(stepFn (seq n).2.val (seq n).2.property.1 (seq n).2.property.2).2.1, rfl⟩
  let b : ℕ → ℕ := fun n ↦ (seq (n + 1)).1
  have hb_in_st : ∀ n, ∀ m ≤ n, b m ∈ (seq (n + 1)).2.val := fun n ↦ by
    induction n with
    | zero => intro m hm; rw [Nat.le_zero.mp hm, (hst_eq 0).2]; exact Finset.mem_insert_self _ _
    | succ n ih =>
      intro m hm; rw [(hst_eq (n + 1)).2, Finset.mem_insert]
      exact (Nat.le_succ_iff.mp hm).elim (fun hle ↦ Or.inr (ih m hle)) (fun h ↦ Or.inl (h ▸ rfl))
  have hb_strict : StrictMono b := strictMono_nat_of_lt_succ fun n ↦
    (mem_tailAfter_iff.mp (hst_eq (n + 1)).1).2 (b n) (hb_in_st n n le_rfl)
  refine ⟨Set.range b, by rintro _ ⟨n, rfl⟩; exact (tailAfter_subset A _) (hst_eq n).1,
    Set.infinite_range_of_injective hb_strict.injective,
    Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_⟩
  obtain ⟨htℬ, htM⟩ := mem_restrict_iff.mp ht
  have ht_sub : ∃ n : ℕ, t ⊆ (seq (n + 1)).2.val := by
    by_cases hte : t.Nonempty
    · obtain ⟨n, hn⟩ : ∃ n, b n = t.max' hte := htM (Finset.max'_mem t hte)
      refine ⟨n, fun x hx ↦ ?_⟩
      obtain ⟨m, rfl⟩ := htM hx
      exact hb_in_st n m (hb_strict.le_iff_le.mp (hn.symm ▸ Finset.le_max' t (b m) hx))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hte]; exact ⟨0, Finset.empty_subset _⟩
  obtain ⟨n, htn⟩ := ht_sub
  exact (seq (n + 1)).2.property.2 t htn (tailAfter A t) Set.Subset.rfl (tailAfter_infinite hA t)
    fun _ hW _ ↦ ⟨t, htℬ, isSetInitSeg_union_of_subset_tailAfter hW⟩

end NashWilliamsProof

/-- **Nash-Williams' theorem**: every thin family `ℱ : Set (Finset ℕ)` is Ramsey. -/
theorem IsThin.isRamsey {ℱ : Set (Finset ℕ)} (hℱ : IsThin ℱ) : IsRamsey ℱ := by
  rw [isRamsey_iff_two_coloring]
  intro c N hN
  let ℬ : Set (Finset ℕ) := {s ∈ ℱ | c s = true}
  obtain ⟨A, hAN, hAinf, hDec⟩ := exists_subset_forall_nwDecides ℬ hN
  rcases hDec ∅ (Finset.coe_empty.symm ▸ Set.empty_subset A) with hAcc | hRej
  · refine ⟨A, hAN, hAinf, true, fun u hu ↦ ?_⟩
    let M' : Set ℕ := (u : Set ℕ) ∪ tailAfter A u
    rw [tailAfter_empty] at hAcc
    obtain ⟨t, htℬ, htM'⟩ := hAcc M' (Set.union_subset hu.2 (tailAfter_subset A u))
      ((tailAfter_infinite hAinf u).mono Set.subset_union_right)
    exact (hℱ.eq_of_isSetInitSeg htℬ.1 hu.1 (by simpa [M'] using htM')
      (isSetInitSeg_union_of_subset_tailAfter Set.Subset.rfl)) ▸ htℬ.2
  · rw [tailAfter_empty] at hRej
    obtain ⟨M, hMA, hMinf, hMempty⟩ := exists_subset_rejects_empty hAinf hDec hRej
    refine ⟨M, hMA.trans hAN, hMinf, false, fun s hs ↦ by_contra fun hnot ↦ ?_⟩
    have hsℬ : s ∈ Combinatorics.restrict ℬ M := ⟨⟨hs.1, Bool.eq_true_of_not_eq_false hnot⟩, hs.2⟩
    rw [hMempty] at hsℬ; exact hsℬ

end RamseyThinSperner

/-! ### 3. Fronts, Barriers, Well-Foundedness, Ordinal Rank, and Extensions -/

section FrontsBarriersAndRank

/-- A family `ℱ : Set (Finset ℕ)` is a **front** on `M : Set ℕ`. -/
def IsFront (ℱ : Set (Finset ℕ)) (M : Set ℕ) : Prop :=
  (∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) ∧ IsThin ℱ ∧ ∀ N ⊆ M, N.Infinite → ∃ s ∈ ℱ, IsSetInitSeg s N
lemma isFront_def (ℱ : Set (Finset ℕ)) (M : Set ℕ) :
    IsFront ℱ M = ((∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) ∧ IsThin ℱ ∧
      ∀ N ⊆ M, N.Infinite → ∃ s ∈ ℱ, IsSetInitSeg s N) := rfl
@[simp, grind =] lemma isFront_iff {ℱ : Set (Finset ℕ)} {M : Set ℕ} :
    IsFront ℱ M ↔ (∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) ∧ IsThin ℱ ∧
      ∀ N ⊆ M, N.Infinite → ∃ s ∈ ℱ, IsSetInitSeg s N := Iff.rfl
lemma IsFront.subset_of_mem {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    {s : Finset ℕ} (hs : s ∈ ℱ) : (s : Set ℕ) ⊆ M := hℱ.1 s hs
lemma IsFront.isThin {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M) : IsThin ℱ := hℱ.2.1
lemma IsFront.exists_isSetInitSeg {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    {N : Set ℕ} (hNM : N ⊆ M) (hN : N.Infinite) : ∃ s ∈ ℱ, IsSetInitSeg s N := hℱ.2.2 N hNM hN
theorem IsFront.isRamsey {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M) : IsRamsey ℱ :=
  hℱ.isThin.isRamsey
/-- Restriction permanence for `IsFront`. -/
theorem IsFront.restrict {ℱ : Set (Finset ℕ)} {M N : Set ℕ} (hℱ : IsFront ℱ M) (hNM : N ⊆ M) :
    IsFront (Combinatorics.restrict ℱ N) N := by
  refine ⟨fun _ hs ↦ hs.2, hℱ.isThin.restrict N, fun K hKN hKinf ↦ ?_⟩
  obtain ⟨s, hsℱ, hsK⟩ := hℱ.exists_isSetInitSeg (hKN.trans hNM) hKinf
  exact ⟨s, ⟨hsℱ, hsK.subset.trans hKN⟩, hsK⟩
theorem IsFront.nonempty_of_infinite {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    (hM : M.Infinite) : ℱ.Nonempty :=
  let ⟨s, hs, _⟩ := hℱ.exists_isSetInitSeg Set.Subset.rfl hM; ⟨s, hs⟩
lemma IsFront.empty_mem_treeOf {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    (hM : M.Infinite) : ∅ ∈ treeOf ℱ := (empty_mem_treeOf_iff ℱ).mpr (hℱ.nonempty_of_infinite hM)
theorem IsFront.countable {ℱ : Set (Finset ℕ)} {M : Set ℕ} (_hℱ : IsFront ℱ M) : ℱ.Countable :=
  Set.to_countable ℱ
lemma IsFront.eq_singleton_empty_of_empty_mem {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsFront ℱ M) (hempty : ∅ ∈ ℱ) : ℱ = {∅} := by
  ext s; exact ⟨fun hs ↦ hℱ.isThin hempty hs (isInitSeg_empty s) |>.symm, fun hs ↦ hs ▸ hempty⟩
lemma IsFront.subset_of_mem_treeOf {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    {s : Finset ℕ} (hs : s ∈ treeOf ℱ) : (s : Set ℕ) ⊆ M :=
  let ⟨_, ht, hst⟩ := hs; (Finset.coe_subset.mpr hst.subset).trans (hℱ.subset_of_mem ht)
lemma IsFront.not_isProperInitSeg_of_mem {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    {s t : Finset ℕ} (hs : s ∈ ℱ) (ht : t ∈ treeOf ℱ) : ¬ IsProperInitSeg s t := fun hst ↦
  let ⟨_, hr, htr⟩ := ht
  hst.ne (hst.isInitSeg.antisymm ((hℱ.2.1 hs hr (hst.isInitSeg.trans htr)) ▸ htr))

/-- A family `ℬ : Set (Finset ℕ)` is a **barrier** on `M : Set ℕ` if it is a Sperner front. -/
def IsBarrier (ℬ : Set (Finset ℕ)) (M : Set ℕ) : Prop := IsFront ℬ M ∧ IsSperner ℬ
lemma isBarrier_def (ℬ : Set (Finset ℕ)) (M : Set ℕ) :
    IsBarrier ℬ M = (IsFront ℬ M ∧ IsSperner ℬ) := rfl
@[simp, grind =] lemma isBarrier_iff {ℬ : Set (Finset ℕ)} {M : Set ℕ} :
    IsBarrier ℬ M ↔ IsFront ℬ M ∧ IsSperner ℬ := Iff.rfl
lemma IsBarrier.isFront {ℬ : Set (Finset ℕ)} {M : Set ℕ} (hℬ : IsBarrier ℬ M) :
    IsFront ℬ M := hℬ.1
lemma IsBarrier.isSperner {ℬ : Set (Finset ℕ)} {M : Set ℕ} (hℬ : IsBarrier ℬ M) :
    IsSperner ℬ := hℬ.2
lemma IsBarrier.isThin {ℬ : Set (Finset ℕ)} {M : Set ℕ} (hℬ : IsBarrier ℬ M) :
    IsThin ℬ := hℬ.isFront.isThin
theorem IsBarrier.isRamsey {ℬ : Set (Finset ℕ)} {M : Set ℕ} (hℬ : IsBarrier ℬ M) :
    IsRamsey ℬ := hℬ.isFront.isRamsey
/-- Restriction permanence for `IsBarrier`. -/
theorem IsBarrier.restrict {ℬ : Set (Finset ℕ)} {M N : Set ℕ} (hℬ : IsBarrier ℬ M)
    (hNM : N ⊆ M) : IsBarrier (Combinatorics.restrict ℬ N) N :=
  ⟨hℬ.isFront.restrict hNM, hℬ.isSperner.restrict N⟩

private lemma isInitSeg_insert_of_forall_lt {s : Finset ℕ} {n : ℕ} (h : ∀ a ∈ s, a < n) :
    IsProperInitSeg s (insert n s) :=
  ⟨⟨Finset.subset_insert n s, fun _ _ ha _ hab hb ↦ (Finset.mem_insert.mp ha).elim
    (fun heq ↦ False.elim ((h _ hb).asymm (heq ▸ hab))) id⟩,
    fun heq ↦ (h n (heq ▸ Finset.mem_insert_self n s)).false⟩

private lemma isProperInitSeg.exists_insert_isInitSeg {s t : Finset ℕ} (hst : IsProperInitSeg s t) :
    ∃ n ∈ t \ s, (∀ a ∈ s, a < n) ∧ IsProperInitSeg s (insert n s) ∧ IsInitSeg (insert n s) t := by
  have hne : (t \ s).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
    hst.ne (Finset.Subset.antisymm hst.isInitSeg.subset hsub)
  let n : ℕ := (t \ s).min' hne
  have hn_sdiff : n ∈ t \ s := Finset.min'_mem (t \ s) hne
  have hlt : ∀ a ∈ s, a < n := fun a ha ↦
    hst.isInitSeg.lt_of_notMem ha (Finset.mem_sdiff.mp hn_sdiff).1 (Finset.mem_sdiff.mp hn_sdiff).2
  refine ⟨n, hn_sdiff, hlt, isInitSeg_insert_of_forall_lt hlt,
    ⟨Finset.insert_subset (Finset.mem_sdiff.mp hn_sdiff).1 hst.isInitSeg.subset,
      fun a b ha _ hab hb' ↦ (Finset.mem_insert.mp hb').elim (fun hbn ↦ Finset.mem_insert_of_mem
        (by_contra fun has ↦ (Finset.min'_le (t \ s) a (Finset.mem_sdiff.mpr ⟨ha, has⟩)).not_gt
          (by subst hbn; exact hab)))
        fun hbs ↦ Finset.mem_insert_of_mem (hst.isInitSeg.mem_of_lt ha hbs hab)⟩⟩

lemma IsFront.insert_mem_treeOf {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    (hM : M.Infinite) {s : Finset ℕ} (hs : s ∈ treeOf ℱ) (hs_not : s ∉ ℱ) {n : ℕ}
    (hn : n ∈ tailAfter M s) : insert n s ∈ treeOf ℱ := by
  let N : Set ℕ := ((insert n s : Finset ℕ) : Set ℕ) ∪ tailAfter M (insert n s)
  have hNM : N ⊆ M := Set.union_subset (Finset.coe_insert n s ▸ Set.insert_subset_iff.mpr
    ⟨(tailAfter_subset M s) hn, hℱ.subset_of_mem_treeOf hs⟩) (tailAfter_subset M (insert n s))
  obtain ⟨t, htℱ, htN⟩ := hℱ.exists_isSetInitSeg hNM
    ((tailAfter_infinite hM (insert n s)).mono Set.subset_union_right)
  rcases htN.linear (isSetInitSeg_union_of_subset_tailAfter (A := M) Set.Subset.rfl) with hti | hit
  · by_cases heq : t = insert n s
    · exact heq ▸ subset_treeOf ℱ htℱ
    · have hn_not_t : n ∉ t := fun hnt ↦ heq (Finset.Subset.antisymm hti.subset
        (Finset.insert_subset hnt fun a ha ↦
          hti.mem_of_lt (Finset.mem_insert_of_mem ha) hnt ((mem_tailAfter_iff.mp hn).2 a ha)))
      have hts : IsInitSeg t s := ⟨fun a ha ↦ (Finset.mem_insert.mp (hti.subset ha)).resolve_left
        (fun h ↦ hn_not_t (h ▸ ha)), fun _ _ ha _ hab hb ↦
          hti.mem_of_lt (Finset.mem_insert_of_mem ha) hb hab⟩
      obtain ⟨r, hrℱ, hsr⟩ := hs
      exact False.elim (hs_not ((hts.antisymm ((hℱ.2.1 htℱ hrℱ (hts.trans hsr)) ▸ hsr)) ▸ htℱ))
  · exact ⟨t, htℱ, hit⟩

/-- **Well-foundedness of strict extensions** on `treeOf ℱ`. -/
theorem IsFront.wellFounded_extensions {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M) :
    WellFounded (fun t s : treeOf ℱ ↦ IsProperInitSeg s.val t.val) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  have hinit_le : ∀ a b : ℕ, a ≤ b → IsInitSeg (f a).val (f b).val := fun a b hab ↦ by
    induction hab with
    | refl => exact isInitSeg_refl _
    | @step _ _ ih => exact ih.trans (hf _).isInitSeg
  have hcard_le : ∀ n : ℕ, n ≤ (f n).val.card := fun n ↦ by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hf n).card_lt)
  let N : Set ℕ := ⋃ n : ℕ, ((f n).val : Set ℕ)
  have hNinf : N.Infinite := fun hNfin ↦ by
    have hle := (hcard_le (hNfin.toFinset.card + 1)).trans (Finset.card_le_card fun x hx ↦
      hNfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨_, hx⟩))
    omega
  obtain ⟨s, hsℱ, hsN⟩ :=
    hℱ.exists_isSetInitSeg (Set.iUnion_subset fun n ↦ hℱ.subset_of_mem_treeOf (f n).property) hNinf
  let n : ℕ := s.card + 1
  have hfn_N : IsSetInitSeg (f n).val N :=
    ⟨Set.subset_iUnion (fun i ↦ ((f i).val : Set ℕ)) n, fun x _ hx _ hxy hy ↦ by
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      exact (hinit_le n (max k n) (le_max_right k n)).mem_of_lt
        ((hinit_le k (max k n) (le_max_left k n)).subset hxk) hy hxy⟩
  have hcard_lt : s.card < (f n).val.card :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self s.card) (hcard_le n)
  rcases hsN.linear hfn_N with hsf | hfs
  · obtain ⟨t, htℱ, hft⟩ := (f n).property
    exact hcard_lt.not_ge (Finset.card_le_card ((hℱ.isThin hsℱ htℱ (hsf.trans hft)) ▸ hft.subset))
  · exact hcard_lt.not_ge (Finset.card_le_card hfs.subset)

/-- The **ordinal front rank** `frontRank ℱ M s : Ordinal.{0}` of `s : Finset ℕ` relative to `ℱ`
on `M`. -/
noncomputable def frontRank (ℱ : Set (Finset ℕ)) (M : Set ℕ) (s : Finset ℕ) : Ordinal.{0} := by
  classical
  exact if h : IsFront ℱ M ∧ s ∈ treeOf ℱ then
    @WellFounded.rank (treeOf ℱ) (fun t u ↦ IsProperInitSeg u.val t.val)
      h.1.wellFounded_extensions ⟨s, h.2⟩
  else 0
/-- The **rank** `rank ℱ M := frontRank ℱ M ∅` of a front `ℱ` on `M`. -/
noncomputable def rank (ℱ : Set (Finset ℕ)) (M : Set ℕ) : Ordinal.{0} := frontRank ℱ M ∅
lemma frontRank_def (ℱ : Set (Finset ℕ)) (M : Set ℕ) (s : Finset ℕ) :
    frontRank ℱ M s = by
      classical
      exact if h : IsFront ℱ M ∧ s ∈ treeOf ℱ then
        @WellFounded.rank (treeOf ℱ) (fun t u ↦ IsProperInitSeg u.val t.val)
          h.1.wellFounded_extensions ⟨s, h.2⟩
      else 0 := rfl
lemma rank_def (ℱ : Set (Finset ℕ)) (M : Set ℕ) : rank ℱ M = frontRank ℱ M ∅ := rfl
lemma IsFront.frontRank_eq_rank {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    {s : Finset ℕ} (hs : s ∈ treeOf ℱ) :
    frontRank ℱ M s =
      @WellFounded.rank (treeOf ℱ) (fun t u ↦ IsProperInitSeg u.val t.val)
        hℱ.wellFounded_extensions ⟨s, hs⟩ := by
  dsimp only [frontRank]; split_ifs with h
  · rfl
  · exact False.elim (h ⟨hℱ, hs⟩)
lemma frontRank_eq_zero_of_notMem {ℱ : Set (Finset ℕ)} {M : Set ℕ} {s : Finset ℕ}
    (hs : s ∉ treeOf ℱ) : frontRank ℱ M s = 0 := by
  dsimp only [frontRank]; split_ifs with h
  · exact False.elim (hs h.2)
  · rfl

/-- Strict monotonicity of `frontRank` under `IsProperInitSeg` in `treeOf ℱ`. -/
theorem IsFront.frontRank_lt_of_isProperInitSeg {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsFront ℱ M) {s t : Finset ℕ} (ht : t ∈ treeOf ℱ) (hst : IsProperInitSeg s t) :
    frontRank ℱ M t < frontRank ℱ M s := by
  have hs : s ∈ treeOf ℱ := isInitSeg_closed_treeOf ht hst.isInitSeg
  rw [hℱ.frontRank_eq_rank ht, hℱ.frontRank_eq_rank hs]
  have : WellFounded (fun a b : treeOf ℱ ↦ IsProperInitSeg b.val a.val) := hℱ.wellFounded_extensions
  exact WellFounded.rank_lt_of_rel (a := (⟨t, ht⟩ : treeOf ℱ)) (b := (⟨s, hs⟩ : treeOf ℱ)) hst

/-- Monotonicity of `frontRank` under `IsInitSeg` in `treeOf ℱ`. -/
theorem IsFront.frontRank_le_of_isInitSeg {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsFront ℱ M) {s t : Finset ℕ} (ht : t ∈ treeOf ℱ) (hst : IsInitSeg s t) :
    frontRank ℱ M t ≤ frontRank ℱ M s :=
  (eq_or_ne s t).elim (· ▸ le_rfl) fun hne ↦ (hℱ.frontRank_lt_of_isProperInitSeg ht ⟨hst, hne⟩).le

/-- Recursive equation for `frontRank` over single-element extensions in `tailAfter M s`. -/
theorem IsFront.frontRank_eq_iSup {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    {s : Finset ℕ} (hs : s ∈ treeOf ℱ) :
    frontRank ℱ M s =
      ⨆ n : {n : ℕ // n ∈ tailAfter M s ∧ insert n s ∈ treeOf ℱ},
        (frontRank ℱ M (insert n.val s) + 1) := by
  have : WellFounded (fun a b : treeOf ℱ ↦ IsProperInitSeg b.val a.val) := hℱ.wellFounded_extensions
  rw [hℱ.frontRank_eq_rank hs, WellFounded.rank_eq]
  apply le_antisymm
  · rw [Ordinal.iSup_le_iff]
    rintro ⟨⟨t, ht⟩, hst⟩
    obtain ⟨n, hn_sdiff, hn_lt, _, hns_t⟩ := isProperInitSeg.exists_insert_isInitSeg hst
    have hn_tail : n ∈ tailAfter M s := mem_tailAfter_iff.mpr
      ⟨hℱ.subset_of_mem_treeOf ht (Finset.mem_sdiff.mp hn_sdiff).1, hn_lt⟩
    have hns_tree : insert n s ∈ treeOf ℱ := isInitSeg_closed_treeOf ht hns_t
    rw [← hℱ.frontRank_eq_rank ht]
    refine (Order.succ_le_succ (hℱ.frontRank_le_of_isInitSeg ht hns_t)).trans ?_
    rw [Order.succ_eq_add_one]
    exact Ordinal.le_iSup (fun m : {m : ℕ // m ∈ tailAfter M s ∧ insert m s ∈ treeOf ℱ} ↦
      frontRank ℱ M (insert m.val s) + 1) ⟨n, hn_tail, hns_tree⟩
  · rw [Ordinal.iSup_le_iff]
    rintro ⟨n, hn_tail, hns_tree⟩
    rw [hℱ.frontRank_eq_rank hns_tree, ← Order.succ_eq_add_one]
    exact Ordinal.le_iSup (fun t : {t : treeOf ℱ // IsProperInitSeg s t.val} ↦
      Order.succ (WellFounded.rank (fun a b : treeOf ℱ ↦ IsProperInitSeg b.val a.val) t.val))
      ⟨⟨insert n s, hns_tree⟩, isInitSeg_insert_of_forall_lt (mem_tailAfter_iff.mp hn_tail).2⟩

/-- Every front rank is strictly below `ω₁` (`Ordinal.omega 1`). -/
theorem frontRank_lt_omega1 (ℱ : Set (Finset ℕ)) (M : Set ℕ) (s : Finset ℕ) :
    frontRank ℱ M s < Ordinal.omega.{0} 1 := by
  classical
  by_cases h : IsFront ℱ M ∧ s ∈ treeOf ℱ
  · have hwf : WellFounded (fun a b : treeOf ℱ ↦ IsProperInitSeg b.val a.val) :=
      h.1.wellFounded_extensions
    have hlt : ∀ t : treeOf ℱ,
        WellFounded.rank (fun a b : treeOf ℱ ↦ IsProperInitSeg b.val a.val) t <
          Ordinal.omega.{0} 1 := fun t ↦ by
      induction t using hwf.induction with
      | h t ih =>
        rw [@WellFounded.rank_eq _ _ hwf t]
        exact Ordinal.iSup_lt_omega_one fun u ↦
          (Cardinal.isSuccLimit_omega 1).succ_lt (ih u.val u.property)
    rw [h.1.frontRank_eq_rank h.2]
    exact hlt ⟨s, h.2⟩
  · have h0 : frontRank ℱ M s = 0 := by
      dsimp only [frontRank]; rw [dite_eq_right_iff]; exact fun h' ↦ False.elim (h h')
    rw [h0]; exact Ordinal.omega_pos 1

theorem rank_lt_omega1 (ℱ : Set (Finset ℕ)) (M : Set ℕ) : rank ℱ M < Ordinal.omega.{0} 1 :=
  frontRank_lt_omega1 ℱ M ∅

/-- On a front `ℱ`, `s ∈ treeOf ℱ` has rank `0` if and only if `s ∈ ℱ`. -/
theorem IsFront.frontRank_eq_zero_iff_mem {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    {s : Finset ℕ} (hs : s ∈ treeOf ℱ) : frontRank ℱ M s = 0 ↔ s ∈ ℱ := by
  constructor
  · intro hrk; by_contra hs_not
    obtain ⟨t, htℱ, hst⟩ := hs
    exact (zero_le.trans_lt (hℱ.frontRank_lt_of_isProperInitSeg (subset_treeOf ℱ htℱ)
      ⟨hst, fun heq ↦ hs_not (heq ▸ htℱ)⟩)).ne' hrk
  · intro hsℱ
    rw [hℱ.frontRank_eq_iSup hs]
    have : IsEmpty {n : ℕ // n ∈ tailAfter M s ∧ insert n s ∈ treeOf ℱ} :=
      ⟨fun ⟨_, hn_tail, hns_tree⟩ ↦ hℱ.not_isProperInitSeg_of_mem hsℱ hns_tree
        (isInitSeg_insert_of_forall_lt (mem_tailAfter_iff.mp hn_tail).2)⟩
    rw [iSup_of_empty]; rfl

theorem IsFront.rank_eq_zero_iff_empty_mem {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    (hM : M.Infinite) : rank ℱ M = 0 ↔ ∅ ∈ ℱ :=
  hℱ.frontRank_eq_zero_iff_mem (hℱ.empty_mem_treeOf hM)

/-- Extensions lemma (a): `extensions ℱ s` is a front on `tailAfter M s` for `s ∈ treeOf ℱ`. -/
theorem IsFront.extensions {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M) {s : Finset ℕ}
    (hs : s ∈ treeOf ℱ) : IsFront (extensions ℱ s) (tailAfter M s) := by
  refine ⟨fun u hu _ hm ↦ ?_, hℱ.isThin.extensions s, fun N hNM hNinf ↦ ?_⟩
  · rw [mem_extensions_iff_union] at hu
    exact mem_tailAfter_iff.mpr ⟨hℱ.subset_of_mem hu.2 (Finset.mem_union_right s hm),
      fun a ha ↦ hu.1 a ha _ hm⟩
  · let N' : Set ℕ := (s : Set ℕ) ∪ N
    obtain ⟨t, htℱ, htN'⟩ := hℱ.exists_isSetInitSeg
      (Set.union_subset (hℱ.subset_of_mem_treeOf hs) (hNM.trans (tailAfter_subset M s)))
      (hNinf.mono Set.subset_union_right)
    have hst : IsInitSeg s t := (isSetInitSeg_union_of_subset_tailAfter hNM).linear htN' |>.elim id
      fun h ↦ let ⟨_, hrℱ, hsr⟩ := hs; (h.antisymm ((hℱ.2.1 htℱ hrℱ (h.trans hsr)) ▸ hsr)) ▸
        isInitSeg_refl t
    refine ⟨t \ s, mem_extensions_iff.mpr ⟨t, htℱ, hst, rfl⟩,
      fun m hm ↦ (htN'.subset (Finset.mem_sdiff.mp (Finset.mem_coe.mp hm)).1).resolve_left
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp hm)).2,
      fun n _ hn _ hnm hm ↦ Finset.mem_sdiff.mpr ⟨htN'.mem_of_lt (Or.inr hn)
        (Finset.mem_sdiff.mp hm).1 hnm, fun hns ↦ ((mem_tailAfter_iff.mp (hNM hn)).2 n hns).false⟩⟩

/-- Extensions lemma (b): `extensions ℬ s` is a barrier on `tailAfter M s` for `s ∈ treeOf ℬ`. -/
theorem IsBarrier.extensions {ℬ : Set (Finset ℕ)} {M : Set ℕ} (hℬ : IsBarrier ℬ M)
    {s : Finset ℕ} (hs : s ∈ treeOf ℬ) :
    IsBarrier (Combinatorics.extensions ℬ s) (tailAfter M s) :=
  ⟨hℬ.isFront.extensions hs, hℬ.isSperner.extensions s⟩

/-- Extensions lemma (c): `frontRank ℱ M (s ∪ t) = frontRank (extensions ℱ s) (tailAfter M s) t`. -/
theorem IsFront.frontRank_union_eq {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    {s : Finset ℕ} (hs : s ∈ treeOf ℱ)
    {t : Finset ℕ} (ht : t ∈ treeOf (Combinatorics.extensions ℱ s)) :
    frontRank ℱ M (s ∪ t) = frontRank (Combinatorics.extensions ℱ s) (tailAfter M s) t := by
  have hℱs : IsFront (Combinatorics.extensions ℱ s) (tailAfter M s) := hℱ.extensions hs
  have hwf : WellFounded
      (fun a b : treeOf (Combinatorics.extensions ℱ s) ↦ IsProperInitSeg b.val a.val) :=
    hℱs.wellFounded_extensions
  let p : treeOf (Combinatorics.extensions ℱ s) := ⟨t, ht⟩
  change frontRank ℱ M (s ∪ p.val) = frontRank (Combinatorics.extensions ℱ s) (tailAfter M s) p.val
  induction p using hwf.induction with
  | h q ih =>
    have hq_ext : q.val ∈ Combinatorics.extensions (treeOf ℱ) s :=
      (Set.ext_iff.mp (treeOf_extensions ℱ s) q.val).mp q.property
    obtain ⟨hlt_sq, hsq_tree⟩ := mem_extensions_iff_union.mp hq_ext
    have hins_eq : ∀ n : ℕ, s ∪ insert n q.val = insert n (s ∪ q.val) := fun n ↦ by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [hℱ.frontRank_eq_iSup hsq_tree, hℱs.frontRank_eq_iSup q.property]
    apply le_antisymm
    · rw [Ordinal.iSup_le_iff]
      rintro ⟨n, hn_tail, hnsq_tree⟩
      have hn_tail' : n ∈ tailAfter (tailAfter M s) q.val := by rwa [tailAfter_union]
      have hlt_s_ins : SetLt s (insert n q.val) := fun a ha b hb ↦ (Finset.mem_insert.mp hb).elim
        (fun hbn ↦ hbn ▸ (mem_tailAfter_iff.mp hn_tail).2 a (Finset.mem_union_left q.val ha))
        (hlt_sq a ha b)
      have hins_tree : insert n q.val ∈ treeOf (Combinatorics.extensions ℱ s) :=
        (Set.ext_iff.mp (treeOf_extensions ℱ s) (insert n q.val)).mpr
          (mem_extensions_iff_union.mpr ⟨hlt_s_ins, hins_eq n ▸ hnsq_tree⟩)
      rw [← hins_eq n, ih ⟨insert n q.val, hins_tree⟩
        (isInitSeg_insert_of_forall_lt (mem_tailAfter_iff.mp hn_tail').2)]
      exact Ordinal.le_iSup (fun m : {m : ℕ // m ∈ tailAfter (tailAfter M s) q.val ∧
          insert m q.val ∈ treeOf (Combinatorics.extensions ℱ s)} ↦
        frontRank (Combinatorics.extensions ℱ s) (tailAfter M s) (insert m.val q.val) + 1)
        ⟨n, hn_tail', hins_tree⟩
    · rw [Ordinal.iSup_le_iff]
      rintro ⟨n, hn_tail', hins_tree⟩
      have hn_tail : n ∈ tailAfter M (s ∪ q.val) := by rwa [← tailAfter_union]
      have hnsq_tree : insert n (s ∪ q.val) ∈ treeOf ℱ :=
        hins_eq n ▸ (mem_extensions_iff_union.mp (treeOf_extensions ℱ s ▸ hins_tree)).2
      have hih := ih ⟨insert n q.val, hins_tree⟩
        (isInitSeg_insert_of_forall_lt (mem_tailAfter_iff.mp hn_tail').2)
      change frontRank (Combinatorics.extensions ℱ s) (tailAfter M s) (insert n q.val) + 1 ≤ _
      rw [← hih, hins_eq n]
      exact Ordinal.le_iSup (fun m : {m : ℕ // m ∈ tailAfter M (s ∪ q.val) ∧
          insert m (s ∪ q.val) ∈ treeOf ℱ} ↦ frontRank ℱ M (insert m.val (s ∪ q.val)) + 1)
        ⟨n, hn_tail, hnsq_tree⟩

/-- Extensions lemma (d, equality): `rank (extensions ℱ s) (tailAfter M s) = frontRank ℱ M s`. -/
theorem IsFront.rank_extensions_eq {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    {s : Finset ℕ} (hs : s ∈ treeOf ℱ) :
    rank (Combinatorics.extensions ℱ s) (tailAfter M s) = frontRank ℱ M s := by
  obtain ⟨t, htℱ, hst⟩ := hs
  rw [rank_def, ← hℱ.frontRank_union_eq ⟨t, htℱ, hst⟩
    ((empty_mem_treeOf_iff _).mpr ⟨t \ s, mem_extensions_iff.mpr ⟨t, htℱ, hst, rfl⟩⟩),
    Finset.union_empty]

/-- Extensions lemma (d, strict inequality): `rank (extensions ℱ s) (tailAfter M s) < rank ℱ M`
when `s ≠ ∅`. -/
theorem IsFront.rank_extensions_lt {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    {s : Finset ℕ} (hs : s ∈ treeOf ℱ) (hne : s ≠ ∅) :
    rank (Combinatorics.extensions ℱ s) (tailAfter M s) < rank ℱ M := by
  rw [hℱ.rank_extensions_eq hs, rank_def]
  exact hℱ.frontRank_lt_of_isProperInitSeg hs ⟨isInitSeg_empty s, hne.symm⟩

end FrontsBarriersAndRank

/-! ### 4. Uniform `n`-Element Barriers and Finite-Rank Thinning -/

section UniformBarrier

/-- The uniform `n`-element barrier `uniformBarrier M n = {s | (s : Set ℕ) ⊆ M ∧ s.card = n}`. -/
def uniformBarrier (M : Set ℕ) (n : ℕ) : Set (Finset ℕ) :=
  {s : Finset ℕ | (s : Set ℕ) ⊆ M ∧ s.card = n}
lemma uniformBarrier_def (M : Set ℕ) (n : ℕ) :
    uniformBarrier M n = {s : Finset ℕ | (s : Set ℕ) ⊆ M ∧ s.card = n} := rfl
@[simp, grind =] lemma mem_uniformBarrier_iff {M : Set ℕ} {n : ℕ} {s : Finset ℕ} :
    s ∈ uniformBarrier M n ↔ (s : Set ℕ) ⊆ M ∧ s.card = n := Iff.rfl
@[simp, grind =] lemma uniformBarrier_zero (M : Set ℕ) : uniformBarrier M 0 = {∅} := by
  ext s; simp only [mem_uniformBarrier_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ Finset.card_eq_zero.mp h, fun h ↦ h ▸ ⟨by simp, Finset.card_empty⟩⟩
@[simp, grind =] lemma restrict_uniformBarrier (M N : Set ℕ) (n : ℕ) :
    restrict (uniformBarrier M n) N = uniformBarrier (M ∩ N) n := by
  ext s; simp only [mem_restrict_iff, mem_uniformBarrier_iff, Set.subset_inter_iff]; tauto

lemma isSperner_uniformBarrier (M : Set ℕ) (n : ℕ) : IsSperner (uniformBarrier M n) :=
  fun _ _ hs ht hst ↦ Finset.eq_of_subset_of_card_le hst (ht.2.trans hs.2.symm).le
lemma isFront_uniformBarrier (M : Set ℕ) (n : ℕ) : IsFront (uniformBarrier M n) M := by
  refine ⟨fun _ hs ↦ hs.1, (isSperner_uniformBarrier M n).isThin, fun N hNM hNinf ↦ ?_⟩
  obtain ⟨a, haN, ha_card⟩ := exists_isSetInitSeg_card hNinf n
  exact ⟨a, ⟨haN.subset.trans hNM, ha_card⟩, haN⟩
/-- Every `uniformBarrier M n` is a barrier on `M`. -/
theorem isBarrier_uniformBarrier (M : Set ℕ) (n : ℕ) : IsBarrier (uniformBarrier M n) M :=
  ⟨isFront_uniformBarrier M n, isSperner_uniformBarrier M n⟩

lemma IsFront.card_sdiff_le_frontRank {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    {s t : Finset ℕ} (hs : s ∈ treeOf ℱ) (ht : t ∈ ℱ) (hst : IsInitSeg s t) :
    ((t \ s).card : Ordinal.{0}) ≤ frontRank ℱ M s := by
  have haux : ∀ k : ℕ, ∀ s ∈ treeOf ℱ, IsInitSeg s t → (t \ s).card = k →
      (k : Ordinal.{0}) ≤ frontRank ℱ M s := fun k ↦ by
    induction k with
    | zero => intro _ _ _ _; simp
    | succ m ih =>
      intro s hs hst hcard
      have hne : (t \ s).Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)
      obtain ⟨n, _, hn_lt, hns_prop, hns_t⟩ :=
        isProperInitSeg.exists_insert_isInitSeg ⟨hst, fun heq ↦ by subst heq; simp at hne⟩
      have hns_tree : insert n s ∈ treeOf ℱ := isInitSeg_closed_treeOf (subset_treeOf ℱ ht) hns_t
      have hcard' : (t \ insert n s).card = m := by
        have hns_not : n ∉ s := fun hns ↦ (hn_lt n hns).false
        have hsub : insert n (t \ insert n s) = t \ s := by
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff]
          by_cases hx : x = n <;> simp [hx, hns_t.subset (Finset.mem_insert_self n s), hns_not]
        have heq := congrArg Finset.card hsub
        rw [Finset.card_insert_of_notMem (fun hx ↦
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_self n s)), hcard] at heq
        exact Nat.succ.inj heq
      rw [Nat.cast_succ, ← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt ((ih (insert n s) hns_tree hns_t hcard').trans_lt
        (hℱ.frontRank_lt_of_isProperInitSeg hns_tree hns_prop))
  exact haux (t \ s).card s hs hst rfl

lemma IsFront.card_le_of_mem_of_rank_natCast {ℱ : Set (Finset ℕ)} {M : Set ℕ} (hℱ : IsFront ℱ M)
    {n : ℕ} (hrk : rank ℱ M = (n : Ordinal.{0})) {t : Finset ℕ} (ht : t ∈ ℱ) : t.card ≤ n := by
  have hle : ((t \ ∅).card : Ordinal.{0}) ≤ (n : Ordinal.{0}) :=
    hrk ▸ hℱ.card_sdiff_le_frontRank ((empty_mem_treeOf_iff ℱ).mpr ⟨t, ht⟩) ht (isInitSeg_empty t)
  rw [Finset.sdiff_empty] at hle; exact Nat.cast_le.mp hle

lemma IsFront.exists_mem_card_eq_of_rank_natCast {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsFront ℱ M) : ∀ k : ℕ, ∀ s ∈ treeOf ℱ, frontRank ℱ M s = (k : Ordinal.{0}) →
      ∃ t ∈ ℱ, IsInitSeg s t ∧ (t \ s).card = k := fun k ↦ by
  induction k with
  | zero =>
    intro s hs hrk
    exact ⟨s, (hℱ.frontRank_eq_zero_iff_mem hs).mp (by simpa using hrk), isInitSeg_refl s, by simp⟩
  | succ m ih =>
    intro s hs hrk
    have hsup := hℱ.frontRank_eq_iSup hs; rw [hrk] at hsup
    obtain ⟨⟨a, ha_tail, ha_tree⟩, ha_lt⟩ := Ordinal.lt_iSup_iff.mp
      (show (m : Ordinal.{0}) < ⨆ a : {a : ℕ // a ∈ tailAfter M s ∧ insert a s ∈ treeOf ℱ},
        (frontRank ℱ M (insert a.val s) + 1) by rw [← hsup, Nat.cast_succ]; exact Order.lt_succ _)
    have hle₁ : (m : Ordinal.{0}) ≤ frontRank ℱ M (insert a s) := by
      rwa [← Order.succ_eq_add_one, Order.lt_succ_iff] at ha_lt
    have hle₂ : frontRank ℱ M (insert a s) ≤ (m : Ordinal.{0}) := by
      have hlt_s := hℱ.frontRank_lt_of_isProperInitSeg ha_tree
        (isInitSeg_insert_of_forall_lt (mem_tailAfter_iff.mp ha_tail).2)
      rwa [hrk, Nat.cast_succ, ← Order.succ_eq_add_one, Order.lt_succ_iff] at hlt_s
    obtain ⟨t, htℱ, hst, hcard⟩ := ih (insert a s) ha_tree (hle₂.antisymm hle₁)
    have hdiff : t \ s = insert a (t \ insert a s) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨hxt, hxs⟩ ↦ by by_cases hxa : x = a <;> tauto, fun h ↦ h.elim
        (fun hxa ↦ ⟨hxa ▸ hst.subset (Finset.mem_insert_self a s),
          hxa ▸ fun h' ↦ ((mem_tailAfter_iff.mp ha_tail).2 a h').false⟩)
        fun ⟨hxt, hxn⟩ ↦ ⟨hxt, fun hxs ↦ hxn (Or.inr hxs)⟩⟩
    refine ⟨t, htℱ, (isInitSeg_insert_of_forall_lt
      (mem_tailAfter_iff.mp ha_tail).2).isInitSeg.trans hst, ?_⟩
    rw [hdiff, Finset.card_insert_of_notMem
      (fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self a s)), hcard]

lemma mem_treeOf_uniformBarrier_iff {M : Set ℕ} (hM : M.Infinite) (n : ℕ) {s : Finset ℕ} :
    s ∈ treeOf (uniformBarrier M n) ↔ (s : Set ℕ) ⊆ M ∧ s.card ≤ n := by
  refine ⟨fun ⟨_, ht, hst⟩ ↦
    ⟨(Finset.coe_subset.mpr hst.subset).trans ht.1, ht.2 ▸ Finset.card_le_card hst.subset⟩,
    fun ⟨hsM, hsn⟩ ↦ ?_⟩
  obtain ⟨u, hu_tail, hu_card⟩ := exists_isSetInitSeg_card (tailAfter_infinite hM s) (n - s.card)
  have hlt : SetLt s u := setLt_of_subset_tailAfter hu_tail.subset
  refine ⟨s ∪ u, ⟨Finset.coe_union s u ▸ Set.union_subset hsM
    (hu_tail.subset.trans (tailAfter_subset M s)), ?_⟩, hlt.isInitSeg_union⟩
  rw [Finset.card_union_of_disjoint hlt.disjoint, hu_card, Nat.add_sub_cancel' hsn]

theorem frontRank_uniformBarrier {M : Set ℕ} (hM : M.Infinite) (n : ℕ) {s : Finset ℕ}
    (hsM : (s : Set ℕ) ⊆ M) (hsn : s.card ≤ n) :
    frontRank (uniformBarrier M n) M s = ((n - s.card : ℕ) : Ordinal.{0}) := by
  have haux : ∀ k : ℕ, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ M → s.card ≤ n → n - s.card = k →
      frontRank (uniformBarrier M n) M s = (k : Ordinal.{0}) := fun k ↦ by
    induction k with
    | zero =>
      intro s hsM hsn hk
      simpa using (isFront_uniformBarrier M n).frontRank_eq_zero_iff_mem
        ((mem_treeOf_uniformBarrier_iff hM n).mpr ⟨hsM, hsn⟩) |>.mpr ⟨hsM, by omega⟩
    | succ m ih =>
      intro s hsM hsn hk
      have hs_tree := (mem_treeOf_uniformBarrier_iff hM n).mpr ⟨hsM, hsn⟩
      rw [(isFront_uniformBarrier M n).frontRank_eq_iSup hs_tree]
      have hterm : ∀ a : {a : ℕ // a ∈ tailAfter M s ∧ insert a s ∈ treeOf (uniformBarrier M n)},
          frontRank (uniformBarrier M n) M (insert a.val s) + 1 = ((m + 1 : ℕ) : Ordinal.{0}) := by
        rintro ⟨a, ha_tail, _⟩
        have ha_not : a ∉ s := fun h ↦ ((mem_tailAfter_iff.mp ha_tail).2 a h).false
        have haM : ((insert a s : Finset ℕ) : Set ℕ) ⊆ M := by
          rw [Finset.coe_insert, Set.insert_subset_iff]
          exact ⟨(tailAfter_subset M s) ha_tail, hsM⟩
        rw [ih (insert a s) haM (by rw [Finset.card_insert_of_notMem ha_not]; omega)
          (by rw [Finset.card_insert_of_notMem ha_not]; omega), Nat.cast_add, Nat.cast_one]
      have hne :
          Nonempty {a : ℕ // a ∈ tailAfter M s ∧ insert a s ∈ treeOf (uniformBarrier M n)} :=
        let ⟨a, ha⟩ := (tailAfter_infinite hM s).nonempty
        ⟨⟨a, ha, (isFront_uniformBarrier M n).insert_mem_treeOf hM hs_tree
          (fun h ↦ by have := h.2; omega) ha⟩⟩
      simp_rw [hterm]; exact ciSup_const
  exact haux (n - s.card) s hsM hsn rfl

/-- The ordinal rank of `uniformBarrier M n` on any infinite `M ⊆ ℕ` is `n`. -/
theorem rank_uniformBarrier {M : Set ℕ} (hM : M.Infinite) (n : ℕ) :
    rank (uniformBarrier M n) M = (n : Ordinal.{0}) := by
  simpa [rank_def] using frontRank_uniformBarrier hM n (s := ∅) (by simp) (Nat.zero_le n)

private lemma IsBarrier.not_mem_of_subset_tailAfter_of_card_lt {ℬ : Set (Finset ℕ)} {M : Set ℕ}
    (hℬ : IsBarrier ℬ M) (hM : M.Infinite) {t u : Finset ℕ} (ht : t ∈ ℬ)
    (hu : (u : Set ℕ) ⊆ tailAfter M t) (hcard : u.card < t.card) : u ∉ ℬ := by
  have hstep : ∀ k : ℕ, ∀ r keep u : Finset ℕ,
      Disjoint r keep → ((r ∪ keep : Finset ℕ) : Set ℕ) ⊆ M →
      (∀ v ⊆ r ∪ keep, v ∉ ℬ) → SetLt (r ∪ keep) u → (u : Set ℕ) ⊆ M →
      u.card = k → k ≤ r.card → ∃ r' : Finset ℕ, keep ∪ u ⊆ r' ∧ ∀ v ⊆ r', v ∉ ℬ := fun k ↦ by
    induction k with
    | zero =>
      intro r keep u _ _ hno _ _ h0 _
      rw [Finset.card_eq_zero.mp h0, Finset.union_empty]
      exact ⟨r ∪ keep, Finset.subset_union_right, hno⟩
    | succ m ih =>
      intro r keep u hdisj hsubM hno hlt huM hcard_u hle_r
      have hu_ne : u.Nonempty := Finset.card_pos.mp (hcard_u ▸ Nat.succ_pos m)
      let x : ℕ := u.min' hu_ne; have hx_u : x ∈ u := Finset.min'_mem u hu_ne
      have hlt_rk_x : ∀ a ∈ r ∪ keep, a < x := fun a ha ↦ hlt a ha x hx_u
      let ins := insert x (r ∪ keep)
      have hins_subM : (ins : Set ℕ) ⊆ M := by
        rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨huM hx_u, hsubM⟩
      obtain ⟨s, hsℬ, hsN⟩ := hℬ.isFront.exists_isSetInitSeg
        (Set.union_subset hins_subM (tailAfter_subset M ins))
        ((tailAfter_infinite hM ins).mono Set.subset_union_right)
      have hins_sub_s : ins ⊆ s :=
        (isSetInitSeg_union_of_subset_tailAfter (A := M) (s := ins) Set.Subset.rfl).linear hsN
          |>.elim (·.subset) fun h ↦ by_contra fun hnot ↦
            have hx_not_s : x ∉ s := fun hxs ↦ hnot (Finset.insert_subset hxs fun a ha ↦
              h.mem_of_lt (Finset.mem_insert_of_mem ha) hxs (hlt_rk_x a ha))
            hno s (fun a ha ↦ (Finset.mem_insert.mp (h.subset ha)).resolve_left
              fun hax ↦ hx_not_s (hax ▸ ha)) hsℬ
      have hr_ne : r.Nonempty := Finset.card_pos.mp (by omega)
      let z : ℕ := r.min' hr_ne; have hz_r : z ∈ r := Finset.min'_mem r hr_ne
      let r₁ := r.erase z; let keep₁ := insert x keep
      have hdisj₁ : Disjoint r₁ keep₁ := Finset.disjoint_insert_right.mpr
        ⟨fun hxr ↦ (hlt_rk_x x (Finset.mem_union_left keep (Finset.mem_erase.mp hxr).2)).false,
          hdisj.mono_left (Finset.erase_subset z r)⟩
      have hx_not_r : x ∉ r := fun h ↦ (hlt_rk_x x (Finset.mem_union_left keep h)).false
      have hz_not_k : z ∉ keep := Finset.disjoint_left.mp hdisj hz_r
      have hxz : z ≠ x := (hlt_rk_x z (Finset.mem_union_left keep hz_r)).ne
      have hsub₁ : r₁ ∪ keep₁ = ins.erase z := by
        ext a; simp only [r₁, keep₁, ins, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
        by_cases haz : a = z <;> by_cases hax : a = x
        · exact absurd (haz.symm.trans hax) hxz
        · simp [haz, hz_not_k, hxz]
        · simp [hax, hx_not_r, hxz.symm]
        · simp [haz, hax]
      have hno₁ : ∀ v ⊆ r₁ ∪ keep₁, v ∉ ℬ := fun v hv hvℬ ↦ by
        have heq := hℬ.isSperner hvℬ hsℬ
          (hv.trans (hsub₁ ▸ (Finset.erase_subset z ins).trans hins_sub_s))
        exact (Finset.mem_erase.mp (hsub₁ ▸ hv (heq ▸ hins_sub_s
          (Finset.mem_insert_of_mem (Finset.mem_union_left keep hz_r))))).1 rfl
      have hlt₁ : SetLt (r₁ ∪ keep₁) (u.erase x) := fun a ha y hy ↦ by
        have hy_u : y ∈ u := (Finset.mem_erase.mp hy).2
        have hxy : x < y := lt_of_le_of_ne (Finset.min'_le u y hy_u)
          (Ne.symm (Finset.mem_erase.mp hy).1)
        rw [hsub₁] at ha
        exact (Finset.mem_insert.mp (Finset.mem_erase.mp ha).2).elim (· ▸ hxy)
          fun hark ↦ hlt a hark y hy_u
      obtain ⟨r', hkeep', hr'⟩ := ih r₁ keep₁ (u.erase x) hdisj₁
        (by rw [hsub₁]; exact (Finset.coe_subset.mpr (Finset.erase_subset z ins)).trans hins_subM)
        hno₁ hlt₁ ((Finset.coe_subset.mpr (Finset.erase_subset x u)).trans huM)
        (by rw [Finset.card_erase_of_mem hx_u, hcard_u]; rfl)
        (by have h1 : r₁.card = r.card - 1 := Finset.card_erase_of_mem hz_r; omega)
      refine ⟨r', fun a ha ↦ (Finset.mem_union.mp ha).elim
        (fun hak ↦ hkeep' (Finset.mem_union_left _ (Finset.mem_insert_of_mem hak)))
        fun hau ↦ ?_, hr'⟩
      by_cases hax : a = x
      · exact hkeep' (Finset.mem_union_left _ (hax ▸ Finset.mem_insert_self x keep))
      · exact hkeep' (Finset.mem_union_right keep₁ (Finset.mem_erase.mpr ⟨hax, hau⟩))
  have ht_ne : t.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  let r₀ := t.erase (t.max' ht_ne)
  have hno₀ : ∀ v ⊆ r₀, v ∉ ℬ := fun v hv hvℬ ↦ (Finset.mem_erase.mp (hv
    ((hℬ.isSperner hvℬ ht (hv.trans (Finset.erase_subset _ t))) ▸ Finset.max'_mem t ht_ne))).1 rfl
  obtain ⟨r', hur', hr'⟩ := hstep u.card r₀ ∅ u (Finset.disjoint_empty_right r₀)
    (by
      rw [Finset.union_empty]
      exact (Finset.coe_subset.mpr (Finset.erase_subset (t.max' ht_ne) t)).trans
        (hℬ.isFront.subset_of_mem ht))
    (by simpa [Finset.union_empty] using hno₀)
    (by
      rw [Finset.union_empty]; dsimp only [r₀]
      exact (setLt_of_subset_tailAfter hu).mono_left (Finset.erase_subset (t.max' ht_ne) t))
    (hu.trans (tailAfter_subset M t)) rfl
    (by rw [Finset.card_erase_of_mem (Finset.max'_mem t ht_ne)]; omega)
  exact fun huℬ ↦ hr' u (Finset.subset_union_right.trans hur') huℬ

/-- **Exact finite-rank thinning for barriers**: if `ℬ` is a barrier on an infinite `M` of finite
rank `n`, then there exists an infinite `N ⊆ M` such that `restrict ℬ N = uniformBarrier N n`. -/
theorem IsBarrier.exists_restrict_eq_uniformBarrier_of_rank_natCast {ℬ : Set (Finset ℕ)}
    {M : Set ℕ} (hℬ : IsBarrier ℬ M) (hM : M.Infinite)
    {n : ℕ} (hrk : rank ℬ M = (n : Ordinal.{0})) :
    ∃ N ⊆ M, N.Infinite ∧ Combinatorics.restrict ℬ N = uniformBarrier N n := by
  obtain ⟨t, htℬ, _, hcard⟩ := hℬ.isFront.exists_mem_card_eq_of_rank_natCast n ∅
    (hℬ.isFront.empty_mem_treeOf hM) (by simpa [rank_def] using hrk)
  rw [Finset.sdiff_empty] at hcard
  refine ⟨tailAfter M t, tailAfter_subset M t, tailAfter_infinite hM t, ?_⟩
  ext u; rw [mem_restrict_iff, mem_uniformBarrier_iff]
  have hge_of : ∀ v ∈ ℬ, (v : Set ℕ) ⊆ tailAfter M t → v.card = n := fun v hvℬ hvN ↦
    le_antisymm (hℬ.isFront.card_le_of_mem_of_rank_natCast hrk hvℬ) (not_lt.mp fun hlt ↦
      hℬ.not_mem_of_subset_tailAfter_of_card_lt hM htℬ hvN (hcard.symm ▸ hlt) hvℬ)
  refine ⟨fun ⟨huℬ, huN⟩ ↦ ⟨huN, hge_of u huℬ huN⟩, fun ⟨huN, hucard⟩ ↦ ?_⟩
  let N' : Set ℕ := (u : Set ℕ) ∪ tailAfter (tailAfter M t) u
  have hN'sub : N' ⊆ tailAfter M t := Set.union_subset huN (tailAfter_subset _ u)
  obtain ⟨v, hvℬ, hvN'⟩ := hℬ.isFront.exists_isSetInitSeg (hN'sub.trans (tailAfter_subset M t))
    ((tailAfter_infinite (tailAfter_infinite hM t) u).mono Set.subset_union_right)
  exact ⟨(isSetInitSeg_union_of_subset_tailAfter Set.Subset.rfl).eq_of_card_eq hvN'
    (hucard.trans (hge_of v hvℬ (hvN'.subset.trans hN'sub)).symm) ▸ hvℬ, huN⟩

theorem IsBarrier.exists_restrict_eq_uniformBarrier_of_rank_lt_omega0 {ℬ : Set (Finset ℕ)}
    {M : Set ℕ} (hℬ : IsBarrier ℬ M) (hM : M.Infinite) (hrk : rank ℬ M < Ordinal.omega0) :
    ∃ N ⊆ M, N.Infinite ∧ ∃ n : ℕ, Combinatorics.restrict ℬ N = uniformBarrier N n :=
  let ⟨n, hn⟩ := Ordinal.lt_omega0.mp hrk
  let ⟨N, hNM, hNinf, hNeq⟩ := hℬ.exists_restrict_eq_uniformBarrier_of_rank_natCast hM hn
  ⟨N, hNM, hNinf, n, hNeq⟩

/-- **Finite-rank thinning for fronts**: if `ℱ` is a front on an infinite `M` of finite rank `n`,
then there exist `k ≤ n` and an infinite `N ⊆ M` with `restrict ℱ N = uniformBarrier N k`. -/
theorem IsFront.exists_restrict_eq_uniformBarrier_of_rank_natCast {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsFront ℱ M) (hM : M.Infinite) {n : ℕ} (hrk : rank ℱ M = (n : Ordinal.{0})) :
    ∃ k ≤ n, ∃ N ⊆ M, N.Infinite ∧ Combinatorics.restrict ℱ N = uniformBarrier N k := by
  have haux : ∀ n : ℕ, ∀ ℱ : Set (Finset ℕ), ∀ M : Set ℕ, IsFront ℱ M → M.Infinite →
      (∀ t ∈ ℱ, t.card ≤ n) →
      ∃ k ≤ n, ∃ N ⊆ M, N.Infinite ∧ Combinatorics.restrict ℱ N = uniformBarrier N k := fun n ↦ by
    induction n with
    | zero =>
      intro ℱ M hℱ hM hcard
      obtain ⟨t, ht⟩ := hℱ.nonempty_of_infinite hM
      have hempty : ∅ ∈ ℱ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard t ht)) ▸ ht
      refine ⟨0, le_rfl, M, Set.Subset.rfl, hM, ?_⟩
      rw [hℱ.eq_singleton_empty_of_empty_mem hempty, uniformBarrier_zero,
        restrict_eq_self_of_subset (by simp)]
    | succ m ih =>
      intro ℱ M hℱ hM hcard
      by_cases hempty : ∅ ∈ ℱ
      · refine ⟨0, Nat.zero_le _, M, Set.Subset.rfl, hM, ?_⟩
        rw [hℱ.eq_singleton_empty_of_empty_mem hempty, uniformBarrier_zero,
          restrict_eq_self_of_subset (by simp)]
      · have hsing_tree : ∀ a ∈ M, ({a} : Finset ℕ) ∈ treeOf ℱ := fun a haM ↦ by
          let N : Set ℕ := (({a} : Finset ℕ) : Set ℕ) ∪ tailAbove M a
          have hNM : N ⊆ M := Set.union_subset (by simpa using haM) (tailAbove_subset M a)
          obtain ⟨t, htℱ, htN⟩ := hℱ.exists_isSetInitSeg hNM
            ((tailAbove_infinite hM a).mono Set.subset_union_right)
          have hinit_a : IsSetInitSeg {a} N := by
            simpa [N, tailAfter_singleton] using
              isSetInitSeg_union_of_subset_tailAfter (A := M) (s := {a}) Set.Subset.rfl
          rcases hinit_a.linear htN with h | h
          · exact ⟨t, htℱ, h⟩
          · rcases Finset.subset_singleton_iff.mp h.subset with rfl | rfl
            · exact False.elim (hempty htℱ)
            · exact ⟨{a}, htℱ, isInitSeg_refl {a}⟩
        have hstep : ∀ p : {A : Set ℕ // A ⊆ M ∧ A.Infinite},
            ∃ a ∈ p.val, ∃ k : Fin (m + 1), ∃ B : {B : Set ℕ // B ⊆ M ∧ B.Infinite},
              B.val ⊆ tailAbove p.val a ∧
                Combinatorics.restrict (Combinatorics.extensions ℱ {a}) B.val =
                  uniformBarrier B.val k.val := fun ⟨A, hAM, hAinf⟩ ↦ by
          let a : ℕ := sInf A; have haA : a ∈ A := Nat.sInf_mem hAinf.nonempty
          have hℱa : IsFront (Combinatorics.restrict (Combinatorics.extensions ℱ {a})
              (tailAbove A a)) (tailAbove A a) :=
            (hℱ.extensions (hsing_tree a (hAM haA))).restrict
              (by rw [tailAfter_singleton]; exact tailAbove_mono hAM a)
          have hcard_a : ∀ u ∈ Combinatorics.restrict (Combinatorics.extensions ℱ {a})
              (tailAbove A a), u.card ≤ m := fun u hu ↦ by
            obtain ⟨hlt, hmem⟩ := mem_extensions_iff_union.mp hu.1
            have hle := hcard ({a} ∪ u) hmem
            rw [Finset.card_union_of_disjoint hlt.disjoint, Finset.card_singleton] at hle; omega
          obtain ⟨k, hk, B, hBA, hBinf, hBeq⟩ :=
            ih _ (tailAbove A a) hℱa (tailAbove_infinite hAinf a) hcard_a
          refine ⟨a, haA, ⟨k, Nat.lt_succ_of_le hk⟩,
            ⟨B, hBA.trans ((tailAbove_subset A a).trans hAM), hBinf⟩, hBA, ?_⟩
          rwa [restrict_restrict, Set.inter_eq_right.mpr hBA] at hBeq
        let seq : ℕ → ℕ × Fin (m + 1) × {A : Set ℕ // A ⊆ M ∧ A.Infinite} :=
          Nat.rec (0, 0, ⟨M, Set.Subset.rfl, hM⟩) fun _ p ↦
            ⟨Classical.choose (hstep p.2.2),
              Classical.choose (Classical.choose_spec (hstep p.2.2)).2,
              Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep p.2.2)).2)⟩
        let a : ℕ → ℕ := fun i ↦ (seq (i + 1)).1
        let k : ℕ → Fin (m + 1) := fun i ↦ (seq (i + 1)).2.1
        let B : ℕ → Set ℕ := fun i ↦ (seq i).2.2.val
        have ha_mem : ∀ i, a i ∈ B i := fun i ↦ (Classical.choose_spec (hstep (seq i).2.2)).1
        have hB_sub : ∀ i, B (i + 1) ⊆ tailAbove (B i) (a i) := fun i ↦
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (hstep (seq i).2.2)).2)).1
        have hB_eq : ∀ i, Combinatorics.restrict (Combinatorics.extensions ℱ {a i}) (B (i + 1)) =
            uniformBarrier (B (i + 1)) (k i).val := fun i ↦
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (hstep (seq i).2.2)).2)).2
        have hB_anti : Antitone B :=
          antitone_nat_of_succ_le fun i ↦ (hB_sub i).trans (tailAbove_subset (B i) (a i))
        have ha_strict : StrictMono a :=
          strictMono_nat_of_lt_succ fun i ↦ (mem_tailAbove_iff.mp (hB_sub i (ha_mem (i + 1)))).2
        obtain ⟨k₀, hk₀_inf⟩ := Finite.exists_infinite_fiber k
        let N : Set ℕ := a '' (k ⁻¹' {k₀})
        refine ⟨k₀.val + 1, Nat.succ_le_of_lt k₀.isLt, N,
          by rintro _ ⟨i, _, rfl⟩; exact (seq i).2.2.property.1 (ha_mem i),
          (Set.infinite_coe_iff.mp hk₀_inf).image ha_strict.injective.injOn, ?_⟩
        ext u; rw [mem_restrict_iff, mem_uniformBarrier_iff]
        have hlt_erase : ∀ {i} {v : Finset ℕ}, (hv_ne : v.Nonempty) → v.min' hv_ne = a i →
            SetLt {a i} (v.erase (a i)) := fun hv_ne hmin z hz y hy ↦ by
          rw [Finset.mem_singleton.mp hz, ← hmin]
          exact lt_of_le_of_ne (Finset.min'_le _ y (Finset.mem_erase.mp hy).2)
            (Ne.symm (hmin ▸ (Finset.mem_erase.mp hy).1))
        have her_B_of : ∀ {i} {v : Finset ℕ}, (v : Set ℕ) ⊆ N →
            SetLt {a i} (v.erase (a i)) → ((v.erase (a i) : Finset ℕ) : Set ℕ) ⊆ B (i + 1) :=
          fun {i} {v} hvN hlt y hy ↦ by
            obtain ⟨j, _, rfl⟩ := hvN (Finset.erase_subset (a i) v hy)
            exact hB_anti (Nat.succ_le_of_lt (ha_strict.lt_iff_lt.mp
              (hlt _ (Finset.mem_singleton_self _) _ hy))) (ha_mem j)
        constructor
        · rintro ⟨huℱ, huN⟩
          have hu_ne : u.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h ↦ hempty (h ▸ huℱ)
          obtain ⟨i, hi_k, hmin⟩ := huN (Finset.min'_mem u hu_ne)
          have hlt := hlt_erase hu_ne hmin.symm
          have ha_u : a i ∈ u := hmin ▸ Finset.min'_mem u hu_ne
          have hu_eq : {a i} ∪ u.erase (a i) = u := by
            rw [Finset.singleton_union, Finset.insert_erase ha_u]
          have her_unif : u.erase (a i) ∈ uniformBarrier (B (i + 1)) (k i).val := by
            rw [← hB_eq i]
            exact ⟨mem_extensions_iff_union.mpr ⟨hlt, by rwa [hu_eq]⟩, her_B_of huN hlt⟩
          refine ⟨huN, ?_⟩
          rw [← Finset.insert_erase ha_u, Finset.card_insert_of_notMem (Finset.notMem_erase _ u),
            her_unif.2, hi_k]
        · rintro ⟨huN, hucard⟩
          have hu_ne : u.Nonempty := Finset.card_pos.mp (hucard ▸ Nat.succ_pos k₀.val)
          obtain ⟨i, hi_k, hmin⟩ := huN (Finset.min'_mem u hu_ne)
          have hlt := hlt_erase hu_ne hmin.symm
          have ha_u : a i ∈ u := hmin ▸ Finset.min'_mem u hu_ne
          have her_unif : u.erase (a i) ∈ uniformBarrier (B (i + 1)) (k i).val :=
            ⟨her_B_of huN hlt, by rw [Finset.card_erase_of_mem ha_u, hucard, hi_k]; rfl⟩
          rw [← hB_eq i] at her_unif
          have hu_eq : {a i} ∪ u.erase (a i) = u := by
            rw [Finset.singleton_union, Finset.insert_erase ha_u]
          exact ⟨hu_eq ▸ (mem_extensions_iff_union.mp her_unif.1).2, huN⟩
  exact haux n ℱ M hℱ hM fun t ht ↦ hℱ.card_le_of_mem_of_rank_natCast hrk ht

/-- Sharpness counterexample: there exists a non-Sperner front `ℱ` on `Set.univ` of rank `2`
such that no infinite restriction of `ℱ` equals `uniformBarrier N 2`. -/
theorem exists_isFront_rank_two_not_restrict_uniformBarrier_two :
    ∃ ℱ : Set (Finset ℕ), IsFront ℱ Set.univ ∧ rank ℱ Set.univ = (2 : Ordinal.{0}) ∧
      ∀ N : Set ℕ, N.Infinite → restrict ℱ N ≠ uniformBarrier N 2 := by
  let ℱ : Set (Finset ℕ) := {s : Finset ℕ | (∃ b ≥ 1, s = {0, b}) ∨ ∃ a ≥ 1, s = {a}}
  have hℱ_front : IsFront ℱ Set.univ := by
    refine ⟨fun _ _ ↦ Set.subset_univ _, ?_, fun N _ hNinf ↦ ?_⟩
    · intro s t hs ht hst
      rcases hs with ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases ht with ⟨b', hb', rfl⟩ | ⟨a', ha', rfl⟩
      · exact (Finset.mem_insert.mp (hst.subset (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self b)))).elim (fun h ↦ False.elim (by omega))
          fun h ↦ by rw [Finset.mem_singleton.mp h]
      · have h0 : 0 ∈ ({a'} : Finset ℕ) := hst.subset (Finset.mem_insert_self 0 {b})
        exact False.elim (by simp at h0; omega)
      · rcases Finset.mem_insert.mp (hst.subset (Finset.mem_singleton_self a)) with h0 | hb''
        · exact False.elim (by omega)
        · have hab : a = b' := Finset.mem_singleton.mp hb''; subst hab
          have h0 : 0 ∈ ({a} : Finset ℕ) := hst.mem_of_lt (Finset.mem_insert_self 0 {a})
            (Finset.mem_singleton_self a) (by omega)
          exact False.elim (by simp at h0; omega)
      · rw [Finset.mem_singleton.mp (hst.subset (Finset.mem_singleton_self a))]
    · by_cases h0N : 0 ∈ N
      · let b : ℕ := sInf (N \ {0})
        have hb_mem : b ∈ N \ {0} := Nat.sInf_mem (hNinf.sdiff (Set.finite_singleton 0)).nonempty
        refine ⟨{0, b}, Or.inl ⟨b, Nat.pos_of_ne_zero hb_mem.2, rfl⟩, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (· ▸ h0N) fun hxb ↦ (Finset.mem_singleton.mp hxb) ▸
            hb_mem.1, fun n m hn _ hnm hm ↦ (Finset.mem_insert.mp hm).elim
            (fun hn0 ↦ False.elim (Nat.not_lt_zero n (hn0 ▸ hnm))) fun hmb ↦ by
              rw [Finset.mem_singleton.mp hmb] at hnm; by_cases hn0 : n = 0
              · exact hn0 ▸ Finset.mem_insert_self 0 {b}
              · exact False.elim ((Nat.sInf_le (⟨hn, hn0⟩ : n ∈ N \ {0})).not_gt hnm)⟩
      · let a : ℕ := sInf N; have haN : a ∈ N := Nat.sInf_mem hNinf.nonempty
        exact ⟨{a}, Or.inr ⟨a, Nat.pos_of_ne_zero fun h ↦ h0N (h ▸ haN), rfl⟩, by simpa,
          fun n m hn _ hnm hm ↦ by
            rw [Finset.mem_singleton.mp hm] at hnm; exact False.elim ((Nat.sInf_le hn).not_gt hnm)⟩
  have h0_tree : ({0} : Finset ℕ) ∈ treeOf ℱ :=
    ⟨{0, 1}, Or.inl ⟨1, le_rfl, rfl⟩, ⟨by simp, fun a b _ _ hab hb ↦
      False.elim (Nat.not_lt_zero a (Finset.mem_singleton.mp hb ▸ hab))⟩⟩
  have hrk0 : frontRank ℱ Set.univ {0} = 1 := by
    rw [hℱ_front.frontRank_eq_iSup h0_tree]
    have hterm : ∀ n : {n : ℕ // n ∈ tailAfter Set.univ {0} ∧ insert n {0} ∈ treeOf ℱ},
        frontRank ℱ Set.univ (insert n.val {0}) + 1 = 1 := fun ⟨n, hn_tail, _⟩ ↦ by
      have hinsℱ : insert n ({0} : Finset ℕ) ∈ ℱ := Or.inl ⟨n,
        (mem_tailAfter_iff.mp hn_tail).2 0 (Finset.mem_singleton_self 0),
        by rw [Finset.pair_comm, Finset.insert_eq]⟩
      rw [(hℱ_front.frontRank_eq_zero_iff_mem (subset_treeOf ℱ hinsℱ)).mpr hinsℱ, zero_add]
    have hne : Nonempty {n : ℕ // n ∈ tailAfter Set.univ {0} ∧ insert n {0} ∈ treeOf ℱ} :=
      ⟨⟨1, mem_tailAfter_iff.mpr ⟨trivial, fun a ha ↦ by rw [Finset.mem_singleton.mp ha]; omega⟩,
        subset_treeOf ℱ (Or.inl ⟨1, le_rfl, by rw [Finset.pair_comm, Finset.insert_eq]⟩)⟩⟩
    simp_rw [hterm]; exact ciSup_const
  have hrk : rank ℱ Set.univ = (2 : Ordinal.{0}) := by
    rw [rank_def, hℱ_front.frontRank_eq_iSup (hℱ_front.empty_mem_treeOf Set.infinite_univ)]
    have htwo : (1 : Ordinal.{0}) + 1 = 2 := by rw [← Nat.cast_one, ← Nat.cast_add]; rfl
    refine le_antisymm (Ordinal.iSup_le_iff.mpr fun ⟨n, _, hn_tree⟩ ↦ ?_) ?_
    · have hins : insert n ∅ = ({n} : Finset ℕ) := rfl; rw [hins] at hn_tree ⊢
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [hrk0]; exact le_of_eq htwo
      · have hnℱ : ({n} : Finset ℕ) ∈ ℱ := Or.inr ⟨n, Nat.pos_of_ne_zero hn0, rfl⟩
        rw [(hℱ_front.frontRank_eq_zero_iff_mem hn_tree).mpr hnℱ, zero_add]; exact one_le_two
    · simpa [hrk0, htwo] using Ordinal.le_iSup (fun m : {m : ℕ // m ∈ tailAfter Set.univ ∅ ∧
        insert m ∅ ∈ treeOf ℱ} ↦ frontRank ℱ Set.univ (insert m.val ∅) + 1)
        ⟨0, by simp, by simpa using h0_tree⟩
  refine ⟨ℱ, hℱ_front, hrk, fun N hNinf hEq ↦ ?_⟩
  obtain ⟨a, haN, ha0⟩ := (hNinf.sdiff (Set.finite_singleton 0)).nonempty
  have haℱ : ({a} : Finset ℕ) ∈ restrict ℱ N :=
    ⟨Or.inr ⟨a, Nat.pos_of_ne_zero ha0, rfl⟩, by simpa using haN⟩
  rw [hEq, mem_uniformBarrier_iff] at haℱ; exact absurd haℱ.2 (by simp)
end UniformBarrier
end Combinatorics
