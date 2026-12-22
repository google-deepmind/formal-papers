module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Ribbon
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Combinatorics.Young.RimHook

/-!
# Skew Diagrams, Strict Partitions, and Dominance Majorization

Combinatorial infrastructure for strict and semi-strict partitions over strong compositions
(`List ℕ+`, reusing `NSym.compWeight` and `NSym.flattenIntSeq`), dominance order and Robin Hood
majorization, and skew diagrams modeled directly as order-convex finite cell sets
`D : Finset (ℕ × ℕ)` matching `YoungDiagram` coordinates (`(i, j)` with row `i` increasing south,
column `j` increasing east).

## Main declarations

- **Partitions**: `IsStrict`, `IsSemiStrict`, `StrictPartitionOf`, `toNatPartition`,
  `sortPartition`, `listNatToPNat`, `strictPartitionOfEquivDistincts`.
- **Dominance & Robin Hood**: `DominatesNat`, `Dominates`, `StrictDominates`,
  `dominates_sortPartition_iff_natPartition`, `dominates_sortPartition_iff_sum_min`,
  `strictDominates_sortPartition_robinHood`, `strictDominates_sortPartition_robinHood_eq`,
  `sub_nonneg_of_perm_nonneg`, `strictDominates_sortPartition_of_perm`.
- **Skew diagrams**: `skewCells`, `outerOfCells`, `innerOfCells`, `IsSkewDiagram`,
  `isSkewDiagram_sdiff`, `isSkewDiagram_cells`, `ContainsTwoByTwo`, `containsTwoByTwo_iff_diag`,
  `minRow`, `maxRow`, `minCol`, `maxCol`, `numRows`, `numCols`, `transposeCells`,
  `maxRow_minCol_mem`, `minRow_maxCol_mem`, `shiftCells`, `normalizeCells`, `IsNormalized`,
  `SameShape`, `rowCount`, `diagramRowLens`, `srl`.

## References

* Amanda Burcroff, Nicholas Ovenhouse, Ralf Schiffler, Sylvester W. Zhang, *Higher $q$-Continued
  Fractions*, arXiv:2408.06902 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SchurQ
open Finset

/-! ### Strict and Semi-Strict Partitions -/
section Partitions
variable (α β : List ℕ+)
/-- A strong composition `α` is *strict* if its parts are strictly decreasing. -/
def IsStrict : Prop := α.Pairwise (· > ·)

theorem isStrict_def : IsStrict α ↔ α.Pairwise (· > ·) := Iff.rfl

instance instDecidableIsStrict : Decidable (IsStrict α) :=
  inferInstanceAs (Decidable (α.Pairwise (· > ·)))

@[simp] theorem isStrict_nil : IsStrict [] := .nil

@[simp] theorem isStrict_cons {a : ℕ+} {α} :
    IsStrict (a :: α) ↔ (∀ b ∈ α, a > b) ∧ IsStrict α := List.pairwise_cons

/-- A strong composition `α` is *semi-strict* (a partition) if its parts weakly decrease. -/
def IsSemiStrict : Prop := α.Pairwise (· ≥ ·)

theorem isSemiStrict_def : IsSemiStrict α ↔ α.Pairwise (· ≥ ·) := Iff.rfl

instance instDecidableIsSemiStrict : Decidable (IsSemiStrict α) :=
  inferInstanceAs (Decidable (α.Pairwise (· ≥ ·)))

@[simp] theorem isSemiStrict_nil : IsSemiStrict [] := .nil

@[simp] theorem isSemiStrict_cons {a : ℕ+} {α} :
    IsSemiStrict (a :: α) ↔ (∀ b ∈ α, a ≥ b) ∧ IsSemiStrict α := List.pairwise_cons

theorem IsStrict.isSemiStrict {α : List ℕ+} (h : IsStrict α) : IsSemiStrict α := h.imp le_of_lt

theorem IsStrict.nodup {α : List ℕ+} (h : IsStrict α) : α.Nodup := h.imp ne_of_gt

theorem isStrict_iff_isSemiStrict_and_nodup {α : List ℕ+} :
    IsStrict α ↔ IsSemiStrict α ∧ α.Nodup :=
  ⟨fun h ↦ ⟨h.isSemiStrict, h.nodup⟩,
    fun ⟨hs, hn⟩ ↦ (hs.and hn).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne.symm⟩

/-- Strict partitions of `n`, represented directly as strictly decreasing strong compositions. -/
abbrev StrictPartitionOf (n : ℕ) := { α : List ℕ+ // IsStrict α ∧ NSym.compWeight α = n }

/-- Convert a strong composition `α` into the `Nat.Partition` of weight `NSym.compWeight α`. -/
def toNatPartition : Nat.Partition (NSym.compWeight α) where
  parts := (α.map PNat.val : Multiset ℕ)
  parts_pos hi := by rcases List.mem_map.mp (Multiset.mem_coe.mp hi) with ⟨a, _, rfl⟩; exact a.pos
  parts_sum := by rw [Multiset.sum_coe]; exact (NSym.compWeight_def α).symm

@[simp] theorem toNatPartition_parts :
    (toNatPartition α).parts = (α.map PNat.val : Multiset ℕ) := rfl

/-- Sort a strong composition into weakly decreasing order (`mergeSort` under `≥`). -/
def sortPartition : List ℕ+ := α.mergeSort (fun a b ↦ decide (a ≥ b))

theorem sortPartition_def : sortPartition α = α.mergeSort (fun a b ↦ decide (a ≥ b)) := rfl

@[simp] theorem sortPartition_nil : sortPartition [] = [] := by simp [sortPartition]

theorem sortPartition_perm : (sortPartition α).Perm α := List.mergeSort_perm α _

@[simp] theorem compWeight_sortPartition :
    NSym.compWeight (sortPartition α) = NSym.compWeight α := by
  rw [NSym.compWeight_def, NSym.compWeight_def]; exact ((sortPartition_perm α).map PNat.val).sum_eq

@[simp] theorem length_sortPartition : (sortPartition α).length = α.length :=
  (sortPartition_perm α).length_eq

theorem isSemiStrict_sortPartition : IsSemiStrict (sortPartition α) :=
  List.pairwise_mergeSort' (· ≥ ·) α

theorem sortPartition_eq_self {α : List ℕ+} (h : IsSemiStrict α) : sortPartition α = α :=
  List.mergeSort_eq_self (· ≥ ·) h

@[simp] theorem sortPartition_idemp : sortPartition (sortPartition α) = sortPartition α :=
  sortPartition_eq_self (isSemiStrict_sortPartition α)

theorem sortPartition_eq_iff_perm {α β : List ℕ+} : sortPartition α = sortPartition β ↔ α.Perm β :=
  ⟨fun h ↦ (sortPartition_perm α).symm.trans (h ▸ sortPartition_perm β),
    fun h ↦ ((sortPartition_perm α).trans (h.trans (sortPartition_perm β).symm)).eq_of_pairwise'
      (isSemiStrict_sortPartition α) (isSemiStrict_sortPartition β)⟩

theorem map_val_sortPartition_eq_sort_parts :
    (sortPartition α).map PNat.val = (toNatPartition α).parts.sort (· ≥ ·) := by
  rw [toNatPartition_parts, Multiset.coe_sort]
  exact (((sortPartition_perm α).map PNat.val).trans (List.mergeSort_perm _ _).symm).eq_of_pairwise'
    (List.pairwise_map.mpr ((isSemiStrict_sortPartition α).imp fun h ↦ h))
    (List.pairwise_mergeSort' (· ≥ ·) (α.map PNat.val))

/-- Convert a list of strictly positive natural numbers into a `List ℕ+`. -/
def listNatToPNat : (l : List ℕ) → (∀ a ∈ l, 0 < a) → List ℕ+
  | [], _ => []
  | a :: t, hp => Nat.toPNat a (hp a List.mem_cons_self) ::
      listNatToPNat t fun x hx ↦ hp x (List.mem_cons_of_mem a hx)

@[simp] theorem listNatToPNat_nil (hp : ∀ a ∈ ([] : List ℕ), 0 < a) : listNatToPNat [] hp = [] :=
  rfl

@[simp] theorem listNatToPNat_cons (a : ℕ) (t : List ℕ) (hp : ∀ x ∈ a :: t, 0 < x) :
    listNatToPNat (a :: t) hp = Nat.toPNat a (hp a List.mem_cons_self) ::
      listNatToPNat t fun x hx ↦ hp x (List.mem_cons_of_mem a hx) := rfl

@[simp] theorem map_val_listNatToPNat (l : List ℕ) (hp : ∀ a ∈ l, 0 < a) :
    (listNatToPNat l hp).map PNat.val = l := by
  induction l with | nil => rfl | cons _ _ ih => rw [listNatToPNat_cons, List.map_cons, ih]; rfl

/-- Canonical equivalence between `StrictPartitionOf n` and `Nat.Partition.distincts n`. -/
def strictPartitionOfEquivDistincts (n : ℕ) : StrictPartitionOf n ≃ Nat.Partition.distincts n where
  toFun α := ⟨{
      parts := (α.val.map PNat.val : Multiset ℕ)
      parts_pos hi := by
        rcases List.mem_map.mp (Multiset.mem_coe.mp hi) with ⟨a, _, rfl⟩; exact a.pos
      parts_sum := by rw [Multiset.sum_coe, ← NSym.compWeight_def]; exact α.property.2 }, by
    simp only [Nat.Partition.distincts, mem_filter, mem_univ, true_and]
    exact Multiset.coe_nodup.mpr ((List.nodup_map_iff PNat.coe_injective).mpr α.property.1.nodup)⟩
  invFun p :=
    let s := p.val.parts.sort (· ≥ ·)
    have hp : ∀ a ∈ s, 0 < a := fun _ ha ↦ p.val.parts_pos ((Multiset.mem_sort _).mp ha)
    have hm : (listNatToPNat s hp).map PNat.val = s := map_val_listNatToPNat s hp
    ⟨listNatToPNat s hp, isStrict_iff_isSemiStrict_and_nodup.mpr ⟨by
        have h : s.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.val.parts (· ≥ ·)
        rwa [← hm, List.pairwise_map] at h, (List.nodup_map_iff PNat.coe_injective).mp <| by
        rw [hm, ← Multiset.coe_nodup, Multiset.sort_eq]; simpa [Nat.Partition.distincts] using
            p.property⟩,
      by rw [NSym.compWeight_def, hm, ← Multiset.sum_coe, Multiset.sort_eq]; exact p.val.parts_sum⟩
  left_inv α := Subtype.ext <| List.map_injective_iff.mpr PNat.coe_injective <| by
    dsimp only; rw [map_val_listNatToPNat]
    simpa [sortPartition_eq_self α.property.1.isSemiStrict] using
      (map_val_sortPartition_eq_sort_parts α.val).symm
  right_inv p := Subtype.ext <| Nat.Partition.ext <| by
    dsimp only; rw [map_val_listNatToPNat, Multiset.sort_eq]

@[simp] theorem strictPartitionOfEquivDistincts_apply_parts (n : ℕ) (α : StrictPartitionOf n) :
    (strictPartitionOfEquivDistincts n α).val.parts = (α.val.map PNat.val : Multiset ℕ) := rfl

@[simp] theorem strictPartitionOfEquivDistincts_symm_map_val (n : ℕ)
    (p : Nat.Partition.distincts n) :
    ((strictPartitionOfEquivDistincts n).symm p).val.map PNat.val = p.val.parts.sort (· ≥ ·) :=
  map_val_listNatToPNat _ _

instance instFintypeStrictPartitionOf (n : ℕ) : Fintype (StrictPartitionOf n) :=
  Fintype.ofEquiv (Nat.Partition.distincts n) (strictPartitionOfEquivDistincts n).symm

theorem card_strictPartitionOf (n : ℕ) :
    Fintype.card (StrictPartitionOf n) = (Nat.Partition.distincts n).card := by
  rw [Fintype.card_congr (strictPartitionOfEquivDistincts n), Fintype.card_coe]
end Partitions

/-! ### Dominance Order and Robin Hood Majorization -/
section Dominance
variable {α β γ : List ℕ+}
/-- Dominance order on `List ℕ`: equal sums and every prefix sum of `b` is at most that of `a`. -/
def DominatesNat (a b : List ℕ) : Prop := a.sum = b.sum ∧ ∀ k : ℕ, (b.take k).sum ≤ (a.take k).sum

theorem dominatesNat_def (a b : List ℕ) :
    DominatesNat a b ↔ a.sum = b.sum ∧ ∀ k : ℕ, (b.take k).sum ≤ (a.take k).sum := Iff.rfl

@[simp, refl] theorem dominatesNat_refl (a : List ℕ) : DominatesNat a a := ⟨rfl, fun _ ↦ le_rfl⟩

@[trans] theorem DominatesNat.trans {a b c : List ℕ}
    (h1 : DominatesNat a b) (h2 : DominatesNat b c) : DominatesNat a c :=
  ⟨h1.1.trans h2.1, fun k ↦ (h2.2 k).trans (h1.2 k)⟩

/-- Dominance order on strong compositions (`List ℕ+`). -/
def Dominates (α β : List ℕ+) : Prop := DominatesNat (α.map PNat.val) (β.map PNat.val)

theorem dominates_def (α β : List ℕ+) :
    Dominates α β ↔ DominatesNat (α.map PNat.val) (β.map PNat.val) := Iff.rfl

theorem dominates_iff : Dominates α β ↔ NSym.compWeight α = NSym.compWeight β ∧
    ∀ k : ℕ, ((β.take k).map PNat.val).sum ≤ ((α.take k).map PNat.val).sum := by
  simp only [Dominates, DominatesNat, NSym.compWeight_def, List.map_take]

@[simp, refl] theorem dominates_refl (α : List ℕ+) : Dominates α α := dominatesNat_refl _

@[trans] theorem Dominates.trans (h1 : Dominates α β) (h2 : Dominates β γ) : Dominates α γ :=
  DominatesNat.trans h1 h2

private lemma list_eq_of_sum_take_map_eq : ∀ (α β : List ℕ+),
    (∀ k : ℕ, ((α.take k).map PNat.val).sum = ((β.take k).map PNat.val).sum) → α = β
  | [], [], _ => rfl
  | [], b :: _, h => absurd (by simpa using h 1 : 0 = b.val).symm b.ne_zero
  | a :: _, [], h => absurd (by simpa using h 1 : a.val = 0) a.ne_zero
  | a :: α, b :: β, h => by
    have hab : a = b := PNat.eq (by simpa using h 1); subst hab; congr 1
    exact list_eq_of_sum_take_map_eq α β fun k ↦ by
      have hk := h (k + 1)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at hk; omega

/-- Dominance on strong compositions (`List ℕ+`) is antisymmetric. -/
theorem Dominates.antisymm (h1 : Dominates α β) (h2 : Dominates β α) : α = β :=
  list_eq_of_sum_take_map_eq α β fun k ↦
    le_antisymm ((dominates_iff.mp h2).2 k) ((dominates_iff.mp h1).2 k)

/-- Strict dominance on strong compositions: `α` dominates `β` and `α ≠ β`. -/
def StrictDominates (α β : List ℕ+) : Prop := Dominates α β ∧ α ≠ β

theorem strictDominates_iff : StrictDominates α β ↔ Dominates α β ∧ α ≠ β := Iff.rfl

theorem strictDominates_iff_not_dominates : StrictDominates α β ↔ Dominates α β ∧ ¬ Dominates β α :=
  ⟨fun ⟨h, hn⟩ ↦ ⟨h, fun h' ↦ hn (h.antisymm h')⟩,
    fun ⟨h, hn⟩ ↦ ⟨h, fun heq ↦ hn (heq ▸ dominates_refl α)⟩⟩

@[simp] theorem strictDominates_irrefl (α : List ℕ+) : ¬ StrictDominates α α := fun h ↦ h.2 rfl

@[trans] theorem StrictDominates.trans (h1 : StrictDominates α β) (h2 : StrictDominates β γ) :
    StrictDominates α γ :=
  ⟨h1.1.trans h2.1, fun heq ↦ (strictDominates_iff_not_dominates.mp h1).2 (heq ▸ h2.1)⟩

private lemma parts_cast {m n : ℕ} (h : m = n) (p : Nat.Partition m) :
    (h ▸ p : Nat.Partition n).parts = p.parts := by subst h; rfl

/-- Bridge between `SchurQ.Dominates` on `sortPartition` and `Nat.Partition.Dominates`. -/
theorem dominates_sortPartition_iff_natPartition (hw : NSym.compWeight β = NSym.compWeight α) :
    Dominates (sortPartition α) (sortPartition β) ↔
      (toNatPartition α).Dominates (hw ▸ toNatPartition β) := by
  rw [dominates_iff, Nat.Partition.dominates_iff, parts_cast hw, compWeight_sortPartition,
    compWeight_sortPartition]
  simp only [hw, true_and, List.map_take, map_val_sortPartition_eq_sort_parts]

/-- Column-count characterization of dominance on sorted compositions. -/
theorem dominates_sortPartition_iff_sum_min :
    Dominates (sortPartition α) (sortPartition β) ↔ NSym.compWeight α = NSym.compWeight β ∧
      ∀ k : ℕ, (α.map fun a ↦ min k a.val).sum ≤ (β.map fun b ↦ min k b.val).sum := by
  have heq (hw : NSym.compWeight α = NSym.compWeight β) :
      Dominates (sortPartition α) (sortPartition β) ↔
        ∀ k : ℕ, (α.map fun a ↦ min k a.val).sum ≤ (β.map fun b ↦ min k b.val).sum := by
    rw [dominates_sortPartition_iff_natPartition hw.symm,
      Nat.Partition.dominates_iff_forall_sum_map_min_le]
    simp [parts_cast hw.symm, toNatPartition_parts, Function.comp_def]
  exact ⟨fun h ↦ have hw := by simpa only [compWeight_sortPartition] using (dominates_iff.mp h).1
      ⟨hw, (heq hw).mp h⟩, fun ⟨hw, h⟩ ↦ (heq hw).mpr h⟩

/-- Column-count characterization of strict dominance on sorted compositions. -/
theorem strictDominates_sortPartition_iff_sum_min :
    StrictDominates (sortPartition α) (sortPartition β) ↔ NSym.compWeight α = NSym.compWeight β ∧
      (∀ k : ℕ, (α.map fun a ↦ min k a.val).sum ≤ (β.map fun b ↦ min k b.val).sum) ∧
      (∃ k : ℕ, (α.map fun a ↦ min k a.val).sum < (β.map fun b ↦ min k b.val).sum) := by
  rw [strictDominates_iff_not_dominates, dominates_sortPartition_iff_sum_min,
    dominates_sortPartition_iff_sum_min]
  exact ⟨fun ⟨⟨hw, hle⟩, hnot⟩ ↦ ⟨hw, hle, by by_contra h; push Not at h; exact hnot ⟨hw.symm, h⟩⟩,
    fun ⟨hw, hle, ⟨k, hk⟩⟩ ↦ ⟨⟨hw, hle⟩, fun ⟨_, hge⟩ ↦ not_le_of_gt hk (hge k)⟩⟩

/-- **Pairwise Robin Hood lemma ($0 < d < x$)**: replacing $x \le y$ by $y + d, x - d$ strictly
increases the sorted partition in dominance order. -/
theorem strictDominates_sortPartition_robinHood {x y : ℕ+} {d : ℕ} (hxy : x ≤ y)
    (hd0 : 0 < d) (hdx : d < x.val) (rest : List ℕ+) :
    StrictDominates (sortPartition (Nat.toPNat (y.val + d) (by omega) ::
      Nat.toPNat (x.val - d) (by omega) :: rest)) (sortPartition (x :: y :: rest)) := by
  rw [strictDominates_sortPartition_iff_sum_min]; have : x.val ≤ y.val := hxy
  have h1 : (Nat.toPNat (y.val + d) (by omega)).val = y.val + d := rfl
  have h2 : (Nat.toPNat (x.val - d) (by omega)).val = x.val - d := rfl
  refine ⟨by simp only [NSym.compWeight_cons, h1, h2]; omega, fun k ↦ ?_, ⟨y.val, ?_⟩⟩ <;>
    (simp only [List.map_cons, List.sum_cons, h1, h2]; omega)

/-- **Pairwise Robin Hood lemma ($d = x$)**: absorbing $x \le y$ into $y$ (dropping $0$) strictly
increases the sorted partition in dominance order. -/
theorem strictDominates_sortPartition_robinHood_eq {x y : ℕ+} (hxy : x ≤ y) (rest : List ℕ+) :
    StrictDominates (sortPartition ((x + y) :: rest)) (sortPartition (x :: y :: rest)) := by
  rw [strictDominates_sortPartition_iff_sum_min]; have : x.val ≤ y.val := hxy; have := x.pos
  have hv : (x + y).val = x.val + y.val := rfl
  refine ⟨by simp only [NSym.compWeight_cons, hv]; omega, fun k ↦ ?_, ⟨y.val, ?_⟩⟩ <;>
    (simp only [List.map_cons, List.sum_cons, hv]; omega)

private lemma sum_min_flattenIntSeq {r : ℕ} (v : Fin r → ℤ) (hv : ∀ i, 0 ≤ v i) (k : ℕ) :
    ((NSym.flattenIntSeq v).map fun a ↦ min k a.val).sum = ∑ i : Fin r, min k (v i).toNat := by
  have hl : ∀ l : List ℤ, (∀ x ∈ l, 0 ≤ x) → ((NSym.flattenIntList l).map fun a ↦ min k a.val).sum =
      (l.map fun x ↦ min k x.toNat).sum := fun l hl ↦ by
    induction l with | nil => simp | cons m ms ih =>
      have hms : ∀ x ∈ ms, 0 ≤ x := fun x hx ↦ hl x (List.mem_cons_of_mem m hx)
      rcases lt_or_eq_of_le (hl m List.mem_cons_self) with hp | rfl
      · rw [NSym.flattenIntList_cons_pos hp, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons, ih hms]; rfl
      · simp [ih hms]
  rw [NSym.flattenIntSeq_def, hl _ (by simp [List.mem_ofFn, hv]), List.map_ofFn, List.sum_ofFn]; rfl

private lemma exists_inversion {r : ℕ} {π : Equiv.Perm (Fin r)} (hπ : π ≠ 1) :
    ∃ i j : Fin r, i < j ∧ π j < π i := by
  by_contra h; push Not at h
  have hsm : StrictMono π := fun a b hab ↦ lt_of_le_of_ne (h a b hab) (π.injective.ne hab.ne)
  have hle' : ∀ n (hn : n < r), n ≤ (π ⟨n, hn⟩).val := fun n ↦ Nat.rec (fun _ ↦ Nat.zero_le _)
    (fun k ih hk ↦ Nat.succ_le_of_lt ((ih (by omega)).trans_lt (hsm (Nat.lt_succ_self k)))) n
  have hle : ∀ j : Fin r, j.val ≤ (π j).val := fun ⟨n, hn⟩ ↦ hle' n hn
  refine hπ (Equiv.ext fun i ↦ by_contra fun hne ↦ ?_)
  have hsum : ∑ j : Fin r, (π j).val = ∑ j : Fin r, j.val := Equiv.sum_comp π Fin.val
  have := Finset.sum_lt_sum (fun x _ ↦ hle x)
    ⟨i, mem_univ i, lt_of_le_of_ne (hle i) fun hv ↦ hne (Fin.ext hv.symm)⟩; omega

private lemma sum_erase_pair {r : ℕ} {i j : Fin r} (hij : i ≠ j) (f : Fin r → ℕ) :
    ∑ t : Fin r, f t = f i + f j + ∑ t ∈ (univ.erase i).erase j, f t := by
  rw [← add_sum_erase _ f (mem_univ i), ← add_sum_erase _ f (mem_erase.mpr ⟨hij.symm, mem_univ _⟩)]
  ring

private lemma perm_swap_all {r : ℕ} {c b : Fin r → ℤ} (hc : StrictAnti c) (hb : StrictAnti b)
    (π : Equiv.Perm (Fin r)) (hnn : ∀ i, 0 ≤ c i - b (π i)) :
    (∀ i, 0 ≤ c i - b i) ∧ (π ≠ 1 → StrictDominates
      (sortPartition (NSym.flattenIntSeq fun i ↦ c i - b (π i)))
      (sortPartition (NSym.flattenIntSeq fun i ↦ c i - b i))) := by
  generalize hm : r * r * r - ∑ k : Fin r, k.val * (π k).val = m
  induction m using Nat.strong_induction_on generalizing π with | ind m ih =>
    by_cases hπ : π = 1; · subst hπ; exact ⟨by simpa using hnn, fun h ↦ absurd rfl h⟩
    obtain ⟨i, j, hij, hinv⟩ := exists_inversion hπ
    let π' := π * Equiv.swap i j; have := hc hij; have := hb hinv
    have hπ'i : π' i = π j := by simp [π']
    have hπ'j : π' j = π i := by simp [π']
    have hπ'o (k) (h1 : k ≠ i) (h2 : k ≠ j) : π' k = π k := by
      simp [π', Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hnn' : ∀ k, 0 ≤ c k - b (π' k) := fun k ↦ by
      by_cases h1 : k = i; · rw [h1, hπ'i]; have := hnn j; omega
      by_cases h2 : k = j; · rw [h2, hπ'j]; have := hnn j; omega
      rw [hπ'o k h1 h2]; exact hnn k
    have hsum_eq (f : Fin r → Fin r → ℕ) :
        ∑ t ∈ (univ.erase i).erase j, f t (π t) = ∑ t ∈ (univ.erase i).erase j, f t (π' t) :=
      sum_congr rfl fun t ht ↦ by
        rw [hπ'o t (mem_erase.mp (mem_erase.mp ht).2).1 (mem_erase.mp ht).1]
    have hlt : r * r * r - ∑ k : Fin r, k.val * (π' k).val < m := by
      have hbd : ∑ k : Fin r, k.val * (π' k).val ≤ r * r * r :=
        (sum_le_sum fun k _ ↦ Nat.mul_le_mul k.isLt.le (π' k).isLt.le).trans (by simp; ring_nf; rfl)
      have hgt : ∑ k : Fin r, k.val * (π k).val < ∑ k : Fin r, k.val * (π' k).val := by
        rw [sum_erase_pair hij.ne, sum_erase_pair hij.ne, hsum_eq (fun t u ↦ t.val * u.val),
          hπ'i, hπ'j]; have : i.val < j.val := hij; have : (π j).val < (π i).val := hinv; nlinarith
      omega
    have hstep : StrictDominates (sortPartition (NSym.flattenIntSeq fun k ↦ c k - b (π k)))
        (sortPartition (NSym.flattenIntSeq fun k ↦ c k - b (π' k))) := by
      rw [strictDominates_sortPartition_iff_sum_min]
      have hw : NSym.compWeight (NSym.flattenIntSeq fun k ↦ c k - b (π k)) =
          NSym.compWeight (NSym.flattenIntSeq fun k ↦ c k - b (π' k)) := by
        have h1 := NSym.compWeight_flattenIntSeq hnn; have h2 := NSym.compWeight_flattenIntSeq hnn'
        rw [sum_sub_distrib, Equiv.sum_comp π b] at h1
        rw [sum_sub_distrib, Equiv.sum_comp π' b] at h2; omega
      have := hnn i; have := hnn j
      refine ⟨hw, fun k ↦ ?_, ⟨max (c i - b (π j)).toNat (c j - b (π i)).toNat, ?_⟩⟩ <;>
        (rw [sum_min_flattenIntSeq _ hnn, sum_min_flattenIntSeq _ hnn', sum_erase_pair hij.ne,
          sum_erase_pair hij.ne, hsum_eq (fun t u ↦ min _ (c t - b u).toNat), hπ'i, hπ'j]; omega)
    obtain ⟨hsub, hdom⟩ := ih _ hlt π' hnn' rfl
    exact ⟨hsub, fun _ ↦ by by_cases h1 : π' = 1; · simpa [h1] using hstep
                            exact hstep.trans (hdom h1)⟩

/-- If `c, b : Fin r → ℤ` are strictly decreasing and `c i ≥ b (π i)` for all `i`, then
`c i ≥ b i` for all `i`. -/
theorem sub_nonneg_of_perm_nonneg {r : ℕ} {c b : Fin r → ℤ} (hc : StrictAnti c) (hb : StrictAnti b)
    (π : Equiv.Perm (Fin r)) (hnn : ∀ i, 0 ≤ c i - b (π i)) : ∀ i, 0 ≤ c i - b i :=
  (perm_swap_all hc hb π hnn).1

/-- **Permutation Robin Hood lemma**: for strictly decreasing `c, b : Fin r → ℤ`, nontrivial
`π : Equiv.Perm (Fin r)`, and `∀ i, 0 ≤ c i - b (π i)`, sorting the positive parts of
`c i - b (π i)` strictly dominates sorting the positive parts of `c i - b i`. -/
theorem strictDominates_sortPartition_of_perm {r : ℕ} {c b : Fin r → ℤ}
    (hc : StrictAnti c) (hb : StrictAnti b) {π : Equiv.Perm (Fin r)} (hπ : π ≠ 1)
    (hnn : ∀ i, 0 ≤ c i - b (π i)) :
    StrictDominates (sortPartition (NSym.flattenIntSeq fun i ↦ c i - b (π i)))
      (sortPartition (NSym.flattenIntSeq fun i ↦ c i - b i)) :=
  (perm_swap_all hc hb π hnn).2 hπ
end Dominance

/-! ### Skew Diagrams, Bounding Box, Transpose, Normalization, and Row Lengths -/
section SkewDiagrams
variable {D D₁ D₂ D₃ : Finset (ℕ × ℕ)}

/-- The cell set `outer \ inner` of a skew Young diagram `outer / inner`. -/
def skewCells (inner outer : YoungDiagram) : Finset (ℕ × ℕ) := outer.cells \ inner.cells

theorem skewCells_def (inner outer : YoungDiagram) :
    skewCells inner outer = outer.cells \ inner.cells := rfl

@[simp] theorem mem_skewCells {inner outer : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ skewCells inner outer ↔ c ∈ outer ∧ c ∉ inner := by simp [skewCells, YoungDiagram.mem_cells]

theorem card_skewCells {inner outer : YoungDiagram} (h : inner ≤ outer) :
    (skewCells inner outer).card = outer.card - inner.card :=
  Finset.card_sdiff_of_subset (Finset.subset_iff.mpr fun _ hc ↦ h hc)

/-- Downward-closed hull of a finite set of grid cells `D`, as a `YoungDiagram`. -/
def outerOfCells (D : Finset (ℕ × ℕ)) : YoungDiagram where
  cells := D.biUnion fun c ↦ range (c.1 + 1) ×ˢ range (c.2 + 1)
  isLowerSet := fun _ _ hle hp ↦ by
    simp only [Finset.mem_coe, mem_biUnion, mem_product, mem_range] at hp ⊢
    rcases hp with ⟨c, hc, _, _⟩
    exact ⟨c, hc, by have := hle.1; omega, by have := hle.2; omega⟩

theorem outerOfCells_def (D : Finset (ℕ × ℕ)) :
    (outerOfCells D).cells = D.biUnion fun c ↦ range (c.1 + 1) ×ˢ range (c.2 + 1) := rfl

@[simp] theorem mem_outerOfCells {p : ℕ × ℕ} :
    p ∈ outerOfCells D ↔ ∃ c ∈ D, p.1 ≤ c.1 ∧ p.2 ≤ c.2 := by
  rw [← YoungDiagram.mem_cells]; change p ∈ D.biUnion _ ↔ _
  simp only [mem_biUnion, mem_product, mem_range]
  exact ⟨fun ⟨c, hc, _, _⟩ ↦ ⟨c, hc, by omega, by omega⟩,
    fun ⟨c, hc, _, _⟩ ↦ ⟨c, hc, by omega, by omega⟩⟩

/-- Inner `YoungDiagram` removed from `outerOfCells D` to form `D`. -/
def innerOfCells (D : Finset (ℕ × ℕ)) : YoungDiagram where
  cells := (outerOfCells D).cells.filter fun p ↦ ∀ c ∈ D, ¬ (c.1 ≤ p.1 ∧ c.2 ≤ p.2)
  isLowerSet := fun _ _ hle hp ↦ by
    simp only [Finset.mem_coe, mem_filter, YoungDiagram.mem_cells] at hp ⊢
    exact ⟨(outerOfCells D).isLowerSet hle hp.1,
      fun c hc ⟨h1, h2⟩ ↦ hp.2 c hc ⟨h1.trans hle.1, h2.trans hle.2⟩⟩

theorem innerOfCells_def (D : Finset (ℕ × ℕ)) :
    (innerOfCells D).cells =
      (outerOfCells D).cells.filter fun p ↦ ∀ c ∈ D, ¬ (c.1 ≤ p.1 ∧ c.2 ≤ p.2) := rfl

@[simp] theorem mem_innerOfCells {p : ℕ × ℕ} :
    p ∈ innerOfCells D ↔ p ∈ outerOfCells D ∧ ∀ c ∈ D, ¬ (c.1 ≤ p.1 ∧ c.2 ≤ p.2) := by
  rw [← YoungDiagram.mem_cells]; change p ∈ (outerOfCells D).cells.filter _ ↔ _
  rw [mem_filter, YoungDiagram.mem_cells]

theorem innerOfCells_le_outerOfCells (D : Finset (ℕ × ℕ)) : innerOfCells D ≤ outerOfCells D :=
  fun _ hp ↦ (mem_innerOfCells.mp hp).1

/-- A finite set `D : Finset (ℕ × ℕ)` is a *skew diagram* if it is order-convex in `ℕ × ℕ`. -/
def IsSkewDiagram (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ c₁ ∈ D, ∀ c₃ ∈ D, ∀ c₂ : ℕ × ℕ,
    c₁.1 ≤ c₂.1 → c₂.1 ≤ c₃.1 → c₁.2 ≤ c₂.2 → c₂.2 ≤ c₃.2 → c₂ ∈ D

theorem isSkewDiagram_iff : IsSkewDiagram D ↔ ∀ c₁ ∈ D, ∀ c₃ ∈ D, ∀ c₂ : ℕ × ℕ,
    c₁.1 ≤ c₂.1 → c₂.1 ≤ c₃.1 → c₁.2 ≤ c₂.2 → c₂.2 ≤ c₃.2 → c₂ ∈ D := Iff.rfl

instance instDecidableIsSkewDiagram (D : Finset (ℕ × ℕ)) : Decidable (IsSkewDiagram D) :=
  decidable_of_iff (∀ c₁ ∈ D, ∀ c₃ ∈ D, ∀ c₂ ∈ Icc c₁.1 c₃.1 ×ˢ Icc c₁.2 c₃.2, c₂ ∈ D)
    ⟨fun h c₁ h1 c₃ h3 c₂ hr1 hr2 hc1 hc2 ↦
      h c₁ h1 c₃ h3 c₂ (mem_product.mpr ⟨mem_Icc.mpr ⟨hr1, hr2⟩, mem_Icc.mpr ⟨hc1, hc2⟩⟩),
    fun h c₁ h1 c₃ h3 c₂ hc2 ↦ let ⟨hr, hc⟩ := mem_product.mp hc2
      h c₁ h1 c₃ h3 c₂ (mem_Icc.mp hr).1 (mem_Icc.mp hr).2 (mem_Icc.mp hc).1 (mem_Icc.mp hc).2⟩

@[simp] theorem isSkewDiagram_empty : IsSkewDiagram ∅ := fun _ h ↦ absurd h (notMem_empty _)

@[simp] theorem isSkewDiagram_singleton (c : ℕ × ℕ) : IsSkewDiagram {c} :=
  fun _ h1 _ h3 _ _ _ _ _ ↦ by
    rw [mem_singleton.mp h1, mem_singleton.mp h3] at *
    exact mem_singleton.mpr (Prod.ext (by omega) (by omega))

theorem isSkewDiagram_skewCells (inner outer : YoungDiagram) :
    IsSkewDiagram (skewCells inner outer) := fun _ h1 _ h3 _ hr1 hr2 hc1 hc2 ↦ by
  rw [mem_skewCells] at h1 h3 ⊢
  exact ⟨outer.up_left_mem hr2 hc2 h3.1, fun hin ↦ h1.2 (inner.up_left_mem hr1 hc1 hin)⟩

/-- Every ordinary skew diagram `outer.cells \ inner.cells` is a skew diagram. -/
theorem isSkewDiagram_sdiff (inner outer : YoungDiagram) :
    IsSkewDiagram (outer.cells \ inner.cells) :=
  isSkewDiagram_skewCells inner outer

/-- Every straight Young diagram `outer.cells` is a skew diagram. -/
theorem isSkewDiagram_cells (outer : YoungDiagram) : IsSkewDiagram outer.cells := by
  simpa [YoungDiagram.cells_bot] using isSkewDiagram_sdiff ⊥ outer

/-- Any skew diagram `D` is canonically recovered as `outerOfCells D \ innerOfCells D`. -/
theorem skewCells_innerOfCells_outerOfCells (hD : IsSkewDiagram D) :
    skewCells (innerOfCells D) (outerOfCells D) = D := by
  ext p; simp only [mem_skewCells, mem_innerOfCells, mem_outerOfCells, not_and, not_forall, not_not]
  exact ⟨fun ⟨⟨c₃, hc₃, hr2, hc2⟩, hn⟩ ↦
      let ⟨c₁, hc₁, hr1, hc1⟩ := hn ⟨c₃, hc₃, hr2, hc2⟩; hD c₁ hc₁ c₃ hc₃ p hr1 hr2 hc1 hc2,
    fun hp ↦ ⟨⟨p, hp, le_rfl, le_rfl⟩, fun _ ↦ ⟨p, hp, le_rfl, le_rfl⟩⟩⟩

/-- Order-convex cell sets coincide with skew differences `outer \ inner` of `YoungDiagram`s. -/
theorem isSkewDiagram_iff_exists_youngDiagram :
    IsSkewDiagram D ↔ ∃ inner outer : YoungDiagram, inner ≤ outer ∧ skewCells inner outer = D :=
  ⟨fun h ↦ ⟨innerOfCells D, outerOfCells D, innerOfCells_le_outerOfCells D,
      skewCells_innerOfCells_outerOfCells h⟩,
    fun ⟨_, _, _, hEq⟩ ↦ hEq ▸ isSkewDiagram_skewCells _ _⟩

/-- `D` contains a `2 × 2` square block of cells. -/
def ContainsTwoByTwo (D : Finset (ℕ × ℕ)) : Prop :=
  ∃ i j : ℕ, (i, j) ∈ D ∧ (i, j + 1) ∈ D ∧ (i + 1, j) ∈ D ∧ (i + 1, j + 1) ∈ D

theorem containsTwoByTwo_def (D : Finset (ℕ × ℕ)) : ContainsTwoByTwo D ↔
    ∃ i j : ℕ, (i, j) ∈ D ∧ (i, j + 1) ∈ D ∧ (i + 1, j) ∈ D ∧ (i + 1, j + 1) ∈ D := Iff.rfl

theorem ContainsTwoByTwo.mono {D₁ D₂ : Finset (ℕ × ℕ)} (hsub : D₁ ⊆ D₂)
    (h : ContainsTwoByTwo D₁) : ContainsTwoByTwo D₂ :=
  let ⟨i, j, h00, h01, h10, h11⟩ := h
  ⟨i, j, hsub h00, hsub h01, hsub h10, hsub h11⟩

theorem containsTwoByTwo_iff_diag (hD : IsSkewDiagram D) :
    ContainsTwoByTwo D ↔ ∃ i j : ℕ, (i, j) ∈ D ∧ (i + 1, j + 1) ∈ D :=
  ⟨fun ⟨i, j, h1, _, _, h4⟩ ↦ ⟨i, j, h1, h4⟩, fun ⟨i, j, h1, h4⟩ ↦ ⟨i, j, h1,
    hD _ h1 _ h4 _ le_rfl (Nat.le_succ _) (Nat.le_succ _) le_rfl,
    hD _ h1 _ h4 _ (Nat.le_succ _) le_rfl le_rfl (Nat.le_succ _), h4⟩⟩

/-- Minimum row index among cells of `D` (`0` when `D = ∅`). -/
def minRow (D : Finset (ℕ × ℕ)) : ℕ :=
  if h : D.Nonempty then (D.image Prod.fst).min' (h.image _) else 0

theorem minRow_def (D : Finset (ℕ × ℕ)) :
    minRow D = if h : D.Nonempty then (D.image Prod.fst).min' (h.image _) else 0 := rfl

/-- Maximum row index among cells of `D` (`0` when `D = ∅`). -/
def maxRow (D : Finset (ℕ × ℕ)) : ℕ :=
  if h : D.Nonempty then (D.image Prod.fst).max' (h.image _) else 0

theorem maxRow_def (D : Finset (ℕ × ℕ)) :
    maxRow D = if h : D.Nonempty then (D.image Prod.fst).max' (h.image _) else 0 := rfl

/-- Minimum column index among cells of `D` (`0` when `D = ∅`). -/
def minCol (D : Finset (ℕ × ℕ)) : ℕ :=
  if h : D.Nonempty then (D.image Prod.snd).min' (h.image _) else 0

theorem minCol_def (D : Finset (ℕ × ℕ)) :
    minCol D = if h : D.Nonempty then (D.image Prod.snd).min' (h.image _) else 0 := rfl

/-- Maximum column index among cells of `D` (`0` when `D = ∅`). -/
def maxCol (D : Finset (ℕ × ℕ)) : ℕ :=
  if h : D.Nonempty then (D.image Prod.snd).max' (h.image _) else 0

theorem maxCol_def (D : Finset (ℕ × ℕ)) :
    maxCol D = if h : D.Nonempty then (D.image Prod.snd).max' (h.image _) else 0 := rfl

/-- Row span `maxRow D - minRow D + 1` of a nonempty cell set `D` (`0` when `D = ∅`). -/
def numRows (D : Finset (ℕ × ℕ)) : ℕ := if D.Nonempty then maxRow D - minRow D + 1 else 0

theorem numRows_def (D : Finset (ℕ × ℕ)) :
    numRows D = if D.Nonempty then maxRow D - minRow D + 1 else 0 := rfl

/-- Column span `maxCol D - minCol D + 1` of a nonempty cell set `D` (`0` when `D = ∅`). -/
def numCols (D : Finset (ℕ × ℕ)) : ℕ := if D.Nonempty then maxCol D - minCol D + 1 else 0

theorem numCols_def (D : Finset (ℕ × ℕ)) :
    numCols D = if D.Nonempty then maxCol D - minCol D + 1 else 0 := rfl

/-- Transpose (conjugate) of a cell set `D`: `(i, j) ↦ (j, i)`. -/
def transposeCells (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := D.image Prod.swap

theorem transposeCells_def (D : Finset (ℕ × ℕ)) : transposeCells D = D.image Prod.swap := rfl

@[simp] theorem minRow_empty : minRow ∅ = 0 := by simp [minRow]

@[simp] theorem maxRow_empty : maxRow ∅ = 0 := by simp [maxRow]

@[simp] theorem minCol_empty : minCol ∅ = 0 := by simp [minCol]

@[simp] theorem maxCol_empty : maxCol ∅ = 0 := by simp [maxCol]

@[simp] theorem numRows_empty : numRows ∅ = 0 := by simp [numRows]

@[simp] theorem numCols_empty : numCols ∅ = 0 := by simp [numCols]

theorem minRow_le {p : ℕ × ℕ} (hp : p ∈ D) : minRow D ≤ p.1 := by
  rw [minRow, dite_eq_left ⟨p, hp⟩]; exact min'_le _ _ (mem_image_of_mem _ hp)

theorem le_maxRow {p : ℕ × ℕ} (hp : p ∈ D) : p.1 ≤ maxRow D := by
  rw [maxRow, dite_eq_left ⟨p, hp⟩]; exact le_max' _ _ (mem_image_of_mem _ hp)

theorem minCol_le {p : ℕ × ℕ} (hp : p ∈ D) : minCol D ≤ p.2 := by
  rw [minCol, dite_eq_left ⟨p, hp⟩]; exact min'_le _ _ (mem_image_of_mem _ hp)

theorem le_maxCol {p : ℕ × ℕ} (hp : p ∈ D) : p.2 ≤ maxCol D := by
  rw [maxCol, dite_eq_left ⟨p, hp⟩]; exact le_max' _ _ (mem_image_of_mem _ hp)

theorem exists_mem_minRow (hne : D.Nonempty) : ∃ p ∈ D, p.1 = minRow D :=
  let ⟨p, hp, h⟩ := mem_image.mp (min'_mem _ (hne.image Prod.fst))
  ⟨p, hp, by rw [minRow, dite_eq_left hne, h]⟩

theorem exists_mem_maxRow (hne : D.Nonempty) : ∃ p ∈ D, p.1 = maxRow D :=
  let ⟨p, hp, h⟩ := mem_image.mp (max'_mem _ (hne.image Prod.fst))
  ⟨p, hp, by rw [maxRow, dite_eq_left hne, h]⟩

theorem exists_mem_minCol (hne : D.Nonempty) : ∃ p ∈ D, p.2 = minCol D :=
  let ⟨p, hp, h⟩ := mem_image.mp (min'_mem _ (hne.image Prod.snd))
  ⟨p, hp, by rw [minCol, dite_eq_left hne, h]⟩

theorem exists_mem_maxCol (hne : D.Nonempty) : ∃ p ∈ D, p.2 = maxCol D :=
  let ⟨p, hp, h⟩ := mem_image.mp (max'_mem _ (hne.image Prod.snd))
  ⟨p, hp, by rw [maxCol, dite_eq_left hne, h]⟩

theorem minRow_eq_of_bounds {m : ℕ} (hle : ∀ p ∈ D, m ≤ p.1) (hex : ∃ p ∈ D, p.1 = m) :
    minRow D = m := let ⟨p, hp, h⟩ := hex; let ⟨q, hq, hq'⟩ := exists_mem_minRow ⟨p, hp⟩
  le_antisymm (h ▸ minRow_le hp) (hq' ▸ hle q hq)

theorem maxRow_eq_of_bounds {m : ℕ} (hle : ∀ p ∈ D, p.1 ≤ m) (hex : ∃ p ∈ D, p.1 = m) :
    maxRow D = m := let ⟨p, hp, h⟩ := hex; let ⟨q, hq, hq'⟩ := exists_mem_maxRow ⟨p, hp⟩
  le_antisymm (hq' ▸ hle q hq) (h ▸ le_maxRow hp)

theorem minCol_eq_of_bounds {m : ℕ} (hle : ∀ p ∈ D, m ≤ p.2) (hex : ∃ p ∈ D, p.2 = m) :
    minCol D = m := let ⟨p, hp, h⟩ := hex; let ⟨q, hq, hq'⟩ := exists_mem_minCol ⟨p, hp⟩
  le_antisymm (h ▸ minCol_le hp) (hq' ▸ hle q hq)

theorem maxCol_eq_of_bounds {m : ℕ} (hle : ∀ p ∈ D, p.2 ≤ m) (hex : ∃ p ∈ D, p.2 = m) :
    maxCol D = m := let ⟨p, hp, h⟩ := hex; let ⟨q, hq, hq'⟩ := exists_mem_maxCol ⟨p, hp⟩
  le_antisymm (hq' ▸ hle q hq) (h ▸ le_maxCol hp)

@[simp] theorem mem_transposeCells {p : ℕ × ℕ} : p ∈ transposeCells D ↔ p.swap ∈ D := by
  simp only [transposeCells, mem_image]
  exact ⟨fun ⟨_, hq, he⟩ ↦ by rw [← he, Prod.swap_swap]; exact hq, fun h ↦ ⟨p.swap, h, by simp⟩⟩

@[simp] theorem transposeCells_empty : transposeCells ∅ = ∅ := by simp [transposeCells]

@[simp] theorem transposeCells_nonempty_iff : (transposeCells D).Nonempty ↔ D.Nonempty :=
  image_nonempty
section TransposeBox
variable (D : Finset (ℕ × ℕ))
@[simp] theorem transposeCells_transposeCells : transposeCells (transposeCells D) = D := by
  ext p; simp

@[simp] theorem card_transposeCells : (transposeCells D).card = D.card :=
  card_image_of_injective D Prod.swap_injective

theorem transposeCells_union (A B : Finset (ℕ × ℕ)) :
    transposeCells (A ∪ B) = transposeCells A ∪ transposeCells B := Finset.image_union _ _

private lemma image_fst_transpose : (transposeCells D).image Prod.fst = D.image Prod.snd := by
  rw [transposeCells, image_image]; rfl

private lemma image_snd_transpose : (transposeCells D).image Prod.snd = D.image Prod.fst := by
  rw [transposeCells, image_image]; rfl

@[simp] theorem minRow_transposeCells : minRow (transposeCells D) = minCol D := by
  simp only [minRow, minCol, transposeCells_nonempty_iff, image_fst_transpose]

@[simp] theorem maxRow_transposeCells : maxRow (transposeCells D) = maxCol D := by
  simp only [maxRow, maxCol, transposeCells_nonempty_iff, image_fst_transpose]

@[simp] theorem minCol_transposeCells : minCol (transposeCells D) = minRow D := by
  simp only [minCol, minRow, transposeCells_nonempty_iff, image_snd_transpose]

@[simp] theorem maxCol_transposeCells : maxCol (transposeCells D) = maxRow D := by
  simp only [maxCol, maxRow, transposeCells_nonempty_iff, image_snd_transpose]

@[simp] theorem numRows_transposeCells : numRows (transposeCells D) = numCols D := by
  simp only [numRows, numCols, transposeCells_nonempty_iff, maxRow_transposeCells,
    minRow_transposeCells]

@[simp] theorem numCols_transposeCells : numCols (transposeCells D) = numRows D := by
  rw [← numRows_transposeCells, transposeCells_transposeCells]

theorem minRow_le_maxRow : minRow D ≤ maxRow D :=
  D.eq_empty_or_nonempty.elim (fun h ↦ by simp [h])
    fun ⟨_, hp⟩ ↦ (minRow_le hp).trans (le_maxRow hp)

theorem minCol_le_maxCol : minCol D ≤ maxCol D := by simpa using minRow_le_maxRow (transposeCells D)
end TransposeBox
theorem isSkewDiagram_transposeCells (hD : IsSkewDiagram D) : IsSkewDiagram (transposeCells D) :=
  fun _ h1 _ h3 c₂ hr1 hr2 hc1 hc2 ↦ mem_transposeCells.mpr
    (hD _ (mem_transposeCells.mp h1) _ (mem_transposeCells.mp h3) c₂.swap hc1 hc2 hr1 hr2)

theorem transposeCells_skewCells (inner outer : YoungDiagram) :
    transposeCells (skewCells inner outer) = skewCells inner.transpose outer.transpose := by
  ext c; simp [YoungDiagram.mem_transpose]

theorem numRows_eq_of_nonempty (hne : D.Nonempty) : numRows D = maxRow D - minRow D + 1 :=
  ite_eq_left hne

theorem numCols_eq_of_nonempty (hne : D.Nonempty) : numCols D = maxCol D - minCol D + 1 :=
  ite_eq_left hne

theorem numRows_pos (hne : D.Nonempty) : 0 < numRows D := by rw [numRows_eq_of_nonempty hne]; omega

theorem numCols_pos (hne : D.Nonempty) : 0 < numCols D := by rw [numCols_eq_of_nonempty hne]; omega

/-- South-west corner cell lemma: every nonempty skew diagram contains `(maxRow D, minCol D)`. -/
theorem maxRow_minCol_mem (hD : IsSkewDiagram D) (hne : D.Nonempty) : (maxRow D, minCol D) ∈ D := by
  obtain ⟨a, ha, _⟩ := exists_mem_maxRow hne; obtain ⟨b, hb, _⟩ := exists_mem_minCol hne
  exact hD b hb a ha (maxRow D, minCol D) (le_maxRow hb) (by omega) (by omega) (minCol_le ha)

/-- North-east corner cell lemma: every nonempty skew diagram contains `(minRow D, maxCol D)`. -/
theorem minRow_maxCol_mem (hD : IsSkewDiagram D) (hne : D.Nonempty) : (minRow D, maxCol D) ∈ D := by
  simpa using mem_transposeCells.mp (maxRow_minCol_mem (isSkewDiagram_transposeCells hD)
    (transposeCells_nonempty_iff.mpr hne))

/-- Translate every cell of `D` south by `r` rows and east by `c` columns. -/
def shiftCells (r c : ℕ) (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  D.image fun p ↦ (p.1 + r, p.2 + c)

theorem shiftCells_def (r c : ℕ) (D : Finset (ℕ × ℕ)) :
    shiftCells r c D = D.image fun p ↦ (p.1 + r, p.2 + c) := rfl

@[simp] theorem mem_shiftCells {r c : ℕ} {p : ℕ × ℕ} :
    p ∈ shiftCells r c D ↔ ∃ q ∈ D, q.1 + r = p.1 ∧ q.2 + c = p.2 := by
  simp [shiftCells, Prod.ext_iff]

@[simp] theorem shiftCells_empty (r c : ℕ) : shiftCells r c ∅ = ∅ := by simp [shiftCells]

@[simp] theorem shiftCells_nonempty_iff {r c : ℕ} : (shiftCells r c D).Nonempty ↔ D.Nonempty :=
  image_nonempty

theorem shiftCells_union (r c : ℕ) (A B : Finset (ℕ × ℕ)) :
    shiftCells r c (A ∪ B) = shiftCells r c A ∪ shiftCells r c B := Finset.image_union _ _
section ShiftExplicit
variable (D : Finset (ℕ × ℕ))
@[simp] theorem shiftCells_zero : shiftCells 0 0 D = D := by ext ⟨i, j⟩; simp [shiftCells]

theorem shiftCells_shiftCells (r₁ c₁ r₂ c₂ : ℕ) :
    shiftCells r₁ c₁ (shiftCells r₂ c₂ D) = shiftCells (r₁ + r₂) (c₁ + c₂) D := by
  ext ⟨i, j⟩; simp only [mem_shiftCells]
  exact ⟨fun ⟨_, ⟨q, hq, _, _⟩, _, _⟩ ↦ ⟨q, hq, by omega, by omega⟩,
    fun ⟨q, hq, _, _⟩ ↦ ⟨(q.1 + r₂, q.2 + c₂), ⟨q, hq, rfl, rfl⟩, by omega, by omega⟩⟩

@[simp] theorem card_shiftCells (r c : ℕ) : (shiftCells r c D).card = D.card :=
  card_image_of_injective D fun _ _ h ↦
    Prod.ext (by have := congrArg Prod.fst h; omega) (by have := congrArg Prod.snd h; omega)

theorem transposeCells_shiftCells (r c : ℕ) :
    transposeCells (shiftCells r c D) = shiftCells c r (transposeCells D) := by
  ext ⟨i, j⟩; simp only [mem_transposeCells, mem_shiftCells, Prod.swap_prod_mk]
  exact ⟨fun ⟨⟨a, b⟩, h, h1, h2⟩ ↦ ⟨(b, a), by simpa, h2, h1⟩,
    fun ⟨⟨a, b⟩, h, h1, h2⟩ ↦ ⟨(b, a), by simpa using h, h2, h1⟩⟩
end ShiftExplicit
theorem minRow_shiftCells {r c : ℕ} (hne : D.Nonempty) : minRow (shiftCells r c D) = minRow D + r :=
  let ⟨q, hq, _⟩ := exists_mem_minRow hne; minRow_eq_of_bounds
    (fun _ hp ↦ by rcases mem_shiftCells.mp hp with ⟨_, hw, _, _⟩; have := minRow_le hw; omega)
    ⟨(q.1 + r, q.2 + c), mem_shiftCells.mpr ⟨q, hq, rfl, rfl⟩, by dsimp; omega⟩

theorem maxRow_shiftCells {r c : ℕ} (hne : D.Nonempty) : maxRow (shiftCells r c D) = maxRow D + r :=
  let ⟨q, hq, _⟩ := exists_mem_maxRow hne; maxRow_eq_of_bounds
    (fun _ hp ↦ by rcases mem_shiftCells.mp hp with ⟨_, hw, _, _⟩; have := le_maxRow hw; omega)
    ⟨(q.1 + r, q.2 + c), mem_shiftCells.mpr ⟨q, hq, rfl, rfl⟩, by dsimp; omega⟩

theorem minCol_shiftCells {r c : ℕ} (hne : D.Nonempty) : minCol (shiftCells r c D) = minCol D + c :=
  by rw [← minRow_transposeCells, transposeCells_shiftCells,
    minRow_shiftCells (transposeCells_nonempty_iff.mpr hne), minRow_transposeCells]

theorem maxCol_shiftCells {r c : ℕ} (hne : D.Nonempty) : maxCol (shiftCells r c D) = maxCol D + c :=
  by rw [← maxRow_transposeCells, transposeCells_shiftCells,
    maxRow_shiftCells (transposeCells_nonempty_iff.mpr hne), maxRow_transposeCells]

@[simp] theorem numRows_shiftCells (r c : ℕ) (D : Finset (ℕ × ℕ)) :
    numRows (shiftCells r c D) = numRows D := by
  rcases D.eq_empty_or_nonempty with rfl | h; · simp
  rw [numRows_eq_of_nonempty (shiftCells_nonempty_iff.mpr h), numRows_eq_of_nonempty h,
    maxRow_shiftCells h, minRow_shiftCells h]; omega

@[simp] theorem numCols_shiftCells (r c : ℕ) (D : Finset (ℕ × ℕ)) :
    numCols (shiftCells r c D) = numCols D := by
  rw [← numRows_transposeCells, transposeCells_shiftCells, numRows_shiftCells,
    numRows_transposeCells]

theorem isSkewDiagram_shiftCells {r c : ℕ} (hD : IsSkewDiagram D) :
    IsSkewDiagram (shiftCells r c D) := fun _ h1 _ h3 p₂ hr1 hr2 hc1 hc2 ↦ by
  rcases mem_shiftCells.mp h1 with ⟨q₁, hq1, _, _⟩; rcases mem_shiftCells.mp h3 with ⟨q₃, hq3, _, _⟩
  exact mem_shiftCells.mpr ⟨(p₂.1 - r, p₂.2 - c),
    hD q₁ hq1 q₃ hq3 _ (by omega) (by omega) (by omega) (by omega), by omega, by omega⟩

/-- Translate `D` north-west so its bounding box starts at `(0, 0)`. -/
def normalizeCells (D : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  D.image fun p ↦ (p.1 - minRow D, p.2 - minCol D)

theorem normalizeCells_def (D : Finset (ℕ × ℕ)) :
    normalizeCells D = D.image fun p ↦ (p.1 - minRow D, p.2 - minCol D) := rfl

@[simp] theorem normalizeCells_empty : normalizeCells ∅ = ∅ := by simp [normalizeCells]

@[simp] theorem normalizeCells_nonempty_iff : (normalizeCells D).Nonempty ↔ D.Nonempty :=
  image_nonempty

theorem mem_normalizeCells {p : ℕ × ℕ} :
    p ∈ normalizeCells D ↔ (p.1 + minRow D, p.2 + minCol D) ∈ D := by
  simp only [normalizeCells, mem_image, Prod.ext_iff]
  exact ⟨fun ⟨q, hq, _, _⟩ ↦ by
      have := minRow_le hq; have := minCol_le hq
      exact (Prod.ext (by omega) (by omega) : (p.1 + minRow D, p.2 + minCol D) = q) ▸ hq,
    fun hp ↦ ⟨_, hp, by simp, by simp⟩⟩
section NormExplicit
variable (D : Finset (ℕ × ℕ))
theorem shiftCells_normalizeCells : shiftCells (minRow D) (minCol D) (normalizeCells D) = D := by
  ext ⟨i, j⟩; simp only [mem_shiftCells, mem_normalizeCells]
  exact ⟨fun ⟨q, hq, h1, h2⟩ ↦ (Prod.ext h1 h2 : (q.1 + minRow D, q.2 + minCol D) = (i, j)) ▸ hq,
    fun h ↦ ⟨(i - minRow D, j - minCol D),
      by simpa [Nat.sub_add_cancel (minRow_le h), Nat.sub_add_cancel (minCol_le h)],
      by have := minRow_le h; omega, by have := minCol_le h; omega⟩⟩

theorem transposeCells_normalizeCells :
    transposeCells (normalizeCells D) = normalizeCells (transposeCells D) := by
  ext ⟨i, j⟩; simp [mem_normalizeCells]

@[simp] theorem card_normalizeCells : (normalizeCells D).card = D.card := by
  rw [← card_shiftCells (normalizeCells D) (minRow D) (minCol D), shiftCells_normalizeCells]

@[simp] theorem minRow_normalizeCells : minRow (normalizeCells D) = 0 := by
  rcases D.eq_empty_or_nonempty with rfl | h; · simp
  have := minRow_shiftCells (r := minRow D) (c := minCol D) (normalizeCells_nonempty_iff.mpr h)
  rw [shiftCells_normalizeCells] at this; omega

@[simp] theorem minCol_normalizeCells : minCol (normalizeCells D) = 0 := by
  rw [← minRow_transposeCells, transposeCells_normalizeCells, minRow_normalizeCells]

theorem maxRow_normalizeCells : maxRow (normalizeCells D) = maxRow D - minRow D := by
  rcases D.eq_empty_or_nonempty with rfl | h; · simp
  have := maxRow_shiftCells (r := minRow D) (c := minCol D) (normalizeCells_nonempty_iff.mpr h)
  rw [shiftCells_normalizeCells] at this; have := minRow_le_maxRow D; omega

theorem maxCol_normalizeCells : maxCol (normalizeCells D) = maxCol D - minCol D := by
  rw [← maxRow_transposeCells, transposeCells_normalizeCells, maxRow_normalizeCells,
    maxRow_transposeCells, minRow_transposeCells]

@[simp] theorem numRows_normalizeCells : numRows (normalizeCells D) = numRows D := by
  rw [← numRows_shiftCells (minRow D) (minCol D), shiftCells_normalizeCells]

@[simp] theorem numCols_normalizeCells : numCols (normalizeCells D) = numCols D := by
  rw [← numRows_transposeCells, transposeCells_normalizeCells, numRows_normalizeCells,
    numRows_transposeCells]

@[simp] theorem normalizeCells_normalizeCells : normalizeCells (normalizeCells D) =
    normalizeCells D := by ext ⟨i, j⟩; simp [mem_normalizeCells]

@[simp] theorem normalizeCells_shiftCells (r c : ℕ) :
    normalizeCells (shiftCells r c D) = normalizeCells D := by
  rcases D.eq_empty_or_nonempty with rfl | h; · simp
  ext ⟨i, j⟩
  rw [mem_normalizeCells, mem_normalizeCells, minRow_shiftCells h, minCol_shiftCells h,
    mem_shiftCells]
  exact ⟨fun ⟨q, hq, _, _⟩ ↦
      (Prod.ext (by omega) (by omega) : (i + minRow D, j + minCol D) = q) ▸ hq,
    fun hp ↦ ⟨_, hp, by dsimp; omega, by dsimp; omega⟩⟩
end NormExplicit
theorem isSkewDiagram_normalizeCells (hD : IsSkewDiagram D) : IsSkewDiagram (normalizeCells D) :=
  fun _ h1 _ h3 _ hr1 hr2 hc1 hc2 ↦ by
    rw [mem_normalizeCells] at h1 h3 ⊢
    exact hD _ h1 _ h3 _ (by omega) (by omega) (by omega) (by omega)

/-- A finite cell set `D` is *normalized* if `normalizeCells D = D`. -/
abbrev IsNormalized (D : Finset (ℕ × ℕ)) : Prop := normalizeCells D = D

theorem isNormalized_iff : IsNormalized D ↔ minRow D = 0 ∧ minCol D = 0 :=
  ⟨fun h ↦ h ▸ ⟨minRow_normalizeCells D, minCol_normalizeCells D⟩,
    fun ⟨hr, hc⟩ ↦ by ext ⟨i, j⟩; simp [mem_normalizeCells, hr, hc]⟩

theorem isNormalized_normalizeCells (D : Finset (ℕ × ℕ)) : IsNormalized (normalizeCells D) :=
  normalizeCells_normalizeCells D

/-- Two cell sets have the *same shape* iff their normalizations coincide. -/
def SameShape (D₁ D₂ : Finset (ℕ × ℕ)) : Prop := normalizeCells D₁ = normalizeCells D₂

theorem sameShape_def (D₁ D₂ : Finset (ℕ × ℕ)) :
    SameShape D₁ D₂ ↔ normalizeCells D₁ = normalizeCells D₂ := Iff.rfl

@[refl] theorem sameShape_refl (D : Finset (ℕ × ℕ)) : SameShape D D := rfl

theorem SameShape.symm (h : SameShape D₁ D₂) : SameShape D₂ D₁ := Eq.symm h

theorem SameShape.trans (h1 : SameShape D₁ D₂) (h2 : SameShape D₂ D₃) : SameShape D₁ D₃ :=
  Eq.trans h1 h2

theorem sameShape_equivalence : Equivalence SameShape := ⟨sameShape_refl, Eq.symm, Eq.trans⟩

theorem sameShape_shiftCells (r c : ℕ) (D : Finset (ℕ × ℕ)) : SameShape (shiftCells r c D) D :=
  normalizeCells_shiftCells D r c

/-- Number of cells of `D` in row `i`. -/
def rowCount (D : Finset (ℕ × ℕ)) (i : ℕ) : ℕ := (D.filter fun p ↦ p.1 = i).card

theorem rowCount_def (D : Finset (ℕ × ℕ)) (i : ℕ) :
    rowCount D i = (D.filter fun p ↦ p.1 = i).card := rfl

theorem rowCount_eq_zero_of_maxRow_lt {i : ℕ} (hi : maxRow D < i) : rowCount D i = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp ↦ by have := le_maxRow hp; omega)

theorem rowCount_union_of_disjoint {A B : Finset (ℕ × ℕ)} (hd : Disjoint A B) (i : ℕ) :
    rowCount (A ∪ B) i = rowCount A i + rowCount B i := by
  simp only [rowCount, filter_union]
  exact card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))

theorem rowCount_shiftCells (r c : ℕ) (D : Finset (ℕ × ℕ)) (i : ℕ) :
    rowCount (shiftCells r c D) i = if r ≤ i then rowCount D (i - r) else 0 := by
  split_ifs with h
  · have hf : (shiftCells r c D).filter (·.1 = i) = shiftCells r c (D.filter (·.1 = i - r)) := by
      ext ⟨a, b⟩; simp only [mem_filter, mem_shiftCells]
      exact ⟨fun ⟨⟨q, hq, h1, h2⟩, _⟩ ↦ ⟨q, ⟨hq, by omega⟩, h1, h2⟩,
        fun ⟨q, ⟨hq, _⟩, h1, h2⟩ ↦ ⟨⟨q, hq, h1, h2⟩, by omega⟩⟩
    rw [rowCount, hf, card_shiftCells, rowCount]
  · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ hp ↦ by
      rcases mem_shiftCells.mp hp with ⟨_, _, _, _⟩; omega)

/-- Nonzero row lengths of `D` read top-to-bottom (`0` to `maxRow D`), as a strong composition. -/
def diagramRowLens (D : Finset (ℕ × ℕ)) : List ℕ+ :=
  NSym.flattenIntList ((List.range (maxRow D + 1)).map fun i ↦ (rowCount D i : ℤ))

theorem diagramRowLens_def (D : Finset (ℕ × ℕ)) :
    diagramRowLens D =
      NSym.flattenIntList ((List.range (maxRow D + 1)).map fun i ↦ (rowCount D i : ℤ)) := rfl

private lemma flattenIntList_eq_nil_of_zero {l : List ℤ} (h : ∀ x ∈ l, x = 0) :
    NSym.flattenIntList l = [] := by
  induction l with | nil => rfl | cons a _ ih =>
    rw [h a List.mem_cons_self, NSym.flattenIntList_cons_zero]
    exact ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)

@[simp] theorem diagramRowLens_empty : diagramRowLens ∅ = [] := by simp [diagramRowLens, rowCount]
section RowLensExplicit
variable (D : Finset (ℕ × ℕ))
@[simp] theorem compWeight_diagramRowLens : NSym.compWeight (diagramRowLens D) = D.card := by
  have hz : (NSym.compWeight (diagramRowLens D) : ℤ) =
      ((List.range (maxRow D + 1)).map fun i ↦ (rowCount D i : ℤ)).sum :=
    NSym.compWeight_flattenIntList fun _ hx ↦ by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.cast_nonneg _
  have hsum : ∀ n, ((List.range n).map fun i ↦ (rowCount D i : ℤ)).sum =
      ((∑ i ∈ range n, rowCount D i : ℕ) : ℤ) := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  have hcard : ∑ i ∈ range (maxRow D + 1), rowCount D i = D.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (fun p hp ↦ mem_range.mpr (Nat.lt_succ_of_le (le_maxRow hp)))]; rfl
  rw [hsum, hcard] at hz; exact Int.ofNat.inj hz

@[simp] theorem diagramRowLens_shiftCells (r c : ℕ) :
    diagramRowLens (shiftCells r c D) = diagramRowLens D := by
  rcases D.eq_empty_or_nonempty with rfl | h; · simp
  rw [diagramRowLens, maxRow_shiftCells h, show maxRow D + r + 1 = r + (maxRow D + 1) by omega,
    List.range_add, List.map_append, NSym.flattenIntList_append]
  have hpre : NSym.flattenIntList ((List.range r).map fun i ↦
      (rowCount (shiftCells r c D) i : ℤ)) = [] := flattenIntList_eq_nil_of_zero fun _ hx ↦ by
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    simp [rowCount_shiftCells, ite_eq_right (by omega : ¬ r ≤ i)]
  rw [hpre, List.nil_append, List.map_map]; congr 1
  exact List.map_congr_left fun _ _ ↦ by simp [Function.comp_apply, rowCount_shiftCells]

@[simp] theorem diagramRowLens_normalizeCells : diagramRowLens (normalizeCells D) =
    diagramRowLens D := by
  rw [← diagramRowLens_shiftCells (normalizeCells D) (minRow D) (minCol D),
    shiftCells_normalizeCells]

/-- Sorted row lengths of a diagram `D` (`sortPartition (diagramRowLens D)`). -/
def srl : List ℕ+ := sortPartition (diagramRowLens D)

theorem srl_def : srl D = sortPartition (diagramRowLens D) := rfl

@[simp] theorem srl_empty : srl ∅ = [] := by simp [srl]

@[simp] theorem compWeight_srl : NSym.compWeight (srl D) = D.card := by
  rw [srl_def, compWeight_sortPartition, compWeight_diagramRowLens]

theorem isSemiStrict_srl : IsSemiStrict (srl D) := isSemiStrict_sortPartition _

@[simp] theorem srl_normalizeCells : srl (normalizeCells D) = srl D := by
  rw [srl_def, srl_def, diagramRowLens_normalizeCells]
end RowLensExplicit
end SkewDiagrams

/-! ### Concrete Positive, Negative, and Sharpness Witnesses -/
section Witnesses
/-- Nontrivial positive and negative witnesses for `IsStrict` (`[3, 1]` vs `[2, 2]`). -/
theorem witness_isStrict_pos_neg : IsStrict [3, 1] ∧ ¬ IsStrict [2, 2] := by decide

/-- Nontrivial positive and negative witnesses for `IsSkewDiagram`: the L-ribbon
`{(0, 1), (1, 0), (1, 1)}` is order-convex, whereas `{(0, 0), (1, 1)}` omits `(0, 1)`. -/
theorem witness_isSkewDiagram_pos_neg :
    IsSkewDiagram {(0, 1), (1, 0), (1, 1)} ∧ ¬ IsSkewDiagram {(0, 0), (1, 1)} := by decide

/-- Nontrivial positive and negative witnesses for `IsNormalized`:
`{(0, 1), (1, 0)}` has `minRow = minCol = 0`, whereas `{(1, 1), (1, 2)}` is shifted. -/
theorem witness_isNormalized_pos_neg :
    IsNormalized ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) ∧
      ¬ IsNormalized ({(1, 1), (1, 2)} : Finset (ℕ × ℕ)) := by decide

/-- Sharpness witness for `strictDominates_sortPartition_of_perm`: `π ≠ 1` is required. -/
theorem witness_perm_robinHood_sharp :
    ¬ StrictDominates (sortPartition (NSym.flattenIntSeq fun i : Fin 2 ↦ (3 - i.val : ℤ)))
      (sortPartition (NSym.flattenIntSeq fun i : Fin 2 ↦ (3 - i.val : ℤ))) :=
  strictDominates_irrefl _
end Witnesses

end SchurQ
