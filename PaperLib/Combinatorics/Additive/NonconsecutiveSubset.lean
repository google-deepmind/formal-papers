module

public import PaperLib.Combinatorics.Additive.IntervalPartition
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Chain

/-!
# Nonconsecutive Subsets and Fibonacci Interval Products

Combinatorial theory of nonconsecutive subsets of finite sets of natural numbers, their Fibonacci
enumeration on integer intervals and separated interval complements, and exact interval counts
of complements of nonconsecutive sets:

* `Finset.IsNonconsecutive`: predicate asserting that `s : Finset ℕ` contains no pair `a, a + 1`.
* `Finset.nonconsecutiveSubsets`: the finset of all nonconsecutive subsets of `U : Finset ℕ`,
  with shift and separated-union equivalences (`Finset.nonconsecutiveSubsetsShiftEquiv`,
  `Finset.nonconsecutiveSubsetsUnionEquiv`).
* `Finset.card_nonconsecutiveSubsets_Icc`: unified Fibonacci count
  `|(Finset.Icc a b).nonconsecutiveSubsets| = Nat.fib (b + 3 - a)` for `a ≤ b + 2`, specializing
  to `Finset.card_nonconsecutiveSubsets_Icc_one` (`Nat.fib (n + 2)`),
  `Finset.card_nonconsecutiveSubsets_Icc_two_sub_one` (`Nat.fib r`), and
  `Finset.card_nonconsecutiveSubsets_Icc_two_sub_one_sdiff`.
* `Finset.intervalCount_eq_card_of_isNonconsecutive`, `Finset.two_mul_card_le_of_isNonconsecutive`,
  `Finset.intervalCount_sdiff_Icc_of_isNonconsecutive`: exact interval counts and cardinality
  bounds for complements of nonconsecutive sets in closed intervals.

## Main declarations

* `Finset.IsNonconsecutive`, `Finset.isNonconsecutive_def`,
  `Finset.isNonconsecutive_iff_forall_ne`, `Finset.isNonconsecutive_iff_forall_add_two_le`,
  `Finset.isNonconsecutive_empty`, `Finset.isNonconsecutive_singleton`,
  `Finset.IsNonconsecutive.subset`, `Finset.isNonconsecutive_insert_iff`,
  `Finset.isNonconsecutive_map_addRightEmbedding`, `Finset.isNonconsecutive_union_of_separated`.
* `Finset.instDecidablePredIsNonconsecutive`, `Finset.nonconsecutiveSubsets`,
  `Finset.nonconsecutiveSubsets_def`, `Finset.mem_nonconsecutiveSubsets_iff`,
  `Finset.nonconsecutiveSubsetsShiftEquiv`,
  `Finset.card_nonconsecutiveSubsets_map_addRightEmbedding`,
  `Finset.nonconsecutiveSubsetsUnionEquiv`, `Finset.card_nonconsecutiveSubsets_union_of_separated`.
* `Finset.card_nonconsecutiveSubsets_Icc`, `Finset.card_nonconsecutiveSubsets_Icc_one`,
  `Finset.card_nonconsecutiveSubsets_Icc_two_sub_one`,
  `Finset.card_nonconsecutiveSubsets_Icc_two_sub_one_sdiff`.
* `Finset.intervalCount_eq_card_of_isNonconsecutive`, `Finset.two_mul_card_le_of_isNonconsecutive`,
  `Finset.intervalCount_sdiff_Icc_of_isNonconsecutive`.

## References

* Matt McClinton, *On the $q$-multiplicity of sums of distinct simple roots of
  $\mathfrak{sl}_{r+1}(\mathbb{C})$*, arXiv:2603.20053 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

/-! ### Nonconsecutive subsets of natural numbers -/

/-- A finite set of natural numbers is **nonconsecutive** if it contains no pair of consecutive
integers `a` and `a + 1`. -/
def IsNonconsecutive (s : Finset ℕ) : Prop :=
  ∀ a ∈ s, a + 1 ∉ s

/-- Defining characterization of `Finset.IsNonconsecutive`. -/
theorem isNonconsecutive_def (s : Finset ℕ) :
    s.IsNonconsecutive ↔ ∀ a ∈ s, a + 1 ∉ s :=
  Iff.rfl

/-- A set is nonconsecutive iff no element's successor also belongs to the set. -/
theorem isNonconsecutive_iff_forall_ne (s : Finset ℕ) :
    s.IsNonconsecutive ↔ ∀ a ∈ s, ∀ b ∈ s, a + 1 ≠ b := by
  refine ⟨fun h a ha b hb hab ↦ h a ha (hab ▸ hb), fun h a ha ha1 ↦ h a ha (a + 1) ha1 rfl⟩

/-- A set is nonconsecutive iff any two distinct elements in increasing order differ by at least
`2`. -/
theorem isNonconsecutive_iff_forall_add_two_le (s : Finset ℕ) :
    s.IsNonconsecutive ↔ ∀ a ∈ s, ∀ b ∈ s, a < b → a + 2 ≤ b := by
  rw [isNonconsecutive_iff_forall_ne]
  refine ⟨fun h a ha b hb hab ↦ ?_, fun h a ha b hb hab ↦ ?_⟩
  · have hne := h a ha b hb
    omega
  · exact absurd (h a ha b hb (by omega)) (by omega)

@[simp]
theorem isNonconsecutive_empty : (∅ : Finset ℕ).IsNonconsecutive := by
  simp [isNonconsecutive_def]

@[simp]
theorem isNonconsecutive_singleton (a : ℕ) : ({a} : Finset ℕ).IsNonconsecutive := by
  simp [isNonconsecutive_def]

/-- Any subset of a nonconsecutive set is nonconsecutive. -/
theorem IsNonconsecutive.subset {s t : Finset ℕ} (ht : t.IsNonconsecutive) (hst : s ⊆ t) :
    s.IsNonconsecutive :=
  fun a ha ha1 ↦ ht a (hst ha) (hst ha1)

/-- Inserting `a` into `s` preserves nonconsecutiveness iff `s` is nonconsecutive and neither
`a + 1` nor `a - 1` (as `b + 1 = a`) lies in `s`. -/
theorem isNonconsecutive_insert_iff {a : ℕ} {s : Finset ℕ} :
    (insert a s).IsNonconsecutive ↔ s.IsNonconsecutive ∧ a + 1 ∉ s ∧ (∀ b ∈ s, b + 1 ≠ a) := by
  simp only [isNonconsecutive_iff_forall_ne, mem_insert]
  constructor
  · intro h
    refine ⟨fun x hx y hy ↦ h x (Or.inr hx) y (Or.inr hy), ?_,
      fun b hb ↦ h b (Or.inr hb) a (Or.inl rfl)⟩
    intro ha1
    exact h a (Or.inl rfl) (a + 1) (Or.inr ha1) rfl
  · rintro ⟨hs, ha1, hba⟩ x (rfl | hx) y (rfl | hy)
    · omega
    · intro hxy
      exact ha1 (hxy ▸ hy)
    · exact hba x hx
    · exact hs x hx y hy

/-- Shifting a set by `+ k` preserves nonconsecutiveness. -/
@[simp]
theorem isNonconsecutive_map_addRightEmbedding {s : Finset ℕ} (k : ℕ) :
    (s.map (addRightEmbedding k)).IsNonconsecutive ↔ s.IsNonconsecutive := by
  simp only [isNonconsecutive_def, mem_map, addRightEmbedding_apply]
  constructor
  · intro h a ha ha1
    exact h (a + k) ⟨a, ha, rfl⟩ ⟨a + 1, ha1, by omega⟩
  · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hb' : b = a + 1 := by omega
    exact h a ha (hb' ▸ hb)

/-- The union of two separated nonconsecutive sets (`a + 1 < b` for all `a ∈ s`, `b ∈ t`) is
nonconsecutive. -/
theorem isNonconsecutive_union_of_separated {s t : Finset ℕ}
    (hs : s.IsNonconsecutive) (ht : t.IsNonconsecutive)
    (hsep : ∀ a ∈ s, ∀ b ∈ t, a + 1 < b) :
    (s ∪ t).IsNonconsecutive := by
  rw [isNonconsecutive_def]
  intro x hx hx1
  rcases mem_union.mp hx with hxs | hxt <;> rcases mem_union.mp hx1 with hx1s | hx1t
  · exact hs x hxs hx1s
  · exact absurd (hsep x hxs (x + 1) hx1t) (by omega)
  · exact absurd (hsep (x + 1) hx1s x hxt) (by omega)
  · exact ht x hxt hx1t

/-! ### The finset of nonconsecutive subsets -/

/-- Decidability of `Finset.IsNonconsecutive` on finite sets of natural numbers. -/
instance instDecidablePredIsNonconsecutive : DecidablePred IsNonconsecutive :=
  fun s ↦ inferInstanceAs (Decidable (∀ a ∈ s, a + 1 ∉ s))

/-- The finset of all nonconsecutive subsets of a finite set `U : Finset ℕ`. -/
def nonconsecutiveSubsets (U : Finset ℕ) : Finset (Finset ℕ) :=
  U.powerset.filter IsNonconsecutive

/-- Defining equation for `Finset.nonconsecutiveSubsets`. -/
theorem nonconsecutiveSubsets_def (U : Finset ℕ) :
    U.nonconsecutiveSubsets = U.powerset.filter IsNonconsecutive := by
  rw [nonconsecutiveSubsets]

@[simp]
theorem mem_nonconsecutiveSubsets_iff {U s : Finset ℕ} :
    s ∈ U.nonconsecutiveSubsets ↔ s ⊆ U ∧ s.IsNonconsecutive := by
  rw [nonconsecutiveSubsets_def, mem_filter, mem_powerset]

@[simp]
theorem nonconsecutiveSubsets_empty : (∅ : Finset ℕ).nonconsecutiveSubsets = {∅} := by
  ext s
  simp only [mem_nonconsecutiveSubsets_iff, subset_empty, mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isNonconsecutive_empty⟩⟩

@[simp]
theorem nonconsecutiveSubsets_singleton (a : ℕ) :
    ({a} : Finset ℕ).nonconsecutiveSubsets = {∅, {a}} := by
  ext s
  simp only [mem_nonconsecutiveSubsets_iff, subset_singleton_iff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, _⟩ <;> simp
  · rintro (rfl | rfl) <;> simp

/-- Explicit bijection between nonconsecutive subsets of `U` and of its right shift
`U.map (addRightEmbedding k)`. -/
def nonconsecutiveSubsetsShiftEquiv (U : Finset ℕ) (k : ℕ) :
    U.nonconsecutiveSubsets ≃ (U.map (addRightEmbedding k)).nonconsecutiveSubsets where
  toFun s := ⟨s.val.map (addRightEmbedding k), by
    rw [mem_nonconsecutiveSubsets_iff, isNonconsecutive_map_addRightEmbedding]
    exact ⟨map_subset_map.mpr (mem_nonconsecutiveSubsets_iff.mp s.property).1,
      (mem_nonconsecutiveSubsets_iff.mp s.property).2⟩⟩
  invFun t := ⟨t.val.image (fun y ↦ y - k), by
    have ht := mem_nonconsecutiveSubsets_iff.mp t.property
    have hmem_iff : ∀ x, x ∈ t.val.image (fun y ↦ y - k) ↔ x + k ∈ t.val := by
      intro x
      simp only [mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨u, _, rfl⟩ := mem_map.mp (ht.1 hy)
        simp only [addRightEmbedding_apply] at hy ⊢
        have hadd : u + k - k + k = u + k := by omega
        rwa [hadd]
      · intro hx
        exact ⟨x + k, hx, Nat.add_sub_cancel x k⟩
    have hsub : t.val.image (fun y ↦ y - k) ⊆ U := by
      intro x hx
      obtain ⟨u, huU, huk⟩ := mem_map.mp (ht.1 ((hmem_iff x).mp hx))
      have hux : u = x := by
        simp only [addRightEmbedding_apply] at huk
        omega
      exact hux ▸ huU
    have hnc : (t.val.image (fun y ↦ y - k)).IsNonconsecutive := by
      intro x hx hx1
      rw [hmem_iff] at hx hx1
      exact ht.2 (x + k) hx (by rwa [add_right_comm])
    exact mem_nonconsecutiveSubsets_iff.mpr ⟨hsub, hnc⟩⟩
  left_inv s := by
    ext x
    simp
  right_inv t := by
    have ht := (mem_nonconsecutiveSubsets_iff.mp t.property).1
    ext y
    simp only [mem_map, mem_image, addRightEmbedding_apply]
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨u, _, rfl⟩ := mem_map.mp (ht hz)
      simp only [addRightEmbedding_apply] at hz ⊢
      have hadd : u + k - k + k = u + k := by omega
      rwa [hadd]
    · intro hy
      obtain ⟨u, _, rfl⟩ := mem_map.mp (ht hy)
      exact ⟨u, ⟨u + k, hy, Nat.add_sub_cancel u k⟩, rfl⟩

@[simp]
theorem coe_nonconsecutiveSubsetsShiftEquiv_apply (U : Finset ℕ) (k : ℕ)
    (s : U.nonconsecutiveSubsets) :
    ((nonconsecutiveSubsetsShiftEquiv U k s : Finset ℕ)) = s.val.map (addRightEmbedding k) := by
  simp [nonconsecutiveSubsetsShiftEquiv]

/-- Shifting a finite set by `+ k` preserves the number of nonconsecutive subsets. -/
theorem card_nonconsecutiveSubsets_map_addRightEmbedding (U : Finset ℕ) (k : ℕ) :
    (U.map (addRightEmbedding k)).nonconsecutiveSubsets.card = U.nonconsecutiveSubsets.card := by
  simpa using (Fintype.card_congr (nonconsecutiveSubsetsShiftEquiv U k)).symm

/-- For separated sets `U, V : Finset ℕ` (`∀ a ∈ U, ∀ b ∈ V, a + 1 < b`), nonconsecutive subsets
of `U ∪ V` correspond bijectively to pairs of nonconsecutive subsets of `U` and `V`. -/
def nonconsecutiveSubsetsUnionEquiv {U V : Finset ℕ}
    (hsep : ∀ a ∈ U, ∀ b ∈ V, a + 1 < b) :
    U.nonconsecutiveSubsets × V.nonconsecutiveSubsets ≃ (U ∪ V).nonconsecutiveSubsets where
  toFun p := ⟨p.1.val ∪ p.2.val, by
    have h1 := mem_nonconsecutiveSubsets_iff.mp p.1.property
    have h2 := mem_nonconsecutiveSubsets_iff.mp p.2.property
    refine mem_nonconsecutiveSubsets_iff.mpr ⟨union_subset_union h1.1 h2.1,
      isNonconsecutive_union_of_separated h1.2 h2.2
        (fun a ha b hb ↦ hsep a (h1.1 ha) b (h2.1 hb))⟩⟩
  invFun w :=
    (⟨w.val ∩ U, mem_nonconsecutiveSubsets_iff.mpr
      ⟨inter_subset_right,
        (mem_nonconsecutiveSubsets_iff.mp w.property).2.subset inter_subset_left⟩⟩,
     ⟨w.val ∩ V, mem_nonconsecutiveSubsets_iff.mpr
      ⟨inter_subset_right,
        (mem_nonconsecutiveSubsets_iff.mp w.property).2.subset inter_subset_left⟩⟩)
  left_inv p := by
    have h1 := (mem_nonconsecutiveSubsets_iff.mp p.1.property).1
    have h2 := (mem_nonconsecutiveSubsets_iff.mp p.2.property).1
    have hdisj : Disjoint U V := disjoint_left.mpr fun x hxU hxV ↦
      absurd (hsep x hxU x hxV) (by omega)
    ext1 <;> ext x <;> simp only [mem_inter, mem_union]
    · constructor
      · rintro ⟨hxs | hxt, hxU⟩
        · exact hxs
        · exact absurd (disjoint_left.mp hdisj hxU (h2 hxt)) False.elim
      · intro hxs
        exact ⟨Or.inl hxs, h1 hxs⟩
    · constructor
      · rintro ⟨hxs | hxt, hxV⟩
        · exact absurd (disjoint_left.mp hdisj (h1 hxs) hxV) False.elim
        · exact hxt
      · intro hxt
        exact ⟨Or.inr hxt, h2 hxt⟩
  right_inv w := by
    have hw := (mem_nonconsecutiveSubsets_iff.mp w.property).1
    ext x
    simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨hxw, _⟩ | ⟨hxw, _⟩) <;> exact hxw
    · intro hxw
      rcases mem_union.mp (hw hxw) with hxU | hxV
      · exact Or.inl ⟨hxw, hxU⟩
      · exact Or.inr ⟨hxw, hxV⟩

@[simp]
theorem coe_nonconsecutiveSubsetsUnionEquiv_apply {U V : Finset ℕ}
    (hsep : ∀ a ∈ U, ∀ b ∈ V, a + 1 < b)
    (p : U.nonconsecutiveSubsets × V.nonconsecutiveSubsets) :
    ((nonconsecutiveSubsetsUnionEquiv hsep p : Finset ℕ)) = p.1.val ∪ p.2.val := by
  simp [nonconsecutiveSubsetsUnionEquiv]

/-- The number of nonconsecutive subsets of a separated union `U ∪ V` is the product of the
numbers of nonconsecutive subsets of `U` and `V`. -/
theorem card_nonconsecutiveSubsets_union_of_separated {U V : Finset ℕ}
    (hsep : ∀ a ∈ U, ∀ b ∈ V, a + 1 < b) :
    (U ∪ V).nonconsecutiveSubsets.card =
      U.nonconsecutiveSubsets.card * V.nonconsecutiveSubsets.card := by
  have h := Fintype.card_congr (nonconsecutiveSubsetsUnionEquiv hsep)
  simpa only [Fintype.card_prod, Fintype.card_coe] using h.symm

/-! ### Fibonacci enumeration on integer intervals -/

/-- Unified Fibonacci count for nonconsecutive subsets of `[a, b]`: for all `a ≤ b + 2`,
`|(Finset.Icc a b).nonconsecutiveSubsets| = Nat.fib (b + 3 - a)`. Because `Icc a b = ∅` when
`a = b + 1` or `a = b + 2` and `Nat.fib 1 = Nat.fib 2 = 1`, this simultaneously covers empty
boundary intervals. -/
theorem card_nonconsecutiveSubsets_Icc (a b : ℕ) (hab : a ≤ b + 2) :
    (Finset.Icc a b).nonconsecutiveSubsets.card = Nat.fib (b + 3 - a) := by
  have aux : ∀ d a b : ℕ, a ≤ b + 2 → b + 2 - a = d →
      (Finset.Icc a b).nonconsecutiveSubsets.card = Nat.fib (d + 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b hab hd
      rcases d with _ | _ | d
      · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
        simp [hempty, Nat.fib_one]
      · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
        simp [hempty, Nat.fib_two]
      · have hab_le : a ≤ b := by omega
        have hpart : (Finset.Icc a b).nonconsecutiveSubsets.card =
            ((Finset.Icc a b).nonconsecutiveSubsets.filter (fun s ↦ a ∉ s)).card +
            ((Finset.Icc a b).nonconsecutiveSubsets.filter (fun s ↦ a ∈ s)).card := by
          rw [add_comm, Finset.card_filter_add_card_filter_not]
        have hnot : ((Finset.Icc a b).nonconsecutiveSubsets.filter (fun s ↦ a ∉ s)) =
            (Finset.Icc (a + 1) b).nonconsecutiveSubsets := by
          ext s
          simp only [Finset.mem_filter, mem_nonconsecutiveSubsets_iff, Finset.subset_iff,
            Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hs, hnc⟩, has⟩
            refine ⟨fun x hx ↦ ⟨?_, (hs hx).2⟩, hnc⟩
            have hle := (hs hx).1
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact absurd hx has
            · exact hlt
          · rintro ⟨hs, hnc⟩
            refine ⟨⟨fun x hx ↦ ⟨by have := (hs hx).1; omega, (hs hx).2⟩, hnc⟩, fun ha ↦ ?_⟩
            have := (hs ha).1
            omega
        have hmem_bij : ((Finset.Icc a b).nonconsecutiveSubsets.filter (fun s ↦ a ∈ s)).card =
            (Finset.Icc (a + 2) b).nonconsecutiveSubsets.card := by
          refine Finset.card_bij (fun s _ ↦ s.erase a) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
            (fun t ht ↦ ?_)
          · simp only [Finset.mem_filter, mem_nonconsecutiveSubsets_iff] at hs
            rcases hs with ⟨⟨hs_sub, hs_nc⟩, ha_mem⟩
            refine mem_nonconsecutiveSubsets_iff.mpr
              ⟨fun x hx ↦ ?_, hs_nc.subset (erase_subset _ _)⟩
            rw [mem_erase] at hx
            have hmem := mem_Icc.mp (hs_sub hx.2)
            have ha1 : a + 1 ∉ s := hs_nc a ha_mem
            have hx_ne1 : x ≠ a + 1 := fun h ↦ ha1 (h ▸ hx.2)
            exact mem_Icc.mpr ⟨by omega, hmem.2⟩
          · simp only [Finset.mem_filter] at hs₁ hs₂
            rw [← insert_erase hs₁.2, ← insert_erase hs₂.2, h]
          · rw [mem_nonconsecutiveSubsets_iff] at ht
            refine ⟨insert a t, Finset.mem_filter.mpr ⟨mem_nonconsecutiveSubsets_iff.mpr
              ⟨insert_subset_iff.mpr ⟨mem_Icc.mpr ⟨le_rfl, hab_le⟩, fun x hx ↦
                mem_Icc.mpr ⟨by have := (mem_Icc.mp (ht.1 hx)).1; omega,
                  (mem_Icc.mp (ht.1 hx)).2⟩⟩, ?_⟩, mem_insert_self a t⟩, ?_⟩
            · rw [isNonconsecutive_insert_iff]
              refine ⟨ht.2, fun ha1 ↦ ?_, fun x hx hxa ↦ ?_⟩
              · have := (mem_Icc.mp (ht.1 ha1)).1; omega
              · have := (mem_Icc.mp (ht.1 hx)).1; omega
            · have ha_notMem : a ∉ t := fun ha ↦ by have := (mem_Icc.mp (ht.1 ha)).1; omega
              exact erase_insert ha_notMem
        have h1 := ih (d + 1) (by omega) (a + 1) b (by omega) (by omega)
        have h2 := ih d (by omega) (a + 2) b (by omega) (by omega)
        rw [hpart, hnot, hmem_bij, h1, h2]
        conv_rhs => rw [Nat.fib_add_two]
        rw [add_comm]
  have hlen : b + 3 - a = (b + 2 - a) + 1 := by omega
  rw [hlen]
  exact aux (b + 2 - a) a b hab rfl

/-- The number of nonconsecutive subsets of `{1, 2, ..., n}` is `Nat.fib (n + 2)`. -/
theorem card_nonconsecutiveSubsets_Icc_one (n : ℕ) :
    (Finset.Icc 1 n).nonconsecutiveSubsets.card = Nat.fib (n + 2) := by
  have h := card_nonconsecutiveSubsets_Icc 1 n (by omega)
  have hidx : n + 3 - 1 = n + 2 := by omega
  rwa [hidx] at h

/-- For `1 ≤ r`, the number of nonconsecutive subsets of `{2, ..., r - 1}` is `Nat.fib r`. -/
theorem card_nonconsecutiveSubsets_Icc_two_sub_one (r : ℕ) (hr : 1 ≤ r) :
    (Finset.Icc 2 (r - 1)).nonconsecutiveSubsets.card = Nat.fib r := by
  have h := card_nonconsecutiveSubsets_Icc 2 (r - 1) (by omega)
  have hidx : r - 1 + 3 - 2 = r := by omega
  rwa [hidx] at h

private lemma mem_foldr_union_zip_iff (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (k : ℕ) :
    k ∈ (L.map (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦
        Finset.Icc (pq.1.2 + 1) (pq.2.1 - 1))).foldr (· ∪ ·) (∅ : Finset ℕ) ↔
      ∃ pq ∈ L, k ∈ Finset.Icc (pq.1.2 + 1) (pq.2.1 - 1) := by
  induction L with
  | nil => simp
  | cons pq L ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨u, hu, hku⟩)
      · exact ⟨pq, Or.inl rfl, h⟩
      · exact ⟨u, Or.inr hu, hku⟩
    · rintro ⟨u, rfl | hu, hku⟩
      · exact Or.inl hku
      · exact Or.inr ⟨u, hu, hku⟩

private lemma mem_Icc_two_sub_one_sdiff_iff {r : ℕ} {s : Finset ℕ}
    (hs_sub : s ⊆ Finset.Icc 1 r) (hs_ne : s.Nonempty) (k : ℕ) :
    k ∈ Finset.Icc 2 (r - 1) \ s ↔
      k ∈ Finset.Icc 2
        ((s.intervalPartition.head (intervalPartition_ne_nil_of_nonempty hs_ne)).1 - 1) ∨
      (∃ pq ∈ s.intervalPartition.zip s.intervalPartition.tail,
        k ∈ Finset.Icc (pq.1.2 + 1) (pq.2.1 - 1)) ∨
      k ∈ Finset.Icc
        ((s.intervalPartition.getLast (intervalPartition_ne_nil_of_nonempty hs_ne)).2 + 1)
        (r - 1) := by
  have hne : s.intervalPartition ≠ [] := intervalPartition_ne_nil_of_nonempty hs_ne
  set p₀ := s.intervalPartition.head hne
  set p₁ := s.intervalPartition.getLast hne
  have hp₀_mem : p₀.1 ∈ Finset.Icc 1 r := hs_sub (head_fst_mem_of_nonempty hs_ne)
  have hp₁_mem : p₁.2 ∈ Finset.Icc 1 r := hs_sub (getLast_snd_mem_of_nonempty hs_ne)
  rw [Finset.mem_Icc] at hp₀_mem hp₁_mem
  have hpart := intervalPartition_sdiff_Icc_one hs_sub hs_ne
  have hp₀_eq : (s.intervalPartition.head (intervalPartition_ne_nil_of_nonempty hs_ne)) = p₀ := rfl
  have hp₁_eq : (s.intervalPartition.getLast (intervalPartition_ne_nil_of_nonempty hs_ne)) = p₁ :=
    rfl
  rw [hp₀_eq, hp₁_eq] at hpart
  have hsdiff_iff : k ∈ Finset.Icc 1 r \ s ↔
      (1 < p₀.1 ∧ k ∈ Finset.Icc 1 (p₀.1 - 1)) ∨
      (∃ pq ∈ s.intervalPartition.zip s.intervalPartition.tail,
        k ∈ Finset.Icc (pq.1.2 + 1) (pq.2.1 - 1)) ∨
      (p₁.2 < r ∧ k ∈ Finset.Icc (p₁.2 + 1) r) := by
    rw [mem_iff_exists_mem_intervalPartition, hpart]
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro ⟨q, (hq | ⟨pq, hpq, rfl⟩) | hq, hkq⟩
      · split_ifs at hq with h1
        · simp only [List.mem_singleton] at hq
          subst hq
          exact Or.inl ⟨h1, hkq⟩
        · simp at hq
      · exact Or.inr (Or.inl ⟨pq, hpq, hkq⟩)
      · split_ifs at hq with h2
        · simp only [List.mem_singleton] at hq
          subst hq
          exact Or.inr (Or.inr ⟨h2, hkq⟩)
        · simp at hq
    · rintro (⟨h1, hkq⟩ | ⟨pq, hpq, hkq⟩ | ⟨h2, hkq⟩)
      · exact ⟨(1, p₀.1 - 1), Or.inl (Or.inl (by simp [h1])), hkq⟩
      · exact ⟨(pq.1.2 + 1, pq.2.1 - 1), Or.inl (Or.inr ⟨pq, hpq, rfl⟩), hkq⟩
      · exact ⟨(p₁.2 + 1, r), Or.inr (by simp [h2]), hkq⟩
  have hk_split : k ∈ Finset.Icc 2 (r - 1) \ s ↔
      (2 ≤ k ∧ k ≤ r - 1) ∧ k ∈ Finset.Icc 1 r \ s := by
    simp only [Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk2, hkr⟩, hns⟩
      exact ⟨⟨hk2, hkr⟩, ⟨by omega, by omega⟩, hns⟩
    · rintro ⟨⟨hk2, hkr⟩, ⟨_, _⟩, hns⟩
      exact ⟨⟨hk2, hkr⟩, hns⟩
  rw [hk_split, hsdiff_iff]
  have hmid_bounds : ∀ pq ∈ s.intervalPartition.zip s.intervalPartition.tail,
      1 ≤ pq.1.2 ∧ pq.2.1 ≤ r := by
    intro pq hpq
    have h1 := (List.of_mem_zip hpq).1
    have h2 := List.mem_of_mem_tail (List.of_mem_zip hpq).2
    have hm1 := hs_sub (mem_iff_exists_mem_intervalPartition.mpr
      ⟨pq.1, h1, Finset.right_mem_Icc.mpr (le_of_mem_intervalPartition h1)⟩)
    have hm2 := hs_sub (mem_iff_exists_mem_intervalPartition.mpr
      ⟨pq.2, h2, Finset.left_mem_Icc.mpr (le_of_mem_intervalPartition h2)⟩)
    rw [Finset.mem_Icc] at hm1 hm2
    exact ⟨hm1.1, hm2.2⟩
  simp only [Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hk2, hkr⟩, ⟨_, _, hk2'⟩ | ⟨pq, hpq, hkpq⟩ | ⟨_, hk1, _⟩⟩
    · exact Or.inl ⟨hk2, hk2'⟩
    · exact Or.inr (Or.inl ⟨pq, hpq, hkpq⟩)
    · exact Or.inr (Or.inr ⟨hk1, hkr⟩)
  · rintro (⟨hk2, hkp⟩ | ⟨pq, hpq, hk1, hk2⟩ | ⟨hkp, hkr⟩)
    · have h1 : 1 < p₀.1 := by omega
      exact ⟨⟨hk2, by omega⟩, Or.inl ⟨h1, by omega, hkp⟩⟩
    · have hmb := hmid_bounds pq hpq
      exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨pq, hpq, hk1, hk2⟩)⟩
    · have h2 : p₁.2 < r := by omega
      exact ⟨⟨by omega, hkr⟩, Or.inr (Or.inr ⟨h2, hkp, by omega⟩)⟩

private lemma pairwise_of_isChain_gap {L : List (ℕ × ℕ)} (hle : ∀ p ∈ L, p.1 ≤ p.2)
    (h : L.IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1)) :
    L.Pairwise (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L' =>
      rw [List.isChain_cons_cons] at h
      have hle_tail : ∀ p ∈ b :: L', p.1 ≤ p.2 := fun p hp ↦ hle p (List.mem_cons_of_mem a hp)
      have ih' := ih hle_tail h.2
      rw [List.pairwise_cons]
      refine ⟨fun c hc ↦ ?_, ih'⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · have hbc := (List.pairwise_cons.mp ih').1 c hc
        have hble : b.1 ≤ b.2 := hle_tail b List.mem_cons_self
        omega

private lemma zip_tail_isChain {α : Type*} {R : α → α → Prop} {L : List α}
    (h : L.IsChain R) : ∀ pq ∈ L.zip L.tail, R pq.1 pq.2 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L' =>
      rw [List.isChain_cons_cons] at h
      intro pq hpq
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hpq
      rcases hpq with rfl | hpq
      · exact h.1
      · exact ih h.2 pq hpq

private lemma prod_card_nonconsecutiveSubsets_zip (L : List (ℕ × ℕ))
    (hch : L.IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1))
    (hle : ∀ p ∈ L, p.1 ≤ p.2) :
    (((L.zip L.tail).map
      (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ Finset.Icc (pq.1.2 + 1) (pq.2.1 - 1))).foldr
        (· ∪ ·) (∅ : Finset ℕ)).nonconsecutiveSubsets.card =
      ((L.zip L.tail).map
        (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ Nat.fib (pq.2.1 - pq.1.2 + 1))).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L' =>
      have hch_cons := List.isChain_cons_cons.mp hch
      have hle_tail : ∀ p ∈ b :: L', p.1 ≤ p.2 := fun p hp ↦ hle p (List.mem_cons_of_mem a hp)
      have hb_le : b.1 ≤ b.2 := hle_tail b List.mem_cons_self
      have ih' := ih hch_cons.2 hle_tail
      simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.foldr_cons, List.prod_cons]
        at ih' ⊢
      have hsep : ∀ x ∈ Finset.Icc (a.2 + 1) (b.1 - 1),
          ∀ y ∈ (((b :: L').zip L').map
            (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ Finset.Icc (pq.1.2 + 1) (pq.2.1 - 1))).foldr
              (· ∪ ·) (∅ : Finset ℕ),
          x + 1 < y := by
        intro x hx y hy
        obtain ⟨uv, huv, hq⟩ := (mem_foldr_union_zip_iff _ y).mp hy
        rw [Finset.mem_Icc] at hx hq
        have huv' : uv ∈ (b :: L').zip (b :: L').tail := huv
        have huv_ch := zip_tail_isChain hch_cons.2 uv huv'
        have hu_mem : uv.1 ∈ b :: L' := (List.of_mem_zip huv').1
        have hbu : b.2 ≤ uv.1.2 := by
          have hpw := pairwise_of_isChain_gap hle_tail hch_cons.2
          rw [List.pairwise_cons] at hpw
          rcases List.mem_cons.mp hu_mem with rfl | hu'
          · exact le_rfl
          · have hbu' := hpw.1 uv.1 hu'
            have hu_le := hle_tail uv.1 (List.mem_cons_of_mem b hu')
            omega
        have hba : a.2 + 2 ≤ b.1 := hch_cons.1
        omega
      rw [card_nonconsecutiveSubsets_union_of_separated hsep, ih']
      have hcard_ab :
          (Finset.Icc (a.2 + 1) (b.1 - 1)).nonconsecutiveSubsets.card =
            Nat.fib (b.1 - a.2 + 1) := by
        have hba : a.2 + 2 ≤ b.1 := hch_cons.1
        have h := card_nonconsecutiveSubsets_Icc (a.2 + 1) (b.1 - 1) (by omega)
        have hidx : (b.1 - 1) + 3 - (a.2 + 1) = b.1 - a.2 + 1 := by omega
        rwa [hidx] at h
      rw [hcard_ab]

/-- Number of nonconsecutive subsets of `Finset.Icc 2 (r - 1) \ s` expressed as the canonical
Fibonacci product over the left gap, interior gaps, and right gap of any nonempty
`s ⊆ Finset.Icc 1 r` (`1 ≤ r`). -/
theorem card_nonconsecutiveSubsets_Icc_two_sub_one_sdiff {r : ℕ} (hr : 1 ≤ r)
    {s : Finset ℕ} (hs_sub : s ⊆ Finset.Icc 1 r) (hs_ne : s.Nonempty) :
    (Finset.Icc 2 (r - 1) \ s).nonconsecutiveSubsets.card =
      Nat.fib (s.intervalPartition.head (intervalPartition_ne_nil_of_nonempty hs_ne)).1 *
      ((s.intervalPartition.zip s.intervalPartition.tail).map
        (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ Nat.fib (pq.2.1 - pq.1.2 + 1))).prod *
      Nat.fib (r -
        (s.intervalPartition.getLast (intervalPartition_ne_nil_of_nonempty hs_ne)).2 + 1) := by
  have hne : s.intervalPartition ≠ [] := intervalPartition_ne_nil_of_nonempty hs_ne
  set p₀ := s.intervalPartition.head hne
  set p₁ := s.intervalPartition.getLast hne
  have hp₀_mem : p₀.1 ∈ Finset.Icc 1 r := hs_sub (head_fst_mem_of_nonempty hs_ne)
  have hp₁_mem : p₁.2 ∈ Finset.Icc 1 r := hs_sub (getLast_snd_mem_of_nonempty hs_ne)
  rw [Finset.mem_Icc] at hp₀_mem hp₁_mem
  let U₀ : Finset ℕ := Finset.Icc 2 (p₀.1 - 1)
  let U_mid : Finset ℕ := ((s.intervalPartition.zip s.intervalPartition.tail).map
    (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ Finset.Icc (pq.1.2 + 1) (pq.2.1 - 1))).foldr
      (· ∪ ·) (∅ : Finset ℕ)
  let U₁ : Finset ℕ := Finset.Icc (p₁.2 + 1) (r - 1)
  have hset_eq : Finset.Icc 2 (r - 1) \ s = U₀ ∪ (U_mid ∪ U₁) := by
    ext k
    rw [mem_Icc_two_sub_one_sdiff_iff hs_sub hs_ne k]
    simp only [U₀, U_mid, U₁, Finset.mem_union, mem_foldr_union_zip_iff]
    rfl
  have hp₀_le_p₁ : p₀.1 ≤ p₁.2 := head_fst_le_of_mem hs_ne (getLast_snd_mem_of_nonempty hs_ne)
  have hsep_mid_1 : ∀ a ∈ U_mid, ∀ b ∈ U₁, a + 1 < b := by
    intro a ha b hb
    obtain ⟨pq, hpq, haq⟩ := (mem_foldr_union_zip_iff _ a).mp ha
    have hpq2_mem : pq.2 ∈ s.intervalPartition :=
      List.mem_of_mem_tail (List.of_mem_zip hpq).2
    have hpq2_le : pq.2.2 ≤ p₁.2 := le_getLast_snd_of_mem hs_ne
      (mem_iff_exists_mem_intervalPartition.mpr
        ⟨pq.2, hpq2_mem, Finset.right_mem_Icc.mpr (le_of_mem_intervalPartition hpq2_mem)⟩)
    have hpq2_le' : pq.2.1 ≤ pq.2.2 := le_of_mem_intervalPartition hpq2_mem
    have hch := zip_tail_isChain (isChain_intervalPartition s) pq hpq
    rw [Finset.mem_Icc] at haq hb
    omega
  have hsep_0_mid1 : ∀ a ∈ U₀, ∀ b ∈ U_mid ∪ U₁, a + 1 < b := by
    intro a ha b hb
    rw [Finset.mem_Icc] at ha
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨pq, hpq, hbq⟩ := (mem_foldr_union_zip_iff _ b).mp hb
      have hpq1_mem : pq.1 ∈ s.intervalPartition := (List.of_mem_zip hpq).1
      have hp₀_le : p₀.1 ≤ pq.1.1 := head_fst_le_of_mem hs_ne
        (mem_iff_exists_mem_intervalPartition.mpr
          ⟨pq.1, hpq1_mem, Finset.left_mem_Icc.mpr (le_of_mem_intervalPartition hpq1_mem)⟩)
      have hpq1_le : pq.1.1 ≤ pq.1.2 := le_of_mem_intervalPartition hpq1_mem
      rw [Finset.mem_Icc] at hbq
      omega
    · rw [Finset.mem_Icc] at hb
      omega
  have h0 : U₀.nonconsecutiveSubsets.card = Nat.fib p₀.1 := by
    have h := card_nonconsecutiveSubsets_Icc 2 (p₀.1 - 1) (by omega)
    have hidx : (p₀.1 - 1) + 3 - 2 = p₀.1 := by omega
    rwa [hidx] at h
  have h1 : U₁.nonconsecutiveSubsets.card = Nat.fib (r - p₁.2 + 1) := by
    have h := card_nonconsecutiveSubsets_Icc (p₁.2 + 1) (r - 1) (by omega)
    have hidx : (r - 1) + 3 - (p₁.2 + 1) = r - p₁.2 + 1 := by omega
    rwa [hidx] at h
  have hmid : U_mid.nonconsecutiveSubsets.card =
      ((s.intervalPartition.zip s.intervalPartition.tail).map
        (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ Nat.fib (pq.2.1 - pq.1.2 + 1))).prod :=
    prod_card_nonconsecutiveSubsets_zip s.intervalPartition (isChain_intervalPartition s)
      (fun p hp ↦ le_of_mem_intervalPartition hp)
  rw [hset_eq, card_nonconsecutiveSubsets_union_of_separated hsep_0_mid1,
    card_nonconsecutiveSubsets_union_of_separated hsep_mid_1, h0, hmid, h1, mul_assoc]

/-! ### Interval counts and cardinality bounds for nonconsecutive sets -/

/-- Every nonconsecutive subset `s : Finset ℕ` has `s.intervalCount = s.card`. -/
theorem intervalCount_eq_card_of_isNonconsecutive {s : Finset ℕ} (hs : s.IsNonconsecutive) :
    s.intervalCount = s.card := by
  have hle := card_add_intervalCount_eq s
  have hlen : (s.intervalPartition.map (fun p : ℕ × ℕ ↦ p.2 + 2 - p.1)).sum =
      2 * s.intervalCount := by
    have hp_eq : ∀ p ∈ s.intervalPartition, p.1 = p.2 := by
      intro p hp
      have h12 := le_of_mem_intervalPartition hp
      rcases eq_or_lt_of_le h12 with h | hlt
      · exact h
      · have hp1 : p.1 ∈ s := mem_iff_exists_mem_intervalPartition.mpr
          ⟨p, hp, Finset.mem_Icc.mpr ⟨le_rfl, h12⟩⟩
        have hp2 : p.1 + 1 ∈ s := mem_iff_exists_mem_intervalPartition.mpr
          ⟨p, hp, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        exact absurd hp2 (hs p.1 hp1)
    rw [intervalCount_def]
    generalize s.intervalPartition = L at hp_eq ⊢
    induction L with
    | nil => simp
    | cons p L ih =>
      have hp1 : p.1 = p.2 := hp_eq p List.mem_cons_self
      have hL : ∀ q ∈ L, q.1 = q.2 := fun q hq ↦ hp_eq q (List.mem_cons_of_mem p hq)
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih hL, hp1]
      omega
  omega

/-- For any nonconsecutive subset `s ⊆ Finset.Icc a b` (`a ≤ b`),
`2 * s.card ≤ (b - a) + [a ∈ s] + [b ∈ s]`. -/
theorem two_mul_card_le_of_isNonconsecutive {a b : ℕ} (hab : a ≤ b) {s : Finset ℕ}
    (hs_sub : s ⊆ Finset.Icc a b) (hs_nc : s.IsNonconsecutive) :
    2 * s.card ≤ (b - a) + (if a ∈ s then 1 else 0) + (if b ∈ s then 1 else 0) := by
  let s' := (s.erase a).erase b
  have hs'_nc : s'.IsNonconsecutive :=
    (hs_nc.subset (Finset.erase_subset _ _)).subset (Finset.erase_subset _ _)
  rcases le_or_gt (a + 2) b with hab2 | hab1
  · let d := if a ∈ s then 1 else 0
    let f := if b ∈ s then 1 else 0
    have hs'_sub : s' ⊆ Finset.Icc (a + 1 + d) (b - 1 - f) := by
      intro x hx
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      have hmem := Finset.mem_Icc.mp (hs_sub hx.2.2)
      have hx_lo : a + 1 + d ≤ x := by
        by_cases ha : a ∈ s
        · have ha1 : a + 1 ∉ s := hs_nc a ha
          have hne : x ≠ a + 1 := fun h ↦ ha1 (h ▸ hx.2.2)
          dsimp only [d]
          simp only [ha, ↓reduceIte]
          omega
        · dsimp only [d]
          simp only [ha, ↓reduceIte]
          omega
      have hx_hi : x ≤ b - 1 - f := by
        by_cases hb : b ∈ s
        · have hadd : b - 1 + 1 = b := by omega
          have hb1 : b - 1 ∉ s := fun h ↦ hs_nc (b - 1) h (hadd ▸ hb)
          have hne : x ≠ b - 1 := fun h ↦ hb1 (h ▸ hx.2.2)
          dsimp only [f]
          simp only [hb, ↓reduceIte]
          omega
        · dsimp only [f]
          simp only [hb, ↓reduceIte]
          omega
      exact Finset.mem_Icc.mpr ⟨hx_lo, hx_hi⟩
    have hbound := card_add_intervalCount_le hs'_sub
    rw [intervalCount_eq_card_of_isNonconsecutive hs'_nc] at hbound
    have hcard_a : (s.erase a).card + d = s.card := by
      dsimp only [d]
      by_cases ha : a ∈ s
      · simp [ha, Finset.card_erase_of_mem ha]
        have := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      · simp [ha]
    have hcard_b : s'.card + f = (s.erase a).card := by
      have hb_iff : b ∈ s.erase a ↔ b ∈ s := Finset.mem_erase.trans (and_iff_right (by omega))
      dsimp only [f]
      by_cases hb : b ∈ s
      · have hb' : b ∈ s.erase a := hb_iff.mpr hb
        simp [hb, s', Finset.card_erase_of_mem hb']
        have := Finset.card_pos.mpr ⟨b, hb'⟩
        omega
      · have hb' : b ∉ s.erase a := fun h ↦ hb (hb_iff.mp h)
        simp [hb, s', hb']
    have h_arith : (b - 1 - f) + 2 - (a + 1 + d) + d + f + a = b := by
      dsimp only [d, f]
      split_ifs <;> omega
    dsimp only [d, f, s'] at hbound hcard_a hcard_b h_arith
    omega
  · have hab_cases : a = b ∨ b = a + 1 := by omega
    rcases hab_cases with rfl | rfl
    · by_cases ha : a ∈ s
      · have hle1 : s.card ≤ 1 := le_trans (Finset.card_le_card hs_sub) (by simp)
        simp [ha]
        omega
      · have hemp : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          have hxa : x = a := by simpa using hs_sub hx
          exact ha (hxa ▸ hx)
        simp [hemp]
    · have hle1 : s.card ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ s.card := by omega
        have hcard_eq : (Finset.Icc a (a + 1)).card ≤ s.card := by
          rw [Nat.card_Icc]
          omega
        have heq : s = Finset.Icc a (a + 1) :=
          Finset.eq_of_subset_of_card_le hs_sub hcard_eq
        have ha_mem : a ∈ s := heq ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have ha1_mem : a + 1 ∈ s := heq ▸ Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        exact hs_nc a ha_mem ha1_mem
      by_cases ha : a ∈ s
      · have ha1 : a + 1 ∉ s := hs_nc a ha
        simp [ha, ha1]
        omega
      · by_cases ha1 : a + 1 ∈ s
        · simp [ha, ha1]
          omega
        · have hemp : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
            have hmem := Finset.mem_Icc.mp (hs_sub hx)
            have hcases : x = a ∨ x = a + 1 := by omega
            rcases hcases with rfl | rfl
            · exact ha hx
            · exact ha1 hx
          simp [hemp]

private lemma intervalCount_sdiff_Icc_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {s : Finset ℕ} (hs_sub : s ⊆ Finset.Icc a b) (hs_nc : s.IsNonconsecutive)
    (hs_ne : s.Nonempty) :
    (Finset.Icc a b \ s).intervalCount =
      1 + s.card - (if a ∈ s then 1 else 0) - (if b ∈ s then 1 else 0) := by
  by_cases ha1 : a = 1
  · subst ha1
    have h := intervalCount_sdiff_Icc_one hs_sub hs_ne
    rw [intervalCount_eq_card_of_isNonconsecutive hs_nc] at h
    have hpos : 1 ≤ s.card := hs_ne.card_pos
    split_ifs at h ⊢ <;> omega
  · let k := a - 1
    have hk_eq : 1 + k = a := by omega
    let r := b - k
    have hr : 1 ≤ r := by omega
    have hbr : r + k = b := by omega
    let s₀ : Finset ℕ := s.image (fun x ↦ x - k)
    have hs₀_mem_iff : ∀ y, y ∈ s₀ ↔ y + k ∈ s := by
      intro y
      simp only [s₀, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hmem := Finset.mem_Icc.mp (hs_sub hx)
        have hadd : x - k + k = x := by omega
        rwa [hadd]
      · intro hy
        exact ⟨y + k, hy, Nat.add_sub_cancel y k⟩
    have hs₀_sub : s₀ ⊆ Finset.Icc 1 r := by
      intro y hy
      have hmem := Finset.mem_Icc.mp (hs_sub ((hs₀_mem_iff y).mp hy))
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hs₀_ne : s₀.Nonempty := by
      obtain ⟨x, hx⟩ := hs_ne
      exact ⟨x - k, Finset.mem_image_of_mem _ hx⟩
    have hs₀_map : s₀.map (addRightEmbedding k) = s := by
      ext y
      simp only [Finset.mem_map, addRightEmbedding_apply, hs₀_mem_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        have hmem := Finset.mem_Icc.mp (hs_sub hy)
        have hadd : y - k + k = y := by omega
        exact ⟨y - k, by rwa [hadd], hadd⟩
    have hs₀_nc : s₀.IsNonconsecutive := by
      rwa [← isNonconsecutive_map_addRightEmbedding k, hs₀_map]
    have hsdiff_map : (Finset.Icc 1 r \ s₀).map (addRightEmbedding k) = Finset.Icc a b \ s := by
      ext y
      simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_Icc, addRightEmbedding_apply,
        hs₀_mem_iff]
      constructor
      · rintro ⟨x, ⟨⟨hx1, hxr⟩, hx⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, hx⟩
      · rintro ⟨⟨hya, hyb⟩, hy⟩
        have hadd : y - k + k = y := by omega
        refine ⟨y - k, ⟨⟨by omega, by omega⟩, ?_⟩, hadd⟩
        rwa [hadd]
    have hcnt := intervalCount_sdiff_Icc_one hs₀_sub hs₀_ne
    rw [← intervalCount_map_addRightEmbedding (Finset.Icc 1 r \ s₀) k, hsdiff_map] at hcnt
    have hs₀_card : s₀.card = s.card := by rw [← hs₀_map, Finset.card_map]
    have h1_mem : 1 ∈ s₀ ↔ a ∈ s := by rw [hs₀_mem_iff, hk_eq]
    have hr_mem : r ∈ s₀ ↔ b ∈ s := by rw [hs₀_mem_iff, hbr]
    rw [intervalCount_eq_card_of_isNonconsecutive hs₀_nc, hs₀_card] at hcnt
    have hpos : 1 ≤ s.card := hs_ne.card_pos
    by_cases ha_mem : a ∈ s <;> by_cases hb_mem : b ∈ s
    · have h1 : 1 ∈ s₀ := h1_mem.mpr ha_mem
      have hr' : r ∈ s₀ := hr_mem.mpr hb_mem
      simp only [ha_mem, hb_mem, h1, hr', ↓reduceIte] at hcnt ⊢
      omega
    · have h1 : 1 ∈ s₀ := h1_mem.mpr ha_mem
      have hr' : r ∉ s₀ := fun h ↦ hb_mem (hr_mem.mp h)
      simp only [ha_mem, hb_mem, h1, hr', ↓reduceIte] at hcnt ⊢
      omega
    · have h1 : 1 ∉ s₀ := fun h ↦ ha_mem (h1_mem.mp h)
      have hr' : r ∈ s₀ := hr_mem.mpr hb_mem
      simp only [ha_mem, hb_mem, h1, hr', ↓reduceIte] at hcnt ⊢
      omega
    · have h1 : 1 ∉ s₀ := fun h ↦ ha_mem (h1_mem.mp h)
      have hr' : r ∉ s₀ := fun h ↦ hb_mem (hr_mem.mp h)
      simp only [ha_mem, hb_mem, h1, hr', ↓reduceIte] at hcnt ⊢
      omega

/-- For any nonconsecutive subset `s ⊆ Finset.Icc a b` (`a ≤ b`), the interval count of
`Finset.Icc a b \ s` is `1 + s.card - [a ∈ s] - [b ∈ s]`. -/
theorem intervalCount_sdiff_Icc_of_isNonconsecutive {a b : ℕ} (hab : a ≤ b) {s : Finset ℕ}
    (hs_sub : s ⊆ Finset.Icc a b) (hs_nc : s.IsNonconsecutive) :
    (Finset.Icc a b \ s).intervalCount =
      1 + s.card - (if a ∈ s then 1 else 0) - (if b ∈ s then 1 else 0) := by
  by_cases hs_empty : s = ∅
  · subst hs_empty
    simp [intervalCount_Icc hab]
  · have hs_ne : s.Nonempty := Finset.ne_empty_iff_nonempty.mp hs_empty
    obtain ⟨x₀, hx₀⟩ := hs_ne
    let s₁ := s.map (addRightEmbedding 1)
    have hs₁_sub : s₁ ⊆ Finset.Icc (a + 1) (b + 1) := by
      intro y hy
      simp only [s₁, Finset.mem_map, addRightEmbedding_apply] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hmem := Finset.mem_Icc.mp (hs_sub hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hs₁_nc : s₁.IsNonconsecutive :=
      (isNonconsecutive_map_addRightEmbedding 1).mpr hs_nc
    have hs₁_ne : s₁.Nonempty := ⟨x₀ + 1, Finset.mem_map.mpr ⟨x₀, hx₀, rfl⟩⟩
    have hsdiff_map : (Finset.Icc a b \ s).map (addRightEmbedding 1) =
        Finset.Icc (a + 1) (b + 1) \ s₁ := by
      ext y
      simp only [s₁, Finset.mem_map, Finset.mem_sdiff, Finset.mem_Icc, addRightEmbedding_apply]
      constructor
      · rintro ⟨x, ⟨⟨hxa, hxb⟩, hx⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, fun ⟨z, hz, hzx⟩ ↦ hx ((by omega : z = x) ▸ hz)⟩
      · rintro ⟨⟨hya, hyb⟩, hy⟩
        refine ⟨y - 1, ⟨⟨by omega, by omega⟩, fun hy1 ↦ hy ⟨y - 1, hy1, by omega⟩⟩, by omega⟩
    have hcnt := intervalCount_sdiff_Icc_pos (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ b + 1)
      hs₁_sub hs₁_nc hs₁_ne
    rw [← hsdiff_map, intervalCount_map_addRightEmbedding] at hcnt
    have hs₁_card : s₁.card = s.card := Finset.card_map _
    have ha1 : a + 1 ∈ s₁ ↔ a ∈ s := by simp [s₁]
    have hb1 : b + 1 ∈ s₁ ↔ b ∈ s := by simp [s₁]
    have ha_ite : (if a + 1 ∈ s₁ then (1 : ℕ) else 0) = if a ∈ s then 1 else 0 := by
      by_cases ha_mem : a ∈ s
      · have h1 := ha1.mpr ha_mem
        simp [ha_mem, h1]
      · have h1 : a + 1 ∉ s₁ := fun h ↦ ha_mem (ha1.mp h)
        simp [ha_mem, h1]
    have hb_ite : (if b + 1 ∈ s₁ then (1 : ℕ) else 0) = if b ∈ s then 1 else 0 := by
      by_cases hb_mem : b ∈ s
      · have h1 := hb1.mpr hb_mem
        simp [hb_mem, h1]
      · have h1 : b + 1 ∉ s₁ := fun h ↦ hb_mem (hb1.mp h)
        simp [hb_mem, h1]
    rw [hs₁_card, ha_ite, hb_ite] at hcnt
    exact hcnt

end Finset
