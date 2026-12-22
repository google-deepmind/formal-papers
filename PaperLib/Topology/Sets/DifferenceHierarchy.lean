/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Sets.Constructible

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Topological Difference Hierarchy

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops the
finite topological difference hierarchy (`PaperLib.Topology.IsDiffOpen`,
`PaperLib.Topology.IsDiffClosed`, `PaperLib.Topology.IsDiffClopen`) via nested differences of
descending open sets (`PaperLib.Topology.nestedDiff`) on arbitrary topological spaces,
complementing `PaperLib.Topology.Sets.Constructible`:

1. **Nested differences of descending families**: `PaperLib.Topology.nestedDiff`, index-shift and
   pullback identities (`nestedDiff_zero`, `nestedDiff_succ`, `nestedDiff_one`, `nestedDiff_two`,
   `nestedDiff_subset_head`, `inter_nestedDiff`, `nestedDiff_inter`, `preimage_nestedDiff`), the
   maximum-index parity characterization `PaperLib.Topology.mem_nestedDiff_iff` for antitone
   families, `PaperLib.Topology.nestedDiff_eq_biUnion_even`, and the intersection-union gluing
   identity `PaperLib.Topology.nestedDiff_iUnion_of_eq_inter`.
2. **Low-level characterizations and lattice interleaving**: identifications of $0$-, $1$-, and
   $2$-open/closed/clopen sets with `∅`, `Set.univ`, `IsOpen`, `IsClosed`, `IsClopen`,
   `IsLocallyClosed`, and `Topology.IsClosedDiff`, together with monotonicity (`IsDiffOpen.mono`,
   `IsDiffClosed.mono`, `IsDiffClopen.mono`), strict interleaving (`IsDiffClosed.isDiffOpen_succ`,
   `IsDiffOpen.isDiffClosed_succ`, `IsDiffOpen.isDiffClopen_succ`,
   `IsDiffClosed.isDiffClopen_succ`), and inclusion into `Topology.IsTopConstructible`.
3. **Closure, subtype transfer, and union decompositions**: stability under intersections with
   open sets and continuous preimages, binary intersection stability at level $2$
   (`IsDiffOpen.inter_two`), local open-neighborhood reduction
   (`IsDiffOpen.inter_open_isDiffClosed_subtype`), pushforward from open subtypes
   (`isDiffOpen_subtype_open_to_ambient`, `isDiffClosed_subtype_open_to_ambient`), union gluing
   (`isDiffOpen_iUnion_of_eq_inter`), and the decomposition of $(n + 1)$-open sets as finite
   unions of $2$-open sets (`isDiffOpen_eq_biUnion_two`,
   `exists_family_isDiffOpen_two_iff_exists_family_isDiffOpen`).
4. **Separation witnesses**: Euclidean witnesses on $\mathbb{R}$ and $\mathbb{R}^2$ separating
   levels $0$, $1$, $1^c$, $2$, $2^c$, and $3$, together with the non-constructibility obstruction
   for $\mathbb{Q} \subset \mathbb{R}$.

## Main definitions

* `PaperLib.Topology.nestedDiff`: recursive nested difference $\Delta_n(O)$ on `Fin n → Set X`.
* `PaperLib.Topology.IsDiffOpen`, `PaperLib.Topology.IsDiffClosed`,
  `PaperLib.Topology.IsDiffClopen`: the $n$-open, $n$-closed, and $n$-clopen classes of the
  topological difference hierarchy.

## Main results

* `PaperLib.Topology.mem_nestedDiff_iff`, `PaperLib.Topology.nestedDiff_eq_biUnion_even`,
  `PaperLib.Topology.nestedDiff_iUnion_of_eq_inter`: maximum-index parity characterization,
  even-slice union decomposition, and compatible union gluing for nested differences.
* `PaperLib.Topology.isDiffOpen_zero_iff`, `PaperLib.Topology.isDiffClosed_zero_iff`,
  `PaperLib.Topology.isDiffOpen_one_iff`, `PaperLib.Topology.isDiffClosed_one_iff`,
  `PaperLib.Topology.isDiffClopen_one_iff`,
  `PaperLib.Topology.isDiffOpen_two_iff_isLocallyClosed`,
  `PaperLib.Topology.isDiffOpen_two_iff_isClosedDiff`: identifications at levels $0$, $1$, and $2$.
* `PaperLib.Topology.IsDiffOpen.mono`, `PaperLib.Topology.IsDiffClosed.mono`,
  `PaperLib.Topology.IsDiffClopen.mono`, `PaperLib.Topology.IsDiffClosed.isDiffOpen_succ`,
  `PaperLib.Topology.IsDiffOpen.isDiffClosed_succ`,
  `PaperLib.Topology.IsDiffOpen.isTopConstructible`,
  `PaperLib.Topology.IsDiffClosed.isTopConstructible`,
  `PaperLib.Topology.IsDiffClopen.isTopConstructible`: monotonicity, strict interleaving, and
  inclusion into topologically constructible subsets.
* `PaperLib.Topology.IsDiffOpen.inter_two`, `PaperLib.Topology.IsDiffOpen.preimage`,
  `PaperLib.Topology.IsDiffOpen.inter_open_isDiffClosed_subtype`,
  `PaperLib.Topology.isDiffOpen_subtype_open_to_ambient`,
  `PaperLib.Topology.isDiffClosed_subtype_open_to_ambient`,
  `PaperLib.Topology.isDiffOpen_iUnion_of_eq_inter`, `PaperLib.Topology.isDiffOpen_eq_biUnion_two`,
  `PaperLib.Topology.exists_sUnion_isDiffOpen_two_iff`,
  `PaperLib.Topology.exists_family_isDiffOpen_two_iff_exists_family_isDiffOpen`: functoriality,
  local open-neighborhood reduction, open-subspace pushforward, gluing, and $2$-open
  decomposition.
* `PaperLib.Topology.isDiffOpen_one_Ioo_not_zero`,
  `PaperLib.Topology.isDiffClosed_one_Icc_not_open`, `PaperLib.Topology.isDiffOpen_two_Ico_not_one`,
  `PaperLib.Topology.isDiffClosed_two_openHalfPlane_union_origin_not_two_open`,
  `PaperLib.Topology.isDiffOpen_two_compl_openHalfPlane_union_origin_not_two_closed`,
  `PaperLib.Topology.isDiffOpen_three_mixed_witness_not_two`,
  `PaperLib.Topology.not_isDiffOpen_range_ratCast`: Euclidean strictness and non-constructibility
  witnesses.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, Section 22.E, `doi:10.1007/978-1-4612-4190-4`,
  `ISBN 0-387-94374-9`.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  `ISBN 3-88538-006-4` (Zbl 0684.54001).
* Siddharth Namachivayam, *Topological Semantics for Common Inductive Knowledge*,
  arXiv:2602.06927 (2026) (source licensed under CC BY 4.0).

## Tags

difference hierarchy, Hausdorff-Kuratowski, nested difference, locally closed, constructible set
-/

public section

open Set TopologicalSpace

namespace PaperLib.Topology

open _root_.Topology

/-! ### Nested differences of indexed families of sets -/

section NestedDiff

variable {X Y : Type*}

/-- The **nested difference** of a finite family $O : \mathrm{Fin}\, n \to \mathcal{P}(X)$,
defined recursively by `nestedDiff 0 O = ∅` and
`nestedDiff (n + 1) O = O 0 \ nestedDiff n (fun j ↦ O j.succ)`. -/
@[expose] def nestedDiff : ∀ n : ℕ, (Fin n → Set X) → Set X
  | 0, _ => ∅
  | n + 1, O => O 0 \ nestedDiff n (fun j ↦ O j.succ)

/-- The empty nested difference vanishes. -/
@[simp]
theorem nestedDiff_zero (O : Fin 0 → Set X) : nestedDiff 0 O = ∅ := rfl

/-- Recursive step equation for `PaperLib.Topology.nestedDiff`. -/
@[simp]
theorem nestedDiff_succ (n : ℕ) (O : Fin (n + 1) → Set X) :
    nestedDiff (n + 1) O = O 0 \ nestedDiff n (fun j ↦ O j.succ) := rfl

/-- At level $1$, the nested difference of `O : Fin 1 → Set X` is `O 0`. -/
theorem nestedDiff_one (O : Fin 1 → Set X) : nestedDiff 1 O = O 0 := by
  simp

/-- At level $2$, the nested difference of `O : Fin 2 → Set X` is `O 0 \ O 1`. -/
theorem nestedDiff_two (O : Fin 2 → Set X) : nestedDiff 2 O = O 0 \ O 1 := by
  simp

/-- The nested difference of the constant empty family is empty. -/
@[simp]
theorem nestedDiff_const_empty (n : ℕ) :
    nestedDiff n (fun _ : Fin n ↦ (∅ : Set X)) = ∅ := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Any nested difference of length $n + 1$ is contained in its leading set `O 0`. -/
theorem nestedDiff_subset_head {n : ℕ} (O : Fin (n + 1) → Set X) :
    nestedDiff (n + 1) O ⊆ O 0 := by
  rw [nestedDiff_succ]
  exact sdiff_subset

/-- Left intersection distributes into `PaperLib.Topology.nestedDiff`. -/
theorem inter_nestedDiff (E : Set X) {n : ℕ} (O : Fin n → Set X) :
    E ∩ nestedDiff n O = nestedDiff n (fun j ↦ E ∩ O j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nestedDiff_succ, nestedDiff_succ, ← ih (fun j ↦ O j.succ)]
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    tauto

/-- Right intersection distributes into `PaperLib.Topology.nestedDiff`. -/
theorem nestedDiff_inter {n : ℕ} (O : Fin n → Set X) (E : Set X) :
    nestedDiff n O ∩ E = nestedDiff n (fun j ↦ O j ∩ E) := by
  simpa only [inter_comm] using inter_nestedDiff E O

/-- Preimages commute with `PaperLib.Topology.nestedDiff`. -/
theorem preimage_nestedDiff (f : X → Y) {n : ℕ} (O : Fin n → Set Y) :
    f ⁻¹' nestedDiff n O = nestedDiff n (fun j ↦ f ⁻¹' O j) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Injective images commute with `PaperLib.Topology.nestedDiff`. -/
theorem image_nestedDiff_of_injective {f : X → Y} (hf : Function.Injective f) {n : ℕ}
    (O : Fin n → Set X) : f '' nestedDiff n O = nestedDiff n (fun j ↦ f '' O j) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Set.image_sdiff hf]

private lemma nestedDiff_antitone_succ {n : ℕ} {O : Fin (n + 1) → Set X} (hO : Antitone O) :
    Antitone (fun j : Fin n ↦ O j.succ) :=
  fun _ _ hij ↦ hO (Fin.succ_le_succ_iff.mpr hij)

private lemma exists_max_mem {n : ℕ} (O : Fin n → Set X) {x : X} (hx : ∃ j : Fin n, x ∈ O j) :
    ∃ k : Fin n, x ∈ O k ∧ ∀ j : Fin n, k < j → x ∉ O j := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ x ∈ O j)
  have hSne : S.Nonempty := by
    rcases hx with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  refine ⟨S.max' hSne, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, fun j hj hxj ↦ ?_⟩
  exact hj.not_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩))

/-- For a descending family `O : Fin n → Set X`, a point $x \in X$ belongs to `nestedDiff n O` if
and only if the largest index $k \in \mathrm{Fin}\, n$ with $x \in O_k$ has even value. -/
theorem mem_nestedDiff_iff {n : ℕ} {O : Fin n → Set X} (hO : Antitone O) {x : X} :
    x ∈ nestedDiff n O ↔
      ∃ k : Fin n, x ∈ O k ∧ (∀ j : Fin n, k < j → x ∉ O j) ∧ Even k.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Step 1: reduce `x ∈ nestedDiff (n + 1) O` to `x ∈ O 0` and the shifted tail induction
    have hO' : Antitone (fun j : Fin n ↦ O j.succ) := nestedDiff_antitone_succ hO
    rw [nestedDiff_succ, mem_sdiff, ih hO']
    constructor
    · -- Step 2: forward direction via maximal tail index (if any) or `k = 0`
      rintro ⟨hx0, hnot⟩
      by_cases hx1 : ∃ j : Fin n, x ∈ O j.succ
      · obtain ⟨k', hxk', hk'max⟩ := exists_max_mem (fun j : Fin n ↦ O j.succ) hx1
        have hodd : ¬ Even k'.val := fun heven ↦ hnot ⟨k', hxk', hk'max, heven⟩
        refine ⟨k'.succ, hxk', fun j hj hxj ↦ ?_, ?_⟩
        · cases j using Fin.cases with
          | zero => exact absurd hj (not_lt_of_ge (Fin.zero_le _))
          | succ j' => exact hk'max j' (Fin.succ_lt_succ_iff.mp hj) hxj
        · simpa [Nat.even_add_one] using hodd
      · push Not at hx1
        refine ⟨0, hx0, fun j hj ↦ ?_, Even.zero⟩
        cases j using Fin.cases with
        | zero => exact absurd hj (not_lt_of_ge (Fin.zero_le _))
        | succ j' => exact hx1 j'
    · -- Step 3: converse using descendance to get `x ∈ O 0` and parity clash to refute tail match
      rintro ⟨k, hxk, hkmax, hkeven⟩
      refine ⟨hO (Fin.zero_le k) hxk, ?_⟩
      rintro ⟨k', hxk', hk'max, hk'even⟩
      have hne : k ≠ k'.succ := by
        rintro rfl
        have : ¬ Even k'.val := by simpa [Nat.even_add_one] using hkeven
        exact this hk'even
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hkmax k'.succ hlt hxk'
      · cases k using Fin.cases with
        | zero => exact absurd hgt (not_lt_of_ge (Fin.zero_le _))
        | succ k₀ => exact hk'max k₀ (Fin.succ_lt_succ_iff.mp hgt) hxk

/-- A descending nested difference of length $n + 1$ equals the union over even indices
$k \in \mathrm{Fin}(n + 1)$ of the step differences $O_k \setminus O_{k + 1}$ (setting
$O_{n + 1} = \emptyset$). -/
theorem nestedDiff_eq_biUnion_even {n : ℕ} {O : Fin (n + 1) → Set X} (hO : Antitone O) :
    nestedDiff (n + 1) O =
      ⋃ k ∈ {k : Fin (n + 1) | Even k.val},
        O k \ (if hk : k.val + 1 < n + 1 then O ⟨k.val + 1, hk⟩ else ∅) := by
  ext x
  rw [mem_nestedDiff_iff hO, mem_iUnion₂]
  constructor
  · rintro ⟨k, hxk, hkmax, hkeven⟩
    refine ⟨k, hkeven, hxk, ?_⟩
    split_ifs with hk
    · exact hkmax ⟨k.val + 1, hk⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.val))
    · simp
  · rintro ⟨k, hkeven, hxk, hxn⟩
    refine ⟨k, hxk, fun j hj hxj ↦ ?_, hkeven⟩
    have hk : k.val + 1 < n + 1 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) j.isLt
    simp only [hk, ↓reduceDIte] at hxn
    exact hxn (hO (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hj)) hxj)

/-- Gluing identity for a family of $(n + 1)$-step nested differences whose members satisfy the
compatibility condition $X_m = O_{m, 0} \cap \bigcup_j X_j$. -/
theorem nestedDiff_iUnion_of_eq_inter {J : Type*} (n : ℕ) (O : J → Fin (n + 1) → Set X)
    (X_ : J → Set X) (hO_anti : ∀ j, Antitone (O j))
    (hX : ∀ j, X_ j = nestedDiff (n + 1) (O j))
    (hinter : ∀ m, X_ m = O m 0 ∩ ⋃ j, X_ j) :
    ⋃ j, X_ j = nestedDiff (n + 1) (fun k ↦ ⋃ j, O j k) := by
  have hU_anti : Antitone (fun k ↦ ⋃ j, O j k) :=
    fun _ _ hij _ hx ↦ let ⟨j, hj⟩ := mem_iUnion.mp hx; mem_iUnion.mpr ⟨j, hO_anti j hij hj⟩
  ext x
  rw [mem_nestedDiff_iff hU_anti]
  constructor
  · -- Step 1: maximize index `k` with `x ∈ ⋃ j, O j k`, match via `X_ m`, and transfer parity
    intro hxU
    have hx0 : x ∈ ⋃ j, O j 0 := by
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxU
      exact mem_iUnion.mpr ⟨j, nestedDiff_subset_head (O j) (hX j ▸ hj)⟩
    obtain ⟨k, hxk, hkmax⟩ := exists_max_mem (fun k ↦ ⋃ j, O j k) ⟨0, hx0⟩
    refine ⟨k, hxk, hkmax, ?_⟩
    obtain ⟨m, hxm⟩ := mem_iUnion.mp hxk
    have hxXm : x ∈ nestedDiff (n + 1) (O m) := by
      rw [← hX m, hinter m]
      exact ⟨hO_anti m (Fin.zero_le k) hxm, hxU⟩
    obtain ⟨k', hxk', hk'max, hk'even⟩ := (mem_nestedDiff_iff (hO_anti m)).mp hxXm
    have hk_eq : k = k' := by
      refine le_antisymm ?_ ?_
      · by_contra! hlt
        exact hk'max k hlt hxm
      · by_contra! hlt
        exact hkmax k' hlt (mem_iUnion.mpr ⟨m, hxk'⟩)
    rwa [hk_eq]
  · -- Step 2: lift an even maximal index witness from `⋃ j, O j k` to some piece `X_ m`
    rintro ⟨k, hxk, hkmax, hkeven⟩
    obtain ⟨m, hxm⟩ := mem_iUnion.mp hxk
    have hxXm : x ∈ X_ m := by
      rw [hX m, mem_nestedDiff_iff (hO_anti m)]
      exact ⟨k, hxm, fun j hj hxj ↦ hkmax j hj (mem_iUnion.mpr ⟨m, hxj⟩), hkeven⟩
    exact mem_iUnion.mpr ⟨m, hxXm⟩

end NestedDiff

/-! ### The topological difference hierarchy: $n$-open, $n$-closed, and $n$-clopen sets -/

section DiffHierarchy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset $s \subseteq X$ is **$n$-open** (at level $n$ of the open difference hierarchy) if
there exists a descending family $O : \mathrm{Fin}\, n \to \mathcal{P}(X)$ of open sets such that
$s = \mathrm{nestedDiff}\, n\, O$. -/
@[expose] def IsDiffOpen (n : ℕ) (s : Set X) : Prop :=
  ∃ O : Fin n → Set X, (∀ j, IsOpen (O j)) ∧ Antitone O ∧ s = nestedDiff n O

/-- Definitional equality for `PaperLib.Topology.IsDiffOpen`. -/
theorem isDiffOpen_def (n : ℕ) (s : Set X) :
    IsDiffOpen n s =
      (∃ O : Fin n → Set X, (∀ j, IsOpen (O j)) ∧ Antitone O ∧ s = nestedDiff n O) := rfl

/-- Unfolding characterization of `PaperLib.Topology.IsDiffOpen`. -/
@[grind =]
theorem isDiffOpen_iff {n : ℕ} {s : Set X} :
    IsDiffOpen n s ↔
      ∃ O : Fin n → Set X, (∀ j, IsOpen (O j)) ∧ Antitone O ∧ s = nestedDiff n O := Iff.rfl

/-- A subset $s \subseteq X$ is **$n$-closed** if its complement $s^c$ is $n$-open. -/
@[expose] def IsDiffClosed (n : ℕ) (s : Set X) : Prop :=
  IsDiffOpen n sᶜ

/-- Definitional equality for `PaperLib.Topology.IsDiffClosed`. -/
theorem isDiffClosed_def (n : ℕ) (s : Set X) : IsDiffClosed n s = IsDiffOpen n sᶜ := rfl

/-- Unfolding characterization of `PaperLib.Topology.IsDiffClosed`. -/
@[grind =]
theorem isDiffClosed_iff {n : ℕ} {s : Set X} : IsDiffClosed n s ↔ IsDiffOpen n sᶜ := Iff.rfl

/-- A subset $s \subseteq X$ is **$n$-clopen** if it is both $n$-open and $n$-closed. -/
@[expose] def IsDiffClopen (n : ℕ) (s : Set X) : Prop :=
  IsDiffOpen n s ∧ IsDiffClosed n s

/-- Definitional equality for `PaperLib.Topology.IsDiffClopen`. -/
theorem isDiffClopen_def (n : ℕ) (s : Set X) :
    IsDiffClopen n s = (IsDiffOpen n s ∧ IsDiffClosed n s) := rfl

/-- Unfolding characterization of `PaperLib.Topology.IsDiffClopen`. -/
@[grind =]
theorem isDiffClopen_iff {n : ℕ} {s : Set X} :
    IsDiffClopen n s ↔ IsDiffOpen n s ∧ IsDiffClosed n s := Iff.rfl

/-- Complementation transfers $n$-closedness to $n$-openness. -/
@[simp, grind =]
theorem isDiffClosed_compl_iff {n : ℕ} {s : Set X} : IsDiffClosed n sᶜ ↔ IsDiffOpen n s := by
  rw [isDiffClosed_iff, compl_compl]

/-- Complementation transfers $n$-openness to $n$-closedness. -/
@[grind =]
theorem isDiffOpen_compl_iff {n : ℕ} {s : Set X} : IsDiffOpen n sᶜ ↔ IsDiffClosed n s := Iff.rfl

/-- Complementation preserves and reflects $n$-clopenness. -/
@[simp, grind =]
theorem isDiffClopen_compl_iff {n : ℕ} {s : Set X} : IsDiffClopen n sᶜ ↔ IsDiffClopen n s := by
  rw [isDiffClopen_iff, isDiffClopen_iff, isDiffClosed_compl_iff, isDiffOpen_compl_iff, and_comm]

/-- A subset is $0$-open if and only if it is empty. -/
@[simp, grind =]
theorem isDiffOpen_zero_iff {s : Set X} : IsDiffOpen 0 s ↔ s = ∅ := by
  refine ⟨fun ⟨O, _, _, hs⟩ ↦ by simpa using hs, fun hs ↦ ?_⟩
  refine ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i, ?_⟩
  simp [hs]

/-- A subset is $0$-closed if and only if it equals `Set.univ`. -/
@[simp, grind =]
theorem isDiffClosed_zero_iff {s : Set X} : IsDiffClosed 0 s ↔ s = univ := by
  rw [isDiffClosed_iff, isDiffOpen_zero_iff, compl_empty_iff]

/-- A subset is $1$-open if and only if it is open. -/
@[simp, grind =]
theorem isDiffOpen_one_iff {s : Set X} : IsDiffOpen 1 s ↔ IsOpen s := by
  refine ⟨fun ⟨O, hO, _, hs⟩ ↦ ?_, fun hs ↦ ?_⟩
  · rw [hs, nestedDiff_one]
    exact hO 0
  · refine ⟨fun _ ↦ s, fun _ ↦ hs, fun _ _ _ ↦ le_rfl, ?_⟩
    simp

/-- A subset is $1$-closed if and only if it is closed. -/
@[simp, grind =]
theorem isDiffClosed_one_iff {s : Set X} : IsDiffClosed 1 s ↔ IsClosed s := by
  rw [isDiffClosed_iff, isDiffOpen_one_iff, isOpen_compl_iff]

/-- A subset is $1$-clopen if and only if it is clopen. -/
@[simp, grind =]
theorem isDiffClopen_one_iff {s : Set X} : IsDiffClopen 1 s ↔ IsClopen s := by
  rw [isDiffClopen_iff, isDiffOpen_one_iff, isDiffClosed_one_iff]
  exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.isOpen, h.isClosed⟩⟩

omit [TopologicalSpace X] in
private lemma antitone_pair {U V : Set X} (hVU : V ⊆ U) : Antitone ![U, V] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact hVU
  · exact absurd hij (by decide)
  · exact le_rfl

/-- A subset is $2$-open if and only if it is locally closed. -/
theorem isDiffOpen_two_iff_isLocallyClosed {s : Set X} : IsDiffOpen 2 s ↔ IsLocallyClosed s := by
  constructor
  · rintro ⟨O, hO, _, hs⟩
    rw [hs, nestedDiff_two]
    exact ⟨O 0, (O 1)ᶜ, hO 0, (hO 1).isClosed_compl, sdiff_eq_compl_inter.symm ▸ inter_comm _ _⟩
  · rintro ⟨U, Z, hU, hZ, rfl⟩
    refine ⟨![U, U ∩ Zᶜ], fun j ↦ ?_, antitone_pair inter_subset_left, ?_⟩
    · fin_cases j
      · exact hU
      · exact hU.inter hZ.isOpen_compl
    · ext x
      simp

/-- A subset is $2$-open if and only if it is a difference of two closed sets. -/
theorem isDiffOpen_two_iff_isClosedDiff {s : Set X} : IsDiffOpen 2 s ↔ IsClosedDiff s :=
  isDiffOpen_two_iff_isLocallyClosed.trans isClosedDiff_iff_isLocallyClosed.symm

/-- The empty subset is $n$-open for every $n \in \mathbb{N}$. -/
theorem isDiffOpen_empty (n : ℕ) : IsDiffOpen n (∅ : Set X) :=
  ⟨fun _ ↦ ∅, fun _ ↦ isOpen_empty, fun _ _ _ ↦ le_rfl, (nestedDiff_const_empty n).symm⟩

/-- `Set.univ` is $n$-closed for every $n \in \mathbb{N}$. -/
theorem isDiffClosed_univ (n : ℕ) : IsDiffClosed n (univ : Set X) := by
  rw [isDiffClosed_iff, compl_univ]
  exact isDiffOpen_empty n

omit [TopologicalSpace X] in
private lemma nestedDiff_extend_empty {m n : ℕ} (h : m ≤ n) (O : Fin m → Set X) :
    nestedDiff n (fun j ↦ if hj : j.val < m then O ⟨j.val, hj⟩ else ∅) = nestedDiff m O := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => exact absurd h (Nat.not_succ_le_zero m)
    | succ k =>
      rw [nestedDiff_succ, nestedDiff_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, Fin.zero_eta]
      congr 1
      have hsucc : (fun j : Fin k ↦
          if hj : j.succ.val < m + 1 then O ⟨j.succ.val, hj⟩ else ∅) =
          fun j : Fin k ↦ if hj : j.val < m then O (⟨j.val, hj⟩ : Fin m).succ else ∅ := by
        ext j x
        by_cases hj : j.val < m
        · simp [hj]
        · simp [hj]
      rw [hsucc]
      exact ih (Nat.le_of_succ_le_succ h) (fun j ↦ O j.succ)

/-- Monotonicity of the $n$-open hierarchy: if $m \le n$, every $m$-open set is $n$-open. -/
theorem IsDiffOpen.mono {m n : ℕ} (h : m ≤ n) {s : Set X} (hs : IsDiffOpen m s) :
    IsDiffOpen n s := by
  rcases hs with ⟨O, hO_open, hO_anti, rfl⟩
  let O' : Fin n → Set X := fun j ↦ if hj : j.val < m then O ⟨j.val, hj⟩ else ∅
  refine ⟨O', fun j ↦ ?_, fun i j hij ↦ ?_, (nestedDiff_extend_empty h O).symm⟩
  · by_cases hj : j.val < m
    · simpa [O', hj] using hO_open ⟨j.val, hj⟩
    · simp [O', hj]
  · by_cases hj : j.val < m
    · have hi : i.val < m := lt_of_le_of_lt hij hj
      simpa [O', hi, hj] using hO_anti (Fin.mk_le_mk.mpr hij)
    · simp [O', hj]

/-- Monotonicity of the $n$-closed hierarchy: if $m \le n$, every $m$-closed set is $n$-closed. -/
theorem IsDiffClosed.mono {m n : ℕ} (h : m ≤ n) {s : Set X} (hs : IsDiffClosed m s) :
    IsDiffClosed n s :=
  IsDiffOpen.mono h hs

/-- Monotonicity of the $n$-clopen hierarchy: if $m \le n$, every $m$-clopen set is $n$-clopen. -/
theorem IsDiffClopen.mono {m n : ℕ} (h : m ≤ n) {s : Set X} (hs : IsDiffClopen m s) :
    IsDiffClopen n s :=
  ⟨hs.1.mono h, hs.2.mono h⟩

/-- `Set.univ` is $(n + 1)$-open for every $n \in \mathbb{N}$. -/
theorem isDiffOpen_univ (n : ℕ) : IsDiffOpen (n + 1) (univ : Set X) :=
  (isDiffOpen_one_iff.mpr isOpen_univ).mono (Nat.succ_le_succ (Nat.zero_le n))

/-- The empty subset is $(n + 1)$-closed for every $n \in \mathbb{N}$. -/
theorem isDiffClosed_empty (n : ℕ) : IsDiffClosed (n + 1) (∅ : Set X) := by
  rw [isDiffClosed_iff, compl_empty]
  exact isDiffOpen_univ n

omit [TopologicalSpace X] in
private lemma antitone_cons_of_subset {n : ℕ} {U : Set X} {O : Fin n → Set X}
    (hhead : ∀ j, O j ⊆ U) (hO : Antitone O) : Antitone (Fin.cons U O) := by
  intro i j hij
  revert hij
  refine Fin.cases (fun _ ↦ Fin.cases Subset.rfl (fun j' ↦ hhead j') j)
    (fun i' ↦ Fin.cases ?_ ?_ j) i
  · intro hle
    exact absurd (Fin.le_def.mp hle) (Nat.not_succ_le_zero _)
  · intro j' hle
    exact hO (Fin.succ_le_succ_iff.mp hle)

/-- Every $n$-closed set is $(n + 1)$-open. -/
theorem IsDiffClosed.isDiffOpen_succ {n : ℕ} {s : Set X} (hs : IsDiffClosed n s) :
    IsDiffOpen (n + 1) s := by
  rcases hs with ⟨O, hO_open, hO_anti, hcomp⟩
  let O' : Fin (n + 1) → Set X := Fin.cons univ O
  refine ⟨O', Fin.cases isOpen_univ hO_open,
    antitone_cons_of_subset (fun _ ↦ subset_univ _) hO_anti, ?_⟩
  rw [nestedDiff_succ]
  have h0 : O' 0 = univ := rfl
  have htail : (fun j : Fin n ↦ O' j.succ) = O := by
    ext j x
    simp [O']
  rw [h0, htail, ← hcomp, ← compl_eq_univ_sdiff, compl_compl]

/-- Every $n$-open set is $(n + 1)$-closed. -/
theorem IsDiffOpen.isDiffClosed_succ {n : ℕ} {s : Set X} (hs : IsDiffOpen n s) :
    IsDiffClosed (n + 1) s :=
  IsDiffClosed.isDiffOpen_succ (isDiffClosed_compl_iff.mpr hs)

/-- Every $n$-open set is $(n + 1)$-clopen. -/
theorem IsDiffOpen.isDiffClopen_succ {n : ℕ} {s : Set X} (hs : IsDiffOpen n s) :
    IsDiffClopen (n + 1) s :=
  ⟨hs.mono (Nat.le_succ n), hs.isDiffClosed_succ⟩

/-- Every $n$-closed set is $(n + 1)$-clopen. -/
theorem IsDiffClosed.isDiffClopen_succ {n : ℕ} {s : Set X} (hs : IsDiffClosed n s) :
    IsDiffClopen (n + 1) s :=
  ⟨hs.isDiffOpen_succ, hs.mono (Nat.le_succ n)⟩

private lemma isTopConstructible_nestedDiff {n : ℕ} {O : Fin n → Set X}
    (hO : ∀ j, IsOpen (O j)) : IsTopConstructible (nestedDiff n O) := by
  induction n with
  | zero =>
    rw [nestedDiff_zero]
    exact IsTopConstructible.empty
  | succ n ih =>
    rw [nestedDiff_succ]
    exact (hO 0).isTopConstructible.sdiff (ih fun j ↦ hO j.succ)

/-- Every $n$-open subset is topologically constructible. -/
theorem IsDiffOpen.isTopConstructible {n : ℕ} {s : Set X} (hs : IsDiffOpen n s) :
    IsTopConstructible s := by
  rcases hs with ⟨O, hO, _, rfl⟩
  exact isTopConstructible_nestedDiff hO

/-- Every $n$-closed subset is topologically constructible. -/
theorem IsDiffClosed.isTopConstructible {n : ℕ} {s : Set X} (hs : IsDiffClosed n s) :
    IsTopConstructible s := by
  rw [← isTopConstructible_compl]
  exact IsDiffOpen.isTopConstructible hs

/-- Every $n$-clopen subset is topologically constructible. -/
theorem IsDiffClopen.isTopConstructible {n : ℕ} {s : Set X} (hs : IsDiffClopen n s) :
    IsTopConstructible s :=
  hs.1.isTopConstructible

/-! ### Stability, subtype localization, and union decompositions -/

/-- Intersecting an $n$-open set on the right with an open set preserves $n$-openness. -/
theorem IsDiffOpen.inter_isOpen {n : ℕ} {s U : Set X} (hs : IsDiffOpen n s) (hU : IsOpen U) :
    IsDiffOpen n (s ∩ U) := by
  rcases hs with ⟨O, hO_open, hO_anti, rfl⟩
  exact ⟨fun j ↦ O j ∩ U, fun j ↦ (hO_open j).inter hU,
    fun _ _ hij ↦ inter_subset_inter_left U (hO_anti hij), nestedDiff_inter O U⟩

/-- Intersecting an $n$-open set on the left with an open set preserves $n$-openness. -/
theorem IsDiffOpen.isOpen_inter {n : ℕ} {U s : Set X} (hU : IsOpen U) (hs : IsDiffOpen n s) :
    IsDiffOpen n (U ∩ s) := by
  rw [inter_comm]
  exact hs.inter_isOpen hU

/-- Taking the union of an $n$-closed set with a closed set preserves $n$-closedness. -/
theorem IsDiffClosed.union_isClosed {n : ℕ} {s F : Set X} (hs : IsDiffClosed n s)
    (hF : IsClosed F) : IsDiffClosed n (s ∪ F) := by
  rw [isDiffClosed_iff, compl_union]
  exact hs.inter_isOpen hF.isOpen_compl

/-- Binary intersections of $2$-open sets are $2$-open. -/
theorem IsDiffOpen.inter_two {s t : Set X} (hs : IsDiffOpen 2 s) (ht : IsDiffOpen 2 t) :
    IsDiffOpen 2 (s ∩ t) :=
  isDiffOpen_two_iff_isLocallyClosed.mpr
    ((isDiffOpen_two_iff_isLocallyClosed.mp hs).inter
      (isDiffOpen_two_iff_isLocallyClosed.mp ht))

/-- Continuous preimages preserve $n$-openness. -/
theorem IsDiffOpen.preimage {n : ℕ} {s : Set Y} (hs : IsDiffOpen n s) {f : X → Y}
    (hf : Continuous f) : IsDiffOpen n (f ⁻¹' s) := by
  rcases hs with ⟨O, hO_open, hO_anti, rfl⟩
  exact ⟨fun j ↦ f ⁻¹' O j, fun j ↦ (hO_open j).preimage hf,
    fun _ _ hij ↦ preimage_mono (hO_anti hij), preimage_nestedDiff f O⟩

/-- Continuous preimages preserve $n$-closedness. -/
theorem IsDiffClosed.preimage {n : ℕ} {s : Set Y} (hs : IsDiffClosed n s) {f : X → Y}
    (hf : Continuous f) : IsDiffClosed n (f ⁻¹' s) :=
  IsDiffOpen.preimage hs hf

/-- Continuous preimages preserve $n$-clopenness. -/
theorem IsDiffClopen.preimage {n : ℕ} {s : Set Y} (hs : IsDiffClopen n s) {f : X → Y}
    (hf : Continuous f) : IsDiffClopen n (f ⁻¹' s) :=
  ⟨hs.1.preimage hf, hs.2.preimage hf⟩

/-- Restriction to an arbitrary subspace preserves $n$-openness. -/
theorem IsDiffOpen.subtype_preimage {n : ℕ} {s : Set X} (hs : IsDiffOpen n s) (E : Set X) :
    IsDiffOpen n (((↑) : E → X) ⁻¹' s) :=
  hs.preimage continuous_subtypeVal

/-- Restriction to an arbitrary subspace preserves $n$-closedness. -/
theorem IsDiffClosed.subtype_preimage {n : ℕ} {s : Set X} (hs : IsDiffClosed n s) (E : Set X) :
    IsDiffClosed n (((↑) : E → X) ⁻¹' s) :=
  hs.preimage continuous_subtypeVal

/-- Restriction to an arbitrary subspace preserves $n$-clopenness. -/
theorem IsDiffClopen.subtype_preimage {n : ℕ} {s : Set X} (hs : IsDiffClopen n s) (E : Set X) :
    IsDiffClopen n (((↑) : E → X) ⁻¹' s) :=
  hs.preimage continuous_subtypeVal

/-- Every $(n + 1)$-open set $W \subseteq X$ is locally $n$-closed around each $w \in W$: there
exists an open neighborhood $E$ of $w$ such that $W$ restricts to an $n$-closed subset of $E$. -/
theorem IsDiffOpen.inter_open_isDiffClosed_subtype {n : ℕ} {W : Set X}
    (hW : IsDiffOpen (n + 1) W) :
    ∀ w ∈ W, ∃ E : Set X, IsOpen E ∧ w ∈ E ∧ IsDiffClosed n (((↑) : E → X) ⁻¹' W) := by
  rcases hW with ⟨O, hO_open, hO_anti, rfl⟩
  intro w hw
  refine ⟨O 0, hO_open 0, nestedDiff_subset_head O hw, ?_⟩
  rw [isDiffClosed_iff]
  refine ⟨fun j ↦ ((↑) : O 0 → X) ⁻¹' O j.succ,
    fun j ↦ (hO_open j.succ).preimage continuous_subtypeVal,
    fun _ _ hij ↦ preimage_mono ((nestedDiff_antitone_succ hO_anti) hij), ?_⟩
  rw [← preimage_nestedDiff]
  ext ⟨x, hx0⟩
  simp

/-- An $n$-open subset of an open subspace $E \subseteq X$ pushes forward to an $n$-open subset
of the ambient space $X$. -/
theorem isDiffOpen_subtype_open_to_ambient {n : ℕ} {E : Set X} (hE : IsOpen E) {U : Set E}
    (hU : IsDiffOpen n U) : IsDiffOpen n (((↑) : E → X) '' U) := by
  rcases hU with ⟨O, hO_open, hO_anti, rfl⟩
  refine ⟨fun j ↦ ((↑) : E → X) '' O j,
    fun j ↦ hE.isOpenMap_subtypeVal _ (hO_open j),
    fun _ _ hij ↦ image_mono (hO_anti hij), ?_⟩
  exact image_nestedDiff_of_injective Subtype.coe_injective O

/-- An $n$-closed subset of an open subspace $E \subseteq X$ pushes forward to an $(n + 1)$-open
subset of the ambient space $X$. -/
theorem isDiffClosed_subtype_open_to_ambient {n : ℕ} {E : Set X} (hE : IsOpen E) {U : Set E}
    (hU : IsDiffClosed n U) : IsDiffOpen (n + 1) (((↑) : E → X) '' U) := by
  -- Step 1: push forward the $n$-open complement `Uᶜ` to an $n$-open set `nestedDiff n O`
  have hUc : IsDiffOpen n (((↑) : E → X) '' Uᶜ) := isDiffOpen_subtype_open_to_ambient hE hU
  rcases hUc with ⟨O, hO_open, hO_anti, hOeq⟩
  -- Step 2: prepend `E` to `j ↦ E ∩ O j` and identify `nestedDiff (n + 1) O'` with the image of `U`
  let O' : Fin (n + 1) → Set X := Fin.cons E (fun j ↦ E ∩ O j)
  refine ⟨O', Fin.cases hE (fun j' ↦ hE.inter (hO_open j')),
    antitone_cons_of_subset (fun _ ↦ inter_subset_left)
      (fun _ _ hij ↦ inter_subset_inter_right E (hO_anti hij)), ?_⟩
  rw [nestedDiff_succ]
  have h0 : O' 0 = E := rfl
  have htail : (fun j : Fin n ↦ O' j.succ) = fun j ↦ E ∩ O j := by
    ext j x
    simp [O']
  rw [h0, htail, ← inter_nestedDiff, ← hOeq]
  ext x
  simp only [mem_image, Subtype.exists, mem_compl_iff, exists_and_right, exists_eq_right,
    mem_sdiff, mem_inter_iff]
  constructor
  · rintro ⟨hx, hxU⟩
    exact ⟨hx, fun ⟨_, _, hxn⟩ ↦ hxn hxU⟩
  · rintro ⟨hx, hnot⟩
    exact ⟨hx, by_contra fun hxn ↦ hnot ⟨hx, hx, hxn⟩⟩

/-- A compatible union of $(n + 1)$-open sets $X_j = \mathrm{nestedDiff}(n + 1)(O_j)$ satisfying
$X_m = O_{m, 0} \cap \bigcup_j X_j$ is itself $(n + 1)$-open. -/
theorem isDiffOpen_iUnion_of_eq_inter {J : Type*} (n : ℕ) (O : J → Fin (n + 1) → Set X)
    (X_ : J → Set X) (hO_open : ∀ j k, IsOpen (O j k)) (hO_anti : ∀ j, Antitone (O j))
    (hX : ∀ j, X_ j = nestedDiff (n + 1) (O j))
    (hinter : ∀ m, X_ m = O m 0 ∩ ⋃ j, X_ j) : IsDiffOpen (n + 1) (⋃ j, X_ j) :=
  ⟨fun k ↦ ⋃ j, O j k, fun k ↦ isOpen_iUnion (fun j ↦ hO_open j k),
    fun _ _ hij _ hx ↦ let ⟨j, hj⟩ := mem_iUnion.mp hx; mem_iUnion.mpr ⟨j, hO_anti j hij hj⟩,
    nestedDiff_iUnion_of_eq_inter n O X_ hO_anti hX hinter⟩

/-- Every $(n + 1)$-open set is a finite union of $2$-open sets indexed by even elements of
`Fin (n + 1)`. -/
theorem isDiffOpen_eq_biUnion_two {n : ℕ} {W : Set X} (hW : IsDiffOpen (n + 1) W) :
    ∃ U : Fin (n + 1) → Set X, (∀ k, IsDiffOpen 2 (U k)) ∧
      W = ⋃ k ∈ {k : Fin (n + 1) | Even k.val}, U k := by
  rcases hW with ⟨O, hO_open, hO_anti, rfl⟩
  let V : Fin (n + 1) → Set X :=
    fun k ↦ if hk : k.val + 1 < n + 1 then O ⟨k.val + 1, hk⟩ else ∅
  refine ⟨fun k ↦ O k \ V k, fun k ↦ ?_, nestedDiff_eq_biUnion_even hO_anti⟩
  have hVk_open : IsOpen (V k) := by
    dsimp [V]
    split_ifs with hk
    · exact hO_open ⟨k.val + 1, hk⟩
    · exact isOpen_empty
  have hVk_sub : V k ⊆ O k := by
    dsimp [V]
    split_ifs with hk
    · exact hO_anti (Fin.mk_le_mk.mpr (Nat.le_succ k.val))
    · exact empty_subset _
  refine ⟨![O k, V k], fun j ↦ ?_, antitone_pair hVk_sub, ?_⟩
  · fin_cases j
    · exact hO_open k
    · exact hVk_open
  · simp

/-- For $n > 0$, a subset $P \subseteq X$ is a union of $2$-open sets if and only if it is a
union of $(n + 1)$-open sets. -/
theorem exists_sUnion_isDiffOpen_two_iff {n : ℕ} (hn : 0 < n) {P : Set X} :
    (∃ ℱ : Set (Set X), (∀ S ∈ ℱ, IsDiffOpen 2 S) ∧ P = ⋃₀ ℱ) ↔
      (∃ ℱ : Set (Set X), (∀ S ∈ ℱ, IsDiffOpen (n + 1) S) ∧ P = ⋃₀ ℱ) := by
  constructor
  · rintro ⟨ℱ, hℱ, rfl⟩
    exact ⟨ℱ, fun S hS ↦ (hℱ S hS).mono (Nat.succ_le_succ hn), rfl⟩
  · rintro ⟨ℱ, hℱ, rfl⟩
    choose U hU_diff hU_eq using fun S (hS : S ∈ ℱ) ↦ isDiffOpen_eq_biUnion_two (hℱ S hS)
    let 𝒢 : Set (Set X) :=
      {T : Set X | ∃ (S : Set X) (hS : S ∈ ℱ) (k : Fin (n + 1)), Even k.val ∧ T = U S hS k}
    refine ⟨𝒢, ?_, ?_⟩
    · rintro T ⟨S, hS, k, _, rfl⟩
      exact hU_diff S hS k
    · ext x
      simp only [mem_sUnion, mem_ofPred_eq, 𝒢]
      constructor
      · rintro ⟨S, hS, hxS⟩
        rw [hU_eq S hS, mem_iUnion₂] at hxS
        rcases hxS with ⟨k, hk, hxk⟩
        exact ⟨U S hS k, ⟨S, hS, k, hk, rfl⟩, hxk⟩
      · rintro ⟨T, ⟨S, hS, k, hk, rfl⟩, hxT⟩
        refine ⟨S, hS, ?_⟩
        rw [hU_eq S hS, mem_iUnion₂]
        exact ⟨k, hk, hxT⟩

end DiffHierarchy

section IndexedFamily

universe u

/-- Indexed-family version of `PaperLib.Topology.exists_sUnion_isDiffOpen_two_iff`: for $n > 0$,
$P$ is an indexed union of $2$-open sets if and only if it is an indexed union of $(n + 1)$-open
sets. -/
theorem exists_family_isDiffOpen_two_iff_exists_family_isDiffOpen {X : Type u}
    [TopologicalSpace X] {n : ℕ} (hn : 0 < n) {P : Set X} :
    (∃ (I : Type u) (F : I → Set X), (∀ i, IsDiffOpen 2 (F i)) ∧ P = ⋃ i, F i) ↔
      (∃ (I : Type u) (F : I → Set X), (∀ i, IsDiffOpen (n + 1) (F i)) ∧ P = ⋃ i, F i) := by
  constructor
  · rintro ⟨I, F, hF, rfl⟩
    exact ⟨I, F, fun i ↦ (hF i).mono (Nat.succ_le_succ hn), rfl⟩
  · rintro ⟨I, F, hF, rfl⟩
    choose U hU_diff hU_eq using fun i ↦ isDiffOpen_eq_biUnion_two (hF i)
    refine ⟨I × {k : Fin (n + 1) // Even k.val}, fun p ↦ U p.1 p.2.val,
      fun p ↦ hU_diff p.1 p.2.val, ?_⟩
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hxi⟩
      rw [hU_eq i, mem_iUnion₂] at hxi
      rcases hxi with ⟨k, hk, hxk⟩
      exact ⟨⟨i, ⟨k, hk⟩⟩, hxk⟩
    · rintro ⟨⟨i, ⟨k, hk⟩⟩, hxk⟩
      refine ⟨i, ?_⟩
      rw [hU_eq i, mem_iUnion₂]
      exact ⟨k, hk, hxk⟩

end IndexedFamily

/-! ### Separation witnesses -/

section Witnesses

/-- On $\mathbb{R}$, the open interval $(0, 1)$ is $1$-open, neither $0$-open nor $1$-closed. -/
theorem isDiffOpen_one_Ioo_not_zero :
    IsDiffOpen 1 (Ioo (0 : ℝ) 1) ∧ ¬ IsDiffOpen 0 (Ioo (0 : ℝ) 1) ∧
      ¬ IsDiffClosed 1 (Ioo (0 : ℝ) 1) := by
  refine ⟨isDiffOpen_one_iff.mpr isOpen_Ioo, fun h0 ↦ ?_, fun h1c ↦ ?_⟩
  · rw [isDiffOpen_zero_iff] at h0
    have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    rw [h0] at hmem
    exact hmem
  · rw [isDiffClosed_one_iff] at h1c
    have hmem : (0 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      rw [← h1c.closure_eq, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
      exact ⟨le_rfl, zero_le_one⟩
    exact lt_irrefl (0 : ℝ) hmem.1

/-- On $\mathbb{R}$, the closed interval $[0, 1]$ is $1$-closed, neither $0$-closed nor
$1$-open. -/
theorem isDiffClosed_one_Icc_not_open :
    IsDiffClosed 1 (Icc (0 : ℝ) 1) ∧ ¬ IsDiffClosed 0 (Icc (0 : ℝ) 1) ∧
      ¬ IsDiffOpen 1 (Icc (0 : ℝ) 1) := by
  refine ⟨isDiffClosed_one_iff.mpr isClosed_Icc, fun h0c ↦ ?_, fun h1o ↦ ?_⟩
  · rw [isDiffClosed_zero_iff] at h0c
    have hmem : (2 : ℝ) ∈ Icc (0 : ℝ) 1 := h0c ▸ mem_univ 2
    norm_num at hmem
  · rw [isDiffOpen_one_iff] at h1o
    have hmem : (0 : ℝ) ∈ interior (Icc (0 : ℝ) 1) := by
      rw [h1o.interior_eq]
      exact ⟨le_rfl, zero_le_one⟩
    rw [interior_Icc] at hmem
    exact lt_irrefl (0 : ℝ) hmem.1

/-- On $\mathbb{R}$, the half-open interval $[0, 1)$ is $2$-open, neither $1$-open nor
$1$-closed. -/
theorem isDiffOpen_two_Ico_not_one :
    IsDiffOpen 2 (Ico (0 : ℝ) 1) ∧ ¬ IsDiffOpen 1 (Ico (0 : ℝ) 1) ∧
      ¬ IsDiffClosed 1 (Ico (0 : ℝ) 1) := by
  refine ⟨isDiffOpen_two_iff_isClosedDiff.mpr isClosedDiff_Ico_zero_one_real, ?_, ?_⟩
  · rw [isDiffOpen_one_iff]
    exact isTopConstructible_Ico_zero_one.2.1
  · rw [isDiffClosed_one_iff]
    exact isTopConstructible_Ico_zero_one.2.2

/-- On $\mathbb{R}^2$, the set $\{(x, y) \mid x > 0\} \cup \{(0, 0)\}$ is $2$-closed (and hence
$3$-open), yet not $2$-open. -/
theorem isDiffClosed_two_openHalfPlane_union_origin_not_two_open :
    IsDiffClosed 2 ({p : ℝ × ℝ | 0 < p.1} ∪ {(0, 0)}) ∧
      ¬ IsDiffOpen 2 ({p : ℝ × ℝ | 0 < p.1} ∪ {(0, 0)}) := by
  refine ⟨?_, ?_⟩
  · rw [isDiffClosed_iff, isDiffOpen_two_iff_isClosedDiff, isClosedDiff_iff_isLocallyClosed]
    refine ⟨univ \ {(0, 0)}, {p : ℝ × ℝ | p.1 ≤ 0},
      isOpen_univ.sdiff isClosed_singleton, isClosed_le continuous_fst continuous_const, ?_⟩
    ext ⟨x, y⟩
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, mem_singleton_iff, mem_sdiff,
      mem_inter_iff, mem_univ, true_and]
    constructor
    · intro h
      push Not at h
      exact ⟨h.2, h.1⟩
    · rintro ⟨hne, hle⟩
      exact not_or.mpr ⟨not_lt.mpr hle, hne⟩
  · rw [isDiffOpen_two_iff_isClosedDiff]
    exact not_isClosedDiff_openHalfPlane_union_origin

/-- On $\mathbb{R}^2$, the complement of $\{(x, y) \mid x > 0\} \cup \{(0, 0)\}$ is $2$-open yet
not $2$-closed. -/
theorem isDiffOpen_two_compl_openHalfPlane_union_origin_not_two_closed :
    IsDiffOpen 2 ({p : ℝ × ℝ | 0 < p.1} ∪ {(0, 0)})ᶜ ∧
      ¬ IsDiffClosed 2 ({p : ℝ × ℝ | 0 < p.1} ∪ {(0, 0)})ᶜ := by
  have h := isDiffClosed_two_openHalfPlane_union_origin_not_two_open
  exact ⟨h.1, by simpa only [isDiffClosed_compl_iff] using h.2⟩

private lemma not_isDiffOpen_two_right_half_bounded :
    ¬ IsDiffOpen 2 (({p : ℝ × ℝ | 0 < p.1} ∪ {(0, 0)}) ∩ {p : ℝ × ℝ | p.1 < 1 / 2}) := by
  rw [isDiffOpen_two_iff_isClosedDiff, isClosedDiff_iff_isClosed_closure_sdiff]
  let S : Set (ℝ × ℝ) := ({p : ℝ × ℝ | 0 < p.1} ∪ {(0, 0)}) ∩ {p : ℝ × ℝ | p.1 < 1 / 2}
  intro hclosed
  have hsub : ({0} : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ) ⊆ closure S \ S := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [mem_singleton_iff] at hx
    subst hx
    simp only [mem_compl_iff, mem_singleton_iff] at hy
    refine ⟨closure_mono (s := Ioo (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ)) ?_ ?_, ?_⟩
    · exact fun p hp ↦ ⟨Or.inl hp.1.1, hp.1.2⟩
    · rw [closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2), closure_univ]
      exact ⟨⟨le_rfl, by norm_num⟩, trivial⟩
    · rintro ⟨(hpos | hzero), _⟩
      · exact lt_irrefl (0 : ℝ) hpos
      · exact hy (Prod.mk.inj hzero).2
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ closure (({0} : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
    rw [closure_prod_eq, (dense_compl_singleton (0 : ℝ)).closure_eq]
    exact ⟨subset_closure (mem_singleton 0), trivial⟩
  exact (hclosed.closure_subset_iff.mpr hsub h00).2 ⟨Or.inr rfl, by norm_num⟩

private lemma mixedWitness_isDiffOpen_three :
    IsDiffOpen 3
      (({p : ℝ × ℝ | 0 < p.1} ∪ {(0, 0)}) ∪ ({p : ℝ × ℝ | p.1 ≤ -1} \ {(-1, 0)})) := by
  let O : Fin 3 → Set (ℝ × ℝ) :=
    ![({(-1, 0)} : Set (ℝ × ℝ))ᶜ, {p : ℝ × ℝ | -1 < p.1} \ {(0, 0)}, {p : ℝ × ℝ | 0 < p.1}]
  refine ⟨O, fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · fin_cases j
    · exact isClosed_singleton.isOpen_compl
    · exact (isOpen_lt continuous_const continuous_fst).sdiff isClosed_singleton
    · exact isOpen_lt continuous_const continuous_fst
  · fin_cases i <;> fin_cases j
    · exact le_rfl
    · rintro ⟨x, y⟩ ⟨hx, _⟩ hneg
      dsimp [O] at hx
      rw [mem_singleton_iff] at hneg
      have h := (Prod.mk.inj hneg).1
      linarith
    · rintro ⟨x, y⟩ hx hneg
      dsimp [O] at hx
      rw [mem_singleton_iff] at hneg
      have h := (Prod.mk.inj hneg).1
      linarith
    · exact absurd hij (by decide)
    · exact le_rfl
    · rintro ⟨x, y⟩ hx
      dsimp [O] at hx ⊢
      refine ⟨?_, fun h0 ↦ ?_⟩
      · rw [mem_ofPred_eq]; linarith
      · rw [mem_singleton_iff] at h0
        have h := (Prod.mk.inj h0).1; linarith
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  · rw [nestedDiff_succ, nestedDiff_two]
    ext ⟨x, y⟩
    simp only [O, Matrix.cons_val_zero, mem_union, mem_ofPred_eq, mem_singleton_iff, mem_sdiff,
      mem_compl_iff]
    by_cases h1 : x ≤ -1
    · have hnot1 : ¬ (-1 < x) := not_lt.mpr h1
      have hnot0 : ¬ (0 < x) := fun h ↦ by linarith
      have hne0 : (x, y) ≠ (0, 0) := fun h ↦ by have := (Prod.mk.inj h).1; linarith
      simp [h1, hnot1, hnot0, hne0]
    · have hgt1 : -1 < x := lt_of_not_ge h1
      by_cases h0 : 0 < x
      · have hne1 : (x, y) ≠ (-1, 0) := fun h ↦ by have := (Prod.mk.inj h).1; linarith
        simp [h1, hgt1, h0, hne1]
      · by_cases heq0 : (x, y) = (0, 0)
        · simp [h1, h0, heq0]
        · simp [h1, hgt1, h0, heq0]

/-- On $\mathbb{R}^2$, the set
$(\{(x, y) \mid x > 0\} \cup \{(0, 0)\}) \cup (\{(x, y) \mid x \le -1\} \setminus \{(-1, 0)\})$
is $3$-open yet neither $2$-open nor $2$-closed. -/
theorem isDiffOpen_three_mixed_witness_not_two :
    let S : Set (ℝ × ℝ) :=
      ({p : ℝ × ℝ | 0 < p.1} ∪ {(0, 0)}) ∪ ({p : ℝ × ℝ | p.1 ≤ -1} \ {(-1, 0)})
    IsDiffOpen 3 S ∧ ¬ IsDiffOpen 2 S ∧ ¬ IsDiffClosed 2 S := by
  intro S
  refine ⟨mixedWitness_isDiffOpen_three, ?_, ?_⟩
  · -- Step 1: rule out `IsDiffOpen 2 S` by intersecting with `{p | -1 / 2 < p.1}`
    intro h2
    have hinter : IsDiffOpen 2 (S ∩ {p : ℝ × ℝ | -1 / 2 < p.1}) :=
      h2.inter_isOpen (isOpen_lt continuous_const continuous_fst)
    have heq : S ∩ {p : ℝ × ℝ | -1 / 2 < p.1} = {p : ℝ × ℝ | 0 < p.1} ∪ {(0, 0)} := by
      ext ⟨x, y⟩
      simp only [S, mem_inter_iff, mem_union, mem_ofPred_eq, mem_singleton_iff, mem_sdiff]
      constructor
      · rintro ⟨(hA | ⟨hx, _⟩), hlt⟩
        · exact hA
        · linarith
      · rintro (hpos | h0)
        · exact ⟨Or.inl (Or.inl hpos), by linarith⟩
        · exact ⟨Or.inl (Or.inr h0), by have := (Prod.mk.inj h0).1; linarith⟩
    rw [heq, isDiffOpen_two_iff_isClosedDiff] at hinter
    exact not_isClosedDiff_openHalfPlane_union_origin hinter
  · -- Step 2: rule out `IsDiffClosed 2 S` by cutting `Sᶜ` with `{p | p.1 < -1 / 2}` and shifting
    intro h2c
    let ψ : ℝ × ℝ ≃ₜ ℝ × ℝ :=
      { toFun := fun p ↦ (p.1 - 1, p.2)
        invFun := fun p ↦ (p.1 + 1, p.2)
        left_inv := fun p ↦ Prod.ext (sub_add_cancel p.1 1) rfl
        right_inv := fun p ↦ Prod.ext (add_sub_cancel_right p.1 1) rfl
        continuous_toFun := (continuous_fst.sub continuous_const).prodMk continuous_snd
        continuous_invFun := (continuous_fst.add continuous_const).prodMk continuous_snd }
    have hinter : IsDiffOpen 2 (ψ ⁻¹' (Sᶜ ∩ {p : ℝ × ℝ | p.1 < -1 / 2})) :=
      (h2c.inter_isOpen (isOpen_lt continuous_fst continuous_const)).preimage ψ.continuous
    have heq : ψ ⁻¹' (Sᶜ ∩ {p : ℝ × ℝ | p.1 < -1 / 2}) =
        ({p : ℝ × ℝ | 0 < p.1} ∪ {(0, 0)}) ∩ {p : ℝ × ℝ | p.1 < 1 / 2} := by
      ext ⟨x, y⟩
      simp only [ψ, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, mem_preimage, mem_inter_iff,
        mem_compl_iff, mem_union, mem_ofPred_eq, mem_singleton_iff, mem_sdiff, S]
      constructor
      · rintro ⟨hnot, hlt⟩
        refine ⟨?_, by linarith⟩
        by_contra hnotA
        apply hnot
        refine Or.inr ⟨?_, ?_⟩
        · have hxle : x ≤ 0 := by
            by_contra hxpos
            exact hnotA (Or.inl (lt_of_not_ge hxpos))
          linarith
        · intro heq1
          apply hnotA
          refine Or.inr (Prod.ext ?_ (Prod.mk.inj heq1).2)
          have := (Prod.mk.inj heq1).1; linarith
      · rintro ⟨hA, hlt⟩
        refine ⟨?_, by linarith⟩
        rintro ((hpos | heq0) | ⟨hle, hne⟩)
        · linarith
        · have := (Prod.mk.inj heq0).1; linarith
        · rcases hA with hxpos | heq0
          · linarith
          · have h0x := (Prod.mk.inj heq0).1
            exact hne (Prod.ext (by linarith) (Prod.mk.inj heq0).2)
    rw [heq] at hinter
    exact not_isDiffOpen_two_right_half_bounded hinter

/-- No level of the finite difference hierarchy contains $\mathbb{Q} \subset \mathbb{R}$. -/
theorem not_isDiffOpen_range_ratCast (n : ℕ) : ¬ IsDiffOpen n (range ((↑) : ℚ → ℝ)) :=
  fun h ↦ not_isTopConstructible_range_ratCast h.isTopConstructible

end Witnesses

end PaperLib.Topology
