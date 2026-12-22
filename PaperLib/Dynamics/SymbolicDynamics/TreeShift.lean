module

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tree-Shifts over Free Monoids, Combinatorial Ultrametric, and Finite-Type Characterizations

This module develops the topological, metric, and finite-type foundations of tree-shifts
`SymbolicDynamics.FullShift.MulSubshift A (FreeMonoid ι)` over a finite branching alphabet `ι`
and a discrete label alphabet `A`.

## Main declarations

* `SymbolicDynamics.FullShift.wordsOfLength` and `SymbolicDynamics.FullShift.wordsLt`: finite
  sets of words in `FreeMonoid ι` of exact length `n` and of length strictly less than `n`,
  together with cardinality, inductive decomposition, monotonicity, and exhaustion lemmas.
* `SymbolicDynamics.FullShift.IsPrefixClosed`: prefix-closed subsets of `FreeMonoid ι`,
  including prefix-closedness of `wordsLt ι n`.
* `SymbolicDynamics.FullShift.treeDist` and `SymbolicDynamics.FullShift.treeMetricSpace`:
  combinatorial ultrametric `2 ^ (-(n : ℤ) - 1)` on labeled trees `FreeMonoid ι → A` whose
  induced topology is definitionally equal to the product topology when `ι` is finite and `A`
  is discrete, and whose open balls of radius `2 ^ (-(n : ℤ))` coincide with cylinders on
  `wordsLt ι n`.
* `SymbolicDynamics.FullShift.mapsTo_mulShift_of_forall_of` and
  `SymbolicDynamics.FullShift.MulSubshift.ofFreeMonoidGen`: construction of tree-shifts from
  invariance under the single-letter generator shifts `mulShift (FreeMonoid.of i)`.
* `SymbolicDynamics.FullShift.restrictBlock`, `SymbolicDynamics.FullShift.blocksOfHeight`, and
  `SymbolicDynamics.FullShift.blockCylinder`: restriction of labeled trees to bounded-height
  prefixes `wordsLt ι n`, admissible blocks of height `n`, clopen block cylinders forming a
  topological basis on any tree-shift, and identification with open `treeMetricSpace` balls.
* `SymbolicDynamics.FullShift.MulSubshift.isOfFiniteType_freeMonoid_iff_exists_prefixClosed`,
  `SymbolicDynamics.FullShift.MulSubshift.isOfFiniteType_freeMonoid_iff_exists_uniformHeight`,
  and `SymbolicDynamics.FullShift.MulSubshift.isOfFiniteType_freeMonoid_iff_exists_blocksOfHeight`:
  characterizations of tree-shifts of finite type over finite alphabets via prefix-closed
  forbidden patterns, uniform-height forbidden patterns on `wordsLt ι n`, and local admissibility
  of shifted `n`-blocks in `blocksOfHeight X n`.
* `SymbolicDynamics.FullShift.goldenMeanTreeShift` and
  `SymbolicDynamics.FullShift.sunnySideUpTreeShift`: nonempty proper tree-shifts on
  `FreeMonoid Bool → Bool` witnessing both finite-type and non-finite-type tree-shifts.

## References

* Dawid Bucki, *On the stability and shadowing of tree-shifts of finite type*, arXiv:2403.04456
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set

namespace SymbolicDynamics.FullShift

/-! ### Words of bounded length and prefix-closed sets on `FreeMonoid ι` -/

section Words

/-- The finite set of all words in `FreeMonoid ι` of exact length `n`. -/
def wordsOfLength (ι : Type*) [Fintype ι] (n : ℕ) : Finset (FreeMonoid ι) :=
  (Finset.univ : Finset (Fin n → ι)).map
    ⟨fun f ↦ FreeMonoid.ofList (List.ofFn f), fun _ _ h ↦
      List.ofFn_injective (by simpa [FreeMonoid.ext_iff] using h)⟩

/-- Definitional expansion of `wordsOfLength`. -/
theorem wordsOfLength_def (ι : Type*) [Fintype ι] (n : ℕ) :
    wordsOfLength ι n =
      (Finset.univ : Finset (Fin n → ι)).map
        ⟨fun f ↦ FreeMonoid.ofList (List.ofFn f), fun _ _ h ↦
          List.ofFn_injective (by simpa [FreeMonoid.ext_iff] using h)⟩ := rfl

/-- A word belongs to `wordsOfLength ι n` if and only if its underlying list has length `n`. -/
@[simp, grind =]
theorem mem_wordsOfLength {ι : Type*} [Fintype ι] {n : ℕ} {w : FreeMonoid ι} :
    w ∈ wordsOfLength ι n ↔ w.toList.length = n := by
  simp only [wordsOfLength, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf⟩
    have hf' : FreeMonoid.ofList (List.ofFn f) = w := hf
    rw [← hf', FreeMonoid.toList_ofList, List.length_ofFn]
  · intro hw
    refine ⟨fun i ↦ w.toList.get (i.cast hw.symm), ?_⟩
    change FreeMonoid.ofList (List.ofFn fun i : Fin n ↦ w.toList.get (i.cast hw.symm)) = w
    rw [FreeMonoid.ext_iff, FreeMonoid.toList_ofList]
    exact List.ext_get (by simp [hw]) fun i hi₁ hi₂ ↦ by simp

/-- The only word of length `0` is the empty word `1`. -/
@[simp]
theorem wordsOfLength_zero (ι : Type*) [Fintype ι] :
    wordsOfLength ι 0 = {1} := by
  ext w
  simp [FreeMonoid.ext_iff]

/-- Words of length `n + 1` decompose as the disjoint union over `i : ι` of left-multiplications
`FreeMonoid.of i * ·` applied to `wordsOfLength ι n`. -/
theorem wordsOfLength_succ (ι : Type*) [Fintype ι] (n : ℕ) :
    wordsOfLength ι (n + 1) =
      Finset.univ.disjiUnion
        (fun i : ι ↦ (wordsOfLength ι n).map (mulLeftEmbedding (FreeMonoid.of i)))
        (by
          intro i _ j _ hij
          exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
            rcases Finset.mem_map.mp hw₁ with ⟨u, _, rfl⟩
            rcases Finset.mem_map.mp hw₂ with ⟨v, _, huv⟩
            have hhead : i :: u.toList = j :: v.toList := by
              simpa [FreeMonoid.ext_iff] using huv.symm
            exact hij (List.cons.inj hhead).1) := by
  ext w
  rw [mem_wordsOfLength]
  simp only [Finset.mem_disjiUnion, Finset.mem_univ, Finset.mem_map, mulLeftEmbedding_apply,
    true_and]
  constructor
  · intro hw
    cases hlist : w.toList with
    | nil => simp [hlist] at hw
    | cons i l =>
      refine ⟨i, FreeMonoid.ofList l, ?_, ?_⟩
      · rw [mem_wordsOfLength, FreeMonoid.toList_ofList]
        simpa [hlist] using hw
      · rw [FreeMonoid.ext_iff]
        simpa using hlist.symm
  · rintro ⟨i, u, hu, rfl⟩
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append, List.length_singleton,
      mem_wordsOfLength.mp hu]
    omega

/-- The number of words of length `n` over a finite alphabet `ι` equals `(Fintype.card ι) ^ n`. -/
@[simp]
theorem card_wordsOfLength (ι : Type*) [Fintype ι] (n : ℕ) :
    (wordsOfLength ι n).card = Fintype.card ι ^ n := by
  rw [wordsOfLength, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- `wordsOfLength ι n` is nonempty whenever `n = 0` or `ι` is nonempty. -/
theorem wordsOfLength_nonempty (ι : Type*) [Fintype ι] {n : ℕ} (h : n = 0 ∨ Nonempty ι) :
    (wordsOfLength ι n).Nonempty := by
  rcases h with rfl | ⟨⟨i⟩⟩
  · exact ⟨1, by simp⟩
  · exact ⟨FreeMonoid.ofList (List.replicate n i), mem_wordsOfLength.mpr (by simp)⟩

/-- The finite set of all words in `FreeMonoid ι` of length strictly less than `n`. -/
def wordsLt (ι : Type*) [Fintype ι] (n : ℕ) : Finset (FreeMonoid ι) :=
  (Finset.range n).disjiUnion (wordsOfLength ι) (by
    intro _ _ _ _ hne
    exact Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
      hne ((mem_wordsOfLength.mp hw₁).symm.trans (mem_wordsOfLength.mp hw₂)))

/-- Definitional expansion of `wordsLt`. -/
theorem wordsLt_def (ι : Type*) [Fintype ι] (n : ℕ) :
    wordsLt ι n =
      (Finset.range n).disjiUnion (wordsOfLength ι) (by
        intro _ _ _ _ hne
        exact Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
          hne ((mem_wordsOfLength.mp hw₁).symm.trans (mem_wordsOfLength.mp hw₂))) := rfl

/-- A word belongs to `wordsLt ι n` if and only if its underlying list has length `< n`. -/
@[simp, grind =]
theorem mem_wordsLt {ι : Type*} [Fintype ι] {n : ℕ} {w : FreeMonoid ι} :
    w ∈ wordsLt ι n ↔ w.toList.length < n := by
  rw [wordsLt]
  simp only [Finset.mem_disjiUnion, Finset.mem_range, mem_wordsOfLength]
  constructor
  · rintro ⟨k, hk, hw⟩
    exact hw ▸ hk
  · intro hlt
    exact ⟨w.toList.length, hlt, rfl⟩

/-- There are no words of length strictly less than `0`. -/
@[simp]
theorem wordsLt_zero (ι : Type*) [Fintype ι] : wordsLt ι 0 = ∅ := by
  ext w
  simp

/-- The empty word `1` belongs to `wordsLt ι n` for every `n > 0`. -/
theorem one_mem_wordsLt {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n) :
    (1 : FreeMonoid ι) ∈ wordsLt ι n :=
  mem_wordsLt.mpr (by simpa using hn)

/-- `wordsLt ι` is monotone with respect to `n`. -/
theorem wordsLt_mono {ι : Type*} [Fintype ι] {m n : ℕ} (h : m ≤ n) :
    wordsLt ι m ⊆ wordsLt ι n := fun _ hw ↦
  mem_wordsLt.mpr (lt_of_lt_of_le (mem_wordsLt.mp hw) h)

/-- Prepending a single letter `i : ι` shifts membership between `wordsLt ι n` and
`wordsLt ι (n + 1)`. -/
theorem of_mul_mem_wordsLt_succ {ι : Type*} [Fintype ι] {i : ι} {w : FreeMonoid ι} {n : ℕ} :
    FreeMonoid.of i * w ∈ wordsLt ι (n + 1) ↔ w ∈ wordsLt ι n := by
  rw [mem_wordsLt, mem_wordsLt, FreeMonoid.toList_mul, FreeMonoid.toList_of,
    List.length_append, List.length_singleton]
  omega

/-- Every finite set of words in `FreeMonoid ι` is contained in `wordsLt ι n` for some `n > 0`. -/
theorem exists_wordsLt_supset {ι : Type*} [Fintype ι] (U : Finset (FreeMonoid ι)) :
    ∃ n > 0, U ⊆ wordsLt ι n := by
  refine ⟨U.sup (fun w ↦ w.toList.length) + 1, Nat.succ_pos _, fun w hw ↦ ?_⟩
  rw [mem_wordsLt]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun w : FreeMonoid ι ↦ w.toList.length) hw)

/-- A subset `C` of `FreeMonoid ι` is **prefix-closed** if every left factor of a word in `C`
also belongs to `C`. -/
def IsPrefixClosed {ι : Type*} (C : Set (FreeMonoid ι)) : Prop :=
  ∀ ⦃w u v : FreeMonoid ι⦄, w ∈ C → u * v = w → u ∈ C

/-- Definitional expansion of `IsPrefixClosed`. -/
theorem isPrefixClosed_def {ι : Type*} (C : Set (FreeMonoid ι)) :
    IsPrefixClosed C = (∀ ⦃w u v : FreeMonoid ι⦄, w ∈ C → u * v = w → u ∈ C) := rfl

/-- Characterization of `IsPrefixClosed C` via left-factorization of elements of `C`. -/
@[simp, grind =]
theorem isPrefixClosed_iff {ι : Type*} {C : Set (FreeMonoid ι)} :
    IsPrefixClosed C ↔ ∀ ⦃w u v : FreeMonoid ι⦄, w ∈ C → u * v = w → u ∈ C := Iff.rfl

/-- Every bounded-length word set `wordsLt ι n` is prefix-closed. -/
theorem isPrefixClosed_wordsLt (ι : Type*) [Fintype ι] (n : ℕ) :
    IsPrefixClosed (wordsLt ι n : Set (FreeMonoid ι)) := by
  intro w u v hw huv
  rw [Finset.mem_coe, mem_wordsLt] at hw ⊢
  have hlen : u.toList.length + v.toList.length = w.toList.length := by
    simpa using congrArg (fun x : FreeMonoid ι ↦ x.toList.length) huv
  omega

end Words

/-! ### Combinatorial ultrametric on labeled trees `FreeMonoid ι → A` -/

section TreeMetric

/-- Combinatorial ultrametric distance on labeled trees `FreeMonoid ι → A`: `0` when `s = t`,
and `(2 : ℝ) ^ (-(n : ℤ) - 1)` when `n` is the minimal length of a word `w` with `s w ≠ t w`. -/
def treeDist {ι A : Type*} (s t : FreeMonoid ι → A) : ℝ :=
  @dite ℝ (s = t) (Classical.propDecidable _) (fun _ ↦ 0) fun h ↦
    (2 : ℝ) ^ (-(@Nat.find (fun n ↦ ∃ w : FreeMonoid ι, w.toList.length = n ∧ s w ≠ t w)
      (Classical.decPred _) (by
        obtain ⟨w, hw⟩ := Function.ne_iff.mp h
        exact ⟨w.toList.length, w, rfl, hw⟩) : ℤ) - 1)

/-- Definitional expansion of `treeDist`. -/
theorem treeDist_def {ι A : Type*} (s t : FreeMonoid ι → A) :
    treeDist s t =
      @dite ℝ (s = t) (Classical.propDecidable _) (fun _ ↦ 0) fun h ↦
        (2 : ℝ) ^ (-(@Nat.find (fun n ↦ ∃ w : FreeMonoid ι, w.toList.length = n ∧ s w ≠ t w)
          (Classical.decPred _) (by
            obtain ⟨w, hw⟩ := Function.ne_iff.mp h
            exact ⟨w.toList.length, w, rfl, hw⟩) : ℤ) - 1) := rfl

/-- The distance from a labeled tree to itself is `0`. -/
@[simp]
theorem treeDist_self {ι A : Type*} (s : FreeMonoid ι → A) : treeDist s s = 0 := by
  rw [treeDist_def, dite_eq_left rfl]

/-- `treeDist` is always nonnegative. -/
theorem treeDist_nonneg {ι A : Type*} (s t : FreeMonoid ι → A) : 0 ≤ treeDist s t := by
  by_cases h : s = t
  · subst h
    simp
  · rw [treeDist_def, dite_eq_right h]
    exact zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _

/-- `treeDist` vanishes if and only if the two labeled trees are equal. -/
@[simp]
theorem treeDist_eq_zero {ι A : Type*} {s t : FreeMonoid ι → A} :
    treeDist s t = 0 ↔ s = t := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ treeDist_self s⟩
  by_contra hne
  rw [treeDist_def, dite_eq_right hne] at h0
  exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne' h0

/-- `treeDist` is symmetric. -/
theorem treeDist_comm {ι A : Type*} (s t : FreeMonoid ι → A) :
    treeDist s t = treeDist t s := by
  classical
  by_cases h : s = t
  · subst h
    rfl
  · have h' : t ≠ s := Ne.symm h
    rw [treeDist_def, dite_eq_right h, treeDist_def, dite_eq_right h']
    have hfind :
        @Nat.find (fun k ↦ ∃ w : FreeMonoid ι, w.toList.length = k ∧ s w ≠ t w)
          (Classical.decPred _) (by
            obtain ⟨u, hu⟩ := Function.ne_iff.mp h
            exact ⟨u.toList.length, u, rfl, hu⟩) =
        @Nat.find (fun k ↦ ∃ w : FreeMonoid ι, w.toList.length = k ∧ t w ≠ s w)
          (Classical.decPred _) (by
            obtain ⟨u, hu⟩ := Function.ne_iff.mp h'
            exact ⟨u.toList.length, u, rfl, hu⟩) := by
      refine le_antisymm ?_ ?_
      · obtain ⟨w, hw, hne⟩ := Nat.find_spec (p := fun k ↦
          ∃ w : FreeMonoid ι, w.toList.length = k ∧ t w ≠ s w) (by
            obtain ⟨u, hu⟩ := Function.ne_iff.mp h'
            exact ⟨u.toList.length, u, rfl, hu⟩)
        exact Nat.find_le (p := fun k ↦
          ∃ w : FreeMonoid ι, w.toList.length = k ∧ s w ≠ t w) ⟨w, hw, Ne.symm hne⟩
      · obtain ⟨w, hw, hne⟩ := Nat.find_spec (p := fun k ↦
          ∃ w : FreeMonoid ι, w.toList.length = k ∧ s w ≠ t w) (by
            obtain ⟨u, hu⟩ := Function.ne_iff.mp h
            exact ⟨u.toList.length, u, rfl, hu⟩)
        exact Nat.find_le (p := fun k ↦
          ∃ w : FreeMonoid ι, w.toList.length = k ∧ t w ≠ s w) ⟨w, hw, Ne.symm hne⟩
    rw [hfind]

/-- Exact value of `treeDist s t` when `n` is the minimal length of a word at which `s` and `t`
differ. -/
theorem treeDist_eq_of_firstDiff {ι A : Type*} {s t : FreeMonoid ι → A} {n : ℕ}
    {w : FreeMonoid ι} (hw : w.toList.length = n) (hne : s w ≠ t w)
    (hmin : ∀ u : FreeMonoid ι, u.toList.length < n → s u = t u) :
    treeDist s t = (2 : ℝ) ^ (-(n : ℤ) - 1) := by
  classical
  have hst : s ≠ t := fun h ↦ hne (congrFun h w)
  rw [treeDist_def, dite_eq_right hst]
  have hfind :
      @Nat.find (fun k ↦ ∃ u : FreeMonoid ι, u.toList.length = k ∧ s u ≠ t u)
        (Classical.decPred _) (by
          obtain ⟨u, hu⟩ := Function.ne_iff.mp hst
          exact ⟨u.toList.length, u, rfl, hu⟩) = n := by
    apply le_antisymm
    · exact Nat.find_le ⟨w, hw, hne⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨u, hu_len, hu_ne⟩ := Nat.find_spec (p := fun k ↦
        ∃ u : FreeMonoid ι, u.toList.length = k ∧ s u ≠ t u) _
      exact hu_ne (hmin u (hu_len ▸ hlt))
  rw [hfind]

/-- Characterization of `treeDist s t < 2 ^ (-(n : ℤ))` by agreement on all words of length
`< n`. -/
theorem treeDist_lt_two_zpow_neg_iff {ι A : Type*} {s t : FreeMonoid ι → A} {n : ℕ} :
    treeDist s t < (2 : ℝ) ^ (-(n : ℤ)) ↔
      ∀ w : FreeMonoid ι, w.toList.length < n → s w = t w := by
  classical
  by_cases h : s = t
  · subst h
    simp only [treeDist_self, implies_true, iff_true]
    exact zpow_pos (by norm_num : (0 : ℝ) < 2) _
  · rw [treeDist_def, dite_eq_right h, zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
    set m : ℕ :=
      @Nat.find (fun k ↦ ∃ u : FreeMonoid ι, u.toList.length = k ∧ s u ≠ t u)
        (Classical.decPred _) (by
          obtain ⟨u, hu⟩ := Function.ne_iff.mp h
          exact ⟨u.toList.length, u, rfl, hu⟩)
    have hle_iff : (-(m : ℤ) - 1 < -(n : ℤ)) ↔ n ≤ m := by omega
    rw [hle_iff]
    constructor
    · intro hnm w hw
      by_contra hw_ne
      have hmlt : m < n := lt_of_le_of_lt (Nat.find_le ⟨w, rfl, hw_ne⟩) hw
      omega
    · intro hag
      by_contra hlt
      push Not at hlt
      obtain ⟨w, hw_len, hw_ne⟩ := Nat.find_spec (p := fun k ↦
        ∃ u : FreeMonoid ι, u.toList.length = k ∧ s u ≠ t u) _
      exact hw_ne (hag w (hw_len ▸ hlt))

/-- Finite-alphabet variant of `treeDist_lt_two_zpow_neg_iff` phrased via `wordsLt ι n`. -/
theorem treeDist_lt_two_zpow_neg_iff_wordsLt {ι A : Type*} [Fintype ι]
    {s t : FreeMonoid ι → A} {n : ℕ} :
    treeDist s t < (2 : ℝ) ^ (-(n : ℤ)) ↔ ∀ w ∈ wordsLt ι n, s w = t w := by
  rw [treeDist_lt_two_zpow_neg_iff]
  simp only [mem_wordsLt]

/-- Strong (ultrametric) triangle inequality for `treeDist`. -/
theorem treeDist_ultrametric {ι A : Type*} (s t u : FreeMonoid ι → A) :
    treeDist s u ≤ max (treeDist s t) (treeDist t u) := by
  classical
  by_cases hsu : s = u
  · subst hsu
    rw [treeDist_self]
    exact le_max_of_le_left (treeDist_nonneg s t)
  by_cases hst : s = t
  · subst hst
    exact le_max_right _ _
  by_cases htu : t = u
  · subst htu
    exact le_max_left _ _
  rw [treeDist_def, dite_eq_right hsu, treeDist_def, dite_eq_right hst,
    treeDist_def, dite_eq_right htu]
  set nsu : ℕ :=
    @Nat.find (fun k ↦ ∃ w : FreeMonoid ι, w.toList.length = k ∧ s w ≠ u w)
      (Classical.decPred _) _
  set nst : ℕ :=
    @Nat.find (fun k ↦ ∃ w : FreeMonoid ι, w.toList.length = k ∧ s w ≠ t w)
      (Classical.decPred _) _
  set ntu : ℕ :=
    @Nat.find (fun k ↦ ∃ w : FreeMonoid ι, w.toList.length = k ∧ t w ≠ u w)
      (Classical.decPred _) _
  have hmin : min nst ntu ≤ nsu := by
    by_contra hlt
    push Not at hlt
    obtain ⟨w, hw_len, hw_ne⟩ := Nat.find_spec (p := fun k ↦
      ∃ w : FreeMonoid ι, w.toList.length = k ∧ s w ≠ u w) _
    have h1 : s w = t w := by
      by_contra hne
      have hle : nst ≤ w.toList.length := Nat.find_le ⟨w, rfl, hne⟩
      omega
    have h2 : t w = u w := by
      by_contra hne
      have hle : ntu ≤ w.toList.length := Nat.find_le ⟨w, rfl, hne⟩
      omega
    exact hw_ne (h1.trans h2)
  rcases min_le_iff.mp hmin with hle | hle
  · refine le_max_of_le_left ?_
    rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
    omega
  · refine le_max_of_le_right ?_
    rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
    omega

/-- Triangle inequality for `treeDist`. -/
theorem treeDist_triangle {ι A : Type*} (s t u : FreeMonoid ι → A) :
    treeDist s u ≤ treeDist s t + treeDist t u :=
  (treeDist_ultrametric s t u).trans
    (max_le_add_of_nonneg (treeDist_nonneg s t) (treeDist_nonneg t u))

/-- Over a finite branching alphabet `ι` and discrete label alphabet `A`, a set of labeled trees
is open in the product topology if and only if it is open for `treeDist`. -/
theorem isOpen_iff_treeDist {ι A : Type*} [Finite ι] [TopologicalSpace A]
    [DiscreteTopology A] (U : Set (FreeMonoid ι → A)) :
    IsOpen U ↔ ∀ s ∈ U, ∃ ε > 0, ∀ t, treeDist s t < ε → t ∈ U := by
  let _ := Fintype.ofFinite ι
  constructor
  · intro hU s hs
    obtain ⟨V, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem hU.isClosed_compl
      (by simpa using hs)
    obtain ⟨n, _, hVn⟩ := exists_wordsLt_supset V
    refine ⟨(2 : ℝ) ^ (-(n : ℤ)), zpow_pos (by norm_num : (0 : ℝ) < 2) _, fun t ht ↦ ?_⟩
    have hcyl : t ∈ cylinder V s := fun w hw ↦
      (treeDist_lt_two_zpow_neg_iff_wordsLt.mp ht w (hVn hw)).symm
    by_contra htU
    exact hdisj.le_bot ⟨hcyl, htU⟩
  · intro h
    rw [isOpen_iff_forall_mem_open]
    intro s hs
    obtain ⟨ε, hε, hsε⟩ := h s hs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    refine ⟨cylinder (wordsLt ι n) s, fun t ht ↦ hsε t ?_, isOpen_cylinder _ _, fun _ _ ↦ rfl⟩
    have ht' : treeDist s t < (2 : ℝ) ^ (-(n : ℤ)) :=
      treeDist_lt_two_zpow_neg_iff_wordsLt.mpr fun w hw ↦ (ht w hw).symm
    exact ht'.trans (hpow ▸ hn)

/-- Combinatorial ultrametric `MetricSpace` structure on labeled trees `FreeMonoid ι → A` over a
finite branching alphabet `ι` and a discrete label alphabet `A`, constructed via
`MetricSpace.replaceTopology` so that its distance is `treeDist` and its underlying topology is
definitionally the product topology `Pi.topologicalSpace`. Not registered as a global instance. -/
@[instance_reducible]
noncomputable def treeMetricSpace (ι A : Type*) [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] : MetricSpace (FreeMonoid ι → A) :=
  let m : MetricSpace (FreeMonoid ι → A) :=
    MetricSpace.ofDistTopology treeDist treeDist_self treeDist_comm treeDist_triangle
      isOpen_iff_treeDist fun _ _ h ↦ treeDist_eq_zero.mp h
  m.replaceTopology rfl

/-- The distance function of `treeMetricSpace ι A` is definitionally `treeDist`. -/
theorem treeMetricSpace_dist_eq {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] (s t : FreeMonoid ι → A) :
    @dist _ (treeMetricSpace ι A).toDist s t = treeDist s t := rfl

/-- The underlying uniform space topology of `treeMetricSpace ι A` is definitionally
`Pi.topologicalSpace`. -/
theorem treeMetricSpace_toTopologicalSpace (ι A : Type*) [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] :
    (treeMetricSpace ι A).toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := rfl

section TreeMetricBalls

variable {ι A : Type*} [Fintype ι] [TopologicalSpace A] [DiscreteTopology A]

attribute [local instance] treeMetricSpace

/-- Under `treeMetricSpace ι A`, the open ball of radius `2 ^ (-(n : ℤ))` around `s` equals the
cylinder `cylinder (wordsLt ι n) s`. -/
theorem treeMetricSpace_ball_two_zpow_neg (s : FreeMonoid ι → A) (n : ℕ) :
    Metric.ball s ((2 : ℝ) ^ (-(n : ℤ))) = cylinder (wordsLt ι n) s := by
  ext t
  simp only [Metric.mem_ball, mem_cylinder]
  change treeDist t s < (2 : ℝ) ^ (-(n : ℤ)) ↔ ∀ w ∈ wordsLt ι n, t w = s w
  exact treeDist_lt_two_zpow_neg_iff_wordsLt

end TreeMetricBalls

end TreeMetric

/-! ### Generator invariance, blocks, and block cylinders on tree-shifts -/

section GeneratorInvariance

/-- On `FreeMonoid ι`, invariance of a configuration set `S` under the single-letter generator
shifts `mulShift (FreeMonoid.of i)` implies invariance under `mulShift w` for all words `w`. -/
theorem mapsTo_mulShift_of_forall_of {ι A : Type*} {S : Set (FreeMonoid ι → A)}
    (h : ∀ i : ι, MapsTo (mulShift (FreeMonoid.of i)) S S) :
    ∀ w : FreeMonoid ι, MapsTo (mulShift w) S S := by
  intro w
  rcases w with ⟨l⟩
  induction l with
  | nil =>
    intro x hx
    simpa [FreeMonoid.ofList_nil] using hx
  | cons i l ih =>
    intro x hx
    rw [FreeMonoid.ofList_cons, mulShift_mul]
    exact ih (h i hx)

/-- Construct a tree-shift `MulSubshift A (FreeMonoid ι)` from a closed set invariant under every
generator shift `mulShift (FreeMonoid.of i)`. -/
def MulSubshift.ofFreeMonoidGen {ι A : Type*} [TopologicalSpace A]
    (carrier : Set (FreeMonoid ι → A)) (isClosed : IsClosed carrier)
    (mapsTo_of : ∀ i : ι, MapsTo (mulShift (FreeMonoid.of i)) carrier carrier) :
    MulSubshift A (FreeMonoid ι) where
  carrier := carrier
  isClosed := isClosed
  mapsTo := mapsTo_mulShift_of_forall_of mapsTo_of

/-- Definitional expansion of `MulSubshift.ofFreeMonoidGen`. -/
theorem MulSubshift.ofFreeMonoidGen_def {ι A : Type*} [TopologicalSpace A]
    (carrier : Set (FreeMonoid ι → A)) (isClosed : IsClosed carrier)
    (mapsTo_of : ∀ i : ι, MapsTo (mulShift (FreeMonoid.of i)) carrier carrier) :
    MulSubshift.ofFreeMonoidGen carrier isClosed mapsTo_of =
      ⟨carrier, isClosed, mapsTo_mulShift_of_forall_of mapsTo_of⟩ := rfl

/-- The underlying configuration set of `MulSubshift.ofFreeMonoidGen` is `carrier`. -/
@[simp, norm_cast]
theorem MulSubshift.coe_ofFreeMonoidGen {ι A : Type*} [TopologicalSpace A]
    (carrier : Set (FreeMonoid ι → A)) (isClosed : IsClosed carrier)
    (mapsTo_of : ∀ i : ι, MapsTo (mulShift (FreeMonoid.of i)) carrier carrier) :
    ((MulSubshift.ofFreeMonoidGen carrier isClosed mapsTo_of : MulSubshift A (FreeMonoid ι)) :
      Set (FreeMonoid ι → A)) = carrier := rfl

/-- Membership in `MulSubshift.ofFreeMonoidGen` coincides with membership in `carrier`. -/
@[simp, grind =]
theorem MulSubshift.mem_ofFreeMonoidGen_iff {ι A : Type*} [TopologicalSpace A]
    {carrier : Set (FreeMonoid ι → A)} {isClosed : IsClosed carrier}
    {mapsTo_of : ∀ i : ι, MapsTo (mulShift (FreeMonoid.of i)) carrier carrier}
    {t : FreeMonoid ι → A} :
    t ∈ MulSubshift.ofFreeMonoidGen carrier isClosed mapsTo_of ↔ t ∈ carrier := Iff.rfl

end GeneratorInvariance

section BlocksAndCylinders

/-- Restriction of a labeled tree `t : FreeMonoid ι → A` to the bounded-height prefix
`wordsLt ι n`. -/
def restrictBlock {ι A : Type*} [Fintype ι] (n : ℕ) (t : FreeMonoid ι → A) :
    wordsLt ι n → A :=
  fun w ↦ t w.val

/-- Definitional expansion of `restrictBlock`. -/
theorem restrictBlock_def {ι A : Type*} [Fintype ι] (n : ℕ) (t : FreeMonoid ι → A) :
    restrictBlock n t = fun w : wordsLt ι n ↦ t w.val := rfl

/-- Coordinate evaluation of `restrictBlock`. -/
@[simp, grind =]
theorem restrictBlock_apply {ι A : Type*} [Fintype ι] (n : ℕ) (t : FreeMonoid ι → A)
    (w : wordsLt ι n) : restrictBlock n t w = t w.val := rfl

/-- The set of admissible height-`n` blocks appearing at the root of configurations in a
tree-shift `X`. -/
def blocksOfHeight {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    (X : MulSubshift A (FreeMonoid ι)) (n : ℕ) : Set (wordsLt ι n → A) :=
  {b | ∃ t ∈ X, restrictBlock n t = b}

/-- Definitional expansion of `blocksOfHeight`. -/
theorem blocksOfHeight_def {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    (X : MulSubshift A (FreeMonoid ι)) (n : ℕ) :
    blocksOfHeight X n = {b | ∃ t ∈ X, restrictBlock n t = b} := rfl

/-- A height-`n` block belongs to `blocksOfHeight X n` iff it is the `restrictBlock n` of some
`t ∈ X`. -/
@[simp, grind =]
theorem mem_blocksOfHeight_iff {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    {X : MulSubshift A (FreeMonoid ι)} {n : ℕ} {b : wordsLt ι n → A} :
    b ∈ blocksOfHeight X n ↔ ∃ t ∈ X, restrictBlock n t = b := Iff.rfl

/-- The cylinder inside a tree-shift `X` consisting of all configurations whose root height-`n`
block equals `b`. -/
def blockCylinder {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    (X : MulSubshift A (FreeMonoid ι)) {n : ℕ} (b : wordsLt ι n → A) : Set X :=
  {t : X | restrictBlock n t.val = b}

/-- Definitional expansion of `blockCylinder`. -/
theorem blockCylinder_def {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    (X : MulSubshift A (FreeMonoid ι)) {n : ℕ} (b : wordsLt ι n → A) :
    blockCylinder X b = {t : X | restrictBlock n t.val = b} := rfl

/-- Membership in `blockCylinder X b` holds iff `restrictBlock n t.1 = b`. -/
@[simp, grind =]
theorem mem_blockCylinder_iff {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    {X : MulSubshift A (FreeMonoid ι)} {n : ℕ} {b : wordsLt ι n → A} {t : X} :
    t ∈ blockCylinder X b ↔ restrictBlock n t.val = b := Iff.rfl

private theorem blockCylinder_eq_preimage_cylinder {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    (X : MulSubshift A (FreeMonoid ι)) {n : ℕ} {b : wordsLt ι n → A} {t : X}
    (ht : restrictBlock n t.val = b) :
    blockCylinder X b = Subtype.val ⁻¹' cylinder (wordsLt ι n) t.val := by
  ext s
  simp only [mem_blockCylinder_iff, mem_preimage, mem_cylinder, ← ht]
  constructor
  · intro h w hw
    exact congrFun h ⟨w, hw⟩
  · intro h
    funext w
    exact h w.val w.property

/-- Every block cylinder in a tree-shift over a discrete alphabet is open. -/
theorem isOpen_blockCylinder {ι A : Type*} [Fintype ι] [TopologicalSpace A] [DiscreteTopology A]
    (X : MulSubshift A (FreeMonoid ι)) {n : ℕ} (b : wordsLt ι n → A) :
    IsOpen (blockCylinder X b) := by
  rcases (blockCylinder X b).eq_empty_or_nonempty with hemp | ⟨t, ht⟩
  · rw [hemp]
    exact isOpen_empty
  · rw [blockCylinder_eq_preimage_cylinder X ht]
    exact (isOpen_cylinder (wordsLt ι n) t.val).preimage continuous_subtypeVal

/-- Every block cylinder in a tree-shift over a `T1Space` alphabet is closed. -/
theorem isClosed_blockCylinder {ι A : Type*} [Fintype ι] [TopologicalSpace A] [T1Space A]
    (X : MulSubshift A (FreeMonoid ι)) {n : ℕ} (b : wordsLt ι n → A) :
    IsClosed (blockCylinder X b) := by
  rcases (blockCylinder X b).eq_empty_or_nonempty with hemp | ⟨t, ht⟩
  · rw [hemp]
    exact isClosed_empty
  · rw [blockCylinder_eq_preimage_cylinder X ht]
    exact (isClosed_cylinder (wordsLt ι n) t.val).preimage continuous_subtypeVal

/-- Every block cylinder in a tree-shift over a discrete alphabet is clopen. -/
theorem isClopen_blockCylinder {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] (X : MulSubshift A (FreeMonoid ι)) {n : ℕ} (b : wordsLt ι n → A) :
    IsClopen (blockCylinder X b) :=
  ⟨isClosed_blockCylinder X b, isOpen_blockCylinder X b⟩

/-- Admissible positive-height block cylinders form a topological basis for any tree-shift `X`
over a finite branching alphabet `ι` and discrete label alphabet `A`. -/
theorem isTopologicalBasis_blockCylinder {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] (X : MulSubshift A (FreeMonoid ι)) :
    TopologicalSpace.IsTopologicalBasis
      {blockCylinder X b | (n : ℕ) (_ : 0 < n) (b : wordsLt ι n → A)
        (_ : b ∈ blocksOfHeight X n)} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨n, _, b, _, rfl⟩
    exact isOpen_blockCylinder X b
  · intro t U ht hU
    rw [isOpen_induced_iff] at hU
    rcases hU with ⟨V, hV, rfl⟩
    obtain ⟨W, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem hV.isClosed_compl
      (by simpa using ht)
    obtain ⟨n, hn, hWn⟩ := exists_wordsLt_supset W
    refine ⟨blockCylinder X (restrictBlock n t.val),
      ⟨n, hn, restrictBlock n t.val, ⟨t.val, t.property, rfl⟩, rfl⟩, rfl, fun s hs ↦ ?_⟩
    rw [blockCylinder_eq_preimage_cylinder X rfl] at hs
    have hsW : s.val ∈ cylinder W t.val := fun w hw ↦ hs w (hWn hw)
    by_contra hsV
    exact hdisj.le_bot ⟨hsW, hsV⟩

/-- A subset `U` of a tree-shift `X` is open if and only if every `t ∈ U` admits a block cylinder
of height `n > N` around `t` contained in `U`. -/
theorem isOpen_iff_forall_exists_blockCylinder_gt {ι A : Type*} [Fintype ι] [TopologicalSpace A]
    [DiscreteTopology A] (X : MulSubshift A (FreeMonoid ι)) (N : ℕ) (U : Set X) :
    IsOpen U ↔ ∀ t ∈ U, ∃ n > N, blockCylinder X (restrictBlock n t.val) ⊆ U := by
  constructor
  · intro hU t ht
    rw [isOpen_induced_iff] at hU
    rcases hU with ⟨V, hV, rfl⟩
    obtain ⟨W, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem hV.isClosed_compl
      (by simpa using ht)
    obtain ⟨m, _, hWm⟩ := exists_wordsLt_supset W
    let n : ℕ := max m (N + 1)
    refine ⟨n, by omega, fun s hs ↦ ?_⟩
    rw [blockCylinder_eq_preimage_cylinder X rfl] at hs
    have hsW : s.val ∈ cylinder W t.val := fun w hw ↦
      hs w (wordsLt_mono (le_max_left m (N + 1)) (hWm hw))
    by_contra hsV
    exact hdisj.le_bot ⟨hsW, hsV⟩
  · intro h
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    obtain ⟨n, _, hnU⟩ := h t ht
    exact ⟨blockCylinder X (restrictBlock n t.val), hnU, isOpen_blockCylinder X _, rfl⟩

section BlockCylinderBalls

variable {ι A : Type*} [Fintype ι] [TopologicalSpace A] [DiscreteTopology A]

attribute [local instance] treeMetricSpace

/-- Under `treeMetricSpace ι A`, if `t : X` has root height-`n` block `b`, then `blockCylinder X b`
coincides with the open metric ball of radius `2 ^ (-(n : ℤ))` around `t` in `X`. -/
theorem blockCylinder_eq_ball (X : MulSubshift A (FreeMonoid ι)) {n : ℕ}
    {b : wordsLt ι n → A} {t : X} (ht : restrictBlock n t.val = b) :
    blockCylinder X b = Metric.ball t ((2 : ℝ) ^ (-(n : ℤ))) := by
  ext s
  rw [blockCylinder_eq_preimage_cylinder X ht, mem_preimage,
    ← treeMetricSpace_ball_two_zpow_neg t.val n]
  rfl

end BlockCylinderBalls

end BlocksAndCylinders

/-! ### Finite-type characterizations of tree-shifts -/

section FiniteTypeCharacterizations

/-- Helper: over a finite alphabet and left-cancellative monoid, any subshift admitting a finite
window `W` is presented by a finite set of forbidden patterns all having support equal to `W`. -/
private theorem MulSubshift.exists_finset_support_eq_of_hasWindow
    {A G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    [Monoid G] [IsLeftCancelMul G]
    {X : MulSubshift A G} {W : Finset G} (hW : X.HasWindow W) :
    ∃ F : Finset (Pattern A G), (∀ p ∈ F, p.support = W) ∧
      X = MulSubshift.ofForbidden (↑F : Set (Pattern A G)) := by
  rcases hW with ⟨F₀, hF₀W, hXF₀⟩
  let S : Set (Pattern A G) :=
    {p : Pattern A G | p.support = W ∧ p ∉ LanguageOn (X : Set (G → A)) W}
  have hS_fin : S.Finite := (finite_setOfPred_pattern_support_eq W).subset fun _ hp ↦ hp.1
  refine ⟨hS_fin.toFinset, fun p hp ↦ (hS_fin.mem_toFinset.mp hp).1, ?_⟩
  ext x
  rw [MulSubshift.mem_ofForbidden_iff, Set.Finite.coe_toFinset]
  constructor
  · intro hx p ⟨hpsup, hpnot⟩ g hoc
    refine hpnot ⟨mulShift g x, X.mapsTo g hx, ?_⟩
    rw [← hpsup]
    exact Pattern.fromConfig_mulShift_eq_iff_mulOccursInAt.mpr hoc
  · intro hx
    rw [hXF₀, MulSubshift.mem_ofForbidden_iff]
    intro q hq g hoc
    let p : Pattern A G := Pattern.fromConfig (mulShift g x) W
    have hp_occ : p.mulOccursInAt x g := by
      rw [← Pattern.fromConfig_mulShift_eq_iff_mulOccursInAt, Pattern.fromConfig_support]
    have hp_lang : p ∈ LanguageOn (X : Set (G → A)) W := by
      by_contra hpnot
      exact hx p ⟨Pattern.fromConfig_support _ _, hpnot⟩ g hp_occ
    rcases hp_lang with ⟨y, hyX, hyp⟩
    have hyX' : y ∈ MulSubshift.ofForbidden F₀ := hXF₀ ▸ hyX
    rw [MulSubshift.mem_ofForbidden_iff] at hyX'
    refine hyX' q hq 1 (Pattern.mulOccursInAt_iff.mpr fun u hu ↦ ?_)
    have huW : u ∈ W := hF₀W q hq hu
    have hcfg := congrArg (fun r : Pattern A G ↦ r.config u) hyp
    rw [Pattern.fromConfig_config_of_mem y W huW,
      Pattern.fromConfig_config_of_mem (mulShift g x) W huW, mulShift_apply] at hcfg
    rw [one_mul, hcfg]
    exact Pattern.mulOccursInAt_iff.mp hoc u hu

/-- Over a finite discrete alphabet `A`, a tree-shift `X : MulSubshift A (FreeMonoid ι)` is of
finite type if and only if it is presented by a finite set of forbidden patterns whose supports
are prefix-closed. -/
theorem MulSubshift.isOfFiniteType_freeMonoid_iff_exists_prefixClosed
    {ι A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    {X : MulSubshift A (FreeMonoid ι)} :
    X.IsOfFiniteType ↔
      ∃ F : Finset (Pattern A (FreeMonoid ι)),
        (∀ p ∈ F, IsPrefixClosed (↑p.support : Set (FreeMonoid ι))) ∧
          X = MulSubshift.ofForbidden (↑F : Set (Pattern A (FreeMonoid ι))) := by
  constructor
  · intro hX
    classical
    obtain ⟨W, hW⟩ := hX.exists_hasWindow
    let W' : Finset (FreeMonoid ι) :=
      W.biUnion fun w ↦
        (Finset.range (w.toList.length + 1)).image fun k ↦ FreeMonoid.ofList (w.toList.take k)
    have hWW' : W ⊆ W' := fun w hw ↦ by
      refine Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr ?_⟩
      exact ⟨w.toList.length, Finset.mem_range.mpr (Nat.lt_succ_self _), by simp⟩
    have hpc : IsPrefixClosed (↑W' : Set (FreeMonoid ι)) := by
      intro w u v hw huv
      rw [Finset.mem_coe] at hw ⊢
      rcases Finset.mem_biUnion.mp hw with ⟨w₀, hw₀W, hwk⟩
      rcases Finset.mem_image.mp hwk with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      refine Finset.mem_biUnion.mpr ⟨w₀, hw₀W, Finset.mem_image.mpr ?_⟩
      have hlist : u.toList ++ v.toList = w₀.toList.take k := by
        simpa [FreeMonoid.ext_iff] using huv
      have hlen : u.toList.length ≤ k := by
        have := congrArg List.length hlist
        simp only [List.length_append, List.length_take] at this
        omega
      refine ⟨u.toList.length, Finset.mem_range.mpr (lt_of_le_of_lt hlen hk), ?_⟩
      rw [FreeMonoid.ext_iff, FreeMonoid.toList_ofList]
      have htake := congrArg (List.take u.toList.length) hlist
      rw [List.take_left, List.take_take, Nat.min_eq_left hlen] at htake
      exact htake.symm
    obtain ⟨F, hFsup, hXF⟩ :=
      MulSubshift.exists_finset_support_eq_of_hasWindow (hW.mono hWW')
    exact ⟨F, fun p hp ↦ (hFsup p hp) ▸ hpc, hXF⟩
  · rintro ⟨F, _, hXF⟩
    exact ⟨F, hXF⟩

/-- Over a finite branching alphabet `ι` and finite discrete label alphabet `A`, a tree-shift
`X : MulSubshift A (FreeMonoid ι)` is of finite type if and only if there exists `n > 0` and a
finite set of forbidden patterns all supported on `wordsLt ι n` presenting `X`. -/
theorem MulSubshift.isOfFiniteType_freeMonoid_iff_exists_uniformHeight
    {ι A : Type*} [Fintype ι] [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    {X : MulSubshift A (FreeMonoid ι)} :
    X.IsOfFiniteType ↔
      ∃ n > 0, ∃ F : Finset (Pattern A (FreeMonoid ι)),
        (∀ p ∈ F, p.support = wordsLt ι n) ∧
          X = MulSubshift.ofForbidden (↑F : Set (Pattern A (FreeMonoid ι))) := by
  constructor
  · intro hX
    obtain ⟨W, hW⟩ := hX.exists_hasWindow
    obtain ⟨n, hn, hWn⟩ := exists_wordsLt_supset W
    obtain ⟨F, hFsup, hXF⟩ := MulSubshift.exists_finset_support_eq_of_hasWindow (hW.mono hWn)
    exact ⟨n, hn, F, hFsup, hXF⟩
  · rintro ⟨_, _, F, _, hXF⟩
    exact ⟨F, hXF⟩

/-- Over a finite branching alphabet `ι` and finite discrete label alphabet `A`, a tree-shift
`X : MulSubshift A (FreeMonoid ι)` is of finite type if and only if there exists `n > 0` such
that membership `t ∈ X` is determined by whether every shifted height-`n` block
`restrictBlock n (mulShift w t)` belongs to `blocksOfHeight X n`. -/
theorem MulSubshift.isOfFiniteType_freeMonoid_iff_exists_blocksOfHeight
    {ι A : Type*} [Fintype ι] [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    {X : MulSubshift A (FreeMonoid ι)} :
    X.IsOfFiniteType ↔
      ∃ n > 0, ∀ t : FreeMonoid ι → A,
        t ∈ X ↔ ∀ w : FreeMonoid ι, restrictBlock n (mulShift w t) ∈ blocksOfHeight X n := by
  constructor
  · intro hX
    obtain ⟨n, hn, F, hFsup, hXF⟩ :=
      MulSubshift.isOfFiniteType_freeMonoid_iff_exists_uniformHeight.mp hX
    refine ⟨n, hn, fun t ↦ ⟨fun ht w ↦ ⟨mulShift w t, X.mapsTo w ht, rfl⟩, fun hall ↦ ?_⟩⟩
    rw [hXF, MulSubshift.mem_ofForbidden_iff]
    intro p hp w hoc
    obtain ⟨s, hsX, hsb⟩ := hall w
    have hsX' : s ∈ MulSubshift.ofForbidden (↑F : Set (Pattern A (FreeMonoid ι))) := hXF ▸ hsX
    rw [MulSubshift.mem_ofForbidden_iff] at hsX'
    refine hsX' p hp 1 (Pattern.mulOccursInAt_iff.mpr fun u hu ↦ ?_)
    have huLt : u ∈ wordsLt ι n := hFsup p (Finset.mem_coe.mp hp) ▸ hu
    have hsu : s u = t (w * u) := by
      simpa using congrFun hsb ⟨u, huLt⟩
    rw [one_mul, hsu]
    exact Pattern.mulOccursInAt_iff.mp hoc u hu
  · rintro ⟨n, _, hchar⟩
    let S : Set (Pattern A (FreeMonoid ι)) :=
      {p : Pattern A (FreeMonoid ι) |
        p.support = wordsLt ι n ∧ p ∉ LanguageOn (X : Set (FreeMonoid ι → A)) (wordsLt ι n)}
    have hS_fin : S.Finite :=
      (finite_setOfPred_pattern_support_eq (wordsLt ι n)).subset fun _ hp ↦ hp.1
    refine ⟨hS_fin.toFinset, ?_⟩
    ext t
    rw [MulSubshift.mem_ofForbidden_iff, Set.Finite.coe_toFinset]
    constructor
    · intro ht p ⟨hpsup, hpnot⟩ w hoc
      refine hpnot ⟨mulShift w t, X.mapsTo w ht, ?_⟩
      rw [← hpsup]
      exact Pattern.fromConfig_mulShift_eq_iff_mulOccursInAt.mpr hoc
    · intro ht
      rw [hchar t]
      intro w
      let p : Pattern A (FreeMonoid ι) := Pattern.fromConfig (mulShift w t) (wordsLt ι n)
      have hp_occ : p.mulOccursInAt t w := by
        rw [← Pattern.fromConfig_mulShift_eq_iff_mulOccursInAt, Pattern.fromConfig_support]
      have hp_lang : p ∈ LanguageOn (X : Set (FreeMonoid ι → A)) (wordsLt ι n) := by
        by_contra hpnot
        exact ht p ⟨Pattern.fromConfig_support _ _, hpnot⟩ w hp_occ
      rcases hp_lang with ⟨s, hsX, hsp⟩
      refine ⟨s, hsX, ?_⟩
      funext u
      have hcfg := congrArg (fun r : Pattern A (FreeMonoid ι) ↦ r.config u.val) hsp
      rw [Pattern.fromConfig_config_of_mem s (wordsLt ι n) u.property,
        Pattern.fromConfig_config_of_mem (mulShift w t) (wordsLt ι n) u.property] at hcfg
      exact hcfg

end FiniteTypeCharacterizations

/-! ### Positive and negative tree-shift witnesses on `FreeMonoid Bool → Bool` -/

section TreeShiftWitnesses

/-- The forbidden parent-child pattern in direction `i : Bool` on `{1, FreeMonoid.of i}`,
assigning `true` to both `1` and `FreeMonoid.of i`. -/
def goldenMeanTreePattern (i : Bool) : Pattern Bool (FreeMonoid Bool) where
  config w := decide (w.toList = [] ∨ w.toList = [i])
  support := Finset.cons 1 {FreeMonoid.of i} (by simp)
  condition w hw := by
    have hw' : ¬ (w.toList = [] ∨ w.toList = [i]) := by
      simpa [FreeMonoid.ext_iff] using hw
    exact decide_eq_false hw'

/-- Definitional expansion of `goldenMeanTreePattern`. -/
theorem goldenMeanTreePattern_def (i : Bool) :
    goldenMeanTreePattern i =
      ⟨fun w ↦ decide (w.toList = [] ∨ w.toList = [i]),
        Finset.cons 1 {FreeMonoid.of i} (by simp),
        (goldenMeanTreePattern i).condition⟩ := rfl

/-- The support of `goldenMeanTreePattern i` consists of `1` and `FreeMonoid.of i`. -/
@[simp, grind =]
theorem goldenMeanTreePattern_support (i : Bool) :
    (goldenMeanTreePattern i).support =
      Finset.cons (1 : FreeMonoid Bool) {FreeMonoid.of i} (by simp) := rfl

/-- Coordinatewise values of `goldenMeanTreePattern i`. -/
@[simp, grind =]
theorem goldenMeanTreePattern_config (i : Bool) (w : FreeMonoid Bool) :
    (goldenMeanTreePattern i).config w = decide (w.toList = [] ∨ w.toList = [i]) := rfl

/-- The **golden-mean tree-shift** on `FreeMonoid Bool → Bool`, consisting of all binary labeled
trees with no adjacent parent-child pair both labeled `true`. -/
def goldenMeanTreeShift : MulSubshift Bool (FreeMonoid Bool) :=
  MulSubshift.ofForbidden {goldenMeanTreePattern false, goldenMeanTreePattern true}

/-- Definitional expansion of `goldenMeanTreeShift`. -/
theorem goldenMeanTreeShift_def :
    goldenMeanTreeShift =
      MulSubshift.ofForbidden {goldenMeanTreePattern false, goldenMeanTreePattern true} := rfl

/-- A binary labeled tree lies in `goldenMeanTreeShift` iff no vertex and child are both
labeled `true`. -/
@[simp, grind =]
theorem mem_goldenMeanTreeShift_iff {t : FreeMonoid Bool → Bool} :
    t ∈ goldenMeanTreeShift ↔
      ∀ (w : FreeMonoid Bool) (i : Bool), ¬ (t w = true ∧ t (w * FreeMonoid.of i) = true) := by
  rw [goldenMeanTreeShift_def, MulSubshift.mem_ofForbidden_iff]
  constructor
  · intro h w i ⟨hw, hwi⟩
    have hoc : (goldenMeanTreePattern i).mulOccursInAt t w := by
      rw [Pattern.mulOccursInAt_iff]
      intro u hu
      rw [goldenMeanTreePattern_support, Finset.mem_cons, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · simp [hw]
      · simp [hwi]
    exact h (goldenMeanTreePattern i) (by cases i <;> simp) w hoc
  · intro h p hp w hoc
    rcases hp with rfl | rfl
    · refine h w false ⟨?_, ?_⟩
      · simpa using (Pattern.mulOccursInAt_iff.mp hoc 1 (by simp))
      · simpa using (Pattern.mulOccursInAt_iff.mp hoc (FreeMonoid.of false) (by simp))
    · refine h w true ⟨?_, ?_⟩
      · simpa using (Pattern.mulOccursInAt_iff.mp hoc 1 (by simp))
      · simpa using (Pattern.mulOccursInAt_iff.mp hoc (FreeMonoid.of true) (by simp))

/-- The alternating-depth tree (`true` at even depth, `false` at odd depth) lies in
`goldenMeanTreeShift`. -/
theorem alternating_mem_goldenMeanTreeShift :
    (fun w : FreeMonoid Bool ↦ decide (w.toList.length % 2 = 0)) ∈ goldenMeanTreeShift := by
  rw [mem_goldenMeanTreeShift_iff]
  intro w i ⟨h0, h1⟩
  have hw0 : w.toList.length % 2 = 0 := of_decide_eq_true h0
  have hw1 : (w.toList.length + 1) % 2 = 0 := by
    simpa using of_decide_eq_true h1
  omega

/-- `goldenMeanTreeShift` is strictly larger than `⊥`. -/
theorem bot_lt_goldenMeanTreeShift : ⊥ < goldenMeanTreeShift :=
  bot_lt_iff_ne_bot.mpr <| MulSubshift.coe_nonempty.mp ⟨_, alternating_mem_goldenMeanTreeShift⟩

/-- `goldenMeanTreeShift` is strictly contained in `⊤`. -/
theorem goldenMeanTreeShift_lt_top : goldenMeanTreeShift < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  have hmem : (fun _ : FreeMonoid Bool ↦ true) ∈ goldenMeanTreeShift := by
    rw [htop]
    exact MulSubshift.mem_top _
  exact mem_goldenMeanTreeShift_iff.mp hmem 1 false ⟨rfl, rfl⟩

/-- `goldenMeanTreeShift` is a tree-shift of finite type. -/
theorem goldenMeanTreeShift_isOfFiniteType : goldenMeanTreeShift.IsOfFiniteType := by
  classical
  refine ⟨{goldenMeanTreePattern false, goldenMeanTreePattern true}, ?_⟩
  simp [goldenMeanTreeShift]

/-- Positive witness: there exists a nonempty proper tree-shift on `FreeMonoid Bool → Bool` of
finite type. -/
theorem exists_proper_treeShift_isOfFiniteType :
    ∃ X : MulSubshift Bool (FreeMonoid Bool), ⊥ < X ∧ X < ⊤ ∧ X.IsOfFiniteType :=
  ⟨goldenMeanTreeShift, bot_lt_goldenMeanTreeShift, goldenMeanTreeShift_lt_top,
    goldenMeanTreeShift_isOfFiniteType⟩

/-- The **sunny-side-up tree-shift** on `FreeMonoid Bool → Bool`, consisting of all binary labeled
trees with at most one vertex labeled `true`. -/
def sunnySideUpTreeShift : MulSubshift Bool (FreeMonoid Bool) :=
  MulSubshift.ofFreeMonoidGen
    {t : FreeMonoid Bool → Bool |
      ∀ u v : FreeMonoid Bool, u ≠ v → ¬ (t u = true ∧ t v = true)}
    (by
      have heq :
          {t : FreeMonoid Bool → Bool |
            ∀ u v : FreeMonoid Bool, u ≠ v → ¬ (t u = true ∧ t v = true)} =
          ⋂ (u : FreeMonoid Bool) (v : FreeMonoid Bool) (_ : u ≠ v),
            ({t : FreeMonoid Bool → Bool | t u = true} ∩
              {t : FreeMonoid Bool → Bool | t v = true})ᶜ := by
        ext t
        simp only [Set.mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_inter_iff]
      rw [heq]
      refine isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ?_
      have hu : IsOpen ((fun t : FreeMonoid Bool → Bool ↦ t u) ⁻¹' ({true} : Set Bool)) :=
        (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply u)
      have hv : IsOpen ((fun t : FreeMonoid Bool → Bool ↦ t v) ⁻¹' ({true} : Set Bool)) :=
        (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply v)
      exact (hu.inter hv).isClosed_compl)
    (fun i t ht u v huv htrue ↦
      ht (FreeMonoid.of i * u) (FreeMonoid.of i * v) (fun h ↦ huv (mul_left_cancel h)) htrue)

/-- Definitional expansion of the carrier of `sunnySideUpTreeShift`. -/
theorem sunnySideUpTreeShift_def :
    (sunnySideUpTreeShift : Set (FreeMonoid Bool → Bool)) =
      {t : FreeMonoid Bool → Bool |
        ∀ u v : FreeMonoid Bool, u ≠ v → ¬ (t u = true ∧ t v = true)} := rfl

/-- A binary labeled tree lies in `sunnySideUpTreeShift` iff it has at most one `true` vertex. -/
@[simp, grind =]
theorem mem_sunnySideUpTreeShift_iff {t : FreeMonoid Bool → Bool} :
    t ∈ sunnySideUpTreeShift ↔
      ∀ u v : FreeMonoid Bool, u ≠ v → ¬ (t u = true ∧ t v = true) := Iff.rfl

/-- Every tree with a single `true` at `w₀` belongs to `sunnySideUpTreeShift`. -/
theorem single_true_mem_sunnySideUpTreeShift (w₀ : FreeMonoid Bool) :
    (fun w : FreeMonoid Bool ↦ decide (w.toList = w₀.toList)) ∈ sunnySideUpTreeShift := by
  rw [mem_sunnySideUpTreeShift_iff]
  intro u v huv ⟨hu, hv⟩
  have h1 : u = w₀ := FreeMonoid.ext (of_decide_eq_true hu)
  have h2 : v = w₀ := FreeMonoid.ext (of_decide_eq_true hv)
  exact huv (h1.trans h2.symm)

/-- The all-`false` tree belongs to `sunnySideUpTreeShift`. -/
theorem const_false_mem_sunnySideUpTreeShift :
    (fun _ : FreeMonoid Bool ↦ false) ∈ sunnySideUpTreeShift := by
  rw [mem_sunnySideUpTreeShift_iff]
  intro _ _ _ ⟨h, _⟩
  exact Bool.false_ne_true h

/-- The all-`true` tree does not belong to `sunnySideUpTreeShift`. -/
theorem const_true_notMem_sunnySideUpTreeShift :
    (fun _ : FreeMonoid Bool ↦ true) ∉ sunnySideUpTreeShift := by
  rw [mem_sunnySideUpTreeShift_iff]
  intro h
  exact h 1 (FreeMonoid.of false) (FreeMonoid.one_ne_of false) ⟨rfl, rfl⟩

/-- `sunnySideUpTreeShift` is strictly larger than `⊥`. -/
theorem bot_lt_sunnySideUpTreeShift : ⊥ < sunnySideUpTreeShift :=
  bot_lt_iff_ne_bot.mpr <| MulSubshift.coe_nonempty.mp ⟨_, single_true_mem_sunnySideUpTreeShift 1⟩

/-- `sunnySideUpTreeShift` is strictly contained in `⊤`. -/
theorem sunnySideUpTreeShift_lt_top : sunnySideUpTreeShift < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ const_true_notMem_sunnySideUpTreeShift ?_
  rw [htop]
  exact MulSubshift.mem_top _

/-- `sunnySideUpTreeShift` is **not** a tree-shift of finite type. -/
theorem not_sunnySideUpTreeShift_isOfFiniteType : ¬ sunnySideUpTreeShift.IsOfFiniteType := by
  rw [MulSubshift.isOfFiniteType_freeMonoid_iff_exists_blocksOfHeight]
  rintro ⟨n, hn, hchar⟩
  let w₀ : FreeMonoid Bool := FreeMonoid.ofList (List.replicate n false)
  have hw₀_len : w₀.toList.length = n := by simp [w₀]
  have hw₀_ne : w₀ ≠ 1 := fun h ↦ by
    have : n = 0 := by simpa [hw₀_len] using congrArg (fun x : FreeMonoid Bool ↦ x.toList.length) h
    omega
  let t : FreeMonoid Bool → Bool := fun w ↦ decide (w.toList = [] ∨ w.toList = w₀.toList)
  have ht_notMem : t ∉ sunnySideUpTreeShift := by
    rw [mem_sunnySideUpTreeShift_iff]
    intro ht
    refine ht 1 w₀ hw₀_ne.symm ⟨?_, ?_⟩
    · simp [t]
    · simp [t]
  have ht_blocks : ∀ w : FreeMonoid Bool,
      restrictBlock n (mulShift w t) ∈ blocksOfHeight sunnySideUpTreeShift n := by
    intro w
    by_cases hw1 : w = 1
    · subst hw1
      refine ⟨fun u ↦ decide (u.toList = (1 : FreeMonoid Bool).toList),
        single_true_mem_sunnySideUpTreeShift 1, ?_⟩
      funext u
      have hu_ne : u.val.toList ≠ w₀.toList := fun h ↦ by
        have hlt : u.val.toList.length < n := mem_wordsLt.mp u.property
        rw [h, hw₀_len] at hlt
        exact lt_irrefl _ hlt
      simp [t, hu_ne]
    · have hw_pos : 0 < w.toList.length := by
        cases hlist : w.toList with
        | nil => exact (hw1 (FreeMonoid.ext hlist)).elim
        | cons _ _ => exact Nat.succ_pos _
      have hwu_ne_one : ∀ u : FreeMonoid Bool, (w * u).toList ≠ [] := fun u h ↦ by
        have hlen : w.toList.length + u.toList.length = 0 := by
          simpa using congrArg List.length h
        omega
      by_cases hex : ∃ u₀ : FreeMonoid Bool, w * u₀ = w₀
      · rcases hex with ⟨u₀, hu₀⟩
        refine ⟨fun u ↦ decide (u.toList = u₀.toList),
          single_true_mem_sunnySideUpTreeShift u₀, ?_⟩
        funext u
        simp only [restrictBlock_apply, mulShift_apply, t, hwu_ne_one u.val, false_or]
        congr 1
        refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · exact congrArg FreeMonoid.toList ((congrArg (w * ·) (FreeMonoid.ext h)).trans hu₀)
        · have heq : w * u.val = w * u₀ := (FreeMonoid.ext h).trans hu₀.symm
          exact congrArg FreeMonoid.toList (mul_left_cancel heq)
      · refine ⟨fun _ ↦ false, const_false_mem_sunnySideUpTreeShift, ?_⟩
        funext u
        have hne : (w * u.val).toList ≠ w₀.toList := fun h ↦ hex ⟨u.val, FreeMonoid.ext h⟩
        simp only [restrictBlock_apply, mulShift_apply, t]
        exact (decide_eq_false (not_or.mpr ⟨hwu_ne_one u.val, hne⟩)).symm
  exact ht_notMem ((hchar t).mpr ht_blocks)

/-- Negative witness: there exists a nonempty proper tree-shift on `FreeMonoid Bool → Bool` that
is not of finite type. -/
theorem exists_proper_treeShift_not_isOfFiniteType :
    ∃ X : MulSubshift Bool (FreeMonoid Bool), ⊥ < X ∧ X < ⊤ ∧ ¬ X.IsOfFiniteType :=
  ⟨sunnySideUpTreeShift, bot_lt_sunnySideUpTreeShift, sunnySideUpTreeShift_lt_top,
    not_sunnySideUpTreeShift_isOfFiniteType⟩

end TreeShiftWitnesses

end SymbolicDynamics.FullShift
