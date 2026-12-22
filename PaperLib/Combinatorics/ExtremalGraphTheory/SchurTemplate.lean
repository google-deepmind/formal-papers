module

public import PaperLib.Combinatorics.Additive.SumFree
public import PaperLib.Combinatorics.ExtremalGraphTheory.SchurNumbers

/-!
# Sum-Free Interval Partitions, Difference Edge Labelings, and Shifted Schur Templates

This module develops the sum-free interval-partition formulation `Nat.schurPartitionNumber` of
Schur numbers alongside `Nat.schurNumber`, constructs explicit triangle-free difference edge
labelings on complete graphs, proves the unconditional width-`10` shifted template recurrence
`10 * schurPartitionNumber k + 2 ≤ schurPartitionNumber (k + 2)`, and states the canonical
five-color template recurrence hypothesis `Nat.AgeronSchurFiveStepHypothesis`:

1. **Sum-free interval partitions and partition Schur numbers**: `Nat.IsSumFreePartition n k C`
   packages a `k`-tuple of pairwise disjoint sum-free subsets `C i ⊆ ℕ` whose union is
   `Finset.Icc 1 n`. We prove `[1, n]` admits a sum-free `k`-partition if and only if
   `n < Nat.schurNumber k`, deduce `BddAbove` and `IsGreatest` for `Nat.schurPartitionNumber k`,
   and establish `Nat.schurPartitionNumber k = Nat.schurNumber k - 1` along with exact values at
   `k = 0, 1, 2` and Schur's recurrence
   `3 * schurPartitionNumber k + 1 ≤ schurPartitionNumber (k + 1)`.
2. **Modular sum-free pullbacks and difference edge labelings**: pulling back a sum-free subset of
   `ZMod M` along `(↑) : ℕ → ZMod M` yields a sum-free subset of `ℕ`, and labeling each edge
   `{u, v}` of `K_{n + 1}` by `c |u - v|` yields a triangle-free edge labeling whenever the color
   classes of `c` on `Finset.Icc 1 n` are sum-free, giving
   `schurPartitionNumber k + 2 ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin k ↦ 3)`.
3. **Width-`10` shifted Schur template recurrence**: given any sum-free `k`-partition of
   `Finset.Icc 1 n`, expanding each class along `{10 * x + d | d ∈ {-7, -6, -1, 0, 1}}` and
   adjoining two residue-structured sum-free classes on `{1, ..., 10 * n + 2}` produces an explicit
   sum-free `(k + 2)`-partition of `Finset.Icc 1 (10 * n + 2)`, proving
   `10 * schurPartitionNumber k + 2 ≤ schurPartitionNumber (k + 2)` under standard Lean axioms.
4. **Five-step Schur template hypothesis**: `Nat.AgeronSchurFiveStepHypothesis` records the
   width-`380` five-color template bound `∀ k, 380 * schurPartitionNumber k + 148 ≤
   schurPartitionNumber (k + 5)` from the preprint of Ageron, Casteras, Pellerin, Portella, Rimmel,
   and Tomasik (`arXiv:2112.03175`).

## Main declarations

- `Nat.IsSumFreePartition`, `Nat.isSumFreePartition_def`, `Nat.isSumFreePartition_iff`,
  `Nat.isSumFreePartition_zero`, `Nat.IsSumFreePartition.subset_Icc`,
  `Nat.IsSumFreePartition.restrict`
- `Nat.exists_isSumFreePartition_iff_lt_schurNumber`, `Nat.schurPartitionNumber`,
  `Nat.schurPartitionNumber_def`, `Nat.bddAbove_setOf_exists_isSumFreePartition`,
  `Nat.isGreatest_schurPartitionNumber`, `Nat.schurPartitionNumber_eq_schurNumber_sub_one`,
  `Nat.schurNumber_eq_schurPartitionNumber_add_one`, `Nat.le_schurPartitionNumber_iff`
- `Nat.schurPartitionNumber_zero`, `Nat.schurPartitionNumber_one`,
  `Nat.schurPartitionNumber_two`, `Nat.three_mul_schurPartitionNumber_add_one_le`,
  `Nat.exists_nontrivial_isSumFreePartition_witnesses`
- `Set.IsSumFree.natCast_preimage_inter`
- `SimpleGraph.differenceEdgeLabeling`, `SimpleGraph.differenceEdgeLabeling_get`,
  `SimpleGraph.cliqueFree_three_labelGraph_differenceEdgeLabeling`,
  `SimpleGraph.schurPartitionNumber_add_two_le_multicolorCliqueRamsey_three`
- `Nat.shiftedTenClass`, `Nat.shiftedTenAuxFirst`, `Nat.shiftedTenAuxSecond`,
  `Nat.shiftedTenPartition`, `Nat.IsSumFreePartition.shiftedTenPartition`,
  `Nat.ten_mul_schurPartitionNumber_add_two_le`, `Nat.ten_mul_schurNumber_sub_seven_le`
- `Nat.AgeronSchurFiveStepHypothesis`, `Nat.ageronSchurFiveStepHypothesis_def`,
  `Nat.ageronSchurFiveStepHypothesis_iff`
-/

public section

namespace Nat

/-! ### 1. Sum-Free Interval Partitions and Partition Schur Numbers -/

section PartitionDefs

/-- `Nat.IsSumFreePartition n k C` states that `C : Fin k → Set ℕ` is a pairwise disjoint family of
sum-free subsets of `ℕ` whose union equals `{1, ..., n}`. -/
def IsSumFreePartition (n k : ℕ) (C : Fin k → Set ℕ) : Prop :=
  Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
    (⋃ i, C i) = (Finset.Icc 1 n : Set ℕ) ∧
    ∀ i, Set.IsSumFree (C i)

/-- Definitional equality for `Nat.IsSumFreePartition`. -/
lemma isSumFreePartition_def (n k : ℕ) (C : Fin k → Set ℕ) :
    IsSumFreePartition n k C =
      (Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
        (⋃ i, C i) = (Finset.Icc 1 n : Set ℕ) ∧
        ∀ i, Set.IsSumFree (C i)) := by rfl

/-- Logical characterization of `Nat.IsSumFreePartition`. -/
@[simp, grind =]
lemma isSumFreePartition_iff {n k : ℕ} {C : Fin k → Set ℕ} :
    IsSumFreePartition n k C ↔
      Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
        (⋃ i, C i) = (Finset.Icc 1 n : Set ℕ) ∧
        ∀ i, Set.IsSumFree (C i) := by rfl

/-- At `n = 0`, the empty family `fun _ ↦ ∅` forms a sum-free `k`-partition of `[1, 0] = ∅` for
every `k : ℕ`. -/
theorem isSumFreePartition_zero (k : ℕ) : IsSumFreePartition 0 k (fun _ ↦ ∅) := by
  refine ⟨fun _ _ _ ↦ disjoint_bot_left, ?_, fun _ ↦ Set.isSumFree_empty⟩
  simp

/-- Every class of a sum-free `k`-partition of `{1, ..., n}` is contained in `{1, ..., n}`. -/
theorem IsSumFreePartition.subset_Icc {n k : ℕ} {C : Fin k → Set ℕ}
    (h : IsSumFreePartition n k C) (i : Fin k) :
    C i ⊆ (Finset.Icc 1 n : Set ℕ) := by
  rw [← h.2.1]
  exact Set.subset_iUnion C i

/-- Restricting a sum-free `k`-partition of `{1, ..., n}` to `{1, ..., m}` (`m ≤ n`) yields a
sum-free `k`-partition of `{1, ..., m}`. -/
theorem IsSumFreePartition.restrict {m n k : ℕ} {C : Fin k → Set ℕ}
    (h : IsSumFreePartition n k C) (hmn : m ≤ n) :
    IsSumFreePartition m k (fun i ↦ C i ∩ (Finset.Icc 1 m : Set ℕ)) := by
  refine ⟨fun i j hij ↦ (h.1 hij).mono Set.inter_subset_left Set.inter_subset_left, ?_,
    fun i ↦ (h.2.2 i).mono Set.inter_subset_left⟩
  rw [← Set.iUnion_inter, h.2.1]
  ext x
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_Icc]
  omega

/-- `{1, ..., n}` admits a sum-free `k`-partition if and only if `n < Nat.schurNumber k`. -/
theorem exists_isSumFreePartition_iff_lt_schurNumber {n k : ℕ} :
    (∃ C : Fin k → Set ℕ, IsSumFreePartition n k C) ↔ n < schurNumber k := by
  classical
  have hschur_pos : 0 < schurNumber k := (isSchurRamsey_iff.mp (isSchurRamsey_schurNumber k)).1
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨fun _ ↦ hschur_pos, fun _ ↦ ⟨fun _ ↦ ∅, isSumFreePartition_zero k⟩⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  rcases eq_or_ne k 0 with rfl | hk
  · rw [schurNumber_zero]
    refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun hlt ↦ by omega⟩
    have h1 : (1 : ℕ) ∈ (Finset.Icc 1 n : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hn_pos⟩)
    rw [← hC.2.1] at h1
    simp at h1
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  rw [lt_schurNumber_iff, isSchurRamsey_iff]
  push Not
  refine ⟨fun ⟨C, hdisj, hunion, hsf⟩ _ ↦ ?_, fun hnot ↦ ?_⟩
  · let c : ℕ → Fin k := fun x ↦
      if hx : x ∈ (Finset.Icc 1 n : Set ℕ) then
        (Set.mem_iUnion.mp (hunion ▸ hx)).choose
      else ⟨0, hk_pos⟩
    have hc_mem : ∀ {x : ℕ}, x ∈ Finset.Icc 1 n → x ∈ C (c x) := by
      intro x hx
      have hx' : x ∈ (Finset.Icc 1 n : Set ℕ) := hx
      simpa only [c, hx', ↓reduceDIte] using (Set.mem_iUnion.mp (hunion ▸ hx')).choose_spec
    refine ⟨c, fun x y z hx hy hz hsum hcxy hcyz ↦ ?_⟩
    have hxC : x ∈ C (c x) := hc_mem hx
    have hyC : y ∈ C (c x) := hcxy ▸ hc_mem hy
    have hzC : z ∈ C (c x) := (hcxy.trans hcyz) ▸ hc_mem hz
    exact hsf (c x) hxC hyC (hsum ▸ hzC)
  · obtain ⟨c, hc⟩ := hnot hn_pos
    refine ⟨fun i ↦ {x ∈ (Finset.Icc 1 n : Set ℕ) | c x = i}, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      rintro x ⟨_, rfl⟩ ⟨_, hxj⟩
      exact hij hxj
    · ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨c x, hx, rfl⟩⟩
    · intro i a ⟨ha, hai⟩ b ⟨hb, hbi⟩ ⟨hab, habi⟩
      exact hc a b (a + b) ha hb hab rfl (hai.trans hbi.symm) (hbi.trans habi.symm)

/-- The `k`-color partition Schur number `S(k)`: the largest `n : ℕ` for which `{1, ..., n}` can be
partitioned into `k` sum-free sets. -/
noncomputable def schurPartitionNumber (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ C : Fin k → Set ℕ, IsSumFreePartition n k C}

/-- Definitional equality for `Nat.schurPartitionNumber`. -/
lemma schurPartitionNumber_def (k : ℕ) :
    schurPartitionNumber k =
      sSup {n : ℕ | ∃ C : Fin k → Set ℕ, IsSumFreePartition n k C} := by rfl

/-- The set of lengths `n` admitting a sum-free `k`-partition is bounded above. -/
theorem bddAbove_setOf_exists_isSumFreePartition (k : ℕ) :
    BddAbove {n : ℕ | ∃ C : Fin k → Set ℕ, IsSumFreePartition n k C} := by
  refine ⟨schurNumber k, fun n hn ↦ ?_⟩
  exact le_of_lt (exists_isSumFreePartition_iff_lt_schurNumber.mp hn)

/-- `schurNumber k - 1` is the greatest integer `n` for which `{1, ..., n}` admits a sum-free
`k`-partition. -/
theorem isGreatest_schurNumber_sub_one (k : ℕ) :
    IsGreatest {n : ℕ | ∃ C : Fin k → Set ℕ, IsSumFreePartition n k C} (schurNumber k - 1) := by
  have hpos : 0 < schurNumber k := (isSchurRamsey_iff.mp (isSchurRamsey_schurNumber k)).1
  refine ⟨exists_isSumFreePartition_iff_lt_schurNumber.mpr (by omega), fun n hn ↦ ?_⟩
  have hlt := exists_isSumFreePartition_iff_lt_schurNumber.mp hn
  omega

/-- Bridge between the partition Schur number `S(k)` and the Ramsey-threshold Schur number
`Nat.schurNumber k`: `schurPartitionNumber k = schurNumber k - 1`. -/
theorem schurPartitionNumber_eq_schurNumber_sub_one (k : ℕ) :
    schurPartitionNumber k = schurNumber k - 1 :=
  IsGreatest.csSup_eq (isGreatest_schurNumber_sub_one k)

/-- Inverse bridge: `schurNumber k = schurPartitionNumber k + 1` for every `k : ℕ`. -/
theorem schurNumber_eq_schurPartitionNumber_add_one (k : ℕ) :
    schurNumber k = schurPartitionNumber k + 1 := by
  have hpos : 0 < schurNumber k := (isSchurRamsey_iff.mp (isSchurRamsey_schurNumber k)).1
  rw [schurPartitionNumber_eq_schurNumber_sub_one]
  omega

/-- `Nat.schurPartitionNumber k` is the greatest element of
`{n : ℕ | ∃ C : Fin k → Set ℕ, IsSumFreePartition n k C}`. -/
theorem isGreatest_schurPartitionNumber (k : ℕ) :
    IsGreatest {n : ℕ | ∃ C : Fin k → Set ℕ, IsSumFreePartition n k C}
      (schurPartitionNumber k) := by
  rw [schurPartitionNumber_eq_schurNumber_sub_one]
  exact isGreatest_schurNumber_sub_one k

/-- Threshold characterization: `n ≤ schurPartitionNumber k` if and only if `{1, ..., n}` admits a
sum-free `k`-partition. -/
@[simp, grind =]
theorem le_schurPartitionNumber_iff {n k : ℕ} :
    n ≤ schurPartitionNumber k ↔ ∃ C : Fin k → Set ℕ, IsSumFreePartition n k C := by
  rw [schurPartitionNumber_eq_schurNumber_sub_one, exists_isSumFreePartition_iff_lt_schurNumber]
  have hpos : 0 < schurNumber k := (isSchurRamsey_iff.mp (isSchurRamsey_schurNumber k)).1
  omega

/-- Zero-color partition Schur number: `schurPartitionNumber 0 = 0`. -/
@[simp, grind =]
theorem schurPartitionNumber_zero : schurPartitionNumber 0 = 0 := by
  rw [schurPartitionNumber_eq_schurNumber_sub_one, schurNumber_zero]

/-- One-color partition Schur number: `schurPartitionNumber 1 = 1`. -/
@[simp, grind =]
theorem schurPartitionNumber_one : schurPartitionNumber 1 = 1 := by
  rw [schurPartitionNumber_eq_schurNumber_sub_one, schurNumber_one]

/-- Two-color partition Schur number: `schurPartitionNumber 2 = 4`. -/
@[simp, grind =]
theorem schurPartitionNumber_two : schurPartitionNumber 2 = 4 := by
  rw [schurPartitionNumber_eq_schurNumber_sub_one, schurNumber_two]

/-- **Schur's recurrence in partition form**: `3 * schurPartitionNumber k + 1 ≤
schurPartitionNumber (k + 1)` for every `k : ℕ`. -/
theorem three_mul_schurPartitionNumber_add_one_le (k : ℕ) :
    3 * schurPartitionNumber k + 1 ≤ schurPartitionNumber (k + 1) := by
  have hstep := three_mul_schurNumber_sub_one_le (r := k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hstep
  have h1 := schurNumber_eq_schurPartitionNumber_add_one k
  have h2 := schurNumber_eq_schurPartitionNumber_add_one (k + 1)
  omega

/-- Positive and negative witnesses separating `Nat.IsSumFreePartition` at `k = 2`: `{1, ..., 4}`
admits a sum-free `2`-partition whereas `{1, ..., 5}` does not. -/
theorem exists_nontrivial_isSumFreePartition_witnesses :
    (∃ C : Fin 2 → Set ℕ, IsSumFreePartition 4 2 C) ∧
      ¬ (∃ C : Fin 2 → Set ℕ, IsSumFreePartition 5 2 C) := by
  rw [← le_schurPartitionNumber_iff, ← le_schurPartitionNumber_iff, schurPartitionNumber_two]
  omega

end PartitionDefs

end Nat

/-! ### 2. Modular Sum-Free Pullbacks and Difference Edge Labelings -/

namespace Set

/-- If `S ⊆ ZMod M` is sum-free in `ZMod M`, then for any `T : Set ℕ`, the pullback
`T ∩ ((↑) : ℕ → ZMod M) ⁻¹' S` is sum-free in `ℕ`. -/
theorem IsSumFree.natCast_preimage_inter {M : ℕ} {S : Set (ZMod M)} (hS : Set.IsSumFree S)
    (T : Set ℕ) :
    Set.IsSumFree (T ∩ ((↑) : ℕ → ZMod M) ⁻¹' S) :=
  (hS.preimage (Nat.castAddMonoidHom (ZMod M))).mono Set.inter_subset_right

end Set

namespace SimpleGraph

/-- The edge labeling of `⊤ : SimpleGraph (Fin M)` coloring each edge `{u, v}` by
`c (max u.val v.val - min u.val v.val)`. -/
def differenceEdgeLabeling (M : ℕ) {κ : Type*} (c : ℕ → κ) : TopEdgeLabeling (Fin M) κ :=
  EdgeLabeling.mk (fun u v _ ↦ c (max u.val v.val - min u.val v.val))
    (fun u v _ ↦ by rw [Nat.max_comm, Nat.min_comm])

/-- Evaluation of `SimpleGraph.differenceEdgeLabeling` on a distinct vertex pair `u ≠ v`. -/
@[simp, grind =]
theorem differenceEdgeLabeling_get {M : ℕ} {κ : Type*} (c : ℕ → κ) {u v : Fin M} (h : u ≠ v) :
    (differenceEdgeLabeling M c).get u v h = c (max u.val v.val - min u.val v.val) := by
  simp only [differenceEdgeLabeling, EdgeLabeling.get_mk]

/-- If every color class `{x ∈ [1, n] | c x = i}` of `c : ℕ → κ` is sum-free in `ℕ`, then every
monochromatic subgraph of `differenceEdgeLabeling (n + 1) c` on `K_{n + 1}` is triangle-free. -/
theorem cliqueFree_three_labelGraph_differenceEdgeLabeling {n : ℕ} {κ : Type*} {c : ℕ → κ}
    (hc : ∀ i : κ, Set.IsSumFree {x ∈ (Finset.Icc 1 n : Set ℕ) | c x = i}) (i : κ) :
    ((differenceEdgeLabeling (n + 1) c).labelGraph i).CliqueFree 3 := by
  by_contra hnc
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 3).mp hnc
  have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
  have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have hcol01 : c (max (f 0).val (f 1).val - min (f 0).val (f 1).val) = i := by
    simpa only [differenceEdgeLabeling, EdgeLabeling.get_mk] using
      ((TopEdgeLabeling.labelGraph_adj (f 0) (f 1)).mp (f.toHom.map_adj (by decide))).2
  have hcol12 : c (max (f 1).val (f 2).val - min (f 1).val (f 2).val) = i := by
    simpa only [differenceEdgeLabeling, EdgeLabeling.get_mk] using
      ((TopEdgeLabeling.labelGraph_adj (f 1) (f 2)).mp (f.toHom.map_adj (by decide))).2
  have hcol02 : c (max (f 0).val (f 2).val - min (f 0).val (f 2).val) = i := by
    simpa only [differenceEdgeLabeling, EdgeLabeling.get_mk] using
      ((TopEdgeLabeling.labelGraph_adj (f 0) (f 2)).mp (f.toHom.map_adj (by decide))).2
  let d01 : ℕ := max (f 0).val (f 1).val - min (f 0).val (f 1).val
  let d12 : ℕ := max (f 1).val (f 2).val - min (f 1).val (f 2).val
  let d02 : ℕ := max (f 0).val (f 2).val - min (f 0).val (f 2).val
  have hv01 : (f 0).val ≠ (f 1).val := fun h ↦ h01 (Fin.ext h)
  have hv12 : (f 1).val ≠ (f 2).val := fun h ↦ h12 (Fin.ext h)
  have hv02 : (f 0).val ≠ (f 2).val := fun h ↦ h02 (Fin.ext h)
  have h0lt : (f 0).val < n + 1 := (f 0).isLt
  have h1lt : (f 1).val < n + 1 := (f 1).isLt
  have h2lt : (f 2).val < n + 1 := (f 2).isLt
  have hd01 : d01 ∈ {x ∈ (Finset.Icc 1 n : Set ℕ) | c x = i} :=
    ⟨Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by dsimp [d01]; omega, by dsimp [d01]; omega⟩),
      hcol01⟩
  have hd12 : d12 ∈ {x ∈ (Finset.Icc 1 n : Set ℕ) | c x = i} :=
    ⟨Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by dsimp [d12]; omega, by dsimp [d12]; omega⟩),
      hcol12⟩
  have hd02 : d02 ∈ {x ∈ (Finset.Icc 1 n : Set ℕ) | c x = i} :=
    ⟨Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by dsimp [d02]; omega, by dsimp [d02]; omega⟩),
      hcol02⟩
  have htri : d01 + d12 = d02 ∨ d01 + d02 = d12 ∨ d02 + d12 = d01 := by
    dsimp [d01, d12, d02]; omega
  rcases htri with hsum | hsum | hsum
  · exact hc i hd01 hd12 (hsum ▸ hd02)
  · exact hc i hd01 hd02 (hsum ▸ hd12)
  · exact hc i hd02 hd12 (hsum ▸ hd01)

/-- **Multicolor triangle Ramsey lower bound in partition form**: for every `k : ℕ`,
`Nat.schurPartitionNumber k + 2 ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin k ↦ 3)`. -/
theorem schurPartitionNumber_add_two_le_multicolorCliqueRamsey_three (k : ℕ) :
    Nat.schurPartitionNumber k + 2 ≤ multicolorCliqueRamsey (fun _ : Fin k ↦ 3) := by
  have hlt := Nat.schurNumber_lt_multicolorCliqueRamsey_three k
  have heq := Nat.schurNumber_eq_schurPartitionNumber_add_one k
  omega

end SimpleGraph

/-! ### 3. Width-Ten Shifted Schur Templates and the Five-Step Template Hypothesis -/

namespace Nat

section ShiftedTenTemplate

/-- Expansion of a base color class `S : Set ℕ` under the width-`10` shifted template shifts
`{-7, -6, -1, 0, 1}`: `{z | ∃ x ∈ S, 1 ≤ x ∧ (z = 10 * x - 7 ∨ z = 10 * x - 6 ∨
z = 10 * x - 1 ∨ z = 10 * x ∨ z = 10 * x + 1)}`. -/
def shiftedTenClass (S : Set ℕ) : Set ℕ :=
  {z : ℕ | ∃ x ∈ S, 1 ≤ x ∧
    (z = 10 * x - 7 ∨ z = 10 * x - 6 ∨ z = 10 * x - 1 ∨ z = 10 * x ∨ z = 10 * x + 1)}

/-- First auxiliary sum-free class of the width-`10` shifted template on `{1, ..., 10 * n + 2}`:
`{1} ∪ {z ∈ [1, 10 * n + 2] \ {2} | z % 10 ∈ {2, 5, 8}}`. -/
def shiftedTenAuxFirst (n : ℕ) : Set ℕ :=
  {z ∈ (Finset.Icc 1 (10 * n + 2) : Set ℕ) |
    z = 1 ∨ (z ≠ 2 ∧ (z % 10 = 2 ∨ z % 10 = 5 ∨ z % 10 = 8))}

/-- Second auxiliary sum-free class of the width-`10` shifted template on `{1, ..., 10 * n + 2}`:
`{2} ∪ {z ∈ [1, 10 * n + 2] | z % 10 ∈ {6, 7}}`. -/
def shiftedTenAuxSecond (n : ℕ) : Set ℕ :=
  {z ∈ (Finset.Icc 1 (10 * n + 2) : Set ℕ) | z = 2 ∨ z % 10 = 6 ∨ z % 10 = 7}

/-- Width-`10` shifted template expansion of a `k`-family `C : Fin k → Set ℕ` to a `(k + 2)`-family
on `{1, ..., 10 * n + 2}`. -/
def shiftedTenPartition (n : ℕ) {k : ℕ} (C : Fin k → Set ℕ) : Fin (k + 2) → Set ℕ :=
  Fin.addCases (fun i ↦ shiftedTenClass (C i))
    (fun j ↦ if j.val = 0 then shiftedTenAuxFirst n else shiftedTenAuxSecond n)

private lemma isSumFree_shiftedTenClass {S : Set ℕ} (hS : Set.IsSumFree S) :
    Set.IsSumFree (shiftedTenClass S) := by
  rintro u ⟨x₁, hx₁, hx₁_pos, hd₁⟩ v ⟨x₂, hx₂, hx₂_pos, hd₂⟩ ⟨x₃, hx₃, hx₃_pos, hd₃⟩
  have hsum : x₁ + x₂ = x₃ := by omega
  exact hS hx₁ hx₂ (hsum ▸ hx₃)

private lemma isSumFree_shiftedTenAuxFirst (n : ℕ) : Set.IsSumFree (shiftedTenAuxFirst n) := by
  rintro u ⟨hu_mem, hu⟩ v ⟨hv_mem, hv⟩ ⟨huv_mem, huv⟩
  rw [Finset.mem_coe, Finset.mem_Icc] at hu_mem hv_mem huv_mem
  omega

private lemma isSumFree_shiftedTenAuxSecond (n : ℕ) : Set.IsSumFree (shiftedTenAuxSecond n) := by
  rintro u ⟨hu_mem, hu⟩ v ⟨hv_mem, hv⟩ ⟨huv_mem, huv⟩
  rw [Finset.mem_coe, Finset.mem_Icc] at hu_mem hv_mem huv_mem
  omega

private lemma shiftedTenClass_subset_Icc {n : ℕ} {S : Set ℕ}
    (hS : S ⊆ (Finset.Icc 1 n : Set ℕ)) :
    shiftedTenClass S ⊆ (Finset.Icc 1 (10 * n + 2) : Set ℕ) := by
  rintro z ⟨x, hxS, _, hd⟩
  have hx := Finset.mem_Icc.mp (hS hxS)
  rw [Finset.mem_coe, Finset.mem_Icc]
  omega

/-- **Width-`10` shifted template construction**: every sum-free `k`-partition `C` of
`{1, ..., n}` expands via `Nat.shiftedTenPartition n C` to an explicit sum-free `(k + 2)`-partition
of `{1, ..., 10 * n + 2}`. -/
theorem IsSumFreePartition.shiftedTenPartition {n k : ℕ} {C : Fin k → Set ℕ}
    (hC : IsSumFreePartition n k C) :
    IsSumFreePartition (10 * n + 2) (k + 2) (Nat.shiftedTenPartition n C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j =>
        have hij : i ≠ j := fun h ↦ hab (congrArg (Fin.castAdd 2) h)
        simp only [Nat.shiftedTenPartition, Fin.addCases_left, Set.disjoint_left]
        rintro z ⟨x₁, hx₁, hx₁_pos, hd₁⟩ ⟨x₂, hx₂, hx₂_pos, hd₂⟩
        have hxeq : x₁ = x₂ := by omega
        exact Set.disjoint_left.mp (hC.1 hij) hx₁ (hxeq ▸ hx₂)
      | right j =>
        simp only [Nat.shiftedTenPartition, Fin.addCases_left, Fin.addCases_right]
        split_ifs
        · rw [Set.disjoint_left]
          rintro z ⟨x, _, hx_pos, hd⟩ ⟨_, hz⟩
          omega
        · rw [Set.disjoint_left]
          rintro z ⟨x, _, hx_pos, hd⟩ ⟨_, hz⟩
          omega
    | right i =>
      induction b using Fin.addCases with
      | left j =>
        simp only [Nat.shiftedTenPartition, Fin.addCases_left, Fin.addCases_right]
        split_ifs
        · rw [Set.disjoint_left]
          rintro z ⟨_, hz⟩ ⟨x, _, hx_pos, hd⟩
          omega
        · rw [Set.disjoint_left]
          rintro z ⟨_, hz⟩ ⟨x, _, hx_pos, hd⟩
          omega
      | right j =>
        have hij : i.val ≠ j.val := fun h ↦ hab (congrArg (Fin.natAdd k) (Fin.ext h))
        have hi2 := i.isLt
        have hj2 := j.isLt
        simp only [Nat.shiftedTenPartition, Fin.addCases_right, Set.disjoint_left]
        rintro z hz₁ hz₂
        split_ifs at hz₁ hz₂ with hi0 hj0 hj0'
        · omega
        · have h1 := hz₁.2; have h2 := hz₂.2; omega
        · have h1 := hz₁.2; have h2 := hz₂.2; omega
        · omega
  · ext z
    constructor
    · rintro ⟨S, ⟨a, rfl⟩, hz⟩
      induction a using Fin.addCases with
      | left i =>
        simp only [Nat.shiftedTenPartition, Fin.addCases_left] at hz
        exact shiftedTenClass_subset_Icc (hC.subset_Icc i) hz
      | right j =>
        simp only [Nat.shiftedTenPartition, Fin.addCases_right] at hz
        split_ifs at hz <;> exact hz.1
    · intro hz
      have hz_bounds := Finset.mem_Icc.mp hz
      by_cases haux1 : z = 1 ∨ (z ≠ 2 ∧ (z % 10 = 2 ∨ z % 10 = 5 ∨ z % 10 = 8))
      · refine Set.mem_iUnion.mpr ⟨Fin.natAdd k ⟨0, by decide⟩, ?_⟩
        simp only [Nat.shiftedTenPartition, Fin.addCases_right, ↓reduceIte]
        exact ⟨hz, haux1⟩
      by_cases haux2 : z = 2 ∨ z % 10 = 6 ∨ z % 10 = 7
      · refine Set.mem_iUnion.mpr ⟨Fin.natAdd k ⟨1, by decide⟩, ?_⟩
        simp only [Nat.shiftedTenPartition, Fin.addCases_right, show (1 : ℕ) ≠ 0 by decide,
          ↓reduceIte]
        exact ⟨hz, haux2⟩
      have hex_x : ∃ x ∈ (Finset.Icc 1 n : Set ℕ),
          1 ≤ x ∧ (z = 10 * x - 7 ∨ z = 10 * x - 6 ∨ z = 10 * x - 1 ∨
            z = 10 * x ∨ z = 10 * x + 1) := by
        let x : ℕ := if z % 10 = 0 ∨ z % 10 = 1 then z / 10 else z / 10 + 1
        refine ⟨x, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by dsimp [x]; split_ifs <;> omega,
          by dsimp [x]; split_ifs <;> omega⟩), by dsimp [x]; split_ifs <;> omega, ?_⟩
        dsimp [x]; split_ifs <;> omega
      obtain ⟨x, hxIcc, hx1, hzd⟩ := hex_x
      rw [← hC.2.1, Set.mem_iUnion] at hxIcc
      obtain ⟨i, hxi⟩ := hxIcc
      refine Set.mem_iUnion.mpr ⟨Fin.castAdd 2 i, ?_⟩
      simp only [Nat.shiftedTenPartition, Fin.addCases_left]
      exact ⟨x, hxi, hx1, hzd⟩
  · intro a
    induction a using Fin.addCases with
    | left i =>
      simp only [Nat.shiftedTenPartition, Fin.addCases_left]
      exact isSumFree_shiftedTenClass (hC.2.2 i)
    | right j =>
      simp only [Nat.shiftedTenPartition, Fin.addCases_right]
      split_ifs
      · exact isSumFree_shiftedTenAuxFirst n
      · exact isSumFree_shiftedTenAuxSecond n

/-- **Width-`10` shifted template recurrence for partition Schur numbers**: for every `k : ℕ`,
`10 * schurPartitionNumber k + 2 ≤ schurPartitionNumber (k + 2)`. -/
theorem ten_mul_schurPartitionNumber_add_two_le (k : ℕ) :
    10 * schurPartitionNumber k + 2 ≤ schurPartitionNumber (k + 2) := by
  obtain ⟨C, hC⟩ := (isGreatest_schurPartitionNumber k).1
  exact le_schurPartitionNumber_iff.mpr ⟨_, hC.shiftedTenPartition⟩

/-- **Width-`10` shifted template recurrence for Ramsey-threshold Schur numbers**: for every
`k : ℕ`, `10 * schurNumber k - 7 ≤ schurNumber (k + 2)`. -/
theorem ten_mul_schurNumber_sub_seven_le (k : ℕ) :
    10 * schurNumber k - 7 ≤ schurNumber (k + 2) := by
  have h := ten_mul_schurPartitionNumber_add_two_le k
  have h1 := schurNumber_eq_schurPartitionNumber_add_one k
  have h2 := schurNumber_eq_schurPartitionNumber_add_one (k + 2)
  omega

/-- **Ageron--Casteras--Pellerin--Portella--Rimmel--Tomasik five-step Schur recurrence hypothesis**
(`arXiv:2112.03175`): for every `k : ℕ`, `380 * schurPartitionNumber k + 148 ≤
schurPartitionNumber (k + 5)`. -/
def AgeronSchurFiveStepHypothesis : Prop :=
  ∀ k : ℕ, 380 * schurPartitionNumber k + 148 ≤ schurPartitionNumber (k + 5)

/-- Definitional equality for `Nat.AgeronSchurFiveStepHypothesis`. -/
lemma ageronSchurFiveStepHypothesis_def :
    AgeronSchurFiveStepHypothesis =
      (∀ k : ℕ, 380 * schurPartitionNumber k + 148 ≤ schurPartitionNumber (k + 5)) := by rfl

/-- Logical characterization of `Nat.AgeronSchurFiveStepHypothesis`. -/
@[simp, grind =]
lemma ageronSchurFiveStepHypothesis_iff :
    AgeronSchurFiveStepHypothesis ↔
      ∀ k : ℕ, 380 * schurPartitionNumber k + 148 ≤ schurPartitionNumber (k + 5) := by rfl

end ShiftedTenTemplate

end Nat
