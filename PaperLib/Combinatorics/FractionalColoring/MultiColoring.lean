module

public import PaperLib.Combinatorics.FractionalColoring.Duality
public import PaperLib.Combinatorics.SimpleGraph.MultiColoring.Defs

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# `(a, b)`-Multicolorings and Weighted Independent-Set Duality

This module develops `(a, b)`-fractional vertex colorings (also called `b`-fold `a`-colorings or
multicolorings) of simple graphs, bridges them with `SimpleGraph.MultiColoring`,
`SimpleGraph.MultiColorable`, and `SimpleGraph.multiChromaticNumber`, establishes their equivalence
with the linear-programming fractional chromatic number `SimpleGraph.fractionalChromaticNumber` via
strong LP duality over `ℚ`, and proves the weighted independent-set LP duality characterization of
fractional chromatic number upper bounds.

## Main declarations

- **`(a, b)`-fractional colorings**: `SimpleGraph.IsABFractionalColoring`,
  `SimpleGraph.isABFractionalColoring_def`, `SimpleGraph.isABFractionalColoring_iff`,
  `SimpleGraph.IsABFractionalColoring.isIndepSet`, `SimpleGraph.IsABFractionalColoring.card_ge`,
  `SimpleGraph.IsABFractionalColoring.anti_right`, `SimpleGraph.HasABFractionalColoring`,
  `SimpleGraph.hasABFractionalColoring_def`, `SimpleGraph.hasABFractionalColoring_iff`,
  `SimpleGraph.HasABFractionalColoring.mono_left`, `SimpleGraph.HasABFractionalColoring.anti_right`,
  and `SimpleGraph.Iso.hasABFractionalColoring_iff`.
- **Canonical `SimpleGraph.MultiColorable` bridges**:
  `SimpleGraph.MultiColoring.isABFractionalColoring_colorClassFinset`,
  `SimpleGraph.HasABFractionalColoring.multiColorable`,
  `SimpleGraph.MultiColorable.hasABFractionalColoring`, and
  `SimpleGraph.hasABFractionalColoring_iff_multiColorable`.
- **Equivalence with `SimpleGraph.fractionalChromaticNumber`**:
  `SimpleGraph.HasABFractionalColoring.fractionalChromaticNumber_le`,
  `SimpleGraph.MultiColorable.fractionalChromaticNumber_le`,
  `SimpleGraph.fractionalChromaticNumber_le_multiChromaticNumber_div`,
  `SimpleGraph.exists_hasABFractionalColoring_eq_fractionalChromaticNumber`,
  `SimpleGraph.exists_multiColorable_eq_fractionalChromaticNumber`,
  `SimpleGraph.exists_multiChromaticNumber_div_eq_fractionalChromaticNumber`,
  `SimpleGraph.fractionalChromaticNumber_eq_sInf_ab`,
  `SimpleGraph.fractionalChromaticNumber_eq_sInf_multiColorable`,
  `SimpleGraph.exists_hasABFractionalColoring_le`, and `SimpleGraph.exists_multiColorable_le`.
- **Weighted independent-set LP duality characterization**:
  `SimpleGraph.fractionalChromaticNumber_le_of_forall_weighted_indepSet`,
  `SimpleGraph.exists_weighted_indepSet_of_fractionalChromaticNumber_le`,
  `SimpleGraph.fractionalChromaticNumber_le_inv_iff_forall_weighted_indepSet`, and
  `SimpleGraph.fractionalChromaticNumber_le_iff_forall_weighted_indepSet`.
- **Nontrivial witnesses**: `SimpleGraph.isABFractionalColoring_cycleGraph_five`,
  `SimpleGraph.not_isABFractionalColoring_cycleGraph_five_empty`,
  `SimpleGraph.hasABFractionalColoring_cycleGraph_five`,
  `SimpleGraph.not_hasABFractionalColoring_cycleGraph_five_four_two`,
  `SimpleGraph.multiColorable_cycleGraph_five`, and
  `SimpleGraph.not_multiColorable_cycleGraph_five_four_two`.

## References

* Tung Nguyen, Alex Scott, Paul Seymour, *Trees and near-linear stable sets*, arXiv:2409.09397
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. `(a, b)`-Fractional Colorings -/

section ABFractionalColoring

variable {V : Type*}

/-- A family `A : Fin a → Finset V` of `a` vertex subsets is an `(a, b)`-fractional coloring
(or `b`-fold `a`-coloring) of `G` if every `A i` is an independent set of `G` and every vertex of
`G` belongs to at least `b` members of the family. -/
def IsABFractionalColoring (G : SimpleGraph V) (a b : ℕ) (A : Fin a → Finset V) : Prop :=
  let _ := Classical.decEq V
  (∀ i : Fin a, G.IsIndepSet (A i : Set V)) ∧
    ∀ v : V, b ≤ (Finset.univ.filter fun i : Fin a ↦ v ∈ A i).card

theorem isABFractionalColoring_def (G : SimpleGraph V) (a b : ℕ) (A : Fin a → Finset V) :
    G.IsABFractionalColoring a b A ↔
      let _ := Classical.decEq V
      (∀ i : Fin a, G.IsIndepSet (A i : Set V)) ∧
        ∀ v : V, b ≤ (Finset.univ.filter fun i : Fin a ↦ v ∈ A i).card :=
  Iff.rfl

@[simp, grind =]
theorem isABFractionalColoring_iff [DecidableEq V] {G : SimpleGraph V} {a b : ℕ}
    {A : Fin a → Finset V} :
    G.IsABFractionalColoring a b A ↔
      (∀ i : Fin a, G.IsIndepSet (A i : Set V)) ∧
        ∀ v : V, b ≤ (Finset.univ.filter fun i : Fin a ↦ v ∈ A i).card := by
  rw [isABFractionalColoring_def]
  refine and_congr Iff.rfl (forall_congr' fun v ↦ ?_)
  have hfilt : @Finset.filter (Fin a) (fun i ↦ v ∈ A i)
      (fun i ↦ @Finset.decidableMem V (Classical.decEq V) v (A i)) Finset.univ =
      Finset.univ.filter (fun i : Fin a ↦ v ∈ A i) :=
    Finset.filter_congr_decidable _ _ _
  rw [hfilt]

theorem IsABFractionalColoring.isIndepSet {G : SimpleGraph V} {a b : ℕ}
    {A : Fin a → Finset V} (hA : G.IsABFractionalColoring a b A) (i : Fin a) :
    G.IsIndepSet (A i : Set V) :=
  hA.1 i

theorem IsABFractionalColoring.card_ge [DecidableEq V] {G : SimpleGraph V} {a b : ℕ}
    {A : Fin a → Finset V} (hA : G.IsABFractionalColoring a b A) (v : V) :
    b ≤ (Finset.univ.filter fun i : Fin a ↦ v ∈ A i).card :=
  (isABFractionalColoring_iff.mp hA).2 v

theorem IsABFractionalColoring.anti_right {G : SimpleGraph V} {a b b' : ℕ}
    {A : Fin a → Finset V} (hA : G.IsABFractionalColoring a b A) (hbb' : b' ≤ b) :
    G.IsABFractionalColoring a b' A := by
  classical
  rw [isABFractionalColoring_iff]
  exact ⟨hA.isIndepSet, fun v ↦ hbb'.trans (hA.card_ge v)⟩

/-- A simple graph `G` admits an `(a, b)`-fractional coloring if `1 ≤ a`, `1 ≤ b`, and there
exists an `(a, b)`-fractional coloring `A : Fin a → Finset V` of `G`. -/
def HasABFractionalColoring (G : SimpleGraph V) (a b : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ ∃ A : Fin a → Finset V, G.IsABFractionalColoring a b A

theorem hasABFractionalColoring_def (G : SimpleGraph V) (a b : ℕ) :
    G.HasABFractionalColoring a b ↔
      1 ≤ a ∧ 1 ≤ b ∧ ∃ A : Fin a → Finset V, G.IsABFractionalColoring a b A :=
  Iff.rfl

@[simp, grind =]
theorem hasABFractionalColoring_iff {G : SimpleGraph V} {a b : ℕ} :
    G.HasABFractionalColoring a b ↔
      1 ≤ a ∧ 1 ≤ b ∧ ∃ A : Fin a → Finset V, G.IsABFractionalColoring a b A :=
  Iff.rfl

/-- Increasing the number of color classes preserves the existence of an `(a, b)`-fractional
coloring. -/
theorem HasABFractionalColoring.mono_left {G : SimpleGraph V} {a a' b : ℕ}
    (h : G.HasABFractionalColoring a b) (haa' : a ≤ a') :
    G.HasABFractionalColoring a' b := by
  classical
  obtain ⟨ha, hb, A, hA⟩ := h
  refine ⟨ha.trans haa', hb, fun j : Fin a' ↦ if hj : j.val < a then A ⟨j.val, hj⟩ else ∅, ?_⟩
  rw [isABFractionalColoring_iff]
  refine ⟨fun j ↦ ?_, fun v ↦ ?_⟩
  · split_ifs with hj
    · exact hA.isIndepSet ⟨j.val, hj⟩
    · simp [IsIndepSet]
  · let f : Fin a ↪ Fin a' := Fin.castLEEmb haa'
    have hsub : (Finset.univ.filter fun i : Fin a ↦ v ∈ A i).map f ⊆
        Finset.univ.filter (fun j : Fin a' ↦
          v ∈ (if hj : j.val < a then A ⟨j.val, hj⟩ else ∅)) := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlt : (f i).val < a := i.isLt
      simp only [hlt, ↓reduceDIte]
      exact hi.2
    calc
      b ≤ (Finset.univ.filter fun i : Fin a ↦ v ∈ A i).card := hA.card_ge v
      _ = ((Finset.univ.filter fun i : Fin a ↦ v ∈ A i).map f).card := (Finset.card_map f).symm
      _ ≤ (Finset.univ.filter (fun j : Fin a' ↦
            v ∈ (if hj : j.val < a then A ⟨j.val, hj⟩ else ∅))).card :=
        Finset.card_le_card hsub

/-- Decreasing the coverage multiplicity `b` (while keeping `1 ≤ b'`) preserves the existence of
an `(a, b)`-fractional coloring. -/
theorem HasABFractionalColoring.anti_right {G : SimpleGraph V} {a b b' : ℕ}
    (h : G.HasABFractionalColoring a b) (hb' : 1 ≤ b') (hbb' : b' ≤ b) :
    G.HasABFractionalColoring a b' := by
  obtain ⟨ha, _, A, hA⟩ := h
  exact ⟨ha, hb', A, hA.anti_right hbb'⟩

private lemma Iso.hasABFractionalColoring_of {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {a b : ℕ}
    (h : G₁.HasABFractionalColoring a b) : G₂.HasABFractionalColoring a b := by
  classical
  obtain ⟨ha, hb, A, hA⟩ := h
  refine ⟨ha, hb, fun i ↦ (A i).map e.toEquiv.toEmbedding, ?_⟩
  rw [isABFractionalColoring_iff]
  refine ⟨fun i x hx y hy hxy hadj ↦ ?_, fun v ↦ ?_⟩
  · simp only [Finset.coe_map, Set.mem_image, Equiv.coe_toEmbedding] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact hA.isIndepSet i hx' hy' (fun hEq ↦ hxy (by rw [hEq])) (e.map_rel_iff.mp hadj)
  · have hfilt : (Finset.univ.filter fun i : Fin a ↦
        v ∈ (A i).map e.toEquiv.toEmbedding) =
        Finset.univ.filter (fun i : Fin a ↦ e.symm v ∈ A i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨u, hu, huv⟩ ↦ by simpa [← huv] using hu,
        fun hv ↦ ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
    rw [hfilt]
    exact hA.card_ge (e.symm v)

/-- Isomorphic simple graphs admit `(a, b)`-fractional colorings for the exact same pairs `(a, b)`.
-/
theorem Iso.hasABFractionalColoring_iff {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {a b : ℕ} :
    G₁.HasABFractionalColoring a b ↔ G₂.HasABFractionalColoring a b :=
  ⟨e.hasABFractionalColoring_of, e.symm.hasABFractionalColoring_of⟩

private lemma hasABFractionalColoring_of_isEmpty [IsEmpty V] (G : SimpleGraph V) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) : G.HasABFractionalColoring a b := by
  classical
  refine ⟨ha, hb, fun _ ↦ ∅, ?_⟩
  rw [isABFractionalColoring_iff]
  exact ⟨fun _ ↦ by simp [IsIndepSet], fun v ↦ isEmptyElim v⟩

/-- Every proper `b`-multi-coloring `C : G.MultiColoring (Fin a) b` on a finite graph yields an
`(a, b)`-fractional coloring via its family of color-class finsets `C.colorClassFinset`. -/
theorem MultiColoring.isABFractionalColoring_colorClassFinset [Fintype V] {G : SimpleGraph V}
    {a b : ℕ} (C : G.MultiColoring (Fin a) b) :
    G.IsABFractionalColoring a b C.colorClassFinset := by
  classical
  rw [isABFractionalColoring_iff]
  refine ⟨fun i ↦ C.isIndepSet_colorClassFinset i, fun v ↦ ?_⟩
  have hfilt : (Finset.univ.filter fun i : Fin a ↦ v ∈ C.colorClassFinset i) = C v := by
    ext i
    simp [MultiColoring.mem_colorClassFinset_iff]
  rw [hfilt, C.card_apply v]

/-- Every `(a, b)`-fractional coloring induces a canonical `SimpleGraph.MultiColorable a b`
coloring by choosing `b` colors for each vertex from the color classes containing it. -/
theorem HasABFractionalColoring.multiColorable {G : SimpleGraph V} {a b : ℕ}
    (h : G.HasABFractionalColoring a b) : G.MultiColorable a b := by
  classical
  obtain ⟨_, _, A, hA⟩ := h
  have hchoice : ∀ v : V, ∃ S : Finset (Fin a),
      S ⊆ Finset.univ.filter (fun i : Fin a ↦ v ∈ A i) ∧ S.card = b := fun v ↦
    Finset.exists_subset_card_eq (hA.card_ge v)
  choose S hS_sub hS_card using hchoice
  refine ⟨⟨S, hS_card, fun {u v} hadj ↦ Finset.disjoint_left.mpr fun i hiu hiv ↦ ?_⟩⟩
  have huA : u ∈ A i := (Finset.mem_filter.mp (hS_sub u hiu)).2
  have hvA : v ∈ A i := (Finset.mem_filter.mp (hS_sub v hiv)).2
  exact hA.isIndepSet i huA hvA (G.ne_of_adj hadj) hadj

/-- Every `(a, b)`-multicolorable finite graph with `1 ≤ a` and `1 ≤ b` admits an
`(a, b)`-fractional coloring. -/
theorem MultiColorable.hasABFractionalColoring [Finite V] {G : SimpleGraph V} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : G.MultiColorable a b) : G.HasABFractionalColoring a b := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨C⟩ := h
  exact ⟨ha, hb, C.colorClassFinset, C.isABFractionalColoring_colorClassFinset⟩

/-- On any finite simple graph, `G.HasABFractionalColoring a b` coincides with `1 ≤ a`, `1 ≤ b`,
and canonical `G.MultiColorable a b`. -/
theorem hasABFractionalColoring_iff_multiColorable [Finite V] {G : SimpleGraph V} {a b : ℕ} :
    G.HasABFractionalColoring a b ↔ 1 ≤ a ∧ 1 ≤ b ∧ G.MultiColorable a b :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.multiColorable⟩, fun ⟨ha, hb, h⟩ ↦ h.hasABFractionalColoring ha hb⟩

end ABFractionalColoring

/-! ### 2. Equivalence with `SimpleGraph.fractionalChromaticNumber` -/

section EquivalenceWithFractionalChromaticNumber

variable {V : Type*} [Fintype V]

/-- Every `(a, b)`-fractional coloring of a finite simple graph `G` yields the upper bound
`G.fractionalChromaticNumber ≤ a / b`. -/
theorem HasABFractionalColoring.fractionalChromaticNumber_le {G : SimpleGraph V} {a b : ℕ}
    (h : G.HasABFractionalColoring a b) :
    G.fractionalChromaticNumber ≤ (a : ℝ) / (b : ℝ) := by
  classical
  obtain ⟨_, hb, A, hA⟩ := h
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hb)
  let γ : Finset V → ℝ :=
    fun S ↦ ((Finset.univ.filter fun i : Fin a ↦ A i = S).card : ℝ) / (b : ℝ)
  have hγ : G.IsFractionalColoring γ := by
    rw [isFractionalColoring_def]
    refine ⟨fun S _ ↦ div_nonneg (Nat.cast_nonneg _) hb_pos.le, fun v ↦ ?_⟩
    rw [vertexWeight_def]
    let Tv : Finset (Finset V) :=
      (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset
    have hsum_nat :
        ∑ S ∈ Tv, (Finset.univ.filter fun i : Fin a ↦ A i = S).card =
          (Finset.univ.filter fun i : Fin a ↦ v ∈ A i).card := by
      have hcongr :
          ∑ S ∈ Tv, (Finset.univ.filter fun i : Fin a ↦ A i = S).card =
            ∑ S ∈ Tv, ((Finset.univ.filter fun i : Fin a ↦ v ∈ A i).filter
              fun i : Fin a ↦ A i = S).card := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hvS : v ∈ S := ((Set.Finite.mem_toFinset _).mp hS).2
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hEq ↦ ⟨hEq.symm ▸ hvS, hEq⟩, fun h' ↦ h'.2⟩
      rw [hcongr]
      exact (Finset.card_eq_sum_card_fiberwise (f := A)
        (s := Finset.univ.filter fun i : Fin a ↦ v ∈ A i) (t := Tv) fun i hi ↦
          (Set.Finite.mem_toFinset _).mpr ⟨hA.isIndepSet i, (Finset.mem_filter.mp hi).2⟩).symm
    have hvw :
        ∑ S ∈ Tv, γ S = ((Finset.univ.filter fun i : Fin a ↦ v ∈ A i).card : ℝ) / (b : ℝ) := by
      rw [← Finset.sum_div]
      congr 1
      exact_mod_cast hsum_nat
    change 1 ≤ ∑ S ∈ Tv, γ S
    rw [hvw, one_le_div hb_pos]
    exact_mod_cast hA.card_ge v
  have htot : G.totalWeight γ = (a : ℝ) / (b : ℝ) := by
    rw [totalWeight_def, ← Finset.sum_div]
    congr 1
    have hsum_nat :
        ∑ S ∈ G.indepSets, (Finset.univ.filter fun i : Fin a ↦ A i = S).card = a := by
      have hfib := (Finset.card_eq_sum_card_fiberwise (f := A) (s := Finset.univ)
        (t := G.indepSets) fun i _ ↦ mem_indepSets_iff.mpr (hA.isIndepSet i)).symm
      simpa using hfib
    exact_mod_cast hsum_nat
  exact (fractionalChromaticNumber_le_totalWeight hγ).trans_eq htot

private lemma exists_rat_optimal_fractionalColoring [DecidableEq V] (G : SimpleGraph V) :
    ∃ x : G.indepSets → ℚ,
      (∀ S : G.indepSets, 0 ≤ x S) ∧
      (∀ v : V, 1 ≤ ∑ S : G.indepSets, if v ∈ S.val then x S else 0) ∧
      ∑ S : G.indepSets, x S = G.fractionalChromaticNumberRat := by
  classical
  let M : Matrix V G.indepSets ℚ := Matrix.of fun v S ↦ if v ∈ S.val then 1 else 0
  let rhs : V → ℚ := fun _ ↦ 1
  let c : G.indepSets → ℚ := fun _ ↦ 1
  have hM_mulVec (x : G.indepSets → ℚ) (v : V) :
      (M *ᵥ x) v = ∑ S : G.indepSets, if v ∈ S.val then x S else 0 := by
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
  have hMT_mulVec (y : V → ℚ) (S : G.indepSets) :
      (Mᵀ *ᵥ y) S = ∑ v ∈ S.val, y v := by
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have hP : ∃ x : G.indepSets → ℚ, LinearProgramming.IsIneqPrimalFeasible M rhs x := by
    let x₀ : G.indepSets → ℚ := fun S ↦ if S.val.card = 1 then 1 else 0
    refine ⟨x₀, fun v ↦ ?_, fun S ↦ by dsimp [x₀]; split_ifs <;> norm_num⟩
    rw [hM_mulVec]
    have hmem : (⟨{v}, G.singleton_mem_indepSets v⟩ : G.indepSets) ∈ Finset.univ :=
      Finset.mem_univ _
    have hle := Finset.single_le_sum
      (f := fun S : G.indepSets ↦ if v ∈ S.val then x₀ S else 0)
      (fun S _ ↦ by dsimp [x₀]; split_ifs <;> norm_num) hmem
    simpa [rhs, x₀] using hle
  have hD : ∃ y : V → ℚ, LinearProgramming.IsIneqDualFeasible M c y :=
    ⟨0, fun S ↦ by rw [hMT_mulVec]; simp [c], fun _ ↦ le_rfl⟩
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hx_feas := hx.isIneqPrimalFeasible
  have hy_feas := hy.isIneqDualFeasible
  let γ : Finset V → ℝ := fun S ↦ if hS : S ∈ G.indepSets then (x ⟨S, hS⟩ : ℝ) else 0
  have hγ_apply (S : G.indepSets) : γ S.val = (x S : ℝ) :=
    dite_eq_left_of_eq_true (eq_true S.property)
  have hγ_fc : G.IsFractionalColoring γ := by
    rw [isFractionalColoring_def]
    refine ⟨fun S hS ↦ by rw [hγ_apply ⟨S, hS⟩]; exact_mod_cast hx_feas.nonneg ⟨S, hS⟩, fun v ↦ ?_⟩
    have hvw : G.vertexWeight γ v = ((M *ᵥ x) v : ℝ) := by
      rw [vertexWeight_def, hM_mulVec]
      have hset :
          (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset =
            G.indepSets.filter (fun S ↦ v ∈ S) := by
        ext S; simp [mem_indepSets_iff]
      rw [hset, Finset.sum_filter, ← Finset.sum_coe_sort G.indepSets]
      push_cast
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs <;> simp [hγ_apply S]
    rw [hvw]
    exact_mod_cast hx_feas.le_mulVec v
  have hγ_tot : G.totalWeight γ = ((∑ S : G.indepSets, x S : ℚ) : ℝ) := by
    rw [totalWeight_def, ← Finset.sum_coe_sort G.indepSets]
    push_cast
    exact Finset.sum_congr rfl fun S _ ↦ hγ_apply S
  let μ : V → ℝ := fun v ↦ (y v : ℝ)
  have hμ_fc : G.IsFractionalClique μ := by
    rw [isFractionalClique_def]
    refine ⟨fun v ↦ by dsimp [μ]; exact_mod_cast hy_feas.nonneg v, fun S hS ↦ ?_⟩
    have hle := hy_feas.le ⟨S, hS⟩
    rw [hMT_mulVec] at hle
    dsimp [μ, c] at hle ⊢
    exact_mod_cast hle
  have hcx : c ⬝ᵥ x = ∑ S : G.indepSets, x S := by simp [c, dotProduct]
  have hby : rhs ⬝ᵥ y = ∑ v : V, y v := by simp [rhs, dotProduct]
  have hsum_eq_real : ((∑ S : G.indepSets, x S : ℚ) : ℝ) = G.fractionalChromaticNumber := by
    have hle1 : G.fractionalChromaticNumber ≤ ((∑ S : G.indepSets, x S : ℚ) : ℝ) :=
      hγ_tot ▸ fractionalChromaticNumber_le_totalWeight hγ_fc
    have hle2 : ((∑ S : G.indepSets, x S : ℚ) : ℝ) ≤ G.fractionalChromaticNumber := by
      have hμ_sum : ∑ v : V, μ v = ((∑ S : G.indepSets, x S : ℚ) : ℝ) := by
        rw [← hcx, hEq, hby]
        push_cast
        rfl
      rw [← hμ_sum, ← G.fractionalCliqueNumber_eq_fractionalChromaticNumber]
      exact le_fractionalCliqueNumber_of_isFractionalClique hμ_fc
    exact le_antisymm hle2 hle1
  refine ⟨x, hx_feas.nonneg, fun v ↦ ?_,
    ((G.fractionalChromaticNumberRat_eq_iff _).mpr hsum_eq_real.symm).symm⟩
  simpa [rhs, hM_mulVec] using hx_feas.le_mulVec v

/-- Every finite simple graph on a nonempty vertex type admits an `(a, b)`-fractional coloring
whose ratio `a / b` equals `G.fractionalChromaticNumber`. -/
theorem exists_hasABFractionalColoring_eq_fractionalChromaticNumber [Nonempty V]
    (G : SimpleGraph V) :
    ∃ a b : ℕ, G.HasABFractionalColoring a b ∧ (a : ℝ) / (b : ℝ) = G.fractionalChromaticNumber := by
  classical
  obtain ⟨x, hx0, hx_cov, hx_sum⟩ := exists_rat_optimal_fractionalColoring G
  let b : ℕ := ∏ S : G.indepSets, (x S).den
  have hb_pos : 0 < b := Finset.prod_pos fun S _ ↦ (x S).den_pos
  have hb_one : 1 ≤ b := Nat.succ_le_iff.mpr hb_pos
  let m : G.indepSets → ℕ := fun S ↦ (x S).num.toNat * (b / (x S).den)
  have hm_cast (S : G.indepSets) : (m S : ℚ) = (b : ℚ) * x S := by
    have hnum_nonneg : 0 ≤ (x S).num := Rat.num_nonneg.mpr (hx0 S)
    have hnum_cast : ((x S).num.toNat : ℚ) = ((x S).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
    have hdvd : (x S).den ∣ b := Finset.dvd_prod_of_mem _ (Finset.mem_univ S)
    have hden_ne : ((x S).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x S).den_nz
    have hdiv_cast : ((b / (x S).den : ℕ) : ℚ) = (b : ℚ) / ((x S).den : ℚ) :=
      Nat.cast_div hdvd hden_ne
    calc
      (m S : ℚ) = ((x S).num.toNat : ℚ) * ((b / (x S).den : ℕ) : ℚ) := by
        dsimp [m]; push_cast; rfl
      _ = ((x S).num : ℚ) * ((b : ℚ) / ((x S).den : ℚ)) := by rw [hnum_cast, hdiv_cast]
      _ = (b : ℚ) * (((x S).num : ℚ) / ((x S).den : ℚ)) := by ring
      _ = (b : ℚ) * x S := by rw [Rat.num_div_den]
  let a : ℕ := ∑ S : G.indepSets, m S
  have hcov_nat (v : V) : b ≤ ∑ S : G.indepSets, if v ∈ S.val then m S else 0 := by
    have hq : (b : ℚ) ≤ ∑ S : G.indepSets, if v ∈ S.val then (m S : ℚ) else 0 := by
      calc
        (b : ℚ) = (b : ℚ) * 1 := (mul_one _).symm
        _ ≤ (b : ℚ) * ∑ S : G.indepSets, if v ∈ S.val then x S else 0 :=
          mul_le_mul_of_nonneg_left (hx_cov v) (Nat.cast_nonneg b)
        _ = ∑ S : G.indepSets, (b : ℚ) * (if v ∈ S.val then x S else 0) := Finset.mul_sum ..
        _ = ∑ S : G.indepSets, if v ∈ S.val then (m S : ℚ) else 0 :=
          Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp [hm_cast S]
    exact_mod_cast hq
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have ha_one : 1 ≤ a := by
    have hba : b ≤ a := (hcov_nat v₀).trans <| Finset.sum_le_sum fun S _ ↦ by
      split_ifs <;> omega
    exact hb_one.trans hba
  have hcard : Fintype.card (Σ S : G.indepSets, Fin (m S)) = a := by
    simp [a, Fintype.card_sigma]
  let e : Fin a ≃ Σ S : G.indepSets, Fin (m S) := (Fintype.equivFinOfCardEq hcard).symm
  let A : Fin a → Finset V := fun i ↦ (e i).1.val
  have hA : G.IsABFractionalColoring a b A := by
    rw [isABFractionalColoring_iff]
    refine ⟨fun i ↦ mem_indepSets_iff.mp (e i).1.property, fun v ↦ ?_⟩
    have hcard_eq :
        (Finset.univ.filter fun i : Fin a ↦ v ∈ A i).card =
          ∑ S : G.indepSets, if v ∈ S.val then m S else 0 := by
      calc
        (Finset.univ.filter fun i : Fin a ↦ v ∈ A i).card
            = ∑ i : Fin a, if v ∈ (e i).1.val then 1 else 0 := by
              simp [A, Finset.sum_boole]
        _ = ∑ p : Σ S : G.indepSets, Fin (m S), if v ∈ p.1.val then 1 else 0 :=
              Equiv.sum_comp e (fun p : Σ S : G.indepSets, Fin (m S) ↦
                if v ∈ p.1.val then 1 else 0)
        _ = ∑ S : G.indepSets, ∑ _k : Fin (m S), if v ∈ S.val then 1 else 0 :=
              Fintype.sum_sigma _
        _ = ∑ S : G.indepSets, if v ∈ S.val then m S else 0 :=
              Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
    rw [hcard_eq]
    exact hcov_nat v
  have hrat : (a : ℚ) / (b : ℚ) = G.fractionalChromaticNumberRat := by
    have ha_rat : (a : ℚ) = (b : ℚ) * G.fractionalChromaticNumberRat := by
      calc
        (a : ℚ) = ∑ S : G.indepSets, (m S : ℚ) := by dsimp [a]; push_cast; rfl
        _ = ∑ S : G.indepSets, (b : ℚ) * x S := Finset.sum_congr rfl fun S _ ↦ hm_cast S
        _ = (b : ℚ) * ∑ S : G.indepSets, x S := (Finset.mul_sum ..).symm
        _ = (b : ℚ) * G.fractionalChromaticNumberRat := by rw [hx_sum]
    rw [ha_rat, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hb_pos.ne')]
  refine ⟨a, b, ⟨ha_one, hb_one, A, hA⟩, ?_⟩
  have hreal : (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) = (G.fractionalChromaticNumberRat : ℝ) :=
    congrArg (Rat.cast : ℚ → ℝ) hrat
  simpa [G.coe_fractionalChromaticNumberRat] using hreal

/-- The fractional chromatic number of any finite simple graph `G` equals the infimum of all
ratios `a / b` over pairs `(a, b)` for which `G` admits an `(a, b)`-fractional coloring. -/
theorem fractionalChromaticNumber_eq_sInf_ab (G : SimpleGraph V) :
    G.fractionalChromaticNumber =
      sInf {r : ℝ | ∃ a b : ℕ, G.HasABFractionalColoring a b ∧ (a : ℝ) / (b : ℝ) = r} := by
  set S : Set ℝ := {r : ℝ | ∃ a b : ℕ, G.HasABFractionalColoring a b ∧ (a : ℝ) / (b : ℝ) = r}
  by_cases hV : Nonempty V
  · obtain ⟨a, b, hab, hEq⟩ := G.exists_hasABFractionalColoring_eq_fractionalChromaticNumber
    refine (IsLeast.csInf_eq ?_).symm
    refine ⟨⟨a, b, hab, hEq⟩, ?_⟩
    rintro r ⟨a', b', hab', rfl⟩
    exact hab'.fractionalChromaticNumber_le
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [G.fractionalChromaticNumber_of_isEmpty]
    have hne : S.Nonempty := ⟨1, 1, 1, hasABFractionalColoring_of_isEmpty G le_rfl le_rfl, by simp⟩
    have hbdd : BddBelow S := ⟨0, by
      rintro r ⟨a, b, _, rfl⟩
      exact div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)⟩
    refine le_antisymm (le_csInf hne fun r hr ↦ ?_) ?_
    · obtain ⟨a, b, _, rfl⟩ := hr
      exact div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
    · by_contra hgt
      push Not at hgt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgt
      have hmem : (1 : ℝ) / ((n : ℝ) + 1) ∈ S := by
        refine ⟨1, n + 1, hasABFractionalColoring_of_isEmpty G le_rfl (Nat.succ_pos n), ?_⟩
        push_cast
        rfl
      exact not_lt_of_ge (csInf_le hbdd hmem) hn

/-- If `G.fractionalChromaticNumber ≤ c` with `0 < c`, then `G` admits an `(a, b)`-fractional
coloring with `a / b ≤ c`. -/
theorem exists_hasABFractionalColoring_le {G : SimpleGraph V} {c : ℝ}
    (hc : 0 < c) (h : G.fractionalChromaticNumber ≤ c) :
    ∃ a b : ℕ, G.HasABFractionalColoring a b ∧ (a : ℝ) / (b : ℝ) ≤ c := by
  by_cases hV : Nonempty V
  · obtain ⟨a, b, hab, hEq⟩ := G.exists_hasABFractionalColoring_eq_fractionalChromaticNumber
    exact ⟨a, b, hab, hEq.trans_le h⟩
  · have : IsEmpty V := not_nonempty_iff.mp hV
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
    refine ⟨1, n + 1, hasABFractionalColoring_of_isEmpty G le_rfl (Nat.succ_pos n), ?_⟩
    exact le_of_lt (by simpa using hn)

/-- Every canonical `(a, b)`-multicolorable finite simple graph with `1 ≤ b` satisfies
`G.fractionalChromaticNumber ≤ a / b`. -/
theorem MultiColorable.fractionalChromaticNumber_le {G : SimpleGraph V} {a b : ℕ}
    (hb : 1 ≤ b) (h : G.MultiColorable a b) :
    G.fractionalChromaticNumber ≤ (a : ℝ) / (b : ℝ) := by
  by_cases ha : 1 ≤ a
  · exact (h.hasABFractionalColoring ha hb).fractionalChromaticNumber_le
  · have ha0 : a = 0 := by omega
    subst ha0
    have : IsEmpty V := ⟨fun v ↦ by
      obtain ⟨C⟩ := h
      have hc : (C v).card = b := C.card_apply v
      have hle : (C v).card ≤ Fintype.card (Fin 0) := Finset.card_le_univ (C v)
      simp only [Fintype.card_fin, nonpos_iff_eq_zero] at hle
      omega⟩
    rw [G.fractionalChromaticNumber_of_isEmpty]
    simp

/-- For every `b ≥ 1`, `G.fractionalChromaticNumber ≤ G.multiChromaticNumber b / b`. -/
theorem fractionalChromaticNumber_le_multiChromaticNumber_div (G : SimpleGraph V) {b : ℕ}
    (hb : 1 ≤ b) :
    G.fractionalChromaticNumber ≤ (G.multiChromaticNumber b : ℝ) / (b : ℝ) :=
  (G.multiChromaticNumber_spec b).fractionalChromaticNumber_le hb

/-- Every finite simple graph on a nonempty vertex type satisfies
`(a : ℝ) / (b : ℝ) = G.fractionalChromaticNumber` for some `1 ≤ a`, `1 ≤ b` with
`G.MultiColorable a b`. -/
theorem exists_multiColorable_eq_fractionalChromaticNumber [Nonempty V] (G : SimpleGraph V) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ G.MultiColorable a b ∧
      (a : ℝ) / (b : ℝ) = G.fractionalChromaticNumber := by
  obtain ⟨a, b, hab, hEq⟩ := G.exists_hasABFractionalColoring_eq_fractionalChromaticNumber
  exact ⟨a, b, hab.1, hab.2.1, hab.multiColorable, hEq⟩

/-- Every finite simple graph on a nonempty vertex type attains its fractional chromatic number as
`G.multiChromaticNumber b / b` for some `b ≥ 1`. -/
theorem exists_multiChromaticNumber_div_eq_fractionalChromaticNumber [Nonempty V]
    (G : SimpleGraph V) :
    ∃ b : ℕ, 1 ≤ b ∧ (G.multiChromaticNumber b : ℝ) / (b : ℝ) = G.fractionalChromaticNumber := by
  obtain ⟨a, b, _, hb, hab, hEq⟩ := G.exists_multiColorable_eq_fractionalChromaticNumber
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  refine ⟨b, hb, le_antisymm ?_ (G.fractionalChromaticNumber_le_multiChromaticNumber_div hb)⟩
  calc
    (G.multiChromaticNumber b : ℝ) / (b : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast G.multiChromaticNumber_le hab) hb_pos.le
    _ = G.fractionalChromaticNumber := hEq

/-- The fractional chromatic number of any finite simple graph `G` equals the infimum of `a / b`
over all pairs `1 ≤ a`, `1 ≤ b` for which `G.MultiColorable a b`. -/
theorem fractionalChromaticNumber_eq_sInf_multiColorable (G : SimpleGraph V) :
    G.fractionalChromaticNumber =
      sInf {r : ℝ | ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ G.MultiColorable a b ∧ (a : ℝ) / (b : ℝ) = r} := by
  rw [G.fractionalChromaticNumber_eq_sInf_ab]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, hasABFractionalColoring_iff_multiColorable]
  constructor <;> rintro ⟨a, b, h1, h2⟩
  · exact ⟨a, b, h1.1, h1.2.1, h1.2.2, h2⟩
  · exact ⟨a, b, ⟨h1, h2.1, h2.2.1⟩, h2.2.2⟩

/-- If `G.fractionalChromaticNumber ≤ c` with `0 < c`, then there exist `1 ≤ a` and `1 ≤ b` with
`G.MultiColorable a b` and `a / b ≤ c`. -/
theorem exists_multiColorable_le {G : SimpleGraph V} {c : ℝ}
    (hc : 0 < c) (h : G.fractionalChromaticNumber ≤ c) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ G.MultiColorable a b ∧ (a : ℝ) / (b : ℝ) ≤ c := by
  obtain ⟨a, b, hab, hle⟩ := exists_hasABFractionalColoring_le hc h
  exact ⟨a, b, hab.1, hab.2.1, hab.multiColorable, hle⟩

end EquivalenceWithFractionalChromaticNumber

/-! ### 3. Weighted Independent-Set LP Duality Characterization -/

section WeightedIndepSetDuality

variable {V : Type*} [Fintype V]

private lemma sum_mul_vertexWeight_eq (G : SimpleGraph V) (w : V → ℝ) (γ : Finset V → ℝ) :
    ∑ v : V, w v * G.vertexWeight γ v = ∑ S ∈ G.indepSets, (∑ v ∈ S, w v) * γ S := by
  classical
  have hvw (v : V) : G.vertexWeight γ v = ∑ S ∈ G.indepSets, if v ∈ S then γ S else 0 := by
    rw [vertexWeight_def, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S; simp [mem_indepSets_iff]
  calc
    ∑ v : V, w v * G.vertexWeight γ v
        = ∑ v : V, ∑ S ∈ G.indepSets, w v * (if v ∈ S then γ S else 0) :=
          Finset.sum_congr rfl fun v _ ↦ by rw [hvw, Finset.mul_sum]
    _ = ∑ S ∈ G.indepSets, ∑ v : V, w v * (if v ∈ S then γ S else 0) := Finset.sum_comm
    _ = ∑ S ∈ G.indepSets, (∑ v ∈ S, w v) * γ S :=
          Finset.sum_congr rfl fun S _ ↦ by
            rw [Finset.sum_mul]
            trans ∑ v : V, if v ∈ S then w v * γ S else 0
            · exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
            · simp [Finset.sum_ite_mem]

/-- **Weighted independent-set sufficiency**: if `0 < c` and every nonnegative vertex weighting
admits an independent set carrying at least fraction `c` of the total weight, then
`G.fractionalChromaticNumber ≤ c⁻¹`. -/
theorem fractionalChromaticNumber_le_of_forall_weighted_indepSet {G : SimpleGraph V} {c : ℝ}
    (hc : 0 < c)
    (h : ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ c * ∑ v, w v ≤ ∑ v ∈ S, w v) :
    G.fractionalChromaticNumber ≤ c⁻¹ := by
  obtain ⟨μ, hμ, hμ_sum⟩ := G.exists_isFractionalClique_eq_fractionalChromaticNumber
  obtain ⟨S, hS, hle⟩ := h μ hμ.nonneg
  have h1 : c * G.fractionalChromaticNumber ≤ 1 := by
    rw [← hμ_sum]
    exact hle.trans (hμ.sum_le_one (mem_indepSets_iff.mpr hS))
  calc
    G.fractionalChromaticNumber = c⁻¹ * (c * G.fractionalChromaticNumber) := by
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
    _ = c⁻¹ := mul_one _

/-- **Weighted independent-set necessity**: if `0 < C` and `G.fractionalChromaticNumber ≤ C`, then
every nonnegative vertex weighting admits an independent set carrying at least fraction `C⁻¹` of
the total weight. -/
theorem exists_weighted_indepSet_of_fractionalChromaticNumber_le {G : SimpleGraph V} {C : ℝ}
    (hC : 0 < C) (h : G.fractionalChromaticNumber ≤ C) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ C⁻¹ * ∑ v, w v ≤ ∑ v ∈ S, w v := by
  have hsum_nonneg : 0 ≤ ∑ v : V, w v := Finset.sum_nonneg fun v _ ↦ hw v
  rcases hsum_nonneg.eq_or_lt with hsum0 | hsum_pos
  · exact ⟨∅, by simp [IsIndepSet], by simp [← hsum0]⟩
  · obtain ⟨γ, hγ, hγ_tot⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
    by_contra hnone
    push Not at hnone
    have hlt : ∀ S ∈ G.indepSets, ∑ v ∈ S, w v < C⁻¹ * ∑ v, w v :=
      fun S hS ↦ hnone S (mem_indepSets_iff.mp hS)
    have hchain : ∑ v : V, w v ≤ ∑ S ∈ G.indepSets, (∑ v ∈ S, w v) * γ S := by
      calc
        ∑ v : V, w v ≤ ∑ v : V, w v * G.vertexWeight γ v :=
          Finset.sum_le_sum fun v _ ↦ by
            simpa using mul_le_mul_of_nonneg_left (hγ.one_le_vertexWeight v) (hw v)
        _ = ∑ S ∈ G.indepSets, (∑ v ∈ S, w v) * γ S := sum_mul_vertexWeight_eq G w γ
    have hex_pos : ∃ S₀ ∈ G.indepSets, 0 < γ S₀ := by
      by_contra hno_pos
      push Not at hno_pos
      have hzero : ∑ S ∈ G.indepSets, (∑ v ∈ S, w v) * γ S = 0 :=
        Finset.sum_eq_zero fun S hS ↦ by
          rw [le_antisymm (hno_pos S hS) (hγ.nonneg hS), mul_zero]
      linarith
    obtain ⟨S₀, hS₀_mem, hS₀_pos⟩ := hex_pos
    have hstrict :
        ∑ S ∈ G.indepSets, (∑ v ∈ S, w v) * γ S <
          ∑ S ∈ G.indepSets, (C⁻¹ * ∑ v, w v) * γ S :=
      Finset.sum_lt_sum
        (fun S hS ↦ mul_le_mul_of_nonneg_right (hlt S hS).le (hγ.nonneg hS))
        ⟨S₀, hS₀_mem, mul_lt_mul_of_pos_right (hlt S₀ hS₀_mem) hS₀_pos⟩
    have hbound : ∑ S ∈ G.indepSets, (C⁻¹ * ∑ v, w v) * γ S ≤ ∑ v : V, w v := by
      calc
        ∑ S ∈ G.indepSets, (C⁻¹ * ∑ v, w v) * γ S
            = (C⁻¹ * ∑ v, w v) * G.totalWeight γ := by
              rw [totalWeight_def, ← Finset.mul_sum]
        _ ≤ (C⁻¹ * ∑ v, w v) * C :=
              mul_le_mul_of_nonneg_left (hγ_tot.trans_le h)
                (mul_nonneg (inv_nonneg.mpr hC.le) hsum_pos.le)
        _ = ∑ v : V, w v := by
              rw [mul_comm (C⁻¹) (∑ v, w v), mul_assoc, inv_mul_cancel₀ hC.ne', mul_one]
    linarith

/-- **Weighted independent-set LP duality characterization**: for `0 < c`,
`G.fractionalChromaticNumber ≤ c⁻¹` holds if and only if every nonnegative vertex weighting admits
an independent set carrying at least fraction `c` of the total weight. -/
theorem fractionalChromaticNumber_le_inv_iff_forall_weighted_indepSet {G : SimpleGraph V} {c : ℝ}
    (hc : 0 < c) :
    G.fractionalChromaticNumber ≤ c⁻¹ ↔
      ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
        ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ c * ∑ v, w v ≤ ∑ v ∈ S, w v :=
  ⟨fun h w hw ↦ by
    simpa [inv_inv] using
      exists_weighted_indepSet_of_fractionalChromaticNumber_le (inv_pos.mpr hc) h w hw,
    fractionalChromaticNumber_le_of_forall_weighted_indepSet hc⟩

/-- Equivalent form of the weighted independent-set characterization for
`G.fractionalChromaticNumber ≤ C` with `0 < C`. -/
theorem fractionalChromaticNumber_le_iff_forall_weighted_indepSet {G : SimpleGraph V} {C : ℝ}
    (hC : 0 < C) :
    G.fractionalChromaticNumber ≤ C ↔
      ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
        ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ C⁻¹ * ∑ v, w v ≤ ∑ v ∈ S, w v := by
  simpa [inv_inv] using
    fractionalChromaticNumber_le_inv_iff_forall_weighted_indepSet (G := G) (inv_pos.mpr hC)

end WeightedIndepSetDuality

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial positive witness for `IsABFractionalColoring`: the five non-adjacent pairs
`{i, i + 2}` form a `(5, 2)`-fractional coloring of `cycleGraph 5`. -/
theorem isABFractionalColoring_cycleGraph_five :
    (cycleGraph 5).IsABFractionalColoring 5 2 (fun i : Fin 5 ↦ {i, i + 2}) := by
  rw [isABFractionalColoring_iff]
  refine ⟨fun i a ha b hb _ hadj ↦ ?_, by decide⟩
  have h : ∀ (j x y : Fin 5), (x = j ∨ x = j + 2) → (y = j ∨ y = j + 2) →
      ¬ (cycleGraph 5).Adj x y := by decide
  exact h i a b (by simpa using ha) (by simpa using hb) hadj

/-- Nontrivial negative witness for `IsABFractionalColoring`: the constant empty family fails to
be a `(5, 2)`-fractional coloring of `cycleGraph 5`. -/
theorem not_isABFractionalColoring_cycleGraph_five_empty :
    ¬ (cycleGraph 5).IsABFractionalColoring 5 2 (fun _ : Fin 5 ↦ ∅) := by
  intro h
  have h0 := h.card_ge 0
  simp at h0

/-- Nontrivial positive witness for `HasABFractionalColoring`: `cycleGraph 5` admits a
`(5, 2)`-fractional coloring. -/
theorem hasABFractionalColoring_cycleGraph_five :
    (cycleGraph 5).HasABFractionalColoring 5 2 :=
  ⟨by decide, by decide, _, isABFractionalColoring_cycleGraph_five⟩

/-- Nontrivial negative witness for `HasABFractionalColoring`: `cycleGraph 5` admits no
`(4, 2)`-fractional coloring since `χ_f(C_5) = 5 / 2 > 4 / 2`. -/
theorem not_hasABFractionalColoring_cycleGraph_five_four_two :
    ¬ (cycleGraph 5).HasABFractionalColoring 4 2 := by
  intro h
  have hle := h.fractionalChromaticNumber_le
  rw [fractionalChromaticNumber_cycleGraph_five] at hle
  norm_num at hle

/-- Nontrivial positive witness for canonical `SimpleGraph.MultiColorable`: `cycleGraph 5` is
`(5, 2)`-multicolorable. -/
theorem multiColorable_cycleGraph_five : (cycleGraph 5).MultiColorable 5 2 :=
  hasABFractionalColoring_cycleGraph_five.multiColorable

/-- Nontrivial negative witness for canonical `SimpleGraph.MultiColorable`: `cycleGraph 5` is not
`(4, 2)`-multicolorable since `χ_f(C_5) = 5 / 2 > 4 / 2`. -/
theorem not_multiColorable_cycleGraph_five_four_two : ¬ (cycleGraph 5).MultiColorable 4 2 := by
  intro h
  exact not_hasABFractionalColoring_cycleGraph_five_four_two
    (h.hasABFractionalColoring (by decide) (by decide))

end Witnesses

end SimpleGraph
