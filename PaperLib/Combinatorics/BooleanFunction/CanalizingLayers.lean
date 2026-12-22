/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BooleanFunction.Canalizing

/-!
# Canalizing Layers, Layer Peeling, and Layer Count Bounds

This module develops the canonical layer stratification of Boolean functions on finite hypercubes:

1. **First canalizing layer and canonical layer inputs/output**:
   `BooleanFunction.canalizingLayerSet`, `BooleanFunction.layerOutput`, and
   `BooleanFunction.layerInput`, proving that every variable in `canalizingLayerSet f` is
   essential and canalizes $f$ with its canonical input `layerInput f i` and shared output
   `layerOutput f`.
2. **Subset and full-layer peeling**: `BooleanFunction.peelLayerSubset` and
   `BooleanFunction.peelFirstLayer`, proving that fixing any subset $S \subseteq
   \mathrm{canalizingLayerSet}(f)$ to its non-canalizing inputs preserves all remaining
   first-layer canalizing variables and reduces `BooleanFunction.canalizingDepth` by $|S|$.
3. **Canalizing layer count, invariance, and nested canalizing bound**:
   `BooleanFunction.numCanalizingLayers`, proving `numCanalizingLayers f ≤ canalizingDepth f`,
   invariance under coordinate relabeling (`BooleanFunction.numCanalizingLayers_relabelVars`) and
   subcube lifting (`BooleanFunction.numCanalizingLayers_embedSubcube`), and the upper bound
   `BooleanFunction.numCanalizingLayers_le_card_sub_one_of_nested` showing that every nested
   canalizing function on $n \ge 2$ variables has at most $n - 1$ canalizing layers.

## Main definitions

- `BooleanFunction.canalizingLayerSet`, `BooleanFunction.layerOutput`,
  `BooleanFunction.layerInput`: first canalizing layer and canonical canalizing inputs and output.
- `BooleanFunction.peelLayerSubset`, `BooleanFunction.peelFirstLayer`: subset and first-layer
  peeled restrictions.
- `BooleanFunction.numCanalizingLayers`: canalizing layer count obtained by recursive peeling.

## Main results

- `BooleanFunction.isCanalizingVar_layerInput_layerOutput`: canonical canalizing input/output
  property on the first canalizing layer.
- `BooleanFunction.isCanalizingVar_peelLayerSubset`,
  `BooleanFunction.canalizingDepth_peelLayerSubset_add_card`,
  `BooleanFunction.canalizingDepth_peelFirstLayer_add_card`: layer peeling invariance and exact
  depth reduction.
- `BooleanFunction.numCanalizingLayers_le_canalizingDepth`,
  `BooleanFunction.numCanalizingLayers_relabelVars`,
  `BooleanFunction.numCanalizingLayers_embedSubcube`,
  `BooleanFunction.numCanalizingLayers_le_card_sub_one_of_nested`: canalizing layer count
  bounds, relabeling/subcube invariance, and the $1 \le r \le n - 1$ bound for nested canalizing
  functions.

## References

- Q. He and M. Macauley, *Stratification and enumeration of Boolean functions by canalizing
  depth*, Phys. D **314** (2016), 1–8, `doi:10.1016/j.physd.2015.09.016`.
- W. Just, I. Shmulevich, and J. Konvalina, *The number and probability of canalizing functions*,
  Phys. D **197** (2004), 211–221, `doi:10.1016/j.physd.2004.07.002`.
- S. Kauffman, C. Peterson, B. Samuelsson, and C. Troein, *Random Boolean network models and the
  yeast transcriptional network*, Proc. Natl. Acad. Sci. U.S.A. **100** (2003).
- L. Layne, E. Dimitrova, and M. Macauley, *Nested canalyzing depth and network stability*,
  Bull. Math. Biol. **74** (2012).
- Y. Li, J. O. Adeyeye, D. Murrugarra, B. Aguilar, and R. Laubenbacher, *Boolean nested
  canalizing functions: A comprehensive analysis*, Theor. Comput. Sci. **481** (2013).
* Claus Kadelka, *On the number of non-degenerate canalizing Boolean functions*,
  arXiv:2510.26556 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanFunction

/-! ### First Canalizing Layer and Layer Peeling -/

section FirstLayer

variable {ι : Type*} [Fintype ι]

/-- The set of all first-layer canalizing variables of $f : (\iota \to \mathrm{Bool}) \to
\mathrm{Bool}$. -/
@[expose] noncomputable def canalizingLayerSet (f : (ι → Bool) → Bool) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i ↦ ∃ a b : Bool, IsCanalizingVar f i a b)

/-- Definitional unfolding of `BooleanFunction.canalizingLayerSet`. -/
lemma canalizingLayerSet_def (f : (ι → Bool) → Bool) :
    canalizingLayerSet f = by
      classical
      exact Finset.univ.filter (fun i ↦ ∃ a b : Bool, IsCanalizingVar f i a b) :=
  rfl

/-- Membership characterization for `BooleanFunction.canalizingLayerSet`. -/
lemma mem_canalizingLayerSet_iff {f : (ι → Bool) → Bool} {i : ι} :
    i ∈ canalizingLayerSet f ↔ ∃ a b : Bool, IsCanalizingVar f i a b := by
  classical
  simp [canalizingLayerSet_def]

/-- `canalizingLayerSet f` is nonempty if and only if $f$ is canalizing. -/
lemma canalizingLayerSet_nonempty_iff {f : (ι → Bool) → Bool} :
    (canalizingLayerSet f).Nonempty ↔ IsCanalizing f := by
  rw [isCanalizing_def]
  simp [Finset.Nonempty, mem_canalizingLayerSet_iff]

/-- `canalizingLayerSet f` is empty if and only if $f$ is not canalizing. -/
lemma canalizingLayerSet_eq_empty_iff {f : (ι → Bool) → Bool} :
    canalizingLayerSet f = ∅ ↔ ¬ IsCanalizing f := by
  rw [← Finset.not_nonempty_iff_eq_empty, canalizingLayerSet_nonempty_iff]

/-- Every first-layer canalizing variable is essential. -/
lemma canalizingLayerSet_subset_essentialVars [DecidableEq ι] (f : (ι → Bool) → Bool) :
    canalizingLayerSet f ⊆ essentialVars f := by
  intro i hi
  obtain ⟨a, b, hiab⟩ := mem_canalizingLayerSet_iff.mp hi
  exact mem_essentialVars_iff.mpr hiab.isEssential

/-- The canonical canalized output shared by all variables in `canalizingLayerSet f`, defined
as `true` iff some variable canalizes $f$ to `true`. -/
@[expose] noncomputable def layerOutput (f : (ι → Bool) → Bool) : Bool := by
  classical
  exact decide (∃ (i : ι) (a : Bool), IsCanalizingVar f i a true)

/-- The canonical canalizing input of variable $i \in \iota$ for $f$ aligned with
`layerOutput f`. -/
@[expose] noncomputable def layerInput (f : (ι → Bool) → Bool) (i : ι) : Bool := by
  classical
  exact decide (IsCanalizingVar f i true (layerOutput f))

/-- Every variable $i \in \mathrm{canalizingLayerSet}(f)$ canalizes $f$ with input
`layerInput f i` and shared output `layerOutput f`. -/
theorem isCanalizingVar_layerInput_layerOutput {f : (ι → Bool) → Bool} {i : ι}
    (hi : i ∈ canalizingLayerSet f) :
    IsCanalizingVar f i (layerInput f i) (layerOutput f) := by
  classical
  obtain ⟨a, b, hiab⟩ := mem_canalizingLayerSet_iff.mp hi
  -- Step 1: Show `i` canalizes `f` with output `layerOutput f` for some input `a'`.
  have hex_out : ∃ a' : Bool, IsCanalizingVar f i a' (layerOutput f) := by
    by_cases htrue : ∃ (i₀ : ι) (a₀ : Bool), IsCanalizingVar f i₀ a₀ true
    · have hout : layerOutput f = true := by
        unfold layerOutput
        exact decide_eq_true htrue
      rw [hout]
      obtain ⟨i₀, a₀, hi₀⟩ := htrue
      by_cases hii₀ : i = i₀
      · subst hii₀
        exact ⟨a₀, hi₀⟩
      · have hb : b = true := hiab.output_eq_of_ne hii₀ hi₀
        exact ⟨a, hb ▸ hiab⟩
    · have hout : layerOutput f = false := by
        unfold layerOutput
        exact decide_eq_false htrue
      rw [hout]
      cases b
      · exact ⟨a, hiab⟩
      · exact False.elim (htrue ⟨i, a, hiab⟩)
  -- Step 2: Uniqueness of the canalizing input identifies `a'` with `layerInput f i`.
  obtain ⟨a', ha'⟩ := hex_out
  have hinput_eq : layerInput f i = a' := by
    unfold layerInput
    cases a'
    · refine decide_eq_false fun htrue ↦ ?_
      have heq := htrue.input_eq_of_output_eq rfl ha'
      cases heq
    · exact decide_eq_true ha'
  rwa [hinput_eq]

/-- Restrict $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ to $\{j \in \iota \mid j \notin
S\}$ by setting every $i \in S$ to its non-canalizing value `!(layerInput f i)`. -/
@[expose] noncomputable def peelLayerSubset [DecidableEq ι] (f : (ι → Bool) → Bool)
    (S : Finset ι) (y : {j : ι // j ∉ S} → Bool) : Bool :=
  f (fun j ↦ if h : j ∈ S then !(layerInput f j) else y ⟨j, h⟩)

/-- Definitional unfolding of `BooleanFunction.peelLayerSubset`. -/
lemma peelLayerSubset_def [DecidableEq ι] (f : (ι → Bool) → Bool) (S : Finset ι) :
    peelLayerSubset f S =
      fun y ↦ f (fun j ↦ if h : j ∈ S then !(layerInput f j) else y ⟨j, h⟩) :=
  rfl

/-- Peel the entire first canalizing layer `canalizingLayerSet f` by fixing every first-layer
variable to its non-canalizing value. -/
@[expose] noncomputable def peelFirstLayer [DecidableEq ι] (f : (ι → Bool) → Bool)
    (y : {j : ι // j ∉ canalizingLayerSet f} → Bool) : Bool :=
  peelLayerSubset f (canalizingLayerSet f) y

/-- Definitional unfolding of `BooleanFunction.peelFirstLayer`. -/
lemma peelFirstLayer_def [DecidableEq ι] (f : (ι → Bool) → Bool) :
    peelFirstLayer f = peelLayerSubset f (canalizingLayerSet f) :=
  rfl

/-- Peeling any subset $S \subseteq \mathrm{canalizingLayerSet}(f)$ preserves every remaining
first-layer canalizing variable $j \in \mathrm{canalizingLayerSet}(f) \setminus S$ with the
same canalizing input and canalized output. -/
theorem isCanalizingVar_peelLayerSubset [DecidableEq ι] {f : (ι → Bool) → Bool} {S : Finset ι}
    (hS : S ⊆ canalizingLayerSet f) {j : ι} (hj : j ∈ canalizingLayerSet f \ S) :
    IsCanalizingVar (peelLayerSubset f S) ⟨j, (Finset.mem_sdiff.mp hj).2⟩
      (layerInput f j) (layerOutput f) := by
  obtain ⟨hj_can, hjS⟩ := Finset.mem_sdiff.mp hj
  have hj_var := isCanalizingVar_layerInput_layerOutput hj_can
  refine ⟨fun y hy ↦ hj_var.1 _ ?_, ?_⟩
  · simp [hjS, hy]
  · obtain ⟨_, x₀, hx₀j, hx₀f⟩ := hj_var
    refine ⟨fun u : {u : ι // u ∉ S} ↦ x₀ u.val, ?_, ?_⟩
    · simpa using hx₀j
    · have hx₀_eq :
          (fun j ↦ if _ : j ∈ S then !(layerInput f j) else x₀ j) = x₀ := by
        ext u
        by_cases huS : u ∈ S
        · simp only [huS, ↓reduceDIte]
          have hu_var := isCanalizingVar_layerInput_layerOutput (hS huS)
          have hne : x₀ u ≠ layerInput f u := fun heq ↦ hx₀f (hu_var.1 x₀ heq)
          exact (Bool.eq_not_of_ne hne).symm
        · simp [huS]
      rw [peelLayerSubset_def]
      dsimp only
      rw [hx₀_eq]
      exact hx₀f

/-- Peeling any subset $S \subseteq \mathrm{canalizingLayerSet}(f)$ lowers the canalizing depth
of $f$ by $|S|$. -/
theorem canalizingDepth_peelLayerSubset_add_card [DecidableEq ι] {f : (ι → Bool) → Bool}
    {S : Finset ι} (hS : S ⊆ canalizingLayerSet f) :
    canalizingDepth (peelLayerSubset f S) + S.card = canalizingDepth f := by
  induction S using Finset.induction_on with
  | empty =>
    let e : {j : ι // j ∉ (∅ : Finset ι)} ≃ ι :=
      { toFun := Subtype.val
        invFun := fun j ↦ ⟨j, Finset.notMem_empty j⟩
        left_inv := fun u ↦ by ext; rfl
        right_inv := fun _ ↦ rfl }
    have hpeel : peelLayerSubset f ∅ = relabelVars e f := by
      ext y
      rw [peelLayerSubset_def, relabelVars_def]
      simp [e]
    rw [hpeel, canalizingDepth_relabelVars, Finset.card_empty, Nat.add_zero]
  | insert i S hiS ih =>
    have hsub : S ⊆ canalizingLayerSet f := (Finset.insert_subset_iff.mp hS).2
    have hi_can : i ∈ canalizingLayerSet f := (Finset.insert_subset_iff.mp hS).1
    have hi_sdiff : i ∈ canalizingLayerSet f \ S := Finset.mem_sdiff.mpr ⟨hi_can, hiS⟩
    have hi_var := isCanalizingVar_peelLayerSubset hsub hi_sdiff
    let e : {u : ι // u ∉ insert i S} ≃ {v : {u : ι // u ∉ S} // v ≠ ⟨i, hiS⟩} :=
      { toFun := fun u ↦
          ⟨⟨u.val, fun h ↦ u.property (Finset.mem_insert_of_mem h)⟩,
            fun h ↦ u.property (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h)))⟩
        invFun := fun v ↦
          ⟨v.val.val, fun h ↦ by
            rcases Finset.mem_insert.mp h with hv_eq | hvS
            · exact v.property (Subtype.ext hv_eq)
            · exact v.val.property hvS⟩
        left_inv := fun u ↦ by ext; rfl
        right_inv := fun v ↦ by ext; rfl }
    have hcomm : peelLayerSubset f (insert i S) =
        relabelVars e (restrictVar ⟨i, hiS⟩ (!(layerInput f i)) (peelLayerSubset f S)) := by
      ext y
      rw [peelLayerSubset_def, relabelVars_def]
      simp only [restrictVar_apply, peelLayerSubset_def]
      congr 1
      ext u
      by_cases hui : u = i
      · subst hui
        simp
      · by_cases huS : u ∈ S
        · simp [hui, huS]
        · have hu_ins : u ∉ insert i S := by simp [hui, huS]
          have hne_sub : (⟨u, huS⟩ : {v : ι // v ∉ S}) ≠ ⟨i, hiS⟩ :=
            fun h ↦ hui (congrArg Subtype.val h)
          let hv : {v : {u : ι // u ∉ S} // v ≠ ⟨i, hiS⟩} := ⟨⟨u, huS⟩, hne_sub⟩
          simp only [huS, hu_ins, ↓reduceDIte]
          rw [extendVar_apply_ne _ _ _ hv]
          rfl
    rw [hcomm, canalizingDepth_relabelVars, Finset.card_insert_of_notMem hiS]
    have hd := canalizingDepth_eq_succ_of_isCanalizingVar hi_var
    have hih := ih hsub
    omega

/-- Peeling the entire first canalizing layer lowers the canalizing depth of $f$ by
$|\mathrm{canalizingLayerSet}(f)|$. -/
theorem canalizingDepth_peelFirstLayer_add_card [DecidableEq ι] (f : (ι → Bool) → Bool) :
    canalizingDepth (peelFirstLayer f) + (canalizingLayerSet f).card = canalizingDepth f :=
  canalizingDepth_peelLayerSubset_add_card subset_rfl

end FirstLayer

/-! ### Canalizing Layer Count, Invariance, and Nested Canalizing Bound -/

private lemma card_subtype_notMem_canalizingLayerSet_lt {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → Bool} [Fintype {j : ι // j ∉ canalizingLayerSet f}]
    (hcan : IsCanalizing f) :
    Fintype.card {j : ι // j ∉ canalizingLayerSet f} < Fintype.card ι := by
  obtain ⟨i, hi⟩ := canalizingLayerSet_nonempty_iff.mpr hcan
  exact Fintype.card_subtype_lt (p := fun j : ι ↦ j ∉ canalizingLayerSet f) (x := i) (by simp [hi])

/-- The number of *canalizing layers* of a Boolean function $f : (\iota \to \mathrm{Bool}) \to
\mathrm{Bool}$, obtained by recursively peeling the first canalizing layer until reaching a
non-canalizing core function. -/
@[expose] noncomputable def numCanalizingLayers :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], ((ι → Bool) → Bool) → ℕ
  | _, _, _, f =>
      by
        classical
        exact if h : IsCanalizing f then
          1 + numCanalizingLayers (peelFirstLayer f)
        else 0
termination_by ι _ _ _ => Fintype.card ι
decreasing_by
  exact card_subtype_notMem_canalizingLayerSet_lt h

section LayerCountProps

variable {ι : Type*} [Fintype ι]

/-- A non-canalizing Boolean function has $0$ canalizing layers. -/
lemma numCanalizingLayers_of_not_isCanalizing [DecidableEq ι] {f : (ι → Bool) → Bool}
    (h : ¬ IsCanalizing f) :
    numCanalizingLayers f = 0 := by
  rw [numCanalizingLayers.eq_1, dite_eq_right_of_eq_false (eq_false h)]

/-- Unfolding of `BooleanFunction.numCanalizingLayers` for a canalizing Boolean function. -/
lemma numCanalizingLayers_of_isCanalizing [DecidableEq ι] {f : (ι → Bool) → Bool}
    (h : IsCanalizing f) :
    numCanalizingLayers f = 1 + numCanalizingLayers (peelFirstLayer f) := by
  rw [numCanalizingLayers.eq_1, dite_eq_left_of_eq_true (eq_true h)]

/-- A Boolean function has $0$ canalizing layers if and only if it is not canalizing. -/
lemma numCanalizingLayers_eq_zero_iff [DecidableEq ι] (f : (ι → Bool) → Bool) :
    numCanalizingLayers f = 0 ↔ ¬ IsCanalizing f := by
  by_cases h : IsCanalizing f
  · rw [numCanalizingLayers_of_isCanalizing h]
    simp [h]
  · rw [numCanalizingLayers_of_not_isCanalizing h]
    simp [h]

/-- A Boolean function has at least $1$ canalizing layer if and only if it is canalizing. -/
lemma one_le_numCanalizingLayers_iff [DecidableEq ι] (f : (ι → Bool) → Bool) :
    1 ≤ numCanalizingLayers f ↔ IsCanalizing f := by
  rw [← not_lt, Nat.lt_one_iff, numCanalizingLayers_eq_zero_iff, not_not]

/-- The number of canalizing layers of $f$ is at most its canalizing depth. -/
theorem numCanalizingLayers_le_canalizingDepth :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
      numCanalizingLayers f ≤ canalizingDepth f := by
  intro ι _ _ f
  generalize hn : Fintype.card ι = n
  induction n using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    by_cases hcan : IsCanalizing f
    · rw [numCanalizingLayers_of_isCanalizing hcan]
      have hne : (canalizingLayerSet f).Nonempty := canalizingLayerSet_nonempty_iff.mpr hcan
      have hlt : Fintype.card {j : ι // j ∉ canalizingLayerSet f} < n :=
        hn ▸ card_subtype_notMem_canalizingLayerSet_lt hcan
      have hih := ih _ hlt (peelFirstLayer f) rfl
      have hdepth := canalizingDepth_peelFirstLayer_add_card f
      have hcard_pos : 1 ≤ (canalizingLayerSet f).card := Finset.one_le_card.mpr hne
      omega
    · rw [numCanalizingLayers_of_not_isCanalizing hcan]
      exact Nat.zero_le _

/-- Variable relabeling preserves `BooleanFunction.layerOutput`. -/
lemma layerOutput_relabelVars {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (f : (ι → Bool) → Bool) :
    layerOutput (relabelVars e f) = layerOutput f := by
  classical
  unfold layerOutput
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨j, a, hj⟩
    exact ⟨e j, a, (isCanalizingVar_relabelVars_iff e f j a true).mp hj⟩
  · rintro ⟨i, a, hi⟩
    exact ⟨e.symm i, a,
      (isCanalizingVar_relabelVars_iff e f (e.symm i) a true).mpr (by simpa using hi)⟩

/-- Variable relabeling preserves `BooleanFunction.layerInput`. -/
lemma layerInput_relabelVars {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (f : (ι → Bool) → Bool) (j : κ) :
    layerInput (relabelVars e f) j = layerInput f (e j) := by
  classical
  unfold layerInput
  rw [layerOutput_relabelVars]
  congr 1
  exact propext (isCanalizingVar_relabelVars_iff e f j true (layerOutput f))

/-- Variable relabeling preserves `BooleanFunction.numCanalizingLayers`. -/
@[simp]
theorem numCanalizingLayers_relabelVars :
    ∀ {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
      (e : κ ≃ ι) (f : (ι → Bool) → Bool),
      numCanalizingLayers (relabelVars e f) = numCanalizingLayers f := by
  intro κ ι _ _ _ _ e f
  generalize hn : Fintype.card ι = n
  induction n using Nat.strong_induction_on generalizing κ ι with
  | ind n ih =>
    by_cases hcan : IsCanalizing f
    · have hcan' : IsCanalizing (relabelVars e f) := (isCanalizing_relabelVars_iff e f).mpr hcan
      rw [numCanalizingLayers_of_isCanalizing hcan', numCanalizingLayers_of_isCanalizing hcan]
      congr 1
      have hset : canalizingLayerSet (relabelVars e f) =
          (canalizingLayerSet f).map ⟨e.symm, e.symm.injective⟩ := by
        ext j
        simp only [mem_canalizingLayerSet_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨a, b, hjab⟩
          refine ⟨e j, ⟨a, b, (isCanalizingVar_relabelVars_iff e f j a b).mp hjab⟩,
            e.symm_apply_apply j⟩
        · rintro ⟨i, ⟨a, b, hiab⟩, rfl⟩
          exact ⟨a, b,
            (isCanalizingVar_relabelVars_iff e f (e.symm i) a b).mpr (by simpa using hiab)⟩
      have hmem_of_map : ∀ x : κ,
          x ∈ (canalizingLayerSet f).map ⟨e.symm, e.symm.injective⟩ →
            x ∈ canalizingLayerSet (relabelVars e f) := by
        rw [hset]
        exact fun _ h ↦ h
      let eSub : {u : κ // u ∉ canalizingLayerSet (relabelVars e f)} ≃
          {v : ι // v ∉ canalizingLayerSet f} :=
        { toFun := fun u ↦
            ⟨e u.val, fun hv ↦ u.property (hmem_of_map u.val
              (Finset.mem_map.mpr ⟨e u.val, hv, e.symm_apply_apply u.val⟩))⟩
          invFun := fun v ↦
            ⟨e.symm v.val, fun hu ↦ v.property (by
              rw [hset] at hu
              obtain ⟨i, hi, hei⟩ := Finset.mem_map.mp hu
              have hiv : i = v.val := e.symm.injective hei
              rwa [← hiv])⟩
          left_inv := fun u ↦ by ext; exact e.symm_apply_apply u.val
          right_inv := fun v ↦ by ext; exact e.apply_symm_apply v.val }
      have hpeel : peelFirstLayer (relabelVars e f) = relabelVars eSub (peelFirstLayer f) := by
        ext y
        simp only [peelFirstLayer_def, peelLayerSubset_def]
        rw [relabelVars_def (e := eSub)]
        conv_lhs => rw (occs := [1]) [relabelVars_def (e := e)]
        dsimp only
        congr 1
        funext i
        by_cases hi : i ∈ canalizingLayerSet f
        · have hmem : e.symm i ∈ canalizingLayerSet (relabelVars e f) :=
            hmem_of_map (e.symm i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
          simp only [hmem, hi, ↓reduceDIte]
          rw [layerInput_relabelVars, e.apply_symm_apply]
        · have hnot : e.symm i ∉ canalizingLayerSet (relabelVars e f) := by
            rw [hset]
            simp [hi]
          simp [hnot, hi, eSub]
      have hlt : Fintype.card {v : ι // v ∉ canalizingLayerSet f} < n :=
        hn ▸ card_subtype_notMem_canalizingLayerSet_lt hcan
      rw [hpeel, ih _ hlt eSub (peelFirstLayer f) rfl]
    · have hcan' : ¬ IsCanalizing (relabelVars e f) := by
        rwa [isCanalizing_relabelVars_iff]
      rw [numCanalizingLayers_of_not_isCanalizing hcan',
        numCanalizingLayers_of_not_isCanalizing hcan]

omit [Fintype ι] in
private lemma isCanalizingVar_embedSubcube_coe_iff (s : Finset ι) (g : (s → Bool) → Bool)
    (i : s) (a b : Bool) :
    IsCanalizingVar (embedSubcube s g) i.val a b ↔ IsCanalizingVar g i a b := by
  classical
  constructor
  · intro hi
    refine ⟨fun y hy ↦ ?_, ?_⟩
    · have h1 := hi.1 (fun k ↦ if hk : k ∈ s then y ⟨k, hk⟩ else false) (by simp [i.property, hy])
      simp only [embedSubcube_apply] at h1
      convert h1 using 2
      ext ⟨k, hk⟩
      simp [hk]
    · obtain ⟨x, hxi, hxf⟩ := hi.2
      exact ⟨fun u ↦ x u.val, hxi, hxf⟩
  · intro hi
    refine ⟨fun x hx ↦ hi.1 _ (by simpa using hx), ?_⟩
    obtain ⟨y, hyi, hyg⟩ := hi.2
    refine ⟨fun k ↦ if hk : k ∈ s then y ⟨k, hk⟩ else false, by simpa [i.property] using hyi, ?_⟩
    simp only [embedSubcube_apply]
    convert hyg using 2
    ext ⟨k, hk⟩
    simp [hk]

omit [Fintype ι] in
private lemma isCanalizingVar_embedSubcube_iff (s : Finset ι)
    (g : (s → Bool) → Bool) {i : ι} {a b : Bool} :
    IsCanalizingVar (embedSubcube s g) i a b ↔
      ∃ hi : i ∈ s, IsCanalizingVar g ⟨i, hi⟩ a b := by
  classical
  constructor
  · intro hi
    obtain ⟨his, _⟩ := (isEssential_embedSubcube_iff s g i).mp hi.isEssential
    exact ⟨his, (isCanalizingVar_embedSubcube_coe_iff s g ⟨i, his⟩ a b).mp hi⟩
  · rintro ⟨his, hi⟩
    exact (isCanalizingVar_embedSubcube_coe_iff s g ⟨i, his⟩ a b).mpr hi

private lemma canalizingLayerSet_embedSubcube (s : Finset ι)
    (g : (s → Bool) → Bool) :
    canalizingLayerSet (embedSubcube s g) =
      (canalizingLayerSet g).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  classical
  ext i
  simp only [mem_canalizingLayerSet_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, b, hiab⟩
    obtain ⟨his, hgi⟩ := (isCanalizingVar_embedSubcube_iff s g).mp hiab
    exact ⟨⟨i, his⟩, ⟨a, b, hgi⟩, rfl⟩
  · rintro ⟨⟨i, his⟩, ⟨a, b, hiab⟩, rfl⟩
    exact ⟨a, b, (isCanalizingVar_embedSubcube_coe_iff s g ⟨i, his⟩ a b).mpr hiab⟩

/-- Subcube lifting preserves `BooleanFunction.layerOutput`. -/
lemma layerOutput_embedSubcube (s : Finset ι) (g : (s → Bool) → Bool) :
    layerOutput (embedSubcube s g) = layerOutput g := by
  classical
  unfold layerOutput
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨i, a, hi⟩
    obtain ⟨his, hgi⟩ := (isCanalizingVar_embedSubcube_iff s g).mp hi
    exact ⟨⟨i, his⟩, a, hgi⟩
  · rintro ⟨⟨i, his⟩, a, hi⟩
    exact ⟨i, a, (isCanalizingVar_embedSubcube_coe_iff s g ⟨i, his⟩ a true).mpr hi⟩

/-- Subcube lifting preserves `BooleanFunction.layerInput` on coordinates in $s$. -/
lemma layerInput_embedSubcube (s : Finset ι) (g : (s → Bool) → Bool) (i : s) :
    layerInput (embedSubcube s g) i.val = layerInput g i := by
  classical
  unfold layerInput
  rw [layerOutput_embedSubcube]
  congr 1
  exact propext (isCanalizingVar_embedSubcube_coe_iff s g i true (layerOutput g))

/-- Lifting a Boolean function from a subset $s \subseteq \iota$ via `embedSubcube s` preserves
its number of canalizing layers. -/
@[simp]
theorem numCanalizingLayers_embedSubcube :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (g : (s → Bool) → Bool),
      numCanalizingLayers (embedSubcube s g) = numCanalizingLayers g := by
  intro ι _ _ s g
  generalize hm : s.card = m
  induction m using Nat.strong_induction_on generalizing ι s with
  | ind m ih =>
    by_cases hcan : IsCanalizing g
    · -- Step 1: Identify the first canalizing layer of `embedSubcube s g` with the image of `s`.
      have hcan_lift : IsCanalizing (embedSubcube s g) := by
        have hd : 1 ≤ canalizingDepth (embedSubcube s g) := by
          rw [canalizingDepth_embedSubcube]
          exact (one_le_canalizingDepth_iff g).mpr hcan
        exact (one_le_canalizingDepth_iff _).mp hd
      rw [numCanalizingLayers_of_isCanalizing hcan_lift, numCanalizingLayers_of_isCanalizing hcan]
      congr 1
      have hset := canalizingLayerSet_embedSubcube s g
      have hmem_of_map : ∀ x : ι,
          x ∈ (canalizingLayerSet g).map ⟨Subtype.val, Subtype.val_injective⟩ →
            x ∈ canalizingLayerSet (embedSubcube s g) := by
        rw [hset]
        exact fun _ h ↦ h
      -- Step 2: Commute `peelFirstLayer` with `embedSubcube` up to coordinate relabeling `e`.
      let s' : Finset {j : ι // j ∉ canalizingLayerSet (embedSubcube s g)} :=
        Finset.univ.filter (fun u ↦ u.val ∈ s)
      let e : {x : {j : ι // j ∉ canalizingLayerSet (embedSubcube s g)} // x ∈ s'} ≃
          {u : s // u ∉ canalizingLayerSet g} :=
        { toFun := fun u ↦
            ⟨⟨u.val.val, (Finset.mem_filter.mp u.property).2⟩, fun hmem ↦ u.val.property
                (hmem_of_map u.val.val
              (Finset.mem_map.mpr ⟨⟨u.val.val, (Finset.mem_filter.mp u.property).2⟩, hmem, rfl⟩))⟩
          invFun := fun u ↦
            ⟨⟨u.val.val, fun hmem ↦ u.property (by
              rw [hset] at hmem
              obtain ⟨v, hv, hvi⟩ := Finset.mem_map.mp hmem
              have huv : v = u.val := Subtype.ext hvi
              rwa [← huv])⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.val.property⟩⟩
          left_inv := fun u ↦ by ext; rfl
          right_inv := fun u ↦ by ext; rfl }
      have hpeel : peelFirstLayer (embedSubcube s g) =
          embedSubcube s' (relabelVars e (peelFirstLayer g)) := by
        ext y
        simp only [peelFirstLayer_def, peelLayerSubset_def, relabelVars_def, embedSubcube_apply]
        congr 1
        ext ⟨k, hk⟩
        by_cases hk_can : (⟨k, hk⟩ : s) ∈ canalizingLayerSet g
        · have hk_lift : k ∈ canalizingLayerSet (embedSubcube s g) :=
            hmem_of_map k (Finset.mem_map.mpr ⟨⟨k, hk⟩, hk_can, rfl⟩)
          simp only [hk_lift, hk_can, ↓reduceDIte]
          rw [layerInput_embedSubcube s g ⟨k, hk⟩]
        · have hk_not : k ∉ canalizingLayerSet (embedSubcube s g) := by
            intro hmem
            rw [hset] at hmem
            obtain ⟨u, hu, huk⟩ := Finset.mem_map.mp hmem
            have hu_eq : u = ⟨k, hk⟩ := Subtype.ext (by simpa using huk)
            exact hk_can (hu_eq ▸ hu)
          simp [hk_not, hk_can, e]
      -- Step 3: Decrease the subcube size `s'.card < m` and apply the induction hypothesis.
      have hcard_lt : s'.card < m := by
        have hbij : s'.card = (s \ (canalizingLayerSet g).map
            ⟨Subtype.val, Subtype.val_injective⟩).card := by
          refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
          · intro u hu
            have hks : u.val ∈ s := (Finset.mem_filter.mp hu).2
            have hnot : u.val ∉ (canalizingLayerSet g).map ⟨Subtype.val, Subtype.val_injective⟩ :=
                by
              rw [← hset]
              exact u.property
            exact Finset.mem_sdiff.mpr ⟨hks, hnot⟩
          · intro u₁ _ u₂ _ h
            exact Subtype.ext h
          · intro k hk
            obtain ⟨hks, hnot⟩ := Finset.mem_sdiff.mp hk
            have hnot' : k ∉ canalizingLayerSet (embedSubcube s g) := by
              rw [hset]
              exact hnot
            exact ⟨⟨k, hnot'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hks⟩, rfl⟩
        have hsub : (canalizingLayerSet g).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ s := by
          intro k hk
          obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hk
          exact u.property
        have hdiff := Finset.card_sdiff_add_card_eq_card hsub
        have hpos : 1 ≤ (canalizingLayerSet g).card :=
          Finset.one_le_card.mpr (canalizingLayerSet_nonempty_iff.mpr hcan)
        rw [Finset.card_map, hm] at hdiff
        omega
      rw [hpeel, ih _ hcard_lt s' _ rfl, numCanalizingLayers_relabelVars]
    · have hnot_lift : ¬ IsCanalizing (embedSubcube s g) := by
        intro h
        have hd : 1 ≤ canalizingDepth (embedSubcube s g) :=
          (one_le_canalizingDepth_iff _).mpr h
        rw [canalizingDepth_embedSubcube, one_le_canalizingDepth_iff] at hd
        exact hcan hd
      rw [numCanalizingLayers_of_not_isCanalizing hnot_lift,
        numCanalizingLayers_of_not_isCanalizing hcan]

private lemma card_canalizingLayerSet_eq_two_of_card_two [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hcard : Fintype.card ι = 2) (hdepth : canalizingDepth f = 2) :
    (canalizingLayerSet f).card = 2 := by
  have hk2 : IsKCanalizing 2 f := (isKCanalizing_iff_le_canalizingDepth 2 f).mpr (by omega)
  obtain ⟨i, a, b, hiab, hrest⟩ := hk2
  rw [isKCanalizing_one] at hrest
  obtain ⟨u, c, d, hucd⟩ := hrest
  have hui : u.val ≠ i := u.property
  have hu_can : u.val ∈ canalizingLayerSet f := by
    rw [mem_canalizingLayerSet_iff]
    by_cases hbd : b = d
    · subst hbd
      refine ⟨c, b, fun x hx ↦ ?_, ?_⟩
      · by_cases hxi : x i = a
        · exact hiab.1 x hxi
        · have hxia : x i = !a := Bool.eq_not_of_ne hxi
          have h1 := hucd.1 (fun w : {j : ι // j ≠ i} ↦ x w.val) hx
          have hxeq : extendVar i (!a) (fun w : {j : ι // j ≠ i} ↦ x w.val) = x := by
            rw [← hxia, extendVar_restrict]
          simpa [restrictVar_apply, hxeq] using h1
      · obtain ⟨_, y, hyu, hyd⟩ := hucd
        exact ⟨extendVar i (!a) y, by simpa using hyu, hyd⟩
    · have hbd' : b = !d := Bool.eq_not_of_ne hbd
      refine ⟨!c, !d, fun x hx ↦ ?_, ?_⟩
      · by_cases hxi : x i = a
        · exact (hiab.1 x hxi).trans hbd'
        · have hxia : x i = !a := Bool.eq_not_of_ne hxi
          have hxeq : extendVar i (!a) (fun w : {j : ι // j ≠ i} ↦ x w.val) = x := by
            rw [← hxia, extendVar_restrict]
          obtain ⟨_, y₀, hy₀u, hy₀d⟩ := hucd
          have hy_eq : (fun w : {j : ι // j ≠ i} ↦ x w.val) = y₀ := by
            ext w
            have hcard1 : Fintype.card {j : ι // j ≠ i} = 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
            rw [Fintype.card_eq_one_iff] at hcard1
            obtain ⟨w₀, hw₀⟩ := hcard1
            obtain rfl := hw₀ w
            obtain rfl := hw₀ u
            cases hc : c <;> cases hxu : x u.val <;> cases hyu' : y₀ u <;> simp_all
          have hres : restrictVar i (!a) f (fun w : {j : ι // j ≠ i} ↦ x w.val) ≠ d := by
            rw [hy_eq]
            exact hy₀d
          simp only [restrictVar_apply, hxeq] at hres
          cases hfx : f x <;> cases hd : d <;> simp_all
      · refine ⟨extendVar i (!a) (fun _ ↦ c), by simp, ?_⟩
        have h1 := hucd.1 (fun _ ↦ c) rfl
        simp only [restrictVar_apply] at h1
        rw [h1]
        cases d <;> decide
  have hi_can : i ∈ canalizingLayerSet f := mem_canalizingLayerSet_iff.mpr ⟨a, b, hiab⟩
  have hsub : ({i, u.val} : Finset ι) ⊆ canalizingLayerSet f := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hi_can
    · rw [Finset.mem_singleton.mp hv']
      exact hu_can
  have hle2 : 2 ≤ (canalizingLayerSet f).card := by
    have hcard_pair : ({i, u.val} : Finset ι).card = 2 := Finset.card_pair (Ne.symm hui)
    exact hcard_pair ▸ Finset.card_le_card hsub
  have hle_univ : (canalizingLayerSet f).card ≤ 2 :=
    hcard ▸ (canalizingLayerSet f).card_le_univ
  omega

/-- **Nested canalizing layer bound**: Every nested canalizing Boolean function on $n \ge 2$
variables has between $1$ and $n - 1$ canalizing layers (since the final layer contains at least
two variables). -/
theorem numCanalizingLayers_le_card_sub_one_of_nested :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Bool},
      2 ≤ Fintype.card ι → canalizingDepth f = Fintype.card ι →
        1 ≤ numCanalizingLayers f ∧ numCanalizingLayers f ≤ Fintype.card ι - 1 := by
  intro ι _ _ f hcard hdepth
  have hcan : IsCanalizing f := (one_le_canalizingDepth_iff f).mp (by omega)
  refine ⟨(one_le_numCanalizingLayers_iff f).mpr hcan, ?_⟩
  generalize hn : Fintype.card ι = n at hcard hdepth ⊢
  induction n using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    rw [numCanalizingLayers_of_isCanalizing hcan]
    by_cases hn2 : n = 2
    · -- Step 1: When `n = 2`, both variables belong to the first canalizing layer.
      subst hn2
      have hlayer2 := card_canalizingLayerSet_eq_two_of_card_two hn hdepth
      have hdepth_peel := canalizingDepth_peelFirstLayer_add_card f
      have hd0 : canalizingDepth (peelFirstLayer f) = 0 := by omega
      have hnotcan : ¬ IsCanalizing (peelFirstLayer f) := (canalizingDepth_eq_zero_iff _).mp hd0
      rw [numCanalizingLayers_of_not_isCanalizing hnotcan]
    · -- Step 2: For `n ≥ 3`, peel the first layer and conclude either directly or by induction.
      have hn3 : 3 ≤ n := by omega
      let s := (canalizingLayerSet f).card
      have hs_pos : 1 ≤ s := Finset.one_le_card.mpr (canalizingLayerSet_nonempty_iff.mpr hcan)
      have hcard_peel : Fintype.card {j : ι // j ∉ canalizingLayerSet f} = n - s := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hn]
      have hdepth_peel : canalizingDepth (peelFirstLayer f) = n - s := by
        have hdp := canalizingDepth_peelFirstLayer_add_card f
        omega
      by_cases hrem : n - s ≤ 1
      · have hle_d := numCanalizingLayers_le_canalizingDepth (peelFirstLayer f)
        omega
      · have hcan_peel : IsCanalizing (peelFirstLayer f) :=
          (one_le_canalizingDepth_iff _).mp (by omega)
        have hlt : n - s < n := by omega
        have hih := ih (n - s) hlt (ι := {j : ι // j ∉ canalizingLayerSet f})
          hcan_peel hcard_peel (by omega) hdepth_peel
        omega

end LayerCountProps

end BooleanFunction
