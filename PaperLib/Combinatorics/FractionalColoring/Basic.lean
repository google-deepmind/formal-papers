module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fractional and Integral Vertex Colorings of Finite Simple Graphs

Reusable Layer-3 foundations for fractional and integral vertex colorings of finite simple graphs
on canonical Mathlib `SimpleGraph` carriers (`SimpleGraph.IsIndepSet` and `SimpleGraph.Coloring`).

## Main declarations

- **Independent sets and weights**: `SimpleGraph.indepSets`, `SimpleGraph.vertexWeight`,
  `SimpleGraph.totalWeight`, `SimpleGraph.subsetContainerWeight`, `SimpleGraph.activeIndepSets`,
  with `_def`, `@[simp]` membership, nonnegativity, congruence, and antitonicity APIs.
- **Fractional and integral colorings**: `SimpleGraph.IsFractionalColoring`,
  `SimpleGraph.IsSupportedOnIndepSets`, `SimpleGraph.fractionalChromaticNumber`,
  `SimpleGraph.IsIntegralColoring`, and cardinality characterizations of `totalWeight`,
  `vertexWeight`, and `subsetContainerWeight` for integral colorings.
- **Singleton coloring and universal bounds**: `SimpleGraph.singletonWeight`,
  `SimpleGraph.fractionalChromaticNumber_nonneg`,
  `SimpleGraph.le_fractionalChromaticNumber_of_forall`,
  `SimpleGraph.fractionalChromaticNumber_le_totalWeight`,
  `SimpleGraph.fractionalChromaticNumber_le_card`,
  `SimpleGraph.fractionalChromaticNumber_bot_of_nonempty`,
  `SimpleGraph.fractionalChromaticNumber_top`.
- **Bridge with `SimpleGraph.Coloring`**: `SimpleGraph.Coloring.colorClassFinset`,
  `SimpleGraph.Coloring.integralWeight`, `SimpleGraph.Coloring.vertexWeight_integralWeight`,
  `SimpleGraph.Coloring.isIntegralColoring_integralWeight`,
  `SimpleGraph.Coloring.subsetContainerWeight_integralWeight_of_nonempty`,
  `SimpleGraph.Coloring.subsetContainerWeight_integralWeight_pair`,
  `SimpleGraph.Coloring.totalWeight_integralWeight_eq_ncard`,
  `SimpleGraph.Coloring.totalWeight_integralWeight_le`,
  `SimpleGraph.Coloring.totalWeight_integralWeight_eq_card`,
  `SimpleGraph.Coloring.fractionalChromaticNumber_le`; and conversely
  `SimpleGraph.IsIntegralColoring.existsUnique_activeIndepSet`,
  `SimpleGraph.IsIntegralColoring.toColoring`, `SimpleGraph.IsIntegralColoring.toColoring_mem`,
  `SimpleGraph.IsIntegralColoring.toColoring_eq_iff`,
  `SimpleGraph.IsIntegralColoring.subsetContainerWeight_of_nonempty`,
  `SimpleGraph.IsIntegralColoring.subsetContainerWeight_pair`,
  `SimpleGraph.IsIntegralColoring.inducedColoring`,
  `SimpleGraph.IsIntegralColoring.inducedColoring_eq_iff`,
  `SimpleGraph.IsIntegralColoring.subsetContainerWeight_pair_inducedColoring`.
- **Nontrivial witnesses**: `SimpleGraph.fractionalChromaticNumber_top_fin_two`,
  `SimpleGraph.fractionalChromaticNumber_bot_fin_two`,
  `SimpleGraph.exists_isIntegralColoring_one_lt_vertexWeight_bot_fin_two`, and positive/negative
  witnesses for `SimpleGraph.IsFractionalColoring`, `SimpleGraph.IsIntegralColoring`, and
  `SimpleGraph.IsSupportedOnIndepSets`.

## References

* Yucheng Liu, Lawrence Ong, Phee Lep Yeoh, Parastoo Sadeghi, Joerg Kliewer, et al.,
  *Information Leakage in Index Coding With Sensitive and Non-Sensitive Messages*,
  arXiv:2205.10827 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Independent Sets, Weights, and Fractional / Integral Colorings -/

section Core

variable {V : Type*}

/-- A weight function `γ : Finset V → ℝ` is supported on independent sets of `G` if `γ S = 0`
for every non-independent finset `S`. -/
def IsSupportedOnIndepSets (G : SimpleGraph V) (γ : Finset V → ℝ) : Prop :=
  ∀ S : Finset V, ¬ G.IsIndepSet (S : Set V) → γ S = 0

theorem isSupportedOnIndepSets_def (G : SimpleGraph V) (γ : Finset V → ℝ) :
    G.IsSupportedOnIndepSets γ ↔ ∀ S : Finset V, ¬ G.IsIndepSet (S : Set V) → γ S = 0 :=
  Iff.rfl

variable [Fintype V]

/-- The finset of all independent vertex subsets of a finite simple graph `G`. -/
noncomputable def indepSets (G : SimpleGraph V) : Finset (Finset V) :=
  (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V)}).toFinset

theorem indepSets_def (G : SimpleGraph V) :
    G.indepSets = (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V)}).toFinset :=
  rfl

@[simp, grind =]
theorem mem_indepSets_iff {G : SimpleGraph V} {S : Finset V} :
    S ∈ G.indepSets ↔ G.IsIndepSet (S : Set V) := by
  simp [indepSets]

theorem empty_mem_indepSets (G : SimpleGraph V) : ∅ ∈ G.indepSets := by
  simp [IsIndepSet]

theorem singleton_mem_indepSets (G : SimpleGraph V) (v : V) : {v} ∈ G.indepSets := by
  simp [IsIndepSet]

theorem mem_indepSets_of_subset {G : SimpleGraph V} {S₁ S₂ : Finset V}
    (hS : S₁ ⊆ S₂) (h₂ : S₂ ∈ G.indepSets) : S₁ ∈ G.indepSets :=
  mem_indepSets_iff.mpr ((mem_indepSets_iff.mp h₂).mono (Finset.coe_subset.mpr hS))

/-- The total weight placed on independent sets of `G` containing a vertex `v`. -/
noncomputable def vertexWeight (G : SimpleGraph V) (γ : Finset V → ℝ) (v : V) : ℝ :=
  ∑ S ∈ (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset, γ S

theorem vertexWeight_def (G : SimpleGraph V) (γ : Finset V → ℝ) (v : V) :
    G.vertexWeight γ v =
      ∑ S ∈ (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset, γ S :=
  rfl

/-- The total weight of a weight function `γ` summed over all independent sets of `G`. -/
noncomputable def totalWeight (G : SimpleGraph V) (γ : Finset V → ℝ) : ℝ :=
  ∑ S ∈ G.indepSets, γ S

theorem totalWeight_def (G : SimpleGraph V) (γ : Finset V → ℝ) :
    G.totalWeight γ = ∑ S ∈ G.indepSets, γ S :=
  rfl

/-- The total weight placed on independent sets of `G` containing a vertex subset `S`. -/
noncomputable def subsetContainerWeight (G : SimpleGraph V) (γ : Finset V → ℝ)
    (S : Finset V) : ℝ :=
  ∑ Z ∈ (Set.toFinite {Z : Finset V | G.IsIndepSet (Z : Set V) ∧ S ⊆ Z}).toFinset, γ Z

theorem subsetContainerWeight_def (G : SimpleGraph V) (γ : Finset V → ℝ) (S : Finset V) :
    G.subsetContainerWeight γ S =
      ∑ Z ∈ (Set.toFinite {Z : Finset V | G.IsIndepSet (Z : Set V) ∧ S ⊆ Z}).toFinset, γ Z :=
  rfl

theorem vertexWeight_nonneg {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : ∀ S ∈ G.indepSets, 0 ≤ γ S) (v : V) : 0 ≤ G.vertexWeight γ v :=
  Finset.sum_nonneg fun S hS ↦ by
    rw [Set.Finite.mem_toFinset] at hS
    exact hγ S (mem_indepSets_iff.mpr hS.1)

theorem vertexWeight_congr {G : SimpleGraph V} {γ₁ γ₂ : Finset V → ℝ}
    (h : ∀ S ∈ G.indepSets, γ₁ S = γ₂ S) (v : V) :
    G.vertexWeight γ₁ v = G.vertexWeight γ₂ v :=
  Finset.sum_congr rfl fun S hS ↦ by
    rw [Set.Finite.mem_toFinset] at hS
    exact h S (mem_indepSets_iff.mpr hS.1)

theorem totalWeight_nonneg {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : ∀ S ∈ G.indepSets, 0 ≤ γ S) : 0 ≤ G.totalWeight γ :=
  Finset.sum_nonneg hγ

theorem totalWeight_congr {G : SimpleGraph V} {γ₁ γ₂ : Finset V → ℝ}
    (h : ∀ S ∈ G.indepSets, γ₁ S = γ₂ S) : G.totalWeight γ₁ = G.totalWeight γ₂ :=
  Finset.sum_congr rfl h

@[simp]
theorem subsetContainerWeight_empty (G : SimpleGraph V) (γ : Finset V → ℝ) :
    G.subsetContainerWeight γ ∅ = G.totalWeight γ :=
  Finset.sum_congr (by ext Z; simp) fun _ _ ↦ rfl

@[simp]
theorem subsetContainerWeight_singleton (G : SimpleGraph V) (γ : Finset V → ℝ) (v : V) :
    G.subsetContainerWeight γ {v} = G.vertexWeight γ v :=
  Finset.sum_congr (by ext Z; simp) fun _ _ ↦ rfl

theorem subsetContainerWeight_nonneg {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : ∀ Z ∈ G.indepSets, 0 ≤ γ Z) (S : Finset V) : 0 ≤ G.subsetContainerWeight γ S :=
  Finset.sum_nonneg fun Z hZ ↦ by
    rw [Set.Finite.mem_toFinset] at hZ
    exact hγ Z (mem_indepSets_iff.mpr hZ.1)

theorem subsetContainerWeight_congr {G : SimpleGraph V} {γ₁ γ₂ : Finset V → ℝ}
    (h : ∀ Z ∈ G.indepSets, γ₁ Z = γ₂ Z) (S : Finset V) :
    G.subsetContainerWeight γ₁ S = G.subsetContainerWeight γ₂ S :=
  Finset.sum_congr rfl fun Z hZ ↦ by
    rw [Set.Finite.mem_toFinset] at hZ
    exact h Z (mem_indepSets_iff.mpr hZ.1)

/-- For a nonnegative weight function on independent sets, `subsetContainerWeight` is antitone
under inclusion of vertex subsets. -/
theorem subsetContainerWeight_anti {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : ∀ Z ∈ G.indepSets, 0 ≤ γ Z) {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) :
    G.subsetContainerWeight γ S₂ ≤ G.subsetContainerWeight γ S₁ := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun Z hZ ↦ ?_) (fun Z hZ _ ↦ ?_)
  · rw [Set.Finite.mem_toFinset] at hZ ⊢
    exact ⟨hZ.1, hS.trans hZ.2⟩
  · rw [Set.Finite.mem_toFinset] at hZ
    exact hγ Z (mem_indepSets_iff.mpr hZ.1)

theorem vertexWeight_le_totalWeight {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : ∀ S ∈ G.indepSets, 0 ≤ γ S) (v : V) : G.vertexWeight γ v ≤ G.totalWeight γ := by
  simpa using subsetContainerWeight_anti hγ (Finset.empty_subset {v})

theorem subsetContainerWeight_eq_zero_of_not_isIndepSet (G : SimpleGraph V) (γ : Finset V → ℝ)
    {S : Finset V} (hS : ¬ G.IsIndepSet (S : Set V)) : G.subsetContainerWeight γ S = 0 :=
  Finset.sum_eq_zero fun Z hZ ↦ by
    rw [Set.Finite.mem_toFinset] at hZ
    exact False.elim (hS (hZ.1.mono (Finset.coe_subset.mpr hZ.2)))

/-- A weight function `γ : Finset V → ℝ` is a fractional coloring of `G` if `γ` is nonnegative on
all independent sets of `G` and every vertex receives total weight at least `1`. -/
def IsFractionalColoring (G : SimpleGraph V) (γ : Finset V → ℝ) : Prop :=
  (∀ S ∈ G.indepSets, 0 ≤ γ S) ∧ ∀ v : V, 1 ≤ G.vertexWeight γ v

theorem isFractionalColoring_def (G : SimpleGraph V) (γ : Finset V → ℝ) :
    G.IsFractionalColoring γ ↔
      (∀ S ∈ G.indepSets, 0 ≤ γ S) ∧ ∀ v : V, 1 ≤ G.vertexWeight γ v :=
  Iff.rfl

theorem IsFractionalColoring.nonneg {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : G.IsFractionalColoring γ) {S : Finset V} (hS : S ∈ G.indepSets) : 0 ≤ γ S :=
  hγ.1 S hS

theorem IsFractionalColoring.one_le_vertexWeight {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : G.IsFractionalColoring γ) (v : V) : 1 ≤ G.vertexWeight γ v :=
  hγ.2 v

theorem IsFractionalColoring.totalWeight_nonneg {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : G.IsFractionalColoring γ) : 0 ≤ G.totalWeight γ :=
  SimpleGraph.totalWeight_nonneg hγ.1

/-- The fractional chromatic number $\chi_f(G)$ of a finite simple graph `G`: the infimum of total
weights over all fractional colorings of `G`. -/
noncomputable def fractionalChromaticNumber (G : SimpleGraph V) : ℝ :=
  sInf {w : ℝ | ∃ γ : Finset V → ℝ, G.IsFractionalColoring γ ∧ G.totalWeight γ = w}

theorem fractionalChromaticNumber_def (G : SimpleGraph V) :
    G.fractionalChromaticNumber =
      sInf {w : ℝ | ∃ γ : Finset V → ℝ, G.IsFractionalColoring γ ∧ G.totalWeight γ = w} :=
  rfl

/-- An integral coloring of `G` is a fractional coloring taking values in `{0, 1}` on every
independent set of `G`. -/
def IsIntegralColoring (G : SimpleGraph V) (γ : Finset V → ℝ) : Prop :=
  G.IsFractionalColoring γ ∧ ∀ S ∈ G.indepSets, γ S = 0 ∨ γ S = 1

theorem isIntegralColoring_def (G : SimpleGraph V) (γ : Finset V → ℝ) :
    G.IsIntegralColoring γ ↔
      G.IsFractionalColoring γ ∧ ∀ S ∈ G.indepSets, γ S = 0 ∨ γ S = 1 :=
  Iff.rfl

theorem IsIntegralColoring.isFractionalColoring {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : G.IsIntegralColoring γ) : G.IsFractionalColoring γ :=
  hγ.1

theorem IsIntegralColoring.zero_or_one {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : G.IsIntegralColoring γ) {S : Finset V} (hS : S ∈ G.indepSets) :
    γ S = 0 ∨ γ S = 1 :=
  hγ.2 S hS

/-- The finset of independent sets of `G` assigned nonzero weight by `γ`. -/
noncomputable def activeIndepSets (G : SimpleGraph V) (γ : Finset V → ℝ) : Finset (Finset V) :=
  (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ γ S ≠ 0}).toFinset

theorem activeIndepSets_def (G : SimpleGraph V) (γ : Finset V → ℝ) :
    G.activeIndepSets γ =
      (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ γ S ≠ 0}).toFinset :=
  rfl

@[simp, grind =]
theorem mem_activeIndepSets_iff {G : SimpleGraph V} {γ : Finset V → ℝ} {S : Finset V} :
    S ∈ G.activeIndepSets γ ↔ G.IsIndepSet (S : Set V) ∧ γ S ≠ 0 := by
  simp [activeIndepSets]

theorem activeIndepSets_subset_indepSets (G : SimpleGraph V) (γ : Finset V → ℝ) :
    G.activeIndepSets γ ⊆ G.indepSets := fun _ hS ↦
  mem_indepSets_iff.mpr (mem_activeIndepSets_iff.mp hS).1

theorem IsIntegralColoring.apply_eq_one_of_mem_activeIndepSets {G : SimpleGraph V}
    {γ : Finset V → ℝ} (hγ : G.IsIntegralColoring γ) {S : Finset V}
    (hS : S ∈ G.activeIndepSets γ) : γ S = 1 := by
  have hmem := mem_activeIndepSets_iff.mp hS
  exact (hγ.zero_or_one (mem_indepSets_iff.mpr hmem.1)).resolve_left hmem.2

private lemma IsIntegralColoring.sum_indep_eq_card_active {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : G.IsIntegralColoring γ) (P : Finset V → Prop) :
    ∑ S ∈ (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ P S}).toFinset, γ S =
      ((Set.toFinite {S : Finset V | S ∈ G.activeIndepSets γ ∧ P S}).toFinset.card : ℝ) := by
  rw [← Finset.sum_subset (s₁ := (Set.toFinite
      {S : Finset V | S ∈ G.activeIndepSets γ ∧ P S}).toFinset)]
  · calc
      ∑ S ∈ (Set.toFinite {S : Finset V | S ∈ G.activeIndepSets γ ∧ P S}).toFinset, γ S
          = ∑ _S ∈ (Set.toFinite {S : Finset V | S ∈ G.activeIndepSets γ ∧ P S}).toFinset,
              (1 : ℝ) := Finset.sum_congr rfl fun S hS ↦ by
            rw [Set.Finite.mem_toFinset] at hS
            exact hγ.apply_eq_one_of_mem_activeIndepSets hS.1
      _ = ((Set.toFinite {S : Finset V | S ∈ G.activeIndepSets γ ∧ P S}).toFinset.card : ℝ) := by
            simp
  · intro S hS
    rw [Set.Finite.mem_toFinset] at hS ⊢
    exact ⟨(mem_activeIndepSets_iff.mp hS.1).1, hS.2⟩
  · intro S hS hnot
    rw [Set.Finite.mem_toFinset] at hS hnot
    by_contra hne
    exact hnot ⟨mem_activeIndepSets_iff.mpr ⟨hS.1, hne⟩, hS.2⟩

/-- For an integral coloring `γ` of `G`, the total weight equals the number of active independent
sets. -/
theorem IsIntegralColoring.totalWeight_eq_card_activeIndepSets {G : SimpleGraph V}
    {γ : Finset V → ℝ} (hγ : G.IsIntegralColoring γ) :
    G.totalWeight γ = ((G.activeIndepSets γ).card : ℝ) := by
  have h := hγ.sum_indep_eq_card_active (fun _ ↦ True)
  have hL : (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ True}).toFinset =
      G.indepSets := by ext S; simp
  have hR : (Set.toFinite {S : Finset V | S ∈ G.activeIndepSets γ ∧ True}).toFinset =
      G.activeIndepSets γ := by ext S; simp
  rw [hL, hR] at h
  exact h

/-- For an integral coloring `γ` of `G`, the vertex weight at `v` equals the number of active
independent sets containing `v`. -/
theorem IsIntegralColoring.vertexWeight_eq_card_activeIndepSets {G : SimpleGraph V}
    {γ : Finset V → ℝ} (hγ : G.IsIntegralColoring γ) (v : V) :
    G.vertexWeight γ v =
      ((Set.toFinite {S : Finset V | S ∈ G.activeIndepSets γ ∧ v ∈ S}).toFinset.card : ℝ) :=
  hγ.sum_indep_eq_card_active (fun S ↦ v ∈ S)

/-- For an integral coloring `γ` of `G`, the container weight of `S` equals the number of active
independent sets containing `S`. -/
theorem IsIntegralColoring.subsetContainerWeight_eq_card_activeIndepSets {G : SimpleGraph V}
    {γ : Finset V → ℝ} (hγ : G.IsIntegralColoring γ) (S : Finset V) :
    G.subsetContainerWeight γ S =
      ((Set.toFinite {Z : Finset V | Z ∈ G.activeIndepSets γ ∧ S ⊆ Z}).toFinset.card : ℝ) :=
  hγ.sum_indep_eq_card_active (fun Z ↦ S ⊆ Z)

end Core

/-! ### 2. Singleton Coloring and Universal Bounds -/

section SingletonAndBounds

variable {V : Type*}

/-- The canonical weight function assigning weight `1` to singleton vertex sets and `0` to all
other finsets. -/
def singletonWeight : Finset V → ℝ :=
  fun S ↦ if S.card = 1 then 1 else 0

theorem singletonWeight_def (S : Finset V) :
    singletonWeight S = if S.card = 1 then 1 else 0 :=
  rfl

@[simp]
theorem singletonWeight_singleton (v : V) : singletonWeight ({v} : Finset V) = 1 := by
  simp [singletonWeight]

theorem singletonWeight_nonneg (S : Finset V) : 0 ≤ singletonWeight S := by
  dsimp [singletonWeight]
  split_ifs <;> norm_num

theorem isSupportedOnIndepSets_singletonWeight (G : SimpleGraph V) :
    G.IsSupportedOnIndepSets singletonWeight := by
  intro S hS
  have hne : S.card ≠ 1 := fun hcard ↦ by
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    exact hS (by simp [IsIndepSet])
  simp [singletonWeight, hne]

variable [Fintype V]

/-- Every vertex receives weight `1` under `singletonWeight`. -/
theorem vertexWeight_singletonWeight (G : SimpleGraph V) (v : V) :
    G.vertexWeight singletonWeight v = 1 := by
  rw [vertexWeight_def, Finset.sum_eq_single ({v} : Finset V)]
  · exact singletonWeight_singleton v
  · intro S hS hne
    rw [Set.Finite.mem_toFinset] at hS
    have hcard : S.card ≠ 1 := fun hc ↦ by
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc
      exact hne (by rw [Finset.mem_singleton.mp hS.2])
    simp [singletonWeight, hcard]
  · intro hnot
    exact False.elim (hnot ((Set.Finite.mem_toFinset _).mpr ⟨by simp [IsIndepSet], by simp⟩))

/-- `singletonWeight` is an integral coloring of every finite simple graph `G`. -/
theorem isIntegralColoring_singletonWeight (G : SimpleGraph V) :
    G.IsIntegralColoring singletonWeight :=
  ⟨⟨fun S _ ↦ singletonWeight_nonneg S, fun v ↦ (vertexWeight_singletonWeight G v).ge⟩,
    fun S _ ↦ by dsimp [singletonWeight]; split_ifs <;> simp⟩

/-- `singletonWeight` is a fractional coloring of every finite simple graph `G`. -/
theorem isFractionalColoring_singletonWeight (G : SimpleGraph V) :
    G.IsFractionalColoring singletonWeight :=
  (isIntegralColoring_singletonWeight G).isFractionalColoring

/-- The total weight of `singletonWeight` on `G` equals the number of vertices of `G`. -/
theorem totalWeight_singletonWeight (G : SimpleGraph V) :
    G.totalWeight singletonWeight = (Fintype.card V : ℝ) := by
  classical
  rw [(isIntegralColoring_singletonWeight G).totalWeight_eq_card_activeIndepSets]
  have hact : G.activeIndepSets singletonWeight =
      Finset.univ.image (fun v : V ↦ ({v} : Finset V)) := by
    ext S
    simp only [mem_activeIndepSets_iff, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ ⟨by simp [IsIndepSet], by simp⟩⟩
    have hcard : S.card = 1 := by
      by_contra hne1
      exact hne (by simp [singletonWeight, hne1])
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨v, rfl⟩
  rw [hact, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

/-- For a nonempty vertex subset `S`, its container weight under `singletonWeight` is `1` when
`S` is a singleton and `0` otherwise. -/
theorem subsetContainerWeight_singletonWeight_of_nonempty (G : SimpleGraph V) {S : Finset V}
    (hS : S.Nonempty) :
    G.subsetContainerWeight singletonWeight S = if S.card = 1 then 1 else 0 := by
  split_ifs with hcard
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [subsetContainerWeight_singleton, vertexWeight_singletonWeight]
  · refine Finset.sum_eq_zero fun Z hZ ↦ ?_
    rw [Set.Finite.mem_toFinset] at hZ
    have hZcard : Z.card ≠ 1 := fun hc ↦
      hcard (le_antisymm (hc ▸ Finset.card_le_card hZ.2) (Finset.card_pos.mpr hS))
    simp [singletonWeight, hZcard]

/-- General lower-bound principle for the fractional chromatic number: if every fractional
coloring of `G` has total weight at least `c`, then `c ≤ G.fractionalChromaticNumber`. -/
theorem le_fractionalChromaticNumber_of_forall {G : SimpleGraph V} {c : ℝ}
    (h : ∀ γ : Finset V → ℝ, G.IsFractionalColoring γ → c ≤ G.totalWeight γ) :
    c ≤ G.fractionalChromaticNumber := by
  refine le_csInf ⟨G.totalWeight singletonWeight, singletonWeight,
    isFractionalColoring_singletonWeight G, rfl⟩ ?_
  rintro w ⟨γ, hγ, rfl⟩
  exact h γ hγ

/-- The fractional chromatic number of a finite simple graph is nonnegative. -/
theorem fractionalChromaticNumber_nonneg (G : SimpleGraph V) :
    0 ≤ G.fractionalChromaticNumber :=
  le_fractionalChromaticNumber_of_forall fun _ hγ ↦ hγ.totalWeight_nonneg

/-- Every fractional coloring provides an upper bound on `G.fractionalChromaticNumber`. -/
theorem fractionalChromaticNumber_le_totalWeight {G : SimpleGraph V} {γ : Finset V → ℝ}
    (hγ : G.IsFractionalColoring γ) : G.fractionalChromaticNumber ≤ G.totalWeight γ := by
  refine csInf_le ⟨0, ?_⟩ ⟨γ, hγ, rfl⟩
  rintro w ⟨γ', hγ', rfl⟩
  exact hγ'.totalWeight_nonneg

/-- The fractional chromatic number of a finite simple graph is at most its number of vertices. -/
theorem fractionalChromaticNumber_le_card (G : SimpleGraph V) :
    G.fractionalChromaticNumber ≤ (Fintype.card V : ℝ) :=
  (fractionalChromaticNumber_le_totalWeight (isFractionalColoring_singletonWeight G)).trans_eq
    (totalWeight_singletonWeight G)

/-- Any graph on an empty vertex type has fractional chromatic number `0`. -/
theorem fractionalChromaticNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.fractionalChromaticNumber = 0 :=
  le_antisymm (by simpa using G.fractionalChromaticNumber_le_card)
    G.fractionalChromaticNumber_nonneg

/-- The edgeless graph on a nonempty finite vertex type has fractional chromatic number `1`. -/
theorem fractionalChromaticNumber_bot_of_nonempty [Nonempty V] :
    (⊥ : SimpleGraph V).fractionalChromaticNumber = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · let γ : Finset V → ℝ := fun S ↦ if S = Finset.univ then 1 else 0
    have hind : (⊥ : SimpleGraph V).IsIndepSet ((Finset.univ : Finset V) : Set V) :=
      fun _ _ _ _ _ ↦ by simp
    have hγ : (⊥ : SimpleGraph V).IsFractionalColoring γ := by
      refine ⟨fun S _ ↦ by dsimp [γ]; split_ifs <;> norm_num, fun v ↦ ?_⟩
      have hvw : (⊥ : SimpleGraph V).vertexWeight γ v = 1 := by
        rw [vertexWeight_def, Finset.sum_eq_single Finset.univ]
        · simp [γ]
        · intro S _ hne; simp [γ, hne]
        · intro hnot
          exact False.elim (hnot ((Set.Finite.mem_toFinset _).mpr ⟨hind, by simp⟩))
      rw [hvw]
    have htot : (⊥ : SimpleGraph V).totalWeight γ = 1 := by
      rw [totalWeight_def, Finset.sum_eq_single Finset.univ]
      · simp [γ]
      · intro S _ hne; simp [γ, hne]
      · intro hnot; exact False.elim (hnot (mem_indepSets_iff.mpr hind))
    exact (fractionalChromaticNumber_le_totalWeight hγ).trans_eq htot
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact le_fractionalChromaticNumber_of_forall fun γ hγ ↦
      (hγ.one_le_vertexWeight v).trans (vertexWeight_le_totalWeight hγ.1 v)

/-- The complete graph on a finite vertex type `V` has fractional chromatic number `|V|`. -/
theorem fractionalChromaticNumber_top :
    (⊤ : SimpleGraph V).fractionalChromaticNumber = (Fintype.card V : ℝ) := by
  classical
  refine le_antisymm (fractionalChromaticNumber_le_card ⊤) ?_
  refine le_fractionalChromaticNumber_of_forall fun γ hγ ↦ ?_
  have hv_le : ∀ v : V, 1 ≤ γ {v} := fun v ↦ by
    have hvw : (⊤ : SimpleGraph V).vertexWeight γ v = γ {v} := by
      rw [vertexWeight_def, Finset.sum_eq_single ({v} : Finset V)]
      · intro S hS hne
        rw [Set.Finite.mem_toFinset] at hS
        refine False.elim (hne (Finset.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ by
          simpa [Finset.mem_singleton.mp hw] using hS.2⟩))
        rw [Finset.mem_singleton]
        by_contra hne'
        exact hS.1 hw hS.2 hne' hne'
      · intro hnot
        exact False.elim (hnot ((Set.Finite.mem_toFinset _).mpr ⟨by simp [IsIndepSet], by simp⟩))
    exact hvw ▸ hγ.one_le_vertexWeight v
  calc
    (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
    _ ≤ ∑ v : V, γ {v} := Finset.sum_le_sum fun v _ ↦ hv_le v
    _ = ∑ S ∈ Finset.univ.image (fun v : V ↦ ({v} : Finset V)), γ S := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
    _ ≤ ∑ S ∈ (⊤ : SimpleGraph V).indepSets, γ S := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_) (fun S hS _ ↦ hγ.nonneg hS)
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
      exact singleton_mem_indepSets ⊤ v
    _ = (⊤ : SimpleGraph V).totalWeight γ := rfl

end SingletonAndBounds

/-! ### 3. Bridge with Mathlib's `SimpleGraph.Coloring` -/

section ColoringBridge

variable {V α : Type*}

private lemma exists_forall_mem_pair_iff [DecidableEq V] (f : V → α) (x y : V) :
    (∃ a : α, ∀ v ∈ ({x, y} : Finset V), f v = a) ↔ f x = f y := by
  refine ⟨fun ⟨a, ha⟩ ↦ (ha x (by simp)).trans (ha y (by simp)).symm,
    fun hxy ↦ ⟨f y, fun v hv ↦ ?_⟩⟩
  rcases Finset.mem_insert.mp hv with rfl | hv'
  · exact hxy
  · rw [Finset.mem_singleton.mp hv']

variable [Fintype V] {G : SimpleGraph V}

/-- The color class of color `a` in a proper vertex coloring `C` of a finite graph, as a finset. -/
noncomputable def Coloring.colorClassFinset (C : G.Coloring α) (a : α) : Finset V :=
  (Set.toFinite (C.colorClass a)).toFinset

theorem Coloring.colorClassFinset_def (C : G.Coloring α) (a : α) :
    C.colorClassFinset a = (Set.toFinite (C.colorClass a)).toFinset :=
  rfl

@[simp, grind =]
theorem Coloring.mem_colorClassFinset_iff (C : G.Coloring α) (a : α) (v : V) :
    v ∈ C.colorClassFinset a ↔ C v = a := by
  simp [Coloring.colorClassFinset, Coloring.colorClass]

@[simp, norm_cast]
theorem Coloring.coe_colorClassFinset (C : G.Coloring α) (a : α) :
    (C.colorClassFinset a : Set V) = C.colorClass a := by
  ext v; simp [Coloring.colorClass]

theorem Coloring.isIndepSet_colorClassFinset (C : G.Coloring α) (a : α) :
    G.IsIndepSet (C.colorClassFinset a : Set V) := by
  rw [C.coe_colorClassFinset]; exact C.isIndepSet_colorClass a

theorem Coloring.colorClassFinset_mem_indepSets (C : G.Coloring α) (a : α) :
    C.colorClassFinset a ∈ G.indepSets :=
  mem_indepSets_iff.mpr (C.isIndepSet_colorClassFinset a)

theorem Coloring.colorClassFinset_disjoint (C : G.Coloring α) {a b : α} (hab : a ≠ b) :
    Disjoint (C.colorClassFinset a) (C.colorClassFinset b) :=
  Finset.disjoint_left.mpr fun v hva hvb ↦
    hab (((C.mem_colorClassFinset_iff a v).mp hva).symm.trans
      ((C.mem_colorClassFinset_iff b v).mp hvb))

theorem Coloring.colorClassFinset_nonempty_iff (C : G.Coloring α) (a : α) :
    (C.colorClassFinset a).Nonempty ↔ a ∈ Set.range C := by
  simp [Finset.Nonempty, Set.mem_range]

/-- The integral weight function associated to a proper coloring `C : G.Coloring α`, assigning
weight `1` to each nonempty color class of `C` and `0` to all other finsets. -/
noncomputable def Coloring.integralWeight (C : G.Coloring α) : Finset V → ℝ := by
  classical
  exact fun S ↦ if ∃ a : α, S = C.colorClassFinset a ∧ S.Nonempty then 1 else 0

theorem Coloring.integralWeight_def (C : G.Coloring α) (S : Finset V)
    [Decidable (∃ a : α, S = C.colorClassFinset a ∧ S.Nonempty)] :
    C.integralWeight S = if ∃ a : α, S = C.colorClassFinset a ∧ S.Nonempty then 1 else 0 := by
  classical
  dsimp [Coloring.integralWeight]
  split_ifs <;> rfl

theorem Coloring.integralWeight_eq_one_iff (C : G.Coloring α) (S : Finset V) :
    C.integralWeight S = 1 ↔ ∃ a : α, S = C.colorClassFinset a ∧ S.Nonempty := by
  classical
  rw [C.integralWeight_def]; split_ifs with h <;> simp [h]

theorem Coloring.integralWeight_eq_zero_iff (C : G.Coloring α) (S : Finset V) :
    C.integralWeight S = 0 ↔ ¬ ∃ a : α, S = C.colorClassFinset a ∧ S.Nonempty := by
  classical
  rw [C.integralWeight_def]; split_ifs with h <;> simp [h]

theorem Coloring.isSupportedOnIndepSets_integralWeight (C : G.Coloring α) :
    G.IsSupportedOnIndepSets C.integralWeight := fun S hS ↦
  (C.integralWeight_eq_zero_iff S).mpr fun ⟨a, hEq, _⟩ ↦ hS (hEq ▸ C.isIndepSet_colorClassFinset a)

/-- Every vertex receives weight `1` under the integral weight function of a proper coloring. -/
theorem Coloring.vertexWeight_integralWeight (C : G.Coloring α) (v : V) :
    G.vertexWeight C.integralWeight v = 1 := by
  rw [vertexWeight_def, Finset.sum_eq_single (C.colorClassFinset (C v))]
  · exact (C.integralWeight_eq_one_iff _).mpr ⟨C v, rfl, ⟨v, by simp⟩⟩
  · intro S hS hne
    rw [Set.Finite.mem_toFinset] at hS
    rw [C.integralWeight_eq_zero_iff]
    rintro ⟨a, rfl, _⟩
    exact hne (by rw [(C.mem_colorClassFinset_iff a v).mp hS.2])
  · intro hnot
    exact False.elim (hnot ((Set.Finite.mem_toFinset _).mpr
      ⟨C.isIndepSet_colorClassFinset (C v), by simp⟩))

/-- The integral weight function of a proper coloring is an integral coloring of `G`. -/
theorem Coloring.isIntegralColoring_integralWeight (C : G.Coloring α) :
    G.IsIntegralColoring C.integralWeight := by
  classical
  refine ⟨⟨fun S _ ↦ ?_, fun v ↦ (C.vertexWeight_integralWeight v).ge⟩, fun S _ ↦ ?_⟩
  · rw [C.integralWeight_def]; split_ifs <;> norm_num
  · rw [C.integralWeight_def]; split_ifs <;> simp

/-- The integral weight function of a proper coloring is a fractional coloring of `G`. -/
theorem Coloring.isFractionalColoring_integralWeight (C : G.Coloring α) :
    G.IsFractionalColoring C.integralWeight :=
  C.isIntegralColoring_integralWeight.isFractionalColoring

/-- For any nonempty vertex subset `S`, its container weight under `C.integralWeight` is `1` if
`C` is constant on `S` and `0` otherwise. -/
theorem Coloring.subsetContainerWeight_integralWeight_of_nonempty (C : G.Coloring α)
    {S : Finset V} (hS : S.Nonempty) [Decidable (∃ a : α, ∀ v ∈ S, C v = a)] :
    G.subsetContainerWeight C.integralWeight S =
      if ∃ a : α, ∀ v ∈ S, C v = a then 1 else 0 := by
  obtain ⟨v₀, hv₀⟩ := hS
  split_ifs with hconst
  · obtain ⟨a, ha⟩ := hconst
    have hsub : S ⊆ C.colorClassFinset a :=
      fun v hv ↦ (C.mem_colorClassFinset_iff a v).mpr (ha v hv)
    rw [subsetContainerWeight_def, Finset.sum_eq_single (C.colorClassFinset a)]
    · exact (C.integralWeight_eq_one_iff _).mpr ⟨a, rfl, ⟨v₀, hsub hv₀⟩⟩
    · intro Z hZ hne
      rw [Set.Finite.mem_toFinset] at hZ
      rw [C.integralWeight_eq_zero_iff]
      rintro ⟨b, rfl, _⟩
      have hab : b = a := ((C.mem_colorClassFinset_iff b v₀).mp (hZ.2 hv₀)).symm.trans (ha v₀ hv₀)
      exact hne (by rw [hab])
    · intro hnot
      exact False.elim (hnot ((Set.Finite.mem_toFinset _).mpr
        ⟨C.isIndepSet_colorClassFinset a, hsub⟩))
  · refine Finset.sum_eq_zero fun Z hZ ↦ ?_
    rw [Set.Finite.mem_toFinset] at hZ
    rw [C.integralWeight_eq_zero_iff]
    rintro ⟨a, rfl, _⟩
    exact hconst ⟨a, fun v hv ↦ (C.mem_colorClassFinset_iff a v).mp (hZ.2 hv)⟩

/-- The container weight of a vertex pair `{x, y}` under `C.integralWeight` indicates whether
`x` and `y` receive the same color under `C`. -/
theorem Coloring.subsetContainerWeight_integralWeight_pair [DecidableEq V] (C : G.Coloring α)
    (x y : V) [Decidable (C x = C y)] :
    G.subsetContainerWeight C.integralWeight {x, y} = if C x = C y then 1 else 0 := by
  classical
  have hpair : ({x, y} : Finset V).Nonempty := ⟨x, by simp⟩
  rw [C.subsetContainerWeight_integralWeight_of_nonempty hpair]
  simp only [exists_forall_mem_pair_iff]

/-- The total weight of `C.integralWeight` equals the number of colors actually used by `C`. -/
theorem Coloring.totalWeight_integralWeight_eq_ncard (C : G.Coloring α) :
    G.totalWeight C.integralWeight = ((Set.range C).ncard : ℝ) := by
  rw [C.isIntegralColoring_integralWeight.totalWeight_eq_card_activeIndepSets]
  norm_cast
  have hset : (G.activeIndepSets C.integralWeight : Set (Finset V)) =
      C.colorClassFinset '' Set.range C := by
    ext S
    simp only [Finset.mem_coe, mem_activeIndepSets_iff, Set.mem_image]
    constructor
    · rintro ⟨hS, hne⟩
      have h1 := C.isIntegralColoring_integralWeight.apply_eq_one_of_mem_activeIndepSets
        (mem_activeIndepSets_iff.mpr ⟨hS, hne⟩)
      obtain ⟨a, rfl, hneS⟩ := (C.integralWeight_eq_one_iff S).mp h1
      exact ⟨a, (C.colorClassFinset_nonempty_iff a).mp hneS, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨C.isIndepSet_colorClassFinset a, ?_⟩
      rw [(C.integralWeight_eq_one_iff _).mpr ⟨a, rfl, (C.colorClassFinset_nonempty_iff a).mpr ha⟩]
      norm_num
  have hinj : Set.InjOn C.colorClassFinset (Set.range C) := by
    rintro a ⟨v, rfl⟩ b _ hEq
    exact (C.mem_colorClassFinset_iff b v).mp
      (hEq ▸ (C.mem_colorClassFinset_iff (C v) v).mpr rfl)
  rw [← Set.ncard_coe_finset, hset, hinj.ncard_image]

/-- For a coloring `C : G.Coloring α` with finite color type `α`, the total weight of
`C.integralWeight` is at most `|α|`. -/
theorem Coloring.totalWeight_integralWeight_le [Fintype α] (C : G.Coloring α) :
    G.totalWeight C.integralWeight ≤ (Fintype.card α : ℝ) := by
  rw [C.totalWeight_integralWeight_eq_ncard]
  exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])

/-- For a surjective coloring `C : G.Coloring α` with finite color type `α`, the total weight of
`C.integralWeight` equals `|α|`. -/
theorem Coloring.totalWeight_integralWeight_eq_card [Fintype α] (C : G.Coloring α)
    (hC : Function.Surjective C) : G.totalWeight C.integralWeight = (Fintype.card α : ℝ) := by
  rw [C.totalWeight_integralWeight_eq_ncard, hC.range_eq, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Any proper coloring `C : G.Coloring α` with finite color type `α` bounds the fractional
chromatic number above by `|α|`. -/
theorem Coloring.fractionalChromaticNumber_le [Fintype α] (C : G.Coloring α) :
    G.fractionalChromaticNumber ≤ (Fintype.card α : ℝ) :=
  (fractionalChromaticNumber_le_totalWeight C.isFractionalColoring_integralWeight).trans
    C.totalWeight_integralWeight_le

/-- If `γ` is an integral coloring of `G` with every vertex covered with weight exactly `1`, then
each vertex belongs to a unique active independent set of `γ`. -/
theorem IsIntegralColoring.existsUnique_activeIndepSet {γ : Finset V → ℝ}
    (hγ : G.IsIntegralColoring γ) (hvw : ∀ v : V, G.vertexWeight γ v = 1) (v : V) :
    ∃! S : Finset V, S ∈ G.activeIndepSets γ ∧ v ∈ S := by
  have hcard :
      (Set.toFinite {S : Finset V | S ∈ G.activeIndepSets γ ∧ v ∈ S}).toFinset.card = 1 := by
    exact_mod_cast (hγ.vertexWeight_eq_card_activeIndepSets v).symm.trans (hvw v)
  obtain ⟨S₀, hS₀⟩ := Finset.card_eq_one.mp hcard
  refine ⟨S₀, (Set.Finite.mem_toFinset _).mp (hS₀ ▸ Finset.mem_singleton_self S₀), fun S hS ↦ ?_⟩
  exact Finset.mem_singleton.mp (hS₀ ▸ (Set.Finite.mem_toFinset _).mpr hS)

/-- The proper vertex coloring of `G` induced by an integral coloring `γ` with unit vertex weights,
mapping each vertex to its unique containing active independent set. -/
noncomputable def IsIntegralColoring.toColoring {γ : Finset V → ℝ} (hγ : G.IsIntegralColoring γ)
    (hvw : ∀ v : V, G.vertexWeight γ v = 1) : G.Coloring (G.activeIndepSets γ) :=
  Coloring.mk
    (fun v ↦ ⟨(hγ.existsUnique_activeIndepSet hvw v).choose,
      (hγ.existsUnique_activeIndepSet hvw v).choose_spec.1.1⟩)
    (fun {u v} huv hEq ↦ by
      have hu := (hγ.existsUnique_activeIndepSet hvw u).choose_spec.1
      have hv := (hγ.existsUnique_activeIndepSet hvw v).choose_spec.1
      have hval : (hγ.existsUnique_activeIndepSet hvw u).choose =
          (hγ.existsUnique_activeIndepSet hvw v).choose := congrArg Subtype.val hEq
      exact (mem_activeIndepSets_iff.mp hu.1).1 hu.2 (hval ▸ hv.2) huv.ne huv)

theorem IsIntegralColoring.toColoring_mem {γ : Finset V → ℝ} (hγ : G.IsIntegralColoring γ)
    (hvw : ∀ v : V, G.vertexWeight γ v = 1) (v : V) :
    v ∈ (hγ.toColoring hvw v : Finset V) :=
  (hγ.existsUnique_activeIndepSet hvw v).choose_spec.1.2

theorem IsIntegralColoring.toColoring_eq_iff_mem {γ : Finset V → ℝ}
    (hγ : G.IsIntegralColoring γ) (hvw : ∀ v : V, G.vertexWeight γ v = 1) (v : V)
    (c : G.activeIndepSets γ) :
    hγ.toColoring hvw v = c ↔ v ∈ (c : Finset V) :=
  ⟨fun h ↦ h ▸ hγ.toColoring_mem hvw v, fun hv ↦ Subtype.ext <|
    (hγ.existsUnique_activeIndepSet hvw v).unique
      (hγ.existsUnique_activeIndepSet hvw v).choose_spec.1 ⟨c.property, hv⟩⟩

/-- Two vertices receive the same color under `hγ.toColoring hvw` if and only if they belong to a
common active independent set of `γ`. -/
theorem IsIntegralColoring.toColoring_eq_iff {γ : Finset V → ℝ} (hγ : G.IsIntegralColoring γ)
    (hvw : ∀ v : V, G.vertexWeight γ v = 1) (x y : V) :
    hγ.toColoring hvw x = hγ.toColoring hvw y ↔
      ∃ S ∈ G.activeIndepSets γ, x ∈ S ∧ y ∈ S := by
  refine ⟨fun hxy ↦ ⟨(hγ.toColoring hvw x : Finset V), (hγ.toColoring hvw x).property,
    hγ.toColoring_mem hvw x, hxy ▸ hγ.toColoring_mem hvw y⟩, fun ⟨S, hS, hx, hy⟩ ↦ ?_⟩
  let c : G.activeIndepSets γ := ⟨S, hS⟩
  rw [(hγ.toColoring_eq_iff_mem hvw x c).mpr hx, (hγ.toColoring_eq_iff_mem hvw y c).mpr hy]

/-- For a nonempty vertex subset `S` and an integral coloring `γ` with unit vertex weights, the
container weight of `S` is `1` if `hγ.toColoring hvw` is constant on `S` and `0` otherwise. -/
theorem IsIntegralColoring.subsetContainerWeight_of_nonempty {γ : Finset V → ℝ}
    (hγ : G.IsIntegralColoring γ) (hvw : ∀ v : V, G.vertexWeight γ v = 1) {S : Finset V}
    (hS : S.Nonempty)
    [Decidable (∃ c : G.activeIndepSets γ, ∀ v ∈ S, hγ.toColoring hvw v = c)] :
    G.subsetContainerWeight γ S =
      if ∃ c : G.activeIndepSets γ, ∀ v ∈ S, hγ.toColoring hvw v = c then 1 else 0 := by
  obtain ⟨v₀, hv₀⟩ := hS
  rw [hγ.subsetContainerWeight_eq_card_activeIndepSets S]
  split_ifs with hconst
  · obtain ⟨c, hc⟩ := hconst
    have hset : (Set.toFinite {Z : Finset V | Z ∈ G.activeIndepSets γ ∧ S ⊆ Z}).toFinset =
        {(c : Finset V)} := by
      ext Z
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      refine ⟨fun ⟨hZ, hSZ⟩ ↦ congrArg Subtype.val
        (((hγ.toColoring_eq_iff_mem hvw v₀ ⟨Z, hZ⟩).mpr (hSZ hv₀)).symm.trans (hc v₀ hv₀)),
        fun hZ ↦ hZ ▸ ⟨c.property, fun v hv ↦ (hγ.toColoring_eq_iff_mem hvw v c).mp (hc v hv)⟩⟩
    rw [hset]
    simp
  · have hset : (Set.toFinite {Z : Finset V | Z ∈ G.activeIndepSets γ ∧ S ⊆ Z}).toFinset = ∅ := by
      ext Z
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false,
        not_and]
      intro hZ hSZ
      exact hconst ⟨⟨Z, hZ⟩, fun v hv ↦ (hγ.toColoring_eq_iff_mem hvw v ⟨Z, hZ⟩).mpr (hSZ hv)⟩
    rw [hset]
    simp

/-- For an integral coloring `γ` with unit vertex weights, the container weight of `{x, y}`
indicates whether `x` and `y` receive the same color under `hγ.toColoring hvw`. -/
theorem IsIntegralColoring.subsetContainerWeight_pair [DecidableEq V] {γ : Finset V → ℝ}
    (hγ : G.IsIntegralColoring γ) (hvw : ∀ v : V, G.vertexWeight γ v = 1) (x y : V) :
    G.subsetContainerWeight γ {x, y} =
      if hγ.toColoring hvw x = hγ.toColoring hvw y then 1 else 0 := by
  classical
  rw [hγ.subsetContainerWeight_of_nonempty hvw (⟨x, by simp⟩ : ({x, y} : Finset V).Nonempty)]
  simp only [exists_forall_mem_pair_iff]

/-- The `Fin k`-valued proper vertex coloring obtained by indexing the active independent sets of
an integral coloring `γ` via an equivalence `idx : G.activeIndepSets γ ≃ Fin k`. -/
noncomputable def IsIntegralColoring.inducedColoring {k : ℕ} {γ : Finset V → ℝ}
    (hγ : G.IsIntegralColoring γ) (hvw : ∀ v : V, G.vertexWeight γ v = 1)
    (idx : G.activeIndepSets γ ≃ Fin k) : G.Coloring (Fin k) :=
  G.recolorOfEquiv idx (hγ.toColoring hvw)

@[simp]
theorem IsIntegralColoring.inducedColoring_apply {k : ℕ} {γ : Finset V → ℝ}
    (hγ : G.IsIntegralColoring γ) (hvw : ∀ v : V, G.vertexWeight γ v = 1)
    (idx : G.activeIndepSets γ ≃ Fin k) (v : V) :
    hγ.inducedColoring hvw idx v = idx (hγ.toColoring hvw v) :=
  rfl

/-- Two vertices receive the same color under `hγ.inducedColoring hvw idx` if and only if they
belong to a common active independent set of `γ`. -/
theorem IsIntegralColoring.inducedColoring_eq_iff {k : ℕ} {γ : Finset V → ℝ}
    (hγ : G.IsIntegralColoring γ) (hvw : ∀ v : V, G.vertexWeight γ v = 1)
    (idx : G.activeIndepSets γ ≃ Fin k) (x y : V) :
    hγ.inducedColoring hvw idx x = hγ.inducedColoring hvw idx y ↔
      ∃ S ∈ G.activeIndepSets γ, x ∈ S ∧ y ∈ S := by
  simp [IsIntegralColoring.inducedColoring_apply, idx.injective.eq_iff, hγ.toColoring_eq_iff hvw]

/-- For an integral coloring `γ` with unit vertex weights and an indexing `idx`, the container
weight of `{x, y}` indicates whether `x` and `y` receive the same color under
`hγ.inducedColoring hvw idx`. -/
theorem IsIntegralColoring.subsetContainerWeight_pair_inducedColoring [DecidableEq V] {k : ℕ}
    {γ : Finset V → ℝ} (hγ : G.IsIntegralColoring γ) (hvw : ∀ v : V, G.vertexWeight γ v = 1)
    (idx : G.activeIndepSets γ ≃ Fin k) (x y : V) :
    G.subsetContainerWeight γ {x, y} =
      if hγ.inducedColoring hvw idx x = hγ.inducedColoring hvw idx y then 1 else 0 := by
  rw [hγ.subsetContainerWeight_pair hvw x y]
  simp [IsIntegralColoring.inducedColoring_apply, idx.injective.eq_iff]

end ColoringBridge

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial witness: the complete graph on `Fin 2` has fractional chromatic number `2`. -/
theorem fractionalChromaticNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).fractionalChromaticNumber = 2 := by
  simpa using (fractionalChromaticNumber_top (V := Fin 2))

/-- Nontrivial witness: the edgeless graph on `Fin 2` has fractional chromatic number `1`. -/
theorem fractionalChromaticNumber_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).fractionalChromaticNumber = 1 :=
  fractionalChromaticNumber_bot_of_nonempty

/-- Positive witness for `IsFractionalColoring` and `IsIntegralColoring` on `K_2`. -/
theorem exists_isIntegralColoring_top_fin_two :
    ∃ γ : Finset (Fin 2) → ℝ, (⊤ : SimpleGraph (Fin 2)).IsIntegralColoring γ :=
  ⟨singletonWeight, isIntegralColoring_singletonWeight ⊤⟩

/-- Negative witness for `IsFractionalColoring` (and hence `IsIntegralColoring`) on `K_2`: the
identically zero weight function fails to cover vertex `0`. -/
theorem exists_not_isFractionalColoring_top_fin_two :
    ∃ γ : Finset (Fin 2) → ℝ, ¬ (⊤ : SimpleGraph (Fin 2)).IsFractionalColoring γ := by
  refine ⟨fun _ ↦ 0, fun h ↦ ?_⟩
  have h0 := h.one_le_vertexWeight 0
  simp [vertexWeight_def] at h0
  norm_num at h0

/-- Positive and negative witnesses for `IsSupportedOnIndepSets` on `K_2`. -/
theorem exists_isSupportedOnIndepSets_and_not_top_fin_two :
    (∃ γ : Finset (Fin 2) → ℝ, (⊤ : SimpleGraph (Fin 2)).IsSupportedOnIndepSets γ) ∧
    (∃ γ : Finset (Fin 2) → ℝ, ¬ (⊤ : SimpleGraph (Fin 2)).IsSupportedOnIndepSets γ) := by
  refine ⟨⟨singletonWeight, isSupportedOnIndepSets_singletonWeight ⊤⟩, ⟨fun _ ↦ 1, fun h ↦ ?_⟩⟩
  have hnot :
      ¬ (⊤ : SimpleGraph (Fin 2)).IsIndepSet ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) :=
    fun hind ↦ hind (by simp) (by simp) (by decide : (0 : Fin 2) ≠ 1) (by decide)
  have h0 := h Finset.univ hnot
  norm_num at h0

/-- Negative witness showing the unit-vertex-weight hypothesis is nontrivial: on the edgeless graph
on `Fin 2`, there exists an integral coloring with overlapping active independent sets giving
vertex weight strictly greater than `1`. -/
theorem exists_isIntegralColoring_one_lt_vertexWeight_bot_fin_two :
    ∃ γ : Finset (Fin 2) → ℝ,
      (⊥ : SimpleGraph (Fin 2)).IsIntegralColoring γ ∧
      1 < (⊥ : SimpleGraph (Fin 2)).vertexWeight γ 0 := by
  let γ : Finset (Fin 2) → ℝ := fun S ↦ if S.Nonempty then 1 else 0
  have hnonneg : ∀ S : Finset (Fin 2), 0 ≤ γ S := fun S ↦ by
    dsimp [γ]; split_ifs <;> norm_num
  have hind : ∀ S : Finset (Fin 2), (⊥ : SimpleGraph (Fin 2)).IsIndepSet (S : Set (Fin 2)) :=
    fun _ _ _ _ _ _ ↦ by simp
  have hcover : ∀ v : Fin 2, 1 ≤ (⊥ : SimpleGraph (Fin 2)).vertexWeight γ v := fun v ↦ by
    have hmem : ({v} : Finset (Fin 2)) ∈
        (Set.toFinite {S : Finset (Fin 2) |
          (⊥ : SimpleGraph (Fin 2)).IsIndepSet (S : Set (Fin 2)) ∧ v ∈ S}).toFinset :=
      (Set.Finite.mem_toFinset _).mpr ⟨hind {v}, by simp⟩
    simpa [γ, vertexWeight_def] using
      Finset.single_le_sum (f := γ) (fun S _ ↦ hnonneg S) hmem
  refine ⟨γ, ⟨⟨fun S _ ↦ hnonneg S, hcover⟩, fun S _ ↦ by dsimp [γ]; split_ifs <;> simp⟩, ?_⟩
  have hne : ({0} : Finset (Fin 2)) ≠ Finset.univ := fun hEq ↦
    (by decide : (1 : Fin 2) ≠ 0) (Finset.mem_singleton.mp (hEq ▸ Finset.mem_univ 1))
  have hsub : ({({0} : Finset (Fin 2)), Finset.univ} : Finset (Finset (Fin 2))) ⊆
      (Set.toFinite {S : Finset (Fin 2) |
        (⊥ : SimpleGraph (Fin 2)).IsIndepSet (S : Set (Fin 2)) ∧ (0 : Fin 2) ∈ S}).toFinset := by
    intro S hS
    rw [Set.Finite.mem_toFinset]
    rcases Finset.mem_insert.mp hS with rfl | hS'
    · exact ⟨hind _, by simp⟩
    · rw [Finset.mem_singleton.mp hS']; exact ⟨hind _, by simp⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ ↦ hnonneg S)
  rw [Finset.sum_pair hne] at hsum
  have hval : γ {0} + γ Finset.univ = 2 := by norm_num [γ]
  rw [vertexWeight_def]
  linarith [hsum, hval]

end Witnesses

end SimpleGraph
