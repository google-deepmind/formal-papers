module

public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Admissible Subset Weights and the Subset Distance

For a pseudometric space `(X, d)` and a real-valued weight function `M : X → ℝ`, this module
introduces admissible subset weights (`Metric.IsSubsetWeight`), the injection matching cost
`Metric.injSubsetDist`, and the symmetric subset distance `Metric.subsetDist` on `Finset X`.

## Main declarations

- `Metric.IsSubsetWeight`, `Metric.isSubsetWeight_def`, `Metric.isSubsetWeight_iff`,
  `Metric.IsSubsetWeight.boundedSpace`, `Metric.isSubsetWeight_const`,
  `Metric.isSubsetWeight_const_diam`: admissible weight predicate
  `∀ x y z : X, dist x y ≤ M x ∧ M x ≤ dist x z + M z`, implied boundedness, and constant weights.
- `Metric.supDistWeight`, `Metric.supDistWeight_def`, `Metric.isSubsetWeight_supDistWeight`,
  `Metric.supDistWeight_le_of_isSubsetWeight`: the pointwise supremum weight
  `M(x) = sup { dist x y | y : X }` and its pointwise minimality among admissible weights.
- `Metric.injSubsetDist`, `Metric.injSubsetDist_def`, `Metric.injSubsetDist_eq_sdiff`,
  `Metric.injSubsetDist_const`, `Metric.injSubsetDist_symm_of_card_eq`: injection matching cost
  `d_χ(A, B)` and its evaluation for constant weights and equal-cardinality bijections.
- `Metric.subsetDist`, `Metric.subsetDist_def`, `Metric.subsetDist_comm`,
  `Metric.subsetDist_eq_sInf_of_le`, `Metric.exists_inj_subsetDist_eq`, `Metric.subsetDist_nonneg`,
  `Metric.subsetDist_self`, `Metric.subsetDist_empty_left`, `Metric.subsetDist_empty_right`,
  `Metric.subsetDist_singleton`: symmetric subset distance `d_S(A, B)` on `Finset X`, attainment
  by an optimal injection, and basic identities.

## References

* Richard Castro, Zhibin Chang, Ethan Ha, Evan Hall, Hiren Maharaj, *On a Subset Metric*,
  arXiv:2302.13433 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Metric

/-! ### Admissible Subset Weights -/

section Weight

variable {X : Type*} [PseudoMetricSpace X]

/-- A function `M : X → ℝ` is an admissible subset weight on a pseudometric space `X` if
`dist x y ≤ M x ≤ dist x z + M z` holds for all `x, y, z : X`. -/
def IsSubsetWeight (M : X → ℝ) : Prop :=
  ∀ x y z : X, dist x y ≤ M x ∧ M x ≤ dist x z + M z

/-- Definitional unfolding of `Metric.IsSubsetWeight`. -/
theorem isSubsetWeight_def (M : X → ℝ) :
    IsSubsetWeight M = (∀ x y z : X, dist x y ≤ M x ∧ M x ≤ dist x z + M z) := rfl

/-- Characterization of `Metric.IsSubsetWeight`. -/
@[simp, grind =]
theorem isSubsetWeight_iff {M : X → ℝ} :
    IsSubsetWeight M ↔ ∀ x y z : X, dist x y ≤ M x ∧ M x ≤ dist x z + M z := Iff.rfl

/-- Every admissible subset weight dominates all pairwise distances from its argument. -/
theorem IsSubsetWeight.dist_le {M : X → ℝ} (hM : IsSubsetWeight M) (x y : X) :
    dist x y ≤ M x :=
  (hM x y x).1

/-- Every admissible subset weight dominates all pairwise distances into its argument. -/
theorem IsSubsetWeight.dist_le' {M : X → ℝ} (hM : IsSubsetWeight M) (x y : X) :
    dist x y ≤ M y := by
  rw [dist_comm]
  exact hM.dist_le y x

/-- Triangle admissibility inequality `M x ≤ dist x z + M z`. -/
theorem IsSubsetWeight.le_dist_add {M : X → ℝ} (hM : IsSubsetWeight M) (x z : X) :
    M x ≤ dist x z + M z :=
  (hM x x z).2

/-- Every admissible subset weight is pointwise nonnegative. -/
theorem IsSubsetWeight.nonneg {M : X → ℝ} (hM : IsSubsetWeight M) (x : X) : 0 ≤ M x := by
  simpa only [dist_self] using hM.dist_le x x

/-- A pseudometric space admitting an admissible subset weight is automatically bounded. -/
theorem IsSubsetWeight.boundedSpace {M : X → ℝ} (hM : IsSubsetWeight M) : BoundedSpace X := by
  rw [boundedSpace_iff]
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ hE.elim x⟩
  · refine ⟨2 * M x₀, fun x y ↦ ?_⟩
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ ≤ M x₀ + M x₀ := add_le_add (hM.dist_le' x x₀) (hM.dist_le x₀ y)
      _ = 2 * M x₀ := by ring

/-- Any constant upper bound `C` on pairwise distances defines an admissible subset weight. -/
theorem isSubsetWeight_const {C : ℝ} (hC : ∀ x y : X, dist x y ≤ C) :
    IsSubsetWeight (fun _ : X ↦ C) :=
  fun x y _ ↦ ⟨hC x y, le_add_of_nonneg_left dist_nonneg⟩

/-- On a bounded pseudometric space, the constant diameter function is an admissible subset
weight. -/
theorem isSubsetWeight_const_diam [BoundedSpace X] :
    IsSubsetWeight (fun _ : X ↦ diam (Set.univ : Set X)) :=
  isSubsetWeight_const fun x y ↦
    dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ x) (Set.mem_univ y)

/-- The pointwise supremum weight `M(x) = sup { dist x y | y : X }`. -/
noncomputable def supDistWeight (x : X) : ℝ :=
  sSup (Set.range (dist x))

/-- Definitional unfolding of `Metric.supDistWeight`. -/
theorem supDistWeight_def (x : X) : supDistWeight x = sSup (Set.range (dist x)) := rfl

/-- `Metric.supDistWeight` is always nonnegative. -/
theorem supDistWeight_nonneg (x : X) : 0 ≤ supDistWeight x :=
  Real.sSup_nonneg fun _ ⟨_, hy⟩ ↦ hy ▸ dist_nonneg

private lemma bddAbove_range_dist [BoundedSpace X] (x : X) : BddAbove (Set.range (dist x)) := by
  obtain ⟨C, hC⟩ := boundedSpace_iff.mp ‹BoundedSpace X›
  exact ⟨C, fun _ ⟨y, hy⟩ ↦ hy ▸ hC x y⟩

/-- In a bounded pseudometric space, `dist x y ≤ supDistWeight x` for all `x, y : X`. -/
theorem dist_le_supDistWeight [BoundedSpace X] (x y : X) : dist x y ≤ supDistWeight x :=
  le_csSup (bddAbove_range_dist x) ⟨y, rfl⟩

/-- In a bounded pseudometric space, `Metric.supDistWeight` is an admissible subset weight. -/
theorem isSubsetWeight_supDistWeight [BoundedSpace X] :
    IsSubsetWeight (supDistWeight (X := X)) := by
  intro x y z
  refine ⟨dist_le_supDistWeight x y, ?_⟩
  refine csSup_le ⟨0, x, dist_self x⟩ ?_
  rintro _ ⟨w, rfl⟩
  exact (dist_triangle x z w).trans (add_le_add le_rfl (dist_le_supDistWeight z w))

/-- `Metric.supDistWeight` is the pointwise smallest admissible subset weight on `X`. -/
theorem supDistWeight_le_of_isSubsetWeight {M : X → ℝ} (hM : IsSubsetWeight M) (x : X) :
    supDistWeight x ≤ M x :=
  csSup_le ⟨0, x, dist_self x⟩ fun _ ⟨y, hy⟩ ↦ hy ▸ hM.dist_le x y

end Weight

/-! ### Injection Matching Cost and Symmetric Subset Distance -/

section SubsetDist

variable {X : Type*} [PseudoMetricSpace X]

/-- The `χ`-matching cost `∑ x ∈ A, dist x (χ x) + ∑ y ∈ B \ χ(A), M y` associated to an
injection `χ : A ↪ B` between finite subsets of `X`. -/
noncomputable def injSubsetDist (M : X → ℝ) {A B : Finset X} (χ : A ↪ B) : ℝ := by
  classical
  exact ∑ x : A, dist x.val (χ x).val + ∑ y : B, if y ∈ Set.range χ then 0 else M y.val

/-- Definitional unfolding of `Metric.injSubsetDist`. -/
theorem injSubsetDist_def (M : X → ℝ) {A B : Finset X} (χ : A ↪ B) :
    injSubsetDist M χ =
      by classical exact ∑ x : A, dist x.val (χ x).val +
        ∑ y : B, if y ∈ Set.range χ then 0 else M y.val := rfl

/-- Explicit `Finset` difference formula for `Metric.injSubsetDist`. -/
theorem injSubsetDist_eq_sdiff [DecidableEq X] (M : X → ℝ) {A B : Finset X} (χ : A ↪ B) :
    injSubsetDist M χ =
      ∑ x : A, dist x.val (χ x).val +
        ∑ y ∈ B \ (Finset.univ.image fun x : A ↦ (χ x).val), M y := by
  classical
  rw [injSubsetDist_def]
  congr 1
  refine (Finset.sum_congr rfl (g := fun y : B ↦
    if y.val ∈ B \ (Finset.univ.image fun x : A ↦ (χ x).val) then M y.val else 0)
    fun y _ ↦ ?_).trans ?_
  · have hy : y ∈ Set.range χ ↔ y.val ∈ Finset.univ.image (fun x : A ↦ (χ x).val) := by
      simp only [Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩,
        fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    split_ifs with h1 h2 h2 <;> simp_all [Finset.mem_sdiff, y.property]
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun y _ ↦ y.val) ?_ ?_ ?_ ?_
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro z hz
      exact ⟨⟨z, (Finset.mem_sdiff.mp hz).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
    · intro _ _
      rfl

/-- Nonnegativity of `Metric.injSubsetDist` for pointwise nonnegative weights. -/
theorem injSubsetDist_nonneg {M : X → ℝ} (hM : ∀ y, 0 ≤ M y) {A B : Finset X} (χ : A ↪ B) :
    0 ≤ injSubsetDist M χ := by
  classical
  rw [injSubsetDist_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Finset.sum_nonneg fun y _ ↦ ?_)
  split_ifs
  · exact le_rfl
  · exact hM y.val

/-- Matching cost from the empty set equals the sum of weights on the target set. -/
@[simp, grind =]
theorem injSubsetDist_empty_left (M : X → ℝ) {B : Finset X} (χ : (∅ : Finset X) ↪ B) :
    injSubsetDist M χ = ∑ y : B, M y.val := by
  classical
  rw [injSubsetDist_def]
  have h2 : ∀ y : B, y ∉ Set.range χ := by
    rintro y ⟨⟨x, hx⟩, _⟩
    exact Finset.notMem_empty x hx
  simp [h2]

/-- Matching cost for the identity embedding on `A` vanishes. -/
@[simp]
theorem injSubsetDist_id (M : X → ℝ) (A : Finset X) :
    injSubsetDist M (Function.Embedding.refl (A : Type _)) = 0 := by
  classical
  rw [injSubsetDist_def]
  simp

/-- For a constant weight `M := fun _ ↦ C`, `injSubsetDist` simplifies to
`∑ x : A, dist x.1 (χ x).1 + C * ((B.card - A.card : ℕ) : ℝ)`. -/
theorem injSubsetDist_const (C : ℝ) {A B : Finset X} (χ : A ↪ B) :
    injSubsetDist (fun _ ↦ C) χ =
      ∑ x : A, dist x.val (χ x).val + C * ((B.card - A.card : ℕ) : ℝ) := by
  classical
  rw [injSubsetDist_def]
  congr 1
  have hcard : (Finset.univ.filter fun y : B ↦ y ∉ Set.range χ).card = B.card - A.card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset B))
      (fun y : B ↦ y ∈ Set.range χ)
    have hmap_eq : (Finset.univ.filter fun y : B ↦ y ∈ Set.range χ) = Finset.univ.map χ := by
      ext y
      simp
    have hrange : (Finset.univ.filter fun y : B ↦ y ∈ Set.range χ).card = A.card := by
      rw [hmap_eq, Finset.card_map]
      exact Fintype.card_coe A
    have huniv : (Finset.univ : Finset B).card = B.card := Fintype.card_coe B
    omega
  calc (∑ y : B, if y ∈ Set.range χ then (0 : ℝ) else C)
      = ∑ y ∈ Finset.univ.filter (fun y : B ↦ y ∉ Set.range χ), C := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ Set.range χ <;> simp [hy]
    _ = ((Finset.univ.filter fun y : B ↦ y ∉ Set.range χ).card : ℝ) * C := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = C * ((B.card - A.card : ℕ) : ℝ) := by rw [hcard, mul_comm]

/-- When `A` and `B` have the same cardinality, any injection `χ : A ↪ B` is bijective and its
inverse equivalence has the exact same matching cost. -/
theorem injSubsetDist_symm_of_card_eq (M : X → ℝ) {A B : Finset X} (hcard : A.card = B.card)
    (χ : A ↪ B) :
    let e : A ≃ B := Equiv.ofBijective χ
      ((Fintype.bijective_iff_injective_and_card χ).mpr ⟨χ.injective, by simpa using hcard⟩)
    injSubsetDist M e.symm.toEmbedding = injSubsetDist M χ := by
  classical
  intro e
  have he_surj : Function.Surjective χ := e.surjective
  have hes_surj : Function.Surjective e.symm := e.symm.surjective
  rw [injSubsetDist_def, injSubsetDist_def]
  have hz₁ : (∑ y : B, if y ∈ Set.range χ then (0 : ℝ) else M y.val) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by simp [he_surj y]
  have hz₂ : (∑ x : A, if x ∈ Set.range e.symm.toEmbedding then (0 : ℝ) else M x.val) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      have hx : x ∈ Set.range e.symm.toEmbedding := hes_surj x
      simp
  rw [hz₁, hz₂, add_zero, add_zero]
  refine Fintype.sum_equiv e.symm _ _ fun y ↦ ?_
  change dist y.val (e.symm y).val = dist (e.symm y).val (χ (e.symm y)).val
  have hχ : χ (e.symm y) = y := e.apply_symm_apply y
  rw [hχ, dist_comm]

/-- The symmetric subset distance `d_S(A, B)` between finite subsets `A, B : Finset X`, defined as
the minimum of `injSubsetDist M χ` over injections `χ` from the smaller set into the larger set. -/
noncomputable def subsetDist (M : X → ℝ) (A B : Finset X) : ℝ :=
  if A.card ≤ B.card then sInf (Set.range (injSubsetDist M (A := A) (B := B)))
  else sInf (Set.range (injSubsetDist M (A := B) (B := A)))

/-- Definitional unfolding of `Metric.subsetDist`. -/
theorem subsetDist_def (M : X → ℝ) (A B : Finset X) :
    subsetDist M A B =
      if A.card ≤ B.card then sInf (Set.range (injSubsetDist M (A := A) (B := B)))
      else sInf (Set.range (injSubsetDist M (A := B) (B := A))) := rfl

private theorem sInf_injSubsetDist_comm_of_card_eq (M : X → ℝ) {A B : Finset X}
    (hcard : A.card = B.card) :
    sInf (Set.range (injSubsetDist M (A := A) (B := B))) =
      sInf (Set.range (injSubsetDist M (A := B) (B := A))) := by
  have hneAB : (Set.range (injSubsetDist M (A := A) (B := B))).Nonempty := by
    obtain ⟨χ⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hcard.le :
      Fintype.card A ≤ Fintype.card B)
    exact ⟨_, χ, rfl⟩
  have hneBA : (Set.range (injSubsetDist M (A := B) (B := A))).Nonempty := by
    obtain ⟨ψ⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hcard.symm.le :
      Fintype.card B ≤ Fintype.card A)
    exact ⟨_, ψ, rfl⟩
  have hfinAB : (Set.range (injSubsetDist M (A := A) (B := B))).Finite := Set.finite_range _
  have hfinBA : (Set.range (injSubsetDist M (A := B) (B := A))).Finite := Set.finite_range _
  refine le_antisymm ?_ ?_
  · refine le_csInf hneBA ?_
    rintro _ ⟨ψ, rfl⟩
    let e : B ≃ A := Equiv.ofBijective ψ
      ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨ψ.injective, by simpa using hcard.symm⟩)
    have heq := injSubsetDist_symm_of_card_eq M hcard.symm ψ
    rw [← heq]
    exact csInf_le hfinAB.bddBelow ⟨e.symm.toEmbedding, rfl⟩
  · refine le_csInf hneAB ?_
    rintro _ ⟨χ, rfl⟩
    let e : A ≃ B := Equiv.ofBijective χ
      ((Fintype.bijective_iff_injective_and_card χ).mpr ⟨χ.injective, by simpa using hcard⟩)
    have heq := injSubsetDist_symm_of_card_eq M hcard χ
    rw [← heq]
    exact csInf_le hfinBA.bddBelow ⟨e.symm.toEmbedding, rfl⟩

/-- Symmetry of the subset distance: `subsetDist M A B = subsetDist M B A`. -/
theorem subsetDist_comm (M : X → ℝ) (A B : Finset X) :
    subsetDist M A B = subsetDist M B A := by
  rcases lt_trichotomy A.card B.card with hlt | heq | hgt
  · have hnot : ¬ B.card ≤ A.card := by omega
    simp [subsetDist_def, hlt.le, hnot]
  · simp [subsetDist_def, heq, sInf_injSubsetDist_comm_of_card_eq M heq]
  · have hnot : ¬ A.card ≤ B.card := by omega
    simp [subsetDist_def, hgt.le, hnot]

/-- When `A.card ≤ B.card`, `subsetDist M A B` equals the infimum of `injSubsetDist M χ` over
all embeddings `χ : A ↪ B`. -/
theorem subsetDist_eq_sInf_of_le (M : X → ℝ) {A B : Finset X} (h : A.card ≤ B.card) :
    subsetDist M A B = sInf (Set.range (injSubsetDist M (A := A) (B := B))) := by
  simp [subsetDist_def, h]

/-- Every embedding `χ : A ↪ B` gives an upper bound `subsetDist M A B ≤ injSubsetDist M χ`. -/
theorem subsetDist_le_injSubsetDist (M : X → ℝ) {A B : Finset X} (χ : A ↪ B) :
    subsetDist M A B ≤ injSubsetDist M χ := by
  have hcard : A.card ≤ B.card := by
    simpa using Fintype.card_le_of_injective χ χ.injective
  rw [subsetDist_eq_sInf_of_le M hcard]
  exact csInf_le (Set.finite_range _).bddBelow ⟨χ, rfl⟩

/-- Whenever `A.card ≤ B.card`, there exists an embedding `χ : A ↪ B` realizing
`subsetDist M A B`. -/
theorem exists_inj_subsetDist_eq (M : X → ℝ) {A B : Finset X} (h : A.card ≤ B.card) :
    ∃ χ : A ↪ B, subsetDist M A B = injSubsetDist M χ := by
  classical
  have hne : Nonempty (A ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h : Fintype.card A ≤ Fintype.card B)
  let _ : Fintype (A ↪ B) := Fintype.ofFinite (A ↪ B)
  obtain ⟨χ₀, _, hmin⟩ := Finset.univ.exists_min_image (injSubsetDist M (A := A) (B := B))
    (Finset.univ_nonempty_iff.mpr hne)
  refine ⟨χ₀, ?_⟩
  rw [subsetDist_eq_sInf_of_le M h]
  exact le_antisymm
    (csInf_le (Set.finite_range _).bddBelow ⟨χ₀, rfl⟩)
    (le_csInf (Set.range_nonempty _) fun _ ⟨χ, hχ⟩ ↦ hχ ▸ hmin χ (Finset.mem_univ χ))

/-- Upper bound on `subsetDist M A B` from an explicit map `f : X → X` injective on `A` into `B`. -/
theorem subsetDist_le_of_injOn (M : X → ℝ) {A B : Finset X} {f : X → X}
    (hinj : Set.InjOn f A) (hmap : ∀ x ∈ A, f x ∈ B) :
    subsetDist M A B ≤
      injSubsetDist M ⟨fun x : A ↦ ⟨f x.val, hmap x.val x.property⟩,
        fun x y hxy ↦ Subtype.ext (hinj x.property y.property (congrArg Subtype.val hxy))⟩ :=
  subsetDist_le_injSubsetDist M _

/-- Nonnegativity of `Metric.subsetDist` whenever `M` is pointwise nonnegative. -/
theorem subsetDist_nonneg {M : X → ℝ} (hM : ∀ y, 0 ≤ M y) (A B : Finset X) :
    0 ≤ subsetDist M A B := by
  by_cases h : A.card ≤ B.card
  · obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M h
    rw [hχ]
    exact injSubsetDist_nonneg hM χ
  · have h' : B.card ≤ A.card := Nat.le_of_not_ge h
    rw [subsetDist_comm]
    obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M h'
    rw [hχ]
    exact injSubsetDist_nonneg hM χ

/-- Self-distance vanishes for `Metric.subsetDist` when `M` is pointwise nonnegative. -/
@[simp]
theorem subsetDist_self {M : X → ℝ} (hM : ∀ y, 0 ≤ M y) (A : Finset X) :
    subsetDist M A A = 0 :=
  le_antisymm
    ((subsetDist_le_injSubsetDist M (Function.Embedding.refl (A : Type _))).trans_eq
      (injSubsetDist_id M A))
    (subsetDist_nonneg hM A A)

/-- Distance from `∅` to `B` equals `∑ y ∈ B, M y`. -/
@[simp, grind =]
theorem subsetDist_empty_left (M : X → ℝ) (B : Finset X) :
    subsetDist M ∅ B = ∑ y ∈ B, M y := by
  obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M (by simp : (∅ : Finset X).card ≤ B.card)
  rw [hχ, injSubsetDist_empty_left]
  exact Finset.sum_coe_sort B M

/-- Distance from `A` to `∅` equals `∑ x ∈ A, M x`. -/
@[simp, grind =]
theorem subsetDist_empty_right (M : X → ℝ) (A : Finset X) :
    subsetDist M A ∅ = ∑ x ∈ A, M x := by
  rw [subsetDist_comm, subsetDist_empty_left]

/-- Distance between two singletons `{x}` and `{y}` equals `dist x y`. -/
@[simp, grind =]
theorem subsetDist_singleton (M : X → ℝ) (x y : X) :
    subsetDist M {x} {y} = dist x y := by
  classical
  have hcard : ({x} : Finset X).card ≤ ({y} : Finset X).card := by simp
  obtain ⟨χ, hχ⟩ := exists_inj_subsetDist_eq M hcard
  have h1 : ∀ a : ({x} : Finset X), a.val = x := fun a ↦ Finset.mem_singleton.mp a.property
  have h2 : ∀ b : ({y} : Finset X), b.val = y := fun b ↦ Finset.mem_singleton.mp b.property
  rw [hχ, injSubsetDist_def]
  have hsurj : Function.Surjective χ :=
    ((Fintype.bijective_iff_injective_and_card χ).mpr ⟨χ.injective, by simp⟩).2
  have hzero : (∑ b : ({y} : Finset X), if b ∈ Set.range χ then (0 : ℝ) else M b.val) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by simp [hsurj b]
  rw [hzero, add_zero]
  have hmem : x ∈ ({x} : Finset X) := Finset.mem_singleton_self x
  calc (∑ a : ({x} : Finset X), dist a.val (χ a).val)
      = dist x (χ ⟨x, hmem⟩).val := by
        rw [Finset.sum_eq_single ⟨x, hmem⟩]
        · intro a _ ha
          exact absurd (Subtype.ext (by simp [h1 a])) ha
        · intro hx
          exact absurd (Finset.mem_univ _) hx
    _ = dist x y := by rw [h2 (χ ⟨x, hmem⟩)]

end SubsetDist

end Metric
