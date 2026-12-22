module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.UnitInterval

import PaperLib.Computability.Complexity.KarpReduction.Simulation
import PaperLib.Computability.Halting.Completeness
import PaperLib.Topology.JordanCurve.ArcCrossing
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Planar String, Outer-String, Circle-Chord Graphs, and the Schaefer–Sedgwick–Štefankovič Theorem
This module formalizes planar string, outer-string, outer-$k$-string, and circle-chord graphs
directly on `SimpleGraph` and curves `unitInterval → EuclideanSpace ℝ (Fin 2)`, proves (Lean with
standard axioms)
structural characterizations, polynomial-time $k = 0$ recognition, outer-$1$-string realization of
circle-chord graphs, strict hierarchy separations, and non-triviality of `Computability.InNP` on
finite graph encodings, and declares the canonical Schaefer–Sedgwick–Štefankovič `megatheorem`
and its `@[megatheorem_corollary]` consequences.

## Main declarations
* Geometric classes: `SimpleGraph.IsStringGraph`, `SimpleGraph.IsOuterStringGraph`,
  `SimpleGraph.IsProperCrossing`, `SimpleGraph.weightedCrossingCount`,
  `SimpleGraph.IsOuterKStringGraph`, `SimpleGraph.ChordsAlternate`,
  `SimpleGraph.IsCircleChordPlacement`, `SimpleGraph.IsCircleChordGraph`,
  `SimpleGraph.isCircleChordGraph_fin_iff`,
  `SimpleGraph.IsCircleChordGraph.isOuterKStringGraph_one`.
* Encodings, base cases & separations: `SimpleGraph.FinGraph`, `SimpleGraph.encodeFinGraph`,
  `SimpleGraph.stringGraphLanguage`, `SimpleGraph.outerStringGraphLanguage`,
  `SimpleGraph.outerKStringGraphLanguage`, `SimpleGraph.circleChordGraphLanguage`,
  `SimpleGraph.isOuterKStringGraph_zero_iff`, `SimpleGraph.inP_outerKStringGraphLanguage_zero`,
  `SimpleGraph.subdividedK4Graph`, `SimpleGraph.isStringGraph_subdividedK4Graph`,
  `SimpleGraph.not_isOuterStringGraph_subdividedK4Graph`,
  `SimpleGraph.outerKStringGraphLanguage_zero_ssubset_one`,
  `SimpleGraph.outerStringGraphLanguage_ssubset_stringGraphLanguage`,
  `SimpleGraph.exists_not_inNP_encodeFinGraph`.
* Megatheorem & corollaries: `SimpleGraph.schaeferSedgwickStefankovic_inNP`,
  `SimpleGraph.inNP_stringGraphLanguage`, `SimpleGraph.inNP_outerStringGraphLanguage`,
  `SimpleGraph.inNP_outerKStringGraphLanguage`, `SimpleGraph.isNPComplete_*_of_isNPHard`, and
  `SimpleGraph.inP_stringGraphLanguage_iff_eq_of_isNPHard`. -/

@[expose] public section

namespace SimpleGraph

section GeometricStringHierarchy

/-- A simple graph `G` on `V` is a *planar string graph* if there exists a family of continuous
injective curves `γ : V → unitInterval → EuclideanSpace ℝ (Fin 2)` whose traces intersect pairwise
precisely along the edges of `G`. -/
def IsStringGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ γ : V → unitInterval → EuclideanSpace ℝ (Fin 2),
    (∀ v, Continuous (γ v) ∧ Function.Injective (γ v)) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty)

@[simp, grind =]
lemma isStringGraph_iff {V : Type*} {G : SimpleGraph V} :
    G.IsStringGraph ↔
      ∃ γ : V → unitInterval → EuclideanSpace ℝ (Fin 2),
        (∀ v, Continuous (γ v) ∧ Function.Injective (γ v)) ∧
        ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty) := Iff.rfl

/-- Pulling back a planar string representation along a graph embedding preserves `IsStringGraph`.
-/
theorem IsStringGraph.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsStringGraph) (f : H ↪g G) : H.IsStringGraph := by
  obtain ⟨γ, hγ, hadj⟩ := hG
  exact ⟨fun w ↦ γ (f w), fun w ↦ hγ (f w), fun u v hne ↦ by
    rw [← f.map_adj_iff, hadj (f u) (f v) (f.injective.ne hne)]⟩

/-- Graph isomorphism invariance of `IsStringGraph`. -/
theorem Iso.isStringGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) : H.IsStringGraph ↔ G.IsStringGraph :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Negative witness: the edgeless graph on `Set (EuclideanSpace ℝ (Fin 2))` is not a planar string
graph, since disjoint traces would inject `Set (EuclideanSpace ℝ (Fin 2))` into the plane. -/
theorem not_isStringGraph_bot_set_plane :
    ¬ (⊥ : SimpleGraph (Set (EuclideanSpace ℝ (Fin 2)))).IsStringGraph := by
  rintro ⟨γ, _, hadj⟩
  have hinj : Function.Injective (fun A : Set (EuclideanSpace ℝ (Fin 2)) ↦ γ A 0) :=
    fun A B hAB ↦ by_contra fun hne ↦
      ((hadj A B hne).mpr ⟨γ A 0, ⟨0, rfl⟩, ⟨0, hAB.symm⟩⟩ : False)
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ A, γ A 0 = x → x ∉ A}
  by_cases hD : γ D 0 ∈ D
  · exact hD D rfl hD
  · simp only [D, Set.mem_ofPred_eq, not_forall, not_not] at hD
    obtain ⟨A, hA, hmem⟩ := hD; rw [hinj hA] at hmem; exact hmem D rfl hmem

/-- Non-tautology witness for `IsStringGraph` on a nontrivial vertex type. -/
theorem exists_nontrivial_not_isStringGraph :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), ¬ G.IsStringGraph :=
  ⟨Set (EuclideanSpace ℝ (Fin 2)), inferInstance, ⊥, not_isStringGraph_bot_set_plane⟩

/-- A simple graph `G` on `V` is an *outer-string graph* if it admits a planar string
representation `γ` in the closed unit disk with pairwise distinct boundary anchors `γ v 0` on the
unit circle (`‖γ v 0‖ = 1`) and `‖γ v t‖ < 1` for every `t ≠ 0`. -/
def IsOuterStringGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ γ : V → unitInterval → EuclideanSpace ℝ (Fin 2),
    (∀ v, Continuous (γ v) ∧ Function.Injective (γ v)) ∧
    (∀ v, ‖γ v 0‖ = 1) ∧
    Function.Injective (fun v ↦ γ v 0) ∧
    (∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty)

@[simp, grind =]
lemma isOuterStringGraph_iff {V : Type*} {G : SimpleGraph V} :
    G.IsOuterStringGraph ↔
      ∃ γ : V → unitInterval → EuclideanSpace ℝ (Fin 2),
        (∀ v, Continuous (γ v) ∧ Function.Injective (γ v)) ∧
        (∀ v, ‖γ v 0‖ = 1) ∧
        Function.Injective (fun v ↦ γ v 0) ∧
        (∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1) ∧
        ∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty) := Iff.rfl

/-- Every outer-string graph is a planar string graph. -/
theorem IsOuterStringGraph.isStringGraph {V : Type*} {G : SimpleGraph V}
    (hG : G.IsOuterStringGraph) : G.IsStringGraph :=
  let ⟨γ, hγ, _, _, _, hadj⟩ := hG; ⟨γ, hγ, hadj⟩

/-- Pulling back an outer-string representation along a graph embedding preserves
`IsOuterStringGraph`. -/
theorem IsOuterStringGraph.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsOuterStringGraph) (f : H ↪g G) : H.IsOuterStringGraph := by
  obtain ⟨γ, hγ, hnorm, hinj, hball, hadj⟩ := hG
  exact ⟨fun w ↦ γ (f w), fun w ↦ hγ (f w), fun w ↦ hnorm (f w),
    fun u v huv ↦ f.injective (hinj huv), fun w t ht ↦ hball (f w) t ht, fun u v hne ↦ by
      rw [← f.map_adj_iff, hadj (f u) (f v) (f.injective.ne hne)]⟩

/-- Graph isomorphism invariance of `IsOuterStringGraph`. -/
theorem Iso.isOuterStringGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) : H.IsOuterStringGraph ↔ G.IsOuterStringGraph :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- A point `p` in `EuclideanSpace ℝ (Fin 2)` is a *proper crossing* of two planar sets `C₁, C₂`
if `p ∈ C₁ ∩ C₂` and there exist an open neighborhood `U` of `p` and a homeomorphism
`φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` sending `p ↦ 0`, `C₁ ∩ U` to the
horizontal diameter `{y ∈ ball 0 1 | y.ofLp 1 = 0}`, and `C₂ ∩ U` to the vertical diameter
`{y ∈ ball 0 1 | y.ofLp 0 = 0}`. -/
def IsProperCrossing (C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p ∈ C₁ ∩ C₂ ∧
  ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (_ : IsOpen U) (hp : p ∈ U)
    (φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
    (φ ⟨p, hp⟩).val = 0 ∧
    (∀ x : U, x.val ∈ C₁ ↔ (φ x).val.ofLp 1 = 0) ∧
    (∀ x : U, x.val ∈ C₂ ↔ (φ x).val.ofLp 0 = 0)

@[simp, grind =]
lemma isProperCrossing_iff {C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsProperCrossing C₁ C₂ p ↔
      p ∈ C₁ ∩ C₂ ∧
      ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (_ : IsOpen U) (hp : p ∈ U)
        (φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        (φ ⟨p, hp⟩).val = 0 ∧
        (∀ x : U, x.val ∈ C₁ ↔ (φ x).val.ofLp 1 = 0) ∧
        (∀ x : U, x.val ∈ C₂ ↔ (φ x).val.ofLp 0 = 0) := Iff.rfl

private noncomputable def swapBallHomeo :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  let sw : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0]
        invFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0]
        left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun x ↦ by ext i; fin_cases i <;> rfl
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  have hmem : ∀ x : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      sw x.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x ↦ by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hx := mem_ball_zero_iff.mp x.property; rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hx
    simpa [sw, add_comm] using hx
  { toFun := fun x ↦ ⟨sw x.val, hmem x⟩, invFun := fun x ↦ ⟨sw x.val, hmem x⟩
    left_inv := fun x ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
    right_inv := fun x ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
    continuous_toFun := (sw.continuous.comp continuous_subtypeVal).subtype_mk hmem
    continuous_invFun := (sw.continuous.comp continuous_subtypeVal).subtype_mk hmem }

/-- Symmetry of `IsProperCrossing` in its two planar sets. -/
theorem IsProperCrossing.symm {C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (h : IsProperCrossing C₁ C₂ p) :
    IsProperCrossing C₂ C₁ p := by
  obtain ⟨⟨hp1, hp2⟩, U, hU, hpU, φ, hφ0, hC1, hC2⟩ := h
  refine ⟨⟨hp2, hp1⟩, U, hU, hpU, φ.trans swapBallHomeo, ?_, fun x ↦ hC2 x, fun x ↦ hC1 x⟩
  change WithLp.toLp 2 ![(φ ⟨p, hpU⟩).val.ofLp 1, (φ ⟨p, hpU⟩).val.ofLp 0] = 0
  rw [hφ0]; ext i; fin_cases i <;> rfl

/-- Positive witness: the coordinate axes cross properly at the origin. -/
theorem isProperCrossing_axes_zero :
    IsProperCrossing {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 = 0}
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 = 0} 0 :=
  ⟨⟨rfl, rfl⟩, Metric.ball 0 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos,
    Homeomorph.refl _, rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩

/-- Negative witness: the horizontal axis does not cross itself properly at the origin. -/
theorem not_isProperCrossing_self_xAxis_zero :
    ¬ IsProperCrossing {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 = 0}
        {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 1 = 0} 0 := by
  rintro ⟨_, U, _, _, φ, _, h1, h2⟩
  let y : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], by
      rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      rw [Real.sqrt_lt' one_pos]; norm_num⟩
  have h1y : (φ.symm y).val.ofLp 1 = 0 := (h1 (φ.symm y)).mpr (by simp [y])
  have h0y : (φ (φ.symm y)).val.ofLp 0 = 0 := (h2 (φ.symm y)).mp h1y
  simp [y] at h0y

/-- Weighted crossing multiplicity of two planar sets `C₁, C₂` in `ℕ∞`: each proper crossing has
weight `1` and each non-proper intersection (touching) point has weight `2`. -/
noncomputable def weightedCrossingCount (C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))) : ℕ∞ :=
  {p ∈ C₁ ∩ C₂ | IsProperCrossing C₁ C₂ p}.encard +
    2 * {p ∈ C₁ ∩ C₂ | ¬ IsProperCrossing C₁ C₂ p}.encard

lemma weightedCrossingCount_def (C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    weightedCrossingCount C₁ C₂ =
      {p ∈ C₁ ∩ C₂ | IsProperCrossing C₁ C₂ p}.encard +
        2 * {p ∈ C₁ ∩ C₂ | ¬ IsProperCrossing C₁ C₂ p}.encard := rfl

@[simp, grind =]
lemma weightedCrossingCount_eq_zero_iff {C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))} :
    weightedCrossingCount C₁ C₂ = 0 ↔ C₁ ∩ C₂ = ∅ := by
  simp only [weightedCrossingCount, add_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
    Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, not_and]
  exact ⟨fun ⟨h1, h2⟩ p hp ↦ (h2 p hp) (by_contra fun hnp ↦ h1 p hp (not_not.mp hnp)),
    fun h ↦ ⟨fun p hp _ ↦ h p hp, fun p hp _ ↦ h p hp⟩⟩

/-- A simple graph `G` on `V` is an *outer-`k`-string graph* if it admits an outer-string
representation `γ` in the closed unit disk such that every pair of distinct vertices satisfies
`weightedCrossingCount (Set.range (γ u)) (Set.range (γ v)) ≤ k`. -/
def IsOuterKStringGraph {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ γ : V → unitInterval → EuclideanSpace ℝ (Fin 2),
    (∀ v, Continuous (γ v) ∧ Function.Injective (γ v)) ∧
    (∀ v, ‖γ v 0‖ = 1) ∧
    Function.Injective (fun v ↦ γ v 0) ∧
    (∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1) ∧
    (∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty)) ∧
    ∀ u v, u ≠ v → weightedCrossingCount (Set.range (γ u)) (Set.range (γ v)) ≤ k

@[simp, grind =]
lemma isOuterKStringGraph_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.IsOuterKStringGraph k ↔
      ∃ γ : V → unitInterval → EuclideanSpace ℝ (Fin 2),
        (∀ v, Continuous (γ v) ∧ Function.Injective (γ v)) ∧
        (∀ v, ‖γ v 0‖ = 1) ∧
        Function.Injective (fun v ↦ γ v 0) ∧
        (∀ v (t : unitInterval), t ≠ 0 → ‖γ v t‖ < 1) ∧
        (∀ u v, u ≠ v → (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty)) ∧
        ∀ u v, u ≠ v → weightedCrossingCount (Set.range (γ u)) (Set.range (γ v)) ≤ k := Iff.rfl

/-- Monotonicity of `IsOuterKStringGraph` in the crossing bound `k₁ ≤ k₂`. -/
theorem IsOuterKStringGraph.mono {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (hG : G.IsOuterKStringGraph k₁) : G.IsOuterKStringGraph k₂ := by
  obtain ⟨γ, hγ, hnorm, hinj, hball, hadj, hcr⟩ := hG
  exact ⟨γ, hγ, hnorm, hinj, hball, hadj, fun u v hne ↦ (hcr u v hne).trans (Nat.cast_le.mpr h)⟩

/-- Every outer-`k`-string graph is an outer-string graph. -/
theorem IsOuterKStringGraph.isOuterStringGraph {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsOuterKStringGraph k) : G.IsOuterStringGraph :=
  let ⟨γ, hγ, hnorm, hinj, hball, hadj, _⟩ := hG; ⟨γ, hγ, hnorm, hinj, hball, hadj⟩

/-- Pulling back an outer-`k`-string representation along a graph embedding preserves
`IsOuterKStringGraph`. -/
theorem IsOuterKStringGraph.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (hG : G.IsOuterKStringGraph k) (f : H ↪g G) : H.IsOuterKStringGraph k := by
  obtain ⟨γ, hγ, hnorm, hinj, hball, hadj, hcr⟩ := hG
  exact ⟨fun w ↦ γ (f w), fun w ↦ hγ (f w), fun w ↦ hnorm (f w),
    fun u v huv ↦ f.injective (hinj huv), fun w t ht ↦ hball (f w) t ht,
    fun u v hne ↦ by rw [← f.map_adj_iff, hadj (f u) (f v) (f.injective.ne hne)],
    fun u v hne ↦ hcr (f u) (f v) (f.injective.ne hne)⟩

/-- Graph isomorphism invariance of `IsOuterKStringGraph`. -/
theorem Iso.isOuterKStringGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : H ≃g G) : H.IsOuterKStringGraph k ↔ G.IsOuterKStringGraph k :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

end GeometricStringHierarchy

section CircleChordGraphs

/-- Two endpoint pairs `(a₁, b₁)` and `(a₂, b₂)` in a type `α` with `<` *alternate* if
`a₁ < a₂ < b₁ < b₂` or `a₂ < a₁ < b₂ < b₁`. -/
def ChordsAlternate {α : Type*} [LT α] (a₁ b₁ a₂ b₂ : α) : Prop :=
  (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁)

@[simp, grind =]
lemma chordsAlternate_iff {α : Type*} [LT α] {a₁ b₁ a₂ b₂ : α} :
    ChordsAlternate a₁ b₁ a₂ b₂ ↔
      (a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁) := Iff.rfl

lemma ChordsAlternate.symm {α : Type*} [LT α] {a₁ b₁ a₂ b₂ : α}
    (h : ChordsAlternate a₁ b₁ a₂ b₂) : ChordsAlternate a₂ b₂ a₁ b₁ := Or.symm h

/-- Positive non-vacuity witness for `ChordsAlternate` on `Fin 4`. -/
lemma chordsAlternate_fin4 : ChordsAlternate (0 : Fin 4) 2 1 3 := by
  rw [chordsAlternate_iff]; decide

/-- Negative non-tautology witness for `ChordsAlternate` on `Fin 4`. -/
lemma not_chordsAlternate_fin4 : ¬ ChordsAlternate (0 : Fin 4) 1 2 3 := by
  rw [chordsAlternate_iff]; decide

/-- A pair of maps `l, r : V → α` into a type with `<` is a *circle-chord placement* of `G` if
`l u < r u` for all `u`, all `2 |V|` endpoints are pairwise distinct, and distinct vertices `u ≠ v`
are adjacent in `G` if and only if `(l u, r u)` and `(l v, r v)` alternate. -/
def IsCircleChordPlacement {V α : Type*} [LT α] (G : SimpleGraph V) (l r : V → α) : Prop :=
  (∀ u : V, l u < r u) ∧
  Function.Injective (Sum.elim l r) ∧
  ∀ u v : V, u ≠ v → (G.Adj u v ↔ ChordsAlternate (l u) (r u) (l v) (r v))

@[simp, grind =]
lemma isCircleChordPlacement_iff {V α : Type*} [LT α] {G : SimpleGraph V} {l r : V → α} :
    G.IsCircleChordPlacement l r ↔
      (∀ u : V, l u < r u) ∧
      Function.Injective (Sum.elim l r) ∧
      ∀ u v : V, u ≠ v → (G.Adj u v ↔ ChordsAlternate (l u) (r u) (l v) (r v)) := Iff.rfl

/-- Pullback of `IsCircleChordPlacement` along a graph embedding `f : H ↪g G` and a strictly
monotone endpoint map `g : α → β`. -/
lemma IsCircleChordPlacement.map_comap {V W α β : Type*} [LinearOrder α] [Preorder β]
    {G : SimpleGraph V} {H : SimpleGraph W} {l r : V → α}
    (h : G.IsCircleChordPlacement l r) (f : H ↪g G) {g : α → β} (hg : StrictMono g) :
    H.IsCircleChordPlacement (g ∘ l ∘ f) (g ∘ r ∘ f) := by
  have hcomp : Sum.elim (g ∘ l ∘ f) (g ∘ r ∘ f) = g ∘ Sum.elim l r ∘ Sum.map f f := by
    ext (w | w) <;> rfl
  refine ⟨fun w ↦ hg (h.1 (f w)), hcomp ▸ hg.injective.comp (h.2.1.comp
    (f.injective.sumMap f.injective)), fun u v hne ↦ ?_⟩
  rw [← f.map_adj_iff, h.2.2 (f u) (f v) (f.injective.ne hne)]
  simp only [ChordsAlternate, Function.comp_apply, hg.lt_iff_lt]

/-- Positive non-vacuity witness for `IsCircleChordPlacement` on `Fin 2`. -/
lemma isCircleChordPlacement_top_fin2 :
    (⊤ : SimpleGraph (Fin 2)).IsCircleChordPlacement (![0, 1] : Fin 2 → Fin 4) ![2, 3] := by
  refine ⟨by decide, ?_, fun u v hne ↦ ?_⟩
  · rintro (u | u) (v | v) h <;> fin_cases u <;> fin_cases v <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h <;> first | rfl | exact absurd h (by decide)
  · fin_cases u <;> fin_cases v <;>
      first | exact (hne rfl).elim | (simp only [top_adj, chordsAlternate_iff]; decide)

/-- Negative non-tautology witness for `IsCircleChordPlacement` on `Fin 2`. -/
lemma not_isCircleChordPlacement_top_fin2 :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsCircleChordPlacement (![0, 2] : Fin 2 → Fin 4) ![1, 3] :=
  fun h ↦ not_chordsAlternate_fin4 ((h.2.2 0 1 (by decide)).mp (by simp))

/-- A simple graph `G` on `V` is a *circle-chord graph* if it admits a circle-chord placement into
`ℝ`. -/
def IsCircleChordGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ l r : V → ℝ, G.IsCircleChordPlacement l r

@[simp, grind =]
lemma isCircleChordGraph_iff {V : Type*} {G : SimpleGraph V} :
    G.IsCircleChordGraph ↔ ∃ l r : V → ℝ, G.IsCircleChordPlacement l r := Iff.rfl

/-- Graph isomorphism invariance of `IsCircleChordGraph`. -/
theorem Iso.isCircleChordGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) : H.IsCircleChordGraph ↔ G.IsCircleChordGraph :=
  ⟨fun ⟨l, r, h⟩ ↦ ⟨l ∘ e.symm, r ∘ e.symm, h.map_comap e.symm.toEmbedding strictMono_id⟩,
   fun ⟨l, r, h⟩ ↦ ⟨l ∘ e, r ∘ e, h.map_comap e.toEmbedding strictMono_id⟩⟩

/-- On `Fin n`, a simple graph `G` is a circle-chord graph if and only if it admits a discrete
circle-chord placement `l, r : Fin n → Fin (2 * n)`. -/
theorem isCircleChordGraph_fin_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.IsCircleChordGraph ↔ ∃ l r : Fin n → Fin (2 * n), G.IsCircleChordPlacement l r := by
  refine ⟨fun ⟨l, r, hl_lt, hinj, hadj⟩ ↦ ?_, fun ⟨l, r, h⟩ ↦
    ⟨_, _, h.map_comap Iso.refl.toEmbedding fun _ _ hlt ↦ Nat.cast_lt.mpr hlt⟩⟩
  let f : Fin n ⊕ Fin n → ℝ := Sum.elim l r
  let s : Finset ℝ := Finset.univ.image f
  have hcard : s.card = 2 * n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, two_mul]
  let eOrd : s ≃o Fin (2 * n) := (s.orderIsoOfFin hcard).symm
  let g : Fin n ⊕ Fin n → Fin (2 * n) :=
    fun x ↦ eOrd ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
  have hg_lt : ∀ x y : Fin n ⊕ Fin n, g x < g y ↔ f x < f y :=
    fun x y ↦ by simp only [g, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  refine ⟨fun u ↦ g (.inl u), fun u ↦ g (.inr u), fun u ↦ (hg_lt (.inl u) (.inr u)).mpr (hl_lt u),
    fun x y heq ↦ ?_, fun u v hne ↦ ?_⟩
  · have hxeq : ∀ z, Sum.elim (fun u ↦ g (.inl u)) (fun u ↦ g (.inr u)) z = g z := by
      rintro (u | u) <;> rfl
    rw [hxeq, hxeq] at heq; exact hinj (congrArg Subtype.val (eOrd.injective heq))
  · rw [hadj u v hne]
    simp only [ChordsAlternate, hg_lt (.inl u) (.inl v), hg_lt (.inl v) (.inr u),
      hg_lt (.inr u) (.inr v), hg_lt (.inl v) (.inl u), hg_lt (.inl u) (.inr v),
      hg_lt (.inr v) (.inr u)]; rfl

/-- Positive non-vacuity witness: $K_2$ on `Fin 2` is a circle-chord graph. -/
theorem isCircleChordGraph_top_fin2 : (⊤ : SimpleGraph (Fin 2)).IsCircleChordGraph :=
  (isCircleChordGraph_fin_iff _).mpr ⟨![0, 1], ![2, 3], isCircleChordPlacement_top_fin2⟩

/-- Positive witness: $K_3$ (`completeGraph (Fin 3)`) is a circle-chord graph. -/
theorem isCircleChordGraph_completeGraph_fin3 : (completeGraph (Fin 3)).IsCircleChordGraph := by
  refine (isCircleChordGraph_fin_iff _).mpr ⟨![0, 1, 2], ![3, 4, 5], by decide, ?_, ?_⟩
  · rintro (u | u) (v | v) h <;> fin_cases u <;> fin_cases v <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h <;> first | rfl | exact absurd h (by decide)
  · intro u v hne; fin_cases u <;> fin_cases v <;>
      first | exact (hne rfl).elim | (simp only [top_adj, chordsAlternate_iff]; decide)

end CircleChordGraphs

section StereographicChordsAndZeroCharacterization

private noncomputable def affineSeg (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := (1 - t) • p + t • q

private lemma affineSeg_reparam (p q : EuclideanSpace ℝ (Fin 2)) (ρ t : ℝ) :
    affineSeg p (affineSeg p q ρ) t = affineSeg p q (ρ * t) := by dsimp only [affineSeg]; module

private lemma continuous_affineSeg_unit (p q : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun t : unitInterval ↦ affineSeg p q t) :=
  ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
    (continuous_subtypeVal.smul continuous_const)

private lemma injective_affineSeg_unit {p q : EuclideanSpace ℝ (Fin 2)} (hne : p ≠ q) :
    Function.Injective (fun t : unitInterval ↦ affineSeg p q t) := fun s t hst ↦ by
  have hsub : ((s : ℝ) - (t : ℝ)) • (q - p) = 0 := by
    have : affineSeg p q s - affineSeg p q t = 0 := sub_eq_zero.mpr hst
    dsimp only [affineSeg] at this
    calc ((s : ℝ) - (t : ℝ)) • (q - p)
        = (1 - (s : ℝ)) • p + (s : ℝ) • q - ((1 - (t : ℝ)) • p + (t : ℝ) • q) := by module
      _ = 0 := this
  rcases smul_eq_zero.mp hsub with h0 | hqp
  · exact Subtype.ext (sub_eq_zero.mp h0)
  · exact (hne (sub_eq_zero.mp hqp).symm).elim

private lemma sq_norm_euclid2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_affineSeg_lt_one_of_sphere {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : p ≠ q) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ‖affineSeg p q r‖ < 1 := by
  have hp_sq : (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 = 1 := by rw [← sq_norm_euclid2, hp]; ring
  have hq_sq : (q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2 = 1 := by rw [← sq_norm_euclid2, hq]; ring
  have hv_pos : 0 < (q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2 := by
    by_contra hle; apply sub_ne_zero.mpr hne.symm
    ext i; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, PiLp.sub_apply, PiLp.zero_apply]; nlinarith)
  have hr_sq : ‖affineSeg p q r‖ ^ 2 < 1 := by
    rw [sq_norm_euclid2]; dsimp only [affineSeg]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hid : ((1 - r) * p.ofLp 0 + r * q.ofLp 0) ^ 2 + ((1 - r) * p.ofLp 1 + r * q.ofLp 1) ^ 2 =
        (1 - r) * ((p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2) + r * ((q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2) -
        r * (1 - r) * ((q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2) := by ring
    rw [hid, hp_sq, hq_sq]; linarith [mul_pos (mul_pos hr.1 (sub_pos.mpr hr.2)) hv_pos]
  nlinarith [norm_nonneg (affineSeg p q r)]

private noncomputable def stereoUnitPt (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * u / (1 + u ^ 2), (1 - u ^ 2) / (1 + u ^ 2)]

private lemma norm_stereoUnitPt (u : ℝ) : ‖stereoUnitPt u‖ = 1 := by
  rw [stereoUnitPt, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hd : 1 + u ^ 2 ≠ 0 := by positivity
  rw [show (2 * u / (1 + u ^ 2)) ^ 2 + ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 = 1 by field_simp; ring,
    Real.sqrt_one]

private lemma stereoUnitPt_injective : Function.Injective stereoUnitPt := fun u v heq ↦ by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) heq
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1) heq
  simp only [stereoUnitPt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hdu : 1 + u ^ 2 ≠ 0 := by positivity
  have hdv : 1 + v ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hdu hdv] at h0 h1
  have hsq : u ^ 2 = v ^ 2 := by
    have : (1 - u ^ 2) * (1 + v ^ 2) - (1 - v ^ 2) * (1 + u ^ 2) = 2 * (v ^ 2 - u ^ 2) := by ring
    linarith
  rw [← hsq] at h0; linarith [mul_right_cancel₀ hdu h0]

/-- A simple graph `G` on a finite vertex type `V` is an outer-`0`-string graph if and only if `G`
is edgeless (`G = ⊥`). -/
theorem isOuterKStringGraph_zero_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsOuterKStringGraph 0 ↔ G = ⊥ := by
  refine ⟨fun ⟨γ, _, _, _, _, hadj, hcr⟩ ↦ ?_, fun hbot ↦ ?_⟩
  · ext u v; simp only [bot_adj, iff_false]; intro huv
    have hne := G.ne_of_adj huv
    exact Set.not_nonempty_empty (weightedCrossingCount_eq_zero_iff.mp
      (nonpos_iff_eq_zero.mp (hcr u v hne)) ▸ (hadj u v hne).mp huv)
  · subst hbot; cases nonempty_fintype V
    let eIso : (⊥ : SimpleGraph V) ≃g (⊥ : SimpleGraph (Fin (Fintype.card V))) :=
      { toEquiv := Fintype.equivFin V, map_rel_iff' := by simp }
    rw [eIso.isOuterKStringGraph_iff]
    let γ : Fin (Fintype.card V) → unitInterval → EuclideanSpace ℝ (Fin 2) :=
      fun i t ↦ (1 - (t : ℝ) / 2) • stereoUnitPt ((i.val : ℝ) + 1)
    have hnorm_γ : ∀ i (t : unitInterval), ‖γ i t‖ = 1 - (t : ℝ) / 2 := fun i t ↦ by
      have hpos : 0 ≤ 1 - (t : ℝ) / 2 := by linarith [unitInterval.le_one t]
      simp only [γ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, norm_stereoUnitPt, mul_one]
    have hdisj : ∀ i j : Fin (Fintype.card V), i ≠ j → Set.range (γ i) ∩ Set.range (γ j) = ∅ :=
      fun i j hne ↦ Set.eq_empty_iff_forall_notMem.mpr fun p ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ ↦ by
        have hts : γ j t = γ i s := ht.trans hs.symm
        have hst : 1 - (t : ℝ) / 2 = 1 - (s : ℝ) / 2 := by rw [← hnorm_γ j t, ← hnorm_γ i s, hts]
        have hpos : (1 - (s : ℝ) / 2) ≠ 0 := by linarith [unitInterval.le_one s]
        have hpt : stereoUnitPt ((j.val : ℝ) + 1) = stereoUnitPt ((i.val : ℝ) + 1) :=
          smul_right_injective _ hpos (by dsimp only [γ] at hts; rwa [hst] at hts)
        exact hne (Fin.ext (by exact_mod_cast add_right_cancel (stereoUnitPt_injective hpt))).symm
    refine ⟨γ, fun i ↦ ⟨(continuous_const.sub (continuous_subtypeVal.div_const 2)).smul
        continuous_const, fun s t hst ↦ ?_⟩,
      fun i ↦ by simpa using hnorm_γ i 0,
      fun i j hij ↦ Fin.ext (Nat.cast_injective (R := ℝ)
        (add_right_cancel (stereoUnitPt_injective (by simpa [γ] using hij)))),
      fun i t ht ↦ ?_, fun i j hne ↦ by simp [hdisj i j hne],
      fun i j hne ↦ by rw [weightedCrossingCount_eq_zero_iff.mpr (hdisj i j hne)]; exact zero_le⟩
    · have := congrArg norm hst; rw [hnorm_γ, hnorm_γ] at this; exact Subtype.ext (by linarith)
    · rw [hnorm_γ]
      linarith [lt_of_le_of_ne (unitInterval.nonneg t) (fun h ↦ ht (Subtype.ext h.symm))]

/-- Every edgeless graph on a finite vertex type is a planar string graph. -/
theorem isStringGraph_bot {V : Type*} [Finite V] : (⊥ : SimpleGraph V).IsStringGraph :=
  ((isOuterKStringGraph_zero_iff (⊥ : SimpleGraph V)).mpr rfl).isOuterStringGraph.isStringGraph

private noncomputable def basisTwoEquiv {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0 ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let d : ℝ := v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0
  have hd : d ≠ 0 := hdet
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ x.ofLp 0 • v₁ + x.ofLp 1 • v₂
      invFun := fun w ↦ WithLp.toLp 2
        ![(w.ofLp 0 * v₂.ofLp 1 - w.ofLp 1 * v₂.ofLp 0) / d,
          (v₁.ofLp 0 * w.ofLp 1 - v₁.ofLp 1 * w.ofLp 0) / d]
      left_inv := fun x ↦ by
        ext i; fin_cases i <;>
          (simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hd]; dsimp only [d]; ring)
      right_inv := fun w ↦ by
        ext i; fin_cases i <;>
          (simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hd]; dsimp only [d]; ring)
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply]; module
      map_smul' := fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }

private lemma basisTwoEquiv_apply {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0 ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    basisTwoEquiv hdet x = x.ofLp 0 • v₁ + x.ofLp 1 • v₂ := rfl

private lemma unique_inter_affineSeg {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 2)} {s₀ s₁ t₀ t₁ : ℝ}
    (hdet : (b₁ - a₁).ofLp 0 * (b₂ - a₂).ofLp 1 - (b₁ - a₁).ofLp 1 * (b₂ - a₂).ofLp 0 ≠ 0)
    (heq₀ : affineSeg a₁ b₁ s₀ = affineSeg a₂ b₂ t₀)
    (heq₁ : affineSeg a₁ b₁ s₁ = affineSeg a₂ b₂ t₁) : s₁ = s₀ ∧ t₁ = t₀ := by
  have hL : basisTwoEquiv hdet (WithLp.toLp 2 ![s₁ - s₀, -(t₁ - t₀)]) = 0 := by
    rw [basisTwoEquiv_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiff : affineSeg a₁ b₁ s₁ - affineSeg a₁ b₁ s₀ -
        (affineSeg a₂ b₂ t₁ - affineSeg a₂ b₂ t₀) = 0 := by rw [heq₁, heq₀, sub_self]
    dsimp only [affineSeg] at hdiff
    calc (s₁ - s₀) • (b₁ - a₁) + -(t₁ - t₀) • (b₂ - a₂)
        = ((1 - s₁) • a₁ + s₁ • b₁ - ((1 - s₀) • a₁ + s₀ • b₁)) -
            ((1 - t₁) • a₂ + t₁ • b₂ - ((1 - t₀) • a₂ + t₀ • b₂)) := by module
      _ = 0 := hdiff
  have hz := (basisTwoEquiv hdet).injective (hL.trans (map_zero _).symm)
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hz
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
  exact ⟨by linarith, by linarith⟩

private lemma isProperCrossing_affineSeg {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin 2)}
    {s₀ t₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : affineSeg a₁ b₁ s₀ = affineSeg a₂ b₂ t₀)
    (hdet : (b₁ - a₁).ofLp 0 * (b₂ - a₂).ofLp 1 - (b₁ - a₁).ofLp 1 * (b₂ - a₂).ofLp 0 ≠ 0) :
    IsProperCrossing (Set.range (fun s : unitInterval ↦ affineSeg a₁ b₁ s))
      (Set.range (fun t : unitInterval ↦ affineSeg a₂ b₂ t)) (affineSeg a₁ b₁ s₀) := by
  let p₀ := affineSeg a₁ b₁ s₀
  let L := basisTwoEquiv hdet
  let r : ℝ := min (min s₀ (1 - s₀)) (min t₀ (1 - t₀))
  have hr : 0 < r := lt_min (lt_min hs₀.1 (sub_pos.mpr hs₀.2)) (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
  let ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ r⁻¹ • L.symm (x - p₀), invFun := fun y ↦ p₀ + r • L y
      left_inv := fun x ↦ by
        dsimp only; rw [map_smul, L.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne',
          one_smul, add_sub_cancel]
      right_inv := fun y ↦ by
        dsimp only; rw [add_sub_cancel_left, map_smul, L.symm_apply_apply, smul_smul,
          inv_mul_cancel₀ hr.ne', one_smul]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hψp₀ : ψ p₀ = 0 := by simp [ψ]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ψ ⁻¹' Metric.ball 0 1
  have hinv : ∀ y : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ψ.symm y.val ∈ U := fun y ↦ by
    rw [Set.mem_preimage, ψ.apply_symm_apply]; exact y.property
  let φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    { toFun := fun x ↦ ⟨ψ x.val, x.property⟩, invFun := fun y ↦ ⟨ψ.symm y.val, hinv y⟩
      left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.val)
      continuous_toFun := (ψ.continuous.comp continuous_subtypeVal).subtype_mk (fun x ↦ x.property)
      continuous_invFun := (ψ.symm.continuous.comp continuous_subtypeVal).subtype_mk hinv }
  have coord_lt : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ i : Fin 2, |y.ofLp i| < 1 :=
    fun y hy i ↦ lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i)
      (mem_ball_zero_iff.mp hy)
  refine ⟨⟨⟨⟨s₀, hs₀.1.le, hs₀.2.le⟩, rfl⟩, ⟨⟨t₀, ht₀.1.le, ht₀.2.le⟩, heq.symm⟩⟩, U,
    Metric.isOpen_ball.preimage ψ.continuous, by rw [Set.mem_preimage, hψp₀]; simp, φ, hψp₀,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hy1 ↦ ?_⟩
    · have hsub : x.val - p₀ = L (WithLp.toLp 2 ![(s : ℝ) - s₀, 0]) := by
        rw [basisTwoEquiv_apply, ← hs]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_smul, add_zero, p₀, affineSeg]; module
      have hφ : (φ x).val = r⁻¹ • WithLp.toLp 2 ![(s : ℝ) - s₀, 0] := by
        change r⁻¹ • L.symm (x.val - p₀) = _; rw [hsub, L.symm_apply_apply]
      simp [hφ]
    · have hy0 := abs_lt.mp (coord_lt (φ x).val (φ x).property 0)
      have hr1 : r ≤ s₀ := (min_le_left _ _).trans (min_le_left _ _)
      have hr2 : r ≤ 1 - s₀ := (min_le_left _ _).trans (min_le_right _ _)
      refine ⟨⟨s₀ + r * (φ x).val.ofLp 0, by rw [Set.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩⟩,
        ?_⟩
      have hx : x.val = p₀ + r • L (φ x).val := (ψ.symm_apply_apply x.val).symm
      change affineSeg a₁ b₁ (s₀ + r * (φ x).val.ofLp 0) = x.val
      rw [hx, basisTwoEquiv_apply, hy1, zero_smul, add_zero]; dsimp only [p₀, affineSeg]; module
  · refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hy0 ↦ ?_⟩
    · have hsub : x.val - p₀ = L (WithLp.toLp 2 ![0, (t : ℝ) - t₀]) := by
        rw [basisTwoEquiv_apply, ← ht]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_smul, zero_add, p₀]; rw [heq]; dsimp only [affineSeg]; module
      have hφ : (φ x).val = r⁻¹ • WithLp.toLp 2 ![0, (t : ℝ) - t₀] := by
        change r⁻¹ • L.symm (x.val - p₀) = _; rw [hsub, L.symm_apply_apply]
      simp [hφ]
    · have hy1 := abs_lt.mp (coord_lt (φ x).val (φ x).property 1)
      have hr1 : r ≤ t₀ := (min_le_right _ _).trans (min_le_left _ _)
      have hr2 : r ≤ 1 - t₀ := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨⟨t₀ + r * (φ x).val.ofLp 1, by rw [Set.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩⟩,
        ?_⟩
      have hx : x.val = p₀ + r • L (φ x).val := (ψ.symm_apply_apply x.val).symm
      change affineSeg a₂ b₂ (t₀ + r * (φ x).val.ofLp 1) = x.val
      rw [hx, basisTwoEquiv_apply, hy0, zero_smul, zero_add]
      dsimp only [p₀]; rw [heq]; dsimp only [affineSeg]; module

private lemma weightedCrossingCount_le_one_of_singleton_properCrossing
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin 2))} {p₀ : EuclideanSpace ℝ (Fin 2)}
    (heq : C₁ ∩ C₂ = {p₀}) (hcross : IsProperCrossing C₁ C₂ p₀) :
    weightedCrossingCount C₁ C₂ ≤ 1 := by
  have hp : {p ∈ C₁ ∩ C₂ | IsProperCrossing C₁ C₂ p} = {p₀} := by
    ext p; rw [Set.mem_ofPred_eq, heq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hcross⟩⟩
  have ht : {p ∈ C₁ ∩ C₂ | ¬ IsProperCrossing C₁ C₂ p} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun p ⟨hm, hnp⟩ ↦
      hnp ((Set.mem_singleton_iff.mp (heq ▸ hm)) ▸ hcross)
  rw [weightedCrossingCount, hp, ht, Set.encard_singleton, Set.encard_empty, mul_zero, add_zero]

private lemma stereo_chord_line_eval (a b u : ℝ) :
    ((stereoUnitPt b).ofLp 1 - (stereoUnitPt a).ofLp 1) *
        ((stereoUnitPt u).ofLp 0 - (stereoUnitPt a).ofLp 0) -
      ((stereoUnitPt b).ofLp 0 - (stereoUnitPt a).ofLp 0) *
        ((stereoUnitPt u).ofLp 1 - (stereoUnitPt a).ofLp 1) =
      4 * (b - a) * (u - a) * (u - b) / ((1 + a ^ 2) * (1 + b ^ 2) * (1 + u ^ 2)) := by
  dsimp only [stereoUnitPt]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have : 1 + a ^ 2 ≠ 0 := (by positivity); have : 1 + b ^ 2 ≠ 0 := (by positivity)
  have : 1 + u ^ 2 ≠ 0 := (by positivity); field_simp; ring

private noncomputable def stereoCrossDen (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  (b₁ - a₂) * (b₁ - b₂) * (1 + a₁ ^ 2) - (a₁ - a₂) * (a₁ - b₂) * (1 + b₁ ^ 2)

private noncomputable def stereoCrossParam (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  -((a₁ - a₂) * (a₁ - b₂) * (1 + b₁ ^ 2)) / stereoCrossDen a₁ b₁ a₂ b₂

private lemma stereo_chord_det_eq (a₁ b₁ a₂ b₂ : ℝ) :
    (stereoUnitPt b₁ - stereoUnitPt a₁).ofLp 0 * (stereoUnitPt b₂ - stereoUnitPt a₂).ofLp 1 -
      (stereoUnitPt b₁ - stereoUnitPt a₁).ofLp 1 * (stereoUnitPt b₂ - stereoUnitPt a₂).ofLp 0 =
      4 * (b₂ - a₂) * stereoCrossDen a₁ b₁ a₂ b₂ /
        ((1 + a₁ ^ 2) * (1 + b₁ ^ 2) * (1 + a₂ ^ 2) * (1 + b₂ ^ 2)) := by
  dsimp only [stereoUnitPt, stereoCrossDen]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have : 1 + a₁ ^ 2 ≠ 0 := (by positivity); have : 1 + b₁ ^ 2 ≠ 0 := (by positivity)
  have : 1 + a₂ ^ 2 ≠ 0 := (by positivity); have : 1 + b₂ ^ 2 ≠ 0 := (by positivity)
  field_simp; ring

private lemma stereo_chord_inter_eq {a₁ b₁ a₂ b₂ : ℝ}
    (hd₁ : stereoCrossDen a₁ b₁ a₂ b₂ ≠ 0) (hd₂ : stereoCrossDen a₂ b₂ a₁ b₁ ≠ 0) :
    affineSeg (stereoUnitPt a₁) (stereoUnitPt b₁) (stereoCrossParam a₁ b₁ a₂ b₂) =
      affineSeg (stereoUnitPt a₂) (stereoUnitPt b₂) (stereoCrossParam a₂ b₂ a₁ b₁) := by
  dsimp only [affineSeg]
  have : 1 + a₁ ^ 2 ≠ 0 := (by positivity); have : 1 + b₁ ^ 2 ≠ 0 := (by positivity)
  have : 1 + a₂ ^ 2 ≠ 0 := (by positivity); have : 1 + b₂ ^ 2 ≠ 0 := (by positivity)
  ext i; fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      stereoUnitPt, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [stereoCrossParam, stereoCrossDen] at hd₁ hd₂ ⊢; field_simp; ring

private lemma stereoCrossParam_bounds_of_chordsAlternate {m : ℕ}
    {i₁ j₁ i₂ j₂ : Fin m} (halt : ChordsAlternate i₁ j₁ i₂ j₂) :
    let a₁ : ℝ := i₁.val + 1; let b₁ : ℝ := j₁.val + 1
    let a₂ : ℝ := i₂.val + 1; let b₂ : ℝ := j₂.val + 1; let M : ℝ := m + 1
    stereoCrossDen a₁ b₁ a₂ b₂ ≠ 0 ∧ 0 < stereoCrossParam a₁ b₁ a₂ b₂ ∧
      stereoCrossParam a₁ b₁ a₂ b₂ < 1 - 1 / (8 * M ^ 4) := by
  intro a₁ b₁ a₂ b₂ M
  have hgap : ∀ {x y : Fin m}, x < y → (x.val + 1 : ℝ) + 1 ≤ (y.val + 1 : ℝ) :=
    fun hxy ↦ by exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hxy)
  have hle_M : ∀ x : Fin m, (x.val + 1 : ℝ) ≤ M :=
    fun x ↦ by dsimp only [M]; exact_mod_cast le_of_lt (Nat.succ_lt_succ x.isLt)
  have h1 : ∀ x : Fin m, (1 : ℝ) ≤ (x.val + 1 : ℝ) := fun x ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) x.val]
  have hparts (d₁ d₂ d₃ d₄ : ℝ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃) (hd₄ : 1 ≤ d₄)
      (hu₁ : d₁ ≤ M) (hu₂ : d₂ ≤ M) (hu₃ : d₃ ≤ M) (hu₄ : d₄ ≤ M)
      (hsign : ((a₁ - a₂) * (a₁ - b₂) = d₁ * d₂ ∧ (b₁ - a₂) * (b₁ - b₂) = -(d₃ * d₄)) ∨
        ((a₁ - a₂) * (a₁ - b₂) = -(d₁ * d₂) ∧ (b₁ - a₂) * (b₁ - b₂) = d₃ * d₄)) :
      stereoCrossDen a₁ b₁ a₂ b₂ ≠ 0 ∧ 0 < stereoCrossParam a₁ b₁ a₂ b₂ ∧
        stereoCrossParam a₁ b₁ a₂ b₂ < 1 - 1 / (8 * M ^ 4) := by
    have hprod : ∀ {x y z : ℝ}, 1 ≤ x → 1 ≤ y → x ≤ M → y ≤ M → 1 ≤ z → z ≤ M →
        2 ≤ x * y * (1 + z ^ 2) ∧ x * y * (1 + z ^ 2) ≤ 2 * M ^ 4 :=
      fun {x y z} hx hy hxm hym hz hzm ↦ by
        have : 1 ≤ x * y := by nlinarith
        have : x * y ≤ M ^ 2 := by nlinarith
        have : 1 + z ^ 2 ≤ 2 * M ^ 2 := by nlinarith
        exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨hp₁, hp₁_ub⟩ := hprod hd₁ hd₂ hu₁ hu₂ (h1 j₁) (hle_M j₁)
    obtain ⟨hp₂, hp₂_ub⟩ := hprod hd₃ hd₄ hu₃ hu₄ (h1 i₁) (hle_M i₁)
    let p₁ := d₁ * d₂ * (1 + b₁ ^ 2); let p₂ := d₃ * d₄ * (1 + a₁ ^ 2)
    have hp : stereoCrossDen a₁ b₁ a₂ b₂ ≠ 0 ∧ stereoCrossParam a₁ b₁ a₂ b₂ = p₁ / (p₁ + p₂) := by
      dsimp only [stereoCrossDen, stereoCrossParam]
      rcases hsign with ⟨hnum, hden⟩ | ⟨hnum, hden⟩ <;> rw [hnum, hden]
      · exact ⟨by linarith, by rw [show -(d₃ * d₄) * (1 + a₁ ^ 2) - d₁ * d₂ * (1 + b₁ ^ 2) =
            -(p₁ + p₂) by dsimp only [p₁, p₂]; ring,
            show -(d₁ * d₂ * (1 + b₁ ^ 2)) = -p₁ from rfl, neg_div_neg_eq]⟩
      · exact ⟨by linarith, by rw [show d₃ * d₄ * (1 + a₁ ^ 2) - -(d₁ * d₂) * (1 + b₁ ^ 2) =
            p₁ + p₂ by dsimp only [p₁, p₂]; ring,
            show -(-(d₁ * d₂) * (1 + b₁ ^ 2)) = p₁ by dsimp only [p₁]; ring]⟩
    have hden : 0 < p₁ + p₂ := by linarith
    have h8M : 0 < 8 * M ^ 4 := by linarith
    refine ⟨hp.1, hp.2 ▸ div_pos (by linarith) hden, hp.2 ▸ ?_⟩
    rw [div_lt_iff₀ hden,
      show (1 - 1 / (8 * M ^ 4)) * (p₁ + p₂) = p₁ + p₂ - (p₁ + p₂) / (8 * M ^ 4) by ring]
    linarith [(div_lt_iff₀ h8M).mpr (by nlinarith : p₁ + p₂ < p₂ * (8 * M ^ 4))]
  have ha₁_le := hle_M i₁; have hb₁_le := hle_M j₁
  have ha₂_le := hle_M i₂; have hb₂_le := hle_M j₂
  have ha₁_ge := h1 i₁; have ha₂_ge := h1 i₂
  rcases halt with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
  · have := hgap h1'; have := hgap h2'; have := hgap h3'
    exact hparts (a₂ - a₁) (b₂ - a₁) (b₁ - a₂) (b₂ - b₁)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (Or.inl ⟨by ring, by ring⟩)
  · have := hgap h1'; have := hgap h2'; have := hgap h3'
    exact hparts (a₁ - a₂) (b₂ - a₁) (b₁ - a₂) (b₁ - b₂)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (Or.inr ⟨by ring, rfl⟩)

private lemma chordsAlternate_of_stereo_chord_inter {a₁ b₁ a₂ b₂ s t : ℝ}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (hna : a₁ ≠ a₂) (hnb : a₁ ≠ b₂) (hnc : b₁ ≠ a₂) (hnd : b₁ ≠ b₂)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (heq : affineSeg (stereoUnitPt a₁) (stereoUnitPt b₁) s =
      affineSeg (stereoUnitPt a₂) (stereoUnitPt b₂) t) : ChordsAlternate a₁ b₁ a₂ b₂ := by
  have hnot_same : ∀ {a b u v r : ℝ}, a < b → 0 ≤ r → r ≤ 1 →
      (∃ r', affineSeg (stereoUnitPt a) (stereoUnitPt b) r' =
        affineSeg (stereoUnitPt u) (stereoUnitPt v) r) →
      ¬ (0 < (u - a) * (u - b) ∧ 0 < (v - a) * (v - b)) ∧
        ¬ ((u - a) * (u - b) < 0 ∧ (v - a) * (v - b) < 0) :=
    fun {a b u v r} hab hr0 hr1 ⟨r', hr'⟩ ↦ by
      have hev : (1 - r) * (4 * (b - a) * (u - a) * (u - b) /
            ((1 + a ^ 2) * (1 + b ^ 2) * (1 + u ^ 2))) +
          r * (4 * (b - a) * (v - a) * (v - b) /
            ((1 + a ^ 2) * (1 + b ^ 2) * (1 + v ^ 2))) = 0 := by
        rw [← stereo_chord_line_eval a b u, ← stereo_chord_line_eval a b v]
        let q := affineSeg (stereoUnitPt u) (stereoUnitPt v) r
        have hq : ((stereoUnitPt b).ofLp 1 - (stereoUnitPt a).ofLp 1) *
              (q.ofLp 0 - (stereoUnitPt a).ofLp 0) -
            ((stereoUnitPt b).ofLp 0 - (stereoUnitPt a).ofLp 0) *
              (q.ofLp 1 - (stereoUnitPt a).ofLp 1) = 0 := by
          dsimp only [q]; rw [← hr']; dsimp only [affineSeg]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        dsimp only [q, affineSeg] at hq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hq; linarith
      have hconv : ∀ {A B : ℝ}, 0 < A → 0 < B → 0 < (1 - r) * A + r * B := fun {A B} hA hB ↦ by
        rcases eq_or_lt_of_le hr0 with rfl | hrpos
        · simpa using hA
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr1) hA.le) (mul_pos hrpos hB)
      refine ⟨fun ⟨ha, hb⟩ ↦ (hconv (div_pos (by nlinarith) (by positivity))
        (div_pos (by nlinarith) (by positivity))).ne' hev, fun ⟨ha, hb⟩ ↦ ?_⟩
      linarith [hconv (neg_pos.mpr (div_neg_of_neg_of_pos (by nlinarith) (by positivity)) :
          0 < -(4 * (b - a) * (u - a) * (u - b) / ((1 + a ^ 2) * (1 + b ^ 2) * (1 + u ^ 2))))
        (neg_pos.mpr (div_neg_of_neg_of_pos (by nlinarith) (by positivity)) :
          0 < -(4 * (b - a) * (v - a) * (v - b) / ((1 + a ^ 2) * (1 + b ^ 2) * (1 + v ^ 2))))]
  obtain ⟨hopp1_pos, hopp1_neg⟩ := hnot_same h1 ht0 ht1 ⟨s, heq⟩
  obtain ⟨_, hopp2_neg⟩ := hnot_same h2 hs0 hs1 ⟨t, heq.symm⟩
  rw [chordsAlternate_iff]
  rcases lt_or_gt_of_ne hna with ha12 | ha21
  · refine Or.inl ⟨ha12, by_contra fun hge ↦ ?_, by_contra fun hge ↦ ?_⟩
    · have := lt_of_le_of_ne (not_lt.mp hge) hnc; exact hopp1_pos ⟨by nlinarith, by nlinarith⟩
    · have := lt_of_le_of_ne (not_lt.mp hge) hnd.symm; exact hopp1_neg ⟨by nlinarith, by nlinarith⟩
  · refine Or.inr ⟨ha21, by_contra fun hge ↦ ?_, by_contra fun hge ↦ ?_⟩
    · have := lt_of_le_of_ne (not_lt.mp hge) hnb.symm; exact hopp1_pos ⟨by nlinarith, by nlinarith⟩
    · have := lt_of_le_of_ne (not_lt.mp hge) hnd; exact hopp2_neg ⟨by nlinarith, by nlinarith⟩

private lemma isOuterKStringGraph_one_of_fin_placement {n : ℕ} {G : SimpleGraph (Fin n)}
    {l r : Fin n → Fin (2 * n)} (h : G.IsCircleChordPlacement l r) : G.IsOuterKStringGraph 1 := by
  let M : ℝ := (2 * n : ℝ) + 1
  have hM1 : 1 ≤ M := by dsimp only [M]; linarith [show (0 : ℝ) ≤ 2 * n by positivity]
  let ρ : ℝ := 1 - 1 / (8 * M ^ 4)
  have hρ_ioo : ρ ∈ Set.Ioo (0 : ℝ) 1 := by
    have h8M : 8 ≤ 8 * M ^ 4 := by linarith [(one_le_pow₀ hM1 : 1 ≤ M ^ 4)]
    have : 0 < 1 / (8 * M ^ 4) := by positivity
    have : 1 / (8 * M ^ 4) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact ⟨by dsimp only [ρ]; linarith, by dsimp only [ρ]; linarith⟩
  let a : Fin n → EuclideanSpace ℝ (Fin 2) := fun u ↦ stereoUnitPt ((l u).val + 1 : ℝ)
  let b : Fin n → EuclideanSpace ℝ (Fin 2) := fun u ↦ stereoUnitPt ((r u).val + 1 : ℝ)
  let tip : Fin n → EuclideanSpace ℝ (Fin 2) := fun u ↦ affineSeg (a u) (b u) ρ
  let γ : Fin n → unitInterval → EuclideanSpace ℝ (Fin 2) := fun u t ↦ affineSeg (a u) (tip u) t
  have hab_ne : ∀ u : Fin n, a u ≠ b u := fun u heq ↦
    (show ((l u).val + 1 : ℝ) < ((r u).val + 1 : ℝ) by exact_mod_cast Nat.succ_lt_succ (h.1 u)).ne
      (stereoUnitPt_injective heq)
  have htip_norm : ∀ u : Fin n, ‖tip u‖ < 1 := fun u ↦
    norm_affineSeg_lt_one_of_sphere (norm_stereoUnitPt _) (norm_stereoUnitPt _) (hab_ne u) hρ_ioo
  have hcast_eq : ∀ {x y : Fin (2 * n)}, ((x.val + 1 : ℝ) = (y.val + 1 : ℝ)) → x = y :=
    fun hxy ↦ Fin.ext (by exact_mod_cast add_right_cancel hxy)
  have hpair : ∀ {u v : Fin n}, u ≠ v →
      (G.Adj u v ↔ (Set.range (γ u) ∩ Set.range (γ v)).Nonempty) ∧
      weightedCrossingCount (Set.range (γ u)) (Set.range (γ v)) ≤ 1 := by
    intro u v hne; by_cases hadj : G.Adj u v
    · have halt := (h.2.2 u v hne).mp hadj
      obtain ⟨hd₁, hs_pos, hs_lt⟩ := stereoCrossParam_bounds_of_chordsAlternate halt
      obtain ⟨hd₂, ht_pos, ht_lt⟩ := stereoCrossParam_bounds_of_chordsAlternate halt.symm
      let s_f := stereoCrossParam ((l u).val + 1) ((r u).val + 1) ((l v).val + 1) ((r v).val + 1)
      let t_f := stereoCrossParam ((l v).val + 1) ((r v).val + 1) ((l u).val + 1) ((r u).val + 1)
      have hM_eq : (((2 * n : ℕ) : ℝ) + 1) = M := by dsimp only [M]; push_cast; ring
      have hs₀ : s_f / ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hs_pos hρ_ioo.1,
        (div_lt_one hρ_ioo.1).mpr (by dsimp [s_f, ρ]; rwa [hM_eq] at hs_lt)⟩
      have ht₀ : t_f / ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos ht_pos hρ_ioo.1,
        (div_lt_one hρ_ioo.1).mpr (by dsimp [t_f, ρ]; rwa [hM_eq] at ht_lt)⟩
      have heq₀ : affineSeg (a u) (tip u) (s_f / ρ) = affineSeg (a v) (tip v) (t_f / ρ) := by
        rw [affineSeg_reparam, affineSeg_reparam, mul_div_cancel₀ _ hρ_ioo.1.ne',
          mul_div_cancel₀ _ hρ_ioo.1.ne']; exact stereo_chord_inter_eq hd₁ hd₂
      let p₀ := affineSeg (a u) (tip u) (s_f / ρ)
      have hp₀_mem : p₀ ∈ Set.range (γ u) ∩ Set.range (γ v) :=
        ⟨⟨⟨s_f / ρ, hs₀.1.le, hs₀.2.le⟩, rfl⟩, ⟨⟨t_f / ρ, ht₀.1.le, ht₀.2.le⟩, heq₀.symm⟩⟩
      have hdet_full : (b u - a u).ofLp 0 * (b v - a v).ofLp 1 -
          (b u - a u).ofLp 1 * (b v - a v).ofLp 0 ≠ 0 := by
        dsimp only [a, b]; rw [stereo_chord_det_eq]
        have hrv : ((l v).val + 1 : ℝ) < ((r v).val + 1 : ℝ) := by
          exact_mod_cast Nat.succ_lt_succ (h.1 v)
        exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hrv.ne')) hd₁)
          (by positivity)
      have htip_sub : ∀ w : Fin n, tip w - a w = ρ • (b w - a w) := fun w ↦ by
        dsimp only [tip, affineSeg]; module
      have hdet_shrunk : (tip u - a u).ofLp 0 * (tip v - a v).ofLp 1 -
          (tip u - a u).ofLp 1 * (tip v - a v).ofLp 0 ≠ 0 := by
        rw [htip_sub u, htip_sub v]; simp only [PiLp.smul_apply, smul_eq_mul]
        rw [show ρ * (b u - a u).ofLp 0 * (ρ * (b v - a v).ofLp 1) -
            ρ * (b u - a u).ofLp 1 * (ρ * (b v - a v).ofLp 0) =
            ρ ^ 2 * ((b u - a u).ofLp 0 * (b v - a v).ofLp 1 -
              (b u - a u).ofLp 1 * (b v - a v).ofLp 0) by ring]
        exact mul_ne_zero (pow_ne_zero 2 hρ_ioo.1.ne') hdet_full
      have hinter_eq : Set.range (γ u) ∩ Set.range (γ v) = {p₀} := by
        ext x; simp only [Set.mem_singleton_iff]
        refine ⟨fun ⟨⟨s, hsx⟩, ⟨t, htx⟩⟩ ↦ ?_, fun hx ↦ hx ▸ hp₀_mem⟩
        rw [← hsx]; exact congrArg (affineSeg (a u) (tip u))
          (unique_inter_affineSeg hdet_shrunk heq₀ (hsx.trans htx.symm)).1
      exact ⟨⟨fun _ ↦ ⟨p₀, hp₀_mem⟩, fun _ ↦ hadj⟩,
        weightedCrossingCount_le_one_of_singleton_properCrossing hinter_eq
          (isProperCrossing_affineSeg hs₀ ht₀ heq₀ hdet_shrunk)⟩
    · have hemp : Set.range (γ u) ∩ Set.range (γ v) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x ⟨⟨s, hsx⟩, ⟨t, htx⟩⟩ ↦ by
          have halt_r := chordsAlternate_of_stereo_chord_inter
            (by exact_mod_cast Nat.succ_lt_succ (h.1 u))
            (by exact_mod_cast Nat.succ_lt_succ (h.1 v))
            (fun e ↦ hne (Sum.inl.inj (h.2.1 (hcast_eq e))))
            (fun e ↦ Sum.inl_ne_inr (h.2.1 (hcast_eq e)))
            (fun e ↦ Sum.inr_ne_inl (h.2.1 (hcast_eq e)))
            (fun e ↦ hne (Sum.inr.inj (h.2.1 (hcast_eq e))))
            (mul_nonneg hρ_ioo.1.le (unitInterval.nonneg s))
            ((mul_le_of_le_one_right hρ_ioo.1.le (unitInterval.le_one s)).trans hρ_ioo.2.le)
            (mul_nonneg hρ_ioo.1.le (unitInterval.nonneg t))
            ((mul_le_of_le_one_right hρ_ioo.1.le (unitInterval.le_one t)).trans hρ_ioo.2.le)
            (by rw [← affineSeg_reparam, ← affineSeg_reparam]; exact hsx.trans htx.symm)
          have hlt_iff : ∀ {x y : Fin (2 * n)}, ((x.val + 1 : ℝ) < (y.val + 1 : ℝ)) ↔ x < y :=
            fun {_ _} ↦ ⟨fun hxy ↦ Nat.lt_of_succ_lt_succ (by exact_mod_cast hxy),
              fun hxy ↦ by exact_mod_cast Nat.succ_lt_succ hxy⟩
          rw [chordsAlternate_iff] at halt_r; simp only [hlt_iff] at halt_r
          exact hadj ((h.2.2 u v hne).mpr halt_r)
      exact ⟨⟨fun ha ↦ (hadj ha).elim, fun hi ↦ (Set.not_nonempty_empty (hemp ▸ hi)).elim⟩,
        by rw [weightedCrossingCount_eq_zero_iff.mpr hemp]; exact zero_le⟩
  refine ⟨γ, fun u ↦ ⟨continuous_affineSeg_unit _ _, injective_affineSeg_unit fun heq ↦ by
      have ha1 : ‖a u‖ = 1 := norm_stereoUnitPt _; linarith [heq ▸ ha1, htip_norm u]⟩,
    fun u ↦ by simp [γ, affineSeg, norm_stereoUnitPt, a],
    fun u v huv ↦ Sum.inl.inj (h.2.1 (hcast_eq (stereoUnitPt_injective
      (by simpa [γ, affineSeg, a] using huv)))),
    fun u t ht ↦ ?_, fun u v hne ↦ (hpair hne).1, fun u v hne ↦ (hpair hne).2⟩
  rw [show γ u t = affineSeg (a u) (b u) (ρ * t) from affineSeg_reparam _ _ _ _]
  have ht_pos : (0 : ℝ) < (t : ℝ) :=
    lt_of_le_of_ne (unitInterval.nonneg t) (fun ht0 ↦ ht (Subtype.ext ht0.symm))
  exact norm_affineSeg_lt_one_of_sphere (norm_stereoUnitPt _) (norm_stereoUnitPt _) (hab_ne u)
    ⟨mul_pos hρ_ioo.1 ht_pos,
      lt_of_le_of_lt (mul_le_of_le_one_right hρ_ioo.1.le (unitInterval.le_one t)) hρ_ioo.2⟩

/-- Every circle-chord graph on a finite vertex type `V` is an outer-`1`-string graph. -/
theorem IsCircleChordGraph.isOuterKStringGraph_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCircleChordGraph) : G.IsOuterKStringGraph 1 := by
  cases nonempty_fintype V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  have he : G ≃g G' := Iso.map e G
  obtain ⟨l, r, hlr⟩ := (isCircleChordGraph_fin_iff G').mp (he.isCircleChordGraph_iff.mp hG)
  exact he.isOuterKStringGraph_iff.mpr (isOuterKStringGraph_one_of_fin_placement hlr)

/-- Base case witness: $K_2$ on `Fin 2` is an outer-`1`-string graph. -/
theorem isOuterKStringGraph_one_top_fin2 : (⊤ : SimpleGraph (Fin 2)).IsOuterKStringGraph 1 :=
  isCircleChordGraph_top_fin2.isOuterKStringGraph_one

/-- Base case witness: $K_3$ (`completeGraph (Fin 3)`) is a planar string graph. -/
theorem isStringGraph_completeGraph_fin3 : (completeGraph (Fin 3)).IsStringGraph :=
  isCircleChordGraph_completeGraph_fin3.isOuterKStringGraph_one.isOuterStringGraph.isStringGraph

end StereographicChordsAndZeroCharacterization

section EncodedLanguagesAndZeroPolyTime

/-- Canonical carrier of finite simple graphs on `Fin n`. -/
abbrev FinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- Canonical row-major $n \times n$ adjacency-matrix bit-string encoding of a finite simple graph
`I = ⟨n, G⟩ : FinGraph`. -/
noncomputable def encodeFinGraph (I : FinGraph) : List Bool :=
  let _ := Classical.decRel I.2.Adj
  (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)

lemma encodeFinGraph_def (I : FinGraph) :
    encodeFinGraph I =
      (let _ := Classical.decRel I.2.Adj
       (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)) :=
  rfl

@[simp, grind =]
lemma length_encodeFinGraph (I : FinGraph) : (encodeFinGraph I).length = I.1 * I.1 := by
  simp [encodeFinGraph, List.length_flatMap, List.sum_replicate]

private lemma encodeFinGraph_getElem (I : FinGraph) (i j : Fin I.1) :
    (encodeFinGraph I)[i.val * I.1 +
        j.val]'(by rw [length_encodeFinGraph]; nlinarith [i.isLt, j.isLt]) =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  classical
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.val]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.isLt]) =
        (f (L[k]'hk))[j.val]'(by rw [hlen]; exact j.isLt) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.isLt)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * I.1 + j.val - (f a).length = k * I.1 + j.val := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  simpa [encodeFinGraph, f] using haux (List.finRange I.1) i.val (by simp)

/-- The row-major adjacency-matrix encoding `encodeFinGraph` is injective on `FinGraph`. -/
theorem encodeFinGraph_injective : Function.Injective encodeFinGraph := by
  rintro ⟨n, G⟩ ⟨m, H⟩ h
  have hlen : n * n = m * m := by simpa [length_encodeFinGraph] using congrArg List.length h
  have hnm : n = m := by nlinarith
  subst hnm; refine Sigma.ext rfl (heq_of_eq ?_); ext i j
  have hidx : i.val * n + j.val < (encodeFinGraph ⟨n, G⟩).length := by
    rw [length_encodeFinGraph]; nlinarith [i.isLt, j.isLt]
  have hget : (encodeFinGraph ⟨n, G⟩)[i.val * n + j.val]'hidx =
      (encodeFinGraph ⟨n, H⟩)[i.val * n + j.val]'(h ▸ hidx) := by simp [h]
  rw [encodeFinGraph_getElem ⟨n, G⟩ i j, encodeFinGraph_getElem ⟨n, H⟩ i j] at hget
  simpa using congrArg (· = true) hget

/-- The encoded bit-string of `I : FinGraph` consists exclusively of `false` bits if and only if
`I.2 = ⊥`. -/
lemma all_false_encodeFinGraph_iff (I : FinGraph) :
    (encodeFinGraph I).all (· == false) = true ↔ I.2 = ⊥ := by
  let _ := Classical.decRel I.2.Adj
  simp only [encodeFinGraph, List.all_eq_true, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, beq_iff_eq, forall_exists_index]
  exact ⟨fun h ↦ by ext i j; simp [decide_eq_false_iff_not.mp (h _ i j rfl)],
    fun h _ i j hEq ↦ by simp [← hEq, h]⟩

/-- Decision language of finite simple graphs admitting a planar string representation. -/
def stringGraphLanguage : Set FinGraph := {I : FinGraph | I.2.IsStringGraph}

lemma stringGraphLanguage_def : stringGraphLanguage = {I : FinGraph | I.2.IsStringGraph} := rfl

@[simp, grind =] lemma mem_stringGraphLanguage_iff {I : FinGraph} :
    I ∈ stringGraphLanguage ↔ I.2.IsStringGraph := Iff.rfl

/-- Decision language of finite simple graphs admitting an outer-string representation. -/
def outerStringGraphLanguage : Set FinGraph := {I : FinGraph | I.2.IsOuterStringGraph}

lemma outerStringGraphLanguage_def :
    outerStringGraphLanguage = {I : FinGraph | I.2.IsOuterStringGraph} := rfl

@[simp, grind =] lemma mem_outerStringGraphLanguage_iff {I : FinGraph} :
    I ∈ outerStringGraphLanguage ↔ I.2.IsOuterStringGraph := Iff.rfl

/-- Decision language of finite simple graphs admitting an outer-`k`-string representation. -/
def outerKStringGraphLanguage (k : ℕ) : Set FinGraph := {I : FinGraph | I.2.IsOuterKStringGraph k}

lemma outerKStringGraphLanguage_def (k : ℕ) :
    outerKStringGraphLanguage k = {I : FinGraph | I.2.IsOuterKStringGraph k} := rfl

@[simp, grind =] lemma mem_outerKStringGraphLanguage_iff {k : ℕ} {I : FinGraph} :
    I ∈ outerKStringGraphLanguage k ↔ I.2.IsOuterKStringGraph k := Iff.rfl

/-- Decision language of finite simple graphs admitting a circle-chord representation. -/
def circleChordGraphLanguage : Set FinGraph := {I : FinGraph | I.2.IsCircleChordGraph}

lemma circleChordGraphLanguage_def :
    circleChordGraphLanguage = {I : FinGraph | I.2.IsCircleChordGraph} := rfl

@[simp, grind =] lemma mem_circleChordGraphLanguage_iff {I : FinGraph} :
    I ∈ circleChordGraphLanguage ↔ I.2.IsCircleChordGraph := Iff.rfl

/-- Monotonicity of `outerKStringGraphLanguage` in the crossing bound `k₁ ≤ k₂`. -/
theorem outerKStringGraphLanguage_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    outerKStringGraphLanguage k₁ ⊆ outerKStringGraphLanguage k₂ := fun _ hI ↦ hI.mono h

/-- Every outer-`k`-string graph belongs to `outerStringGraphLanguage`. -/
theorem outerKStringGraphLanguage_subset_outerStringGraphLanguage (k : ℕ) :
    outerKStringGraphLanguage k ⊆ outerStringGraphLanguage := fun _ hI ↦ hI.isOuterStringGraph

/-- Every outer-string graph belongs to `stringGraphLanguage`. -/
theorem outerStringGraphLanguage_subset_stringGraphLanguage :
    outerStringGraphLanguage ⊆ stringGraphLanguage := fun _ hI ↦ hI.isStringGraph

/-- Every finite circle-chord graph belongs to `outerKStringGraphLanguage 1`. -/
theorem circleChordGraphLanguage_subset_outerKStringGraphLanguage_one :
    circleChordGraphLanguage ⊆ outerKStringGraphLanguage 1 := fun _ hI ↦ hI.isOuterKStringGraph_one

private def allFalseProg : Bool → Turing.TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun s ↦ s.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ true))
        (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
      (.push true (fun _ ↦ true) (.load (fun _ ↦ none) .halt)))
  | true => .pop false (fun _ o ↦ o) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ true))
      (.push true (fun _ ↦ false) (.load (fun _ ↦ none) .halt)))

private def allFalseCfg (l : Option Bool) (u v : List Bool) :
    Turing.TM2.Cfg (fun _ : Bool ↦ Bool) Bool (Option Bool) :=
  ⟨l, none, fun | false => u | true => v⟩

private lemma allFalseCfg_ext {l₁ l₂ v₁ v₂ : Option Bool} {s₁ s₂ : ∀ _ : Bool, List Bool}
    (hl : l₁ = l₂) (hv : v₁ = v₂) (hs : ∀ b, s₁ b = s₂ b) :
    (⟨l₁, v₁, s₁⟩ : Turing.TM2.Cfg (fun _ : Bool ↦ Bool) Bool (Option Bool)) = ⟨l₂, v₂, s₂⟩ := by
  subst hl; subst hv; congr 1; funext b; exact hs b

private lemma allFalseProg_eval (u : List Bool) : ∀ b : Bool,
    (flip bind (Turing.TM2.step allFalseProg))^[u.length + 1] (some (allFalseCfg (some b) u [])) =
      some (allFalseCfg none [] [!b && u.all (· == false)]) := by
  induction u with
  | nil =>
    intro b; cases b <;> exact congrArg some (allFalseCfg_ext rfl rfl fun c ↦ by cases c <;> rfl)
  | cons x xs ih =>
    intro b; rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    have hstep : Turing.TM2.step allFalseProg (allFalseCfg (some b) (x :: xs) []) =
        some (allFalseCfg (some (b || x)) xs []) := by
      cases b <;> cases x <;>
        exact congrArg some (allFalseCfg_ext rfl rfl fun c ↦ by cases c <;> rfl)
    change (flip bind (Turing.TM2.step allFalseProg))^[xs.length + 1]
      (Turing.TM2.step allFalseProg (allFalseCfg (some b) (x :: xs) [])) = _
    rw [hstep, ih (b || x)]; cases b <;> cases x <;> simp

private abbrev allFalseTM : Turing.FinTM2 :=
  { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Bool, main := false,
    σ := Option Bool, initialState := none, m := allFalseProg }

private noncomputable def allFalseComputableInPolyTime :
    Turing.TM2ComputableInPolyTime encodeFinGraph Computability.encodeBool
      (fun I ↦ (encodeFinGraph I).all (· == false)) :=
  { tm := allFalseTM, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun I ↦
      { steps := (encodeFinGraph I).length + 1, steps_le_m := by simp
        evals_in_steps := by
          let enc := encodeFinGraph I
          have hinit : Turing.initList allFalseTM (enc.map (Equiv.refl Bool).invFun) =
              allFalseCfg (some false) enc [] :=
            allFalseCfg_ext rfl rfl fun b ↦ by cases b <;> simp [allFalseTM]
          have hhalt : Turing.haltList allFalseTM
              ((Computability.encodeBool (enc.all (· == false))).map (Equiv.refl Bool).invFun) =
              allFalseCfg none [] [enc.all (· == false)] :=
            allFalseCfg_ext rfl rfl fun b ↦ by cases b <;> simp [Computability.encodeBool]
          change (flip bind (Turing.TM2.step allFalseProg))^[enc.length + 1]
            (some (Turing.initList allFalseTM (enc.map (Equiv.refl Bool).invFun))) =
            some (Turing.haltList allFalseTM ((Computability.encodeBool
              (enc.all (· == false))).map (Equiv.refl Bool).invFun))
          rw [hinit, hhalt]; exact allFalseProg_eval enc false } }

/-- Recognizing outer-`0`-string graphs belongs to deterministic polynomial time
(`Computability.InP encodeFinGraph`) via a single-pass linear-time multi-stack scan. -/
theorem inP_outerKStringGraphLanguage_zero :
    Computability.InP encodeFinGraph (outerKStringGraphLanguage 0) :=
  Computability.inP_iff.mpr
    ⟨fun I ↦ (encodeFinGraph I).all (· == false),
      fun I ↦ by rw [mem_outerKStringGraphLanguage_iff, isOuterKStringGraph_zero_iff,
        all_false_encodeFinGraph_iff],
      Computability.computableInPolyTime_iff.mpr ⟨allFalseComputableInPolyTime⟩⟩

/-- Recognizing outer-`0`-string graphs belongs to `Computability.InNP encodeFinGraph`. -/
theorem inNP_outerKStringGraphLanguage_zero :
    Computability.InNP encodeFinGraph (outerKStringGraphLanguage 0) :=
  inP_outerKStringGraphLanguage_zero.inNP

end EncodedLanguagesAndZeroPolyTime

section SeparationsAndSharpness

/-- $K_2$ belongs to `outerKStringGraphLanguage 1`. -/
theorem mem_outerKStringGraphLanguage_one_k2 :
    (⟨2, ⊤⟩ : FinGraph) ∈ outerKStringGraphLanguage 1 := isOuterKStringGraph_one_top_fin2

/-- $K_2$ does not belong to `outerKStringGraphLanguage 0`, separating $k = 1$ from $k = 0$. -/
theorem not_mem_outerKStringGraphLanguage_zero_k2 :
    (⟨2, ⊤⟩ : FinGraph) ∉ outerKStringGraphLanguage 0 := by
  rw [mem_outerKStringGraphLanguage_iff, isOuterKStringGraph_zero_iff]
  intro hbot; have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
  change (⊤ : SimpleGraph (Fin 2)) = ⊥ at hbot; rw [hbot] at hadj; exact hadj

/-- Strict inclusion $\mathcal{L}_{\mathrm{outer}\text{-}0} \subsetneq
\mathcal{L}_{\mathrm{outer}\text{-}1}$, witnessed by $K_2$. -/
theorem outerKStringGraphLanguage_zero_ssubset_one :
    outerKStringGraphLanguage 0 ⊂ outerKStringGraphLanguage 1 :=
  ⟨outerKStringGraphLanguage_mono (by decide), fun h ↦
    not_mem_outerKStringGraphLanguage_zero_k2 (h mem_outerKStringGraphLanguage_one_k2)⟩

/-- The $10$-vertex $1$-subdivision of $K_4$, consisting of the induced $8$-cycle
`(0, 1, 2, 3, 4, 5, 6, 7)` together with subdivision vertices `8` (adjacent to `0, 4`) and `9`
(adjacent to `2, 6`). -/
def subdividedK4Graph : SimpleGraph (Fin 10) where
  Adj u v :=
    (u.val < 8 ∧ v.val < 8 ∧ ((u.val + 1) % 8 = v.val ∨ (v.val + 1) % 8 = u.val)) ∨
    (u.val = 8 ∧ (v.val = 0 ∨ v.val = 4)) ∨ (v.val = 8 ∧ (u.val = 0 ∨ u.val = 4)) ∨
    (u.val = 9 ∧ (v.val = 2 ∨ v.val = 6)) ∨ (v.val = 9 ∧ (u.val = 2 ∨ u.val = 6))
  symm := ⟨fun u v h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

@[simp, grind =]
lemma subdividedK4Graph_adj_iff (u v : Fin 10) :
    subdividedK4Graph.Adj u v ↔
      (u.val < 8 ∧ v.val < 8 ∧ ((u.val + 1) % 8 = v.val ∨ (v.val + 1) % 8 = u.val)) ∨
      (u.val = 8 ∧ (v.val = 0 ∨ v.val = 4)) ∨ (v.val = 8 ∧ (u.val = 0 ∨ u.val = 4)) ∨
      (u.val = 9 ∧ (v.val = 2 ∨ v.val = 6)) ∨ (v.val = 9 ∧ (u.val = 2 ∨ u.val = 6)) := Iff.rfl

private instance : DecidableRel subdividedK4Graph.Adj := fun u v ↦
  decidable_of_iff' _ (subdividedK4Graph_adj_iff u v)

private def sk4Box (u : Fin 10) : (ℤ × ℤ) × (ℤ × ℤ) :=
  match u.val with
  | 0 => ((0, 0), (0, 20)) | 1 => ((0, 4), (8, 8)) | 2 => ((4, 4), (2, 10))
  | 3 => ((2, 4), (3, 3)) | 4 => ((2, 2), (-10, 4)) | 5 => ((2, 6), (-5, -5))
  | 6 => ((6, 6), (-10, 20)) | 7 => ((0, 6), (15, 15)) | 8 => ((0, 2), (1, 1))
  | _ => ((4, 6), (5, 5))

private lemma axisAligned_range_eq {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hor : x₁ = x₂ ∨ y₁ = y₂) :
    Set.range (fun t : unitInterval ↦
        affineSeg (WithLp.toLp 2 ![x₁, y₁]) (WithLp.toLp 2 ![x₂, y₂]) t) =
      {p : EuclideanSpace ℝ (Fin 2) |
        x₁ ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ x₂ ∧ y₁ ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ y₂} := by
  ext p; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨t, htp⟩ ↦ ?_, fun ⟨hp0a, hp0b, hp1a, hp1b⟩ ↦ ?_⟩
  · subst htp; dsimp only [affineSeg]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have := unitInterval.nonneg t; have := unitInterval.le_one t
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · have h1d : ∀ {a b z : ℝ}, a ≤ z → z ≤ b → ∃ t : unitInterval, (1 - (t : ℝ)) * a + t * b = z :=
      fun {a b z} haz hzb ↦ by
        by_cases hab : a = b
        · exact ⟨0, by simp [hab]; linarith⟩
        · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (haz.trans hzb) hab)
          refine ⟨⟨(z - a) / (b - a), div_nonneg (by linarith) hpos.le,
            (div_le_one hpos).mpr (by linarith)⟩, by have := hpos.ne'; field_simp; ring⟩
    rcases hor with rfl | rfl
    · obtain ⟨t, htz⟩ := h1d hp1a hp1b
      refine ⟨t, by ext i; fin_cases i <;> (dsimp only [affineSeg]; simp; linarith)⟩
    · obtain ⟨t, htz⟩ := h1d hp0a hp0b
      refine ⟨t, by ext i; fin_cases i <;> (dsimp only [affineSeg]; simp; linarith)⟩

private def sk4BoxesMeet (u v : Fin 10) : Bool :=
  let bu := sk4Box u; let bv := sk4Box v
  decide (bu.1.1 ≤ bv.1.2 ∧ bv.1.1 ≤ bu.1.2 ∧ bu.2.1 ≤ bv.2.2 ∧ bv.2.1 ≤ bu.2.2)

private lemma subdividedK4Graph_adj_iff_sk4BoxesMeet {u v : Fin 10} (hne : u ≠ v) :
    subdividedK4Graph.Adj u v ↔ sk4BoxesMeet u v = true := by
  rw [subdividedK4Graph_adj_iff]; fin_cases u <;> fin_cases v <;>
    first | exact (hne rfl).elim | (simp only [sk4BoxesMeet, sk4Box]; decide)

/-- The $10$-vertex $1$-subdivided $K_4$ graph `subdividedK4Graph` admits an explicit rectilinear
planar string representation. -/
theorem isStringGraph_subdividedK4Graph : subdividedK4Graph.IsStringGraph := by
  let γ : Fin 10 → unitInterval → EuclideanSpace ℝ (Fin 2) := fun u t ↦
    let b := sk4Box u
    affineSeg (WithLp.toLp 2 ![(b.1.1 : ℝ), (b.2.1 : ℝ)])
      (WithLp.toLp 2 ![(b.1.2 : ℝ), (b.2.2 : ℝ)]) t
  have hrange : ∀ u : Fin 10, Set.range (γ u) =
      let b := sk4Box u
      {p : EuclideanSpace ℝ (Fin 2) | (b.1.1 : ℝ) ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ (b.1.2 : ℝ) ∧
        (b.2.1 : ℝ) ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ (b.2.2 : ℝ)} := fun u ↦ by
    have hp : (sk4Box u).1.1 ≤ (sk4Box u).1.2 ∧ (sk4Box u).2.1 ≤ (sk4Box u).2.2 ∧
        ((sk4Box u).1.1 = (sk4Box u).1.2 ∨ (sk4Box u).2.1 = (sk4Box u).2.2) := by
      fin_cases u <;> decide
    exact axisAligned_range_eq (Int.cast_le.mpr hp.1) (Int.cast_le.mpr hp.2.1)
      (hp.2.2.imp (congrArg Int.cast) (congrArg Int.cast))
  refine ⟨γ, fun u ↦ ⟨continuous_affineSeg_unit _ _, injective_affineSeg_unit ?_⟩, fun u v hne ↦ ?_⟩
  · have hdiff : (sk4Box u).1.1 ≠ (sk4Box u).1.2 ∨ (sk4Box u).2.1 ≠ (sk4Box u).2.2 := by
      fin_cases u <;> decide
    intro heq; rcases hdiff with hx | hy
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) heq
      simp only [Matrix.cons_val_zero, Int.cast_inj] at h0; exact hx h0
    · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1) heq
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_inj] at h1; exact hy h1
  · rw [subdividedK4Graph_adj_iff_sk4BoxesMeet hne, hrange u, hrange v]
    simp only [sk4BoxesMeet, decide_eq_true_eq]
    have hbu : (sk4Box u).1.1 ≤ (sk4Box u).1.2 ∧ (sk4Box u).2.1 ≤ (sk4Box u).2.2 := by
      fin_cases u <;> decide
    have hbv : (sk4Box v).1.1 ≤ (sk4Box v).1.2 ∧ (sk4Box v).2.1 ≤ (sk4Box v).2.2 := by
      fin_cases v <;> decide
    refine ⟨fun ⟨hx1, hx2, hy1, hy2⟩ ↦
      ⟨WithLp.toLp 2 ![max ((sk4Box u).1.1 : ℝ) ((sk4Box v).1.1 : ℝ),
          max ((sk4Box u).2.1 : ℝ) ((sk4Box v).2.1 : ℝ)],
        ⟨le_max_left _ _, max_le (Int.cast_le.mpr hbu.1) (Int.cast_le.mpr hx2),
          le_max_left _ _, max_le (Int.cast_le.mpr hbu.2) (Int.cast_le.mpr hy2)⟩,
        ⟨le_max_right _ _, max_le (Int.cast_le.mpr hx1) (Int.cast_le.mpr hbv.1),
          le_max_right _ _, max_le (Int.cast_le.mpr hy1) (Int.cast_le.mpr hbv.2)⟩⟩,
      fun ⟨_, ⟨hux1, hux2, huy1, huy2⟩, ⟨hvx1, hvx2, hvy1, hvy2⟩⟩ ↦
        ⟨Int.cast_le.mp (hux1.trans hvx2), Int.cast_le.mp (hvx1.trans hux2),
          Int.cast_le.mp (huy1.trans hvy2), Int.cast_le.mp (hvy1.trans huy2)⟩⟩

private noncomputable def euclidToComplex : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
  (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟨x.ofLp 0, x.ofLp 1⟩ : ℂ)
      invFun := fun z : ℂ ↦ WithLp.toLp 2 ![z.re, z.im]
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun z ↦ by apply Complex.ext <;> rfl
      map_add' := fun _ _ ↦ by apply Complex.ext <;> rfl
      map_smul' := fun (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦ by
        apply Complex.ext <;> simp [Complex.real_smul] }).toHomeomorph

private lemma norm_euclidToComplex (x : EuclideanSpace ℝ (Fin 2)) : ‖euclidToComplex x‖ = ‖x‖ := by
  have hre : (euclidToComplex x).re = x.ofLp 0 := rfl
  have him : (euclidToComplex x).im = x.ofLp 1 := rfl
  have h1 : ‖euclidToComplex x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  nlinarith [sq_norm_euclid2 x, norm_nonneg (euclidToComplex x), norm_nonneg x]

private lemma joinedIn_range_unitInterval {f : unitInterval → ℂ} (hf : Continuous f)
    {x y : ℂ} (hx : x ∈ Set.range f) (hy : y ∈ Set.range f) : JoinedIn (Set.range f) x y := by
  obtain ⟨s, rfl⟩ := hx; obtain ⟨t, rfl⟩ := hy
  let g : unitInterval → unitInterval := fun u ↦
    ⟨(1 - (u : ℝ)) * s + u * t, by
      have := unitInterval.nonneg u; have := unitInterval.le_one u
      have := unitInterval.nonneg s; have := unitInterval.le_one s
      have := unitInterval.nonneg t; have := unitInterval.le_one t
      rw [Set.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩⟩
  have hg : Continuous g :=
    (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
      (continuous_subtypeVal.mul continuous_const)).subtype_mk _
  exact ⟨⟨⟨f ∘ g, hf.comp hg⟩, by simp [g], by simp [g]⟩, fun u ↦ ⟨g u, rfl⟩⟩

/-- The $1$-subdivided $K_4$ graph `subdividedK4Graph` is not an outer-string graph: the four even
cycle anchors `0, 2, 4, 6` admit pairwise non-adjacent $3$-vertex connecting paths for all three
pairings, contradicting Jordan-curve four-point separation trichotomy. -/
theorem not_isOuterStringGraph_subdividedK4Graph : ¬ subdividedK4Graph.IsOuterStringGraph := by
  rintro ⟨γ, hγ, hnorm, hinj, hball, hadj⟩
  let δ : Fin 10 → unitInterval → ℂ := fun v t ↦ euclidToComplex (γ v t)
  let a : Fin 10 → ℂ := fun v ↦ δ v 0
  let C : Fin 10 → Set ℂ := fun v ↦ Set.range (δ v)
  have hC_sub : ∀ v, C v ⊆ TauCeti.filledHull (Metric.sphere (0 : ℂ) 1) := by
    rw [TauCeti.filledHull_sphere 0 zero_le_one]
    rintro v _ ⟨t, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, norm_euclidToComplex]
    by_cases ht : t = 0
    · rw [ht, hnorm v]
    · exact (hball v t ht).le
  have ha_mem : ∀ v, a v ∈ Metric.sphere (0 : ℂ) 1 := fun v ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_euclidToComplex, hnorm v]
  have ha_inj : Function.Injective a := fun u v huv ↦ hinj (euclidToComplex.injective huv)
  have hC_inter : ∀ u v : Fin 10, u ≠ v → (subdividedK4Graph.Adj u v ↔ (C u ∩ C v).Nonempty) :=
    fun u v hne ↦ (hadj u v hne).trans
      ⟨fun ⟨p, ⟨s, hs⟩, ⟨t, ht⟩⟩ ↦ ⟨euclidToComplex p, ⟨s, by simp [δ, hs]⟩, ⟨t, by simp [δ, ht]⟩⟩,
       fun ⟨q, ⟨s, hs⟩, ⟨t, ht⟩⟩ ↦
         ⟨euclidToComplex.symm q, ⟨s, by simp [← hs, δ]⟩, ⟨t, by simp [← ht, δ]⟩⟩⟩
  have hpath3 : ∀ {u m v : Fin 10}, subdividedK4Graph.Adj u m → subdividedK4Graph.Adj m v →
      ∃ p : Path (a u) (a v), Set.range p ⊆ C u ∪ C m ∪ C v := fun {u m v} hum hmv ↦ by
    obtain ⟨x, hxu, hxm⟩ := (hC_inter u m (subdividedK4Graph.ne_of_adj hum)).mp hum
    obtain ⟨y, hym, hyv⟩ := (hC_inter m v (subdividedK4Graph.ne_of_adj hmv)).mp hmv
    have hj := ((joinedIn_range_unitInterval (euclidToComplex.continuous.comp (hγ u).1) ⟨0, rfl⟩
        hxu).mono (Set.subset_union_left.trans Set.subset_union_left)).trans
      (((joinedIn_range_unitInterval (euclidToComplex.continuous.comp (hγ m).1) hxm hym).mono
        (Set.subset_union_right.trans Set.subset_union_left)).trans
      ((joinedIn_range_unitInterval (euclidToComplex.continuous.comp (hγ v).1) hyv ⟨0, rfl⟩).mono
        Set.subset_union_right))
    exact ⟨hj.somePath, by rintro _ ⟨t, rfl⟩; exact hj.somePath_mem t⟩
  have hnot_sep : ∀ {u₁ m₁ v₁ u₂ m₂ v₂ : Fin 10},
      subdividedK4Graph.Adj u₁ m₁ → subdividedK4Graph.Adj m₁ v₁ →
      subdividedK4Graph.Adj u₂ m₂ → subdividedK4Graph.Adj m₂ v₂ →
      (∀ x ∈ ({u₁, m₁, v₁} : Finset (Fin 10)), ∀ y ∈ ({u₂, m₂, v₂} : Finset (Fin 10)),
        x ≠ y ∧ ¬ subdividedK4Graph.Adj x y) →
      ¬ TauCeti.CurveSeparates (Metric.sphere (0 : ℂ) 1) (a u₁) (a v₁) (a u₂) (a v₂) :=
    fun {u₁ m₁ v₁ u₂ m₂ v₂} h1a h1b h2a h2b hdisj hsep ↦ by
      obtain ⟨p, hp⟩ := hpath3 h1a h1b; obtain ⟨q, hq⟩ := hpath3 h2a h2b
      have hSub : ∀ x y z, C x ∪ C y ∪ C z ⊆ TauCeti.filledHull (Metric.sphere (0 : ℂ) 1) :=
        fun x y z ↦ Set.union_subset (Set.union_subset (hC_sub x) (hC_sub y)) (hC_sub z)
      obtain ⟨z, hzp, hzq⟩ :=
        (TauCeti.isJordanCurve_sphere 0 one_pos).range_inter_nonempty_of_curveSeparates_filledHull
          hsep (hp.trans (hSub u₁ m₁ v₁)) (hq.trans (hSub u₂ m₂ v₂))
      have hmem : ∀ {x y w : Fin 10}, z ∈ C x ∪ C y ∪ C w →
          ∃ t ∈ ({x, y, w} : Finset (Fin 10)), z ∈ C t := fun h ↦ by
        rcases h with (h | h) | h <;> exact ⟨_, by simp, h⟩
      obtain ⟨x, hx, hzx⟩ := hmem (hp hzp); obtain ⟨y, hy, hzy⟩ := hmem (hq hzq)
      obtain ⟨hne, hna⟩ := hdisj x hx y hy
      exact hna ((hC_inter x y hne).mpr ⟨z, hzx, hzy⟩)
  rcases (TauCeti.isJordanCurve_sphere 0 one_pos).curveSeparates_trichotomy
      (ha_mem 0) (ha_mem 2) (ha_mem 4) (ha_mem 6)
      (ha_inj.ne (by decide)) (ha_inj.ne (by decide)) (ha_inj.ne (by decide))
      (ha_inj.ne (by decide)) (ha_inj.ne (by decide)) (ha_inj.ne (by decide))
    with h02 | h04 | h06
  · exact hnot_sep (u₁ := 0) (m₁ := 1) (v₁ := 2) (u₂ := 4) (m₂ := 5) (v₂ := 6)
      (by simp) (by simp) (by simp) (by simp) (by decide) h02
  · exact hnot_sep (u₁ := 0) (m₁ := 8) (v₁ := 4) (u₂ := 2) (m₂ := 9) (v₂ := 6)
      (by simp) (by simp) (by simp) (by simp) (by decide) h04
  · exact hnot_sep (u₁ := 0) (m₁ := 7) (v₁ := 6) (u₂ := 2) (m₂ := 3) (v₂ := 4)
      (by simp) (by simp) (by simp) (by simp) (by decide) h06

/-- For every `k : ℕ`, `subdividedK4Graph` is not an outer-`k`-string graph. -/
theorem not_isOuterKStringGraph_subdividedK4Graph (k : ℕ) :
    ¬ subdividedK4Graph.IsOuterKStringGraph k :=
  fun h ↦ not_isOuterStringGraph_subdividedK4Graph h.isOuterStringGraph

/-- `subdividedK4Graph` is not a circle-chord graph. -/
theorem not_isCircleChordGraph_subdividedK4Graph : ¬ subdividedK4Graph.IsCircleChordGraph :=
  fun h ↦ not_isOuterKStringGraph_subdividedK4Graph 1 h.isOuterKStringGraph_one

/-- `⟨10, subdividedK4Graph⟩` belongs to `stringGraphLanguage`. -/
theorem mem_stringGraphLanguage_subdividedK4 :
    (⟨10, subdividedK4Graph⟩ : FinGraph) ∈ stringGraphLanguage := isStringGraph_subdividedK4Graph

/-- `⟨10, subdividedK4Graph⟩` does not belong to `outerStringGraphLanguage`. -/
theorem not_mem_outerStringGraphLanguage_subdividedK4 :
    (⟨10, subdividedK4Graph⟩ : FinGraph) ∉ outerStringGraphLanguage :=
  not_isOuterStringGraph_subdividedK4Graph

/-- `⟨10, subdividedK4Graph⟩` does not belong to `outerKStringGraphLanguage k` for any `k`. -/
theorem not_mem_outerKStringGraphLanguage_subdividedK4 (k : ℕ) :
    (⟨10, subdividedK4Graph⟩ : FinGraph) ∉ outerKStringGraphLanguage k :=
  not_isOuterKStringGraph_subdividedK4Graph k

/-- Strict inclusion $\mathcal{L}_{\mathrm{outer}} \subsetneq \mathcal{L}_{\mathrm{string}}$,
witnessed by the $1$-subdivided $K_4$ graph. -/
theorem outerStringGraphLanguage_ssubset_stringGraphLanguage :
    outerStringGraphLanguage ⊂ stringGraphLanguage :=
  ⟨outerStringGraphLanguage_subset_stringGraphLanguage, fun h ↦
    not_mem_outerStringGraphLanguage_subdividedK4 (h mem_stringGraphLanguage_subdividedK4)⟩

private lemma primrec_poly_eval (q : Polynomial ℕ) : Primrec (fun n : ℕ ↦ q.eval n) := by
  induction q using Polynomial.induction_on with
  | C c => simpa using Primrec.const c
  | add _ _ ih₁ ih₂ => simpa [Polynomial.eval_add] using Primrec.nat_add.comp ih₁ ih₂
  | monomial _ _ ih => simpa [pow_succ, ← mul_assoc] using Primrec.nat_mul.comp ih Primrec.id

private lemma primrec_list_replicate_false : Primrec (fun k : ℕ ↦ List.replicate k false) := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const [])
    (Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂).of_eq fun k ↦ ?_
  dsimp only [id_eq]; induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', List.replicate_succ, ← ih]

/-- Non-triviality of `Computability.InNP encodeFinGraph`: there exists a finite-graph language
outside `Computability.InNP encodeFinGraph` (witnessed by graphs whose vertex count lies in the
complement of the diagonal halting set). -/
theorem exists_not_inNP_encodeFinGraph :
    ∃ L : Set FinGraph, ¬ Computability.InNP encodeFinGraph L := by
  let L : Set FinGraph := {I : FinGraph | I.1 ∉ Nat.Partrec.diagonalHaltingSet}
  refine ⟨L, fun hL ↦ ?_⟩
  rcases Computability.inNP_iff.mp hL with ⟨q, V, hVP, hVL⟩
  rcases Computability.computableInPolyTime_iff.mp hVP with ⟨MV⟩
  have henc_bot : ∀ n : ℕ, encodeFinGraph ⟨n, ⊥⟩ = List.replicate (n * n) false := fun n ↦
    List.ext_getElem (by simp) fun idx h1 _ ↦ by
      have hall := (all_false_encodeFinGraph_iff ⟨n, ⊥⟩).mpr rfl
      simp only [List.all_eq_true, beq_iff_eq] at hall; simp [hall _ (List.getElem_mem h1)]
  let ea' : ℕ × List Bool → List (Bool ⊕ Bool) :=
    fun p ↦ (List.replicate (p.1 * p.1) false).map Sum.inl ++ p.2.map Sum.inr
  let M' : Turing.TM2Computable ea' Computability.encodeBool
      (fun p : ℕ × List Bool ↦ V (⟨p.1, ⊥⟩, p.2)) :=
    { tm := MV.tm, inputAlphabet := MV.inputAlphabet, outputAlphabet := MV.outputAlphabet
      outputsFun := fun ⟨n, w⟩ ↦ by
        rw [show ea' (n, w) = Computability.encodeProdList encodeFinGraph id (⟨n, ⊥⟩, w) by
          simp [ea', henc_bot]]; exact (MV.outputsFun (⟨n, ⊥⟩, w)).toEvalsTo }
  have hea'_prim : Primrec ea' := Primrec.list_append.comp
    (Primrec.list_map (primrec_list_replicate_false.comp (Primrec.nat_mul.comp Primrec.fst
      Primrec.fst)) (Primrec.sumInl.comp Primrec.snd).to₂)
    (Primrec.list_map Primrec.snd (Primrec.sumInr.comp Primrec.snd).to₂)
  have hV_comp : _root_.Computable (fun p : ℕ × List Bool ↦ V (⟨p.1, ⊥⟩, p.2)) :=
    M'.computable_of_encoding hea'_prim.to_comp Primrec.list_headI.to_comp (fun _ ↦ rfl)
  let check : ℕ → ℕ → Option Unit := fun n m ↦
    (Encodable.decode (α := List Bool) m).bind fun w ↦
      if (w.length - q.eval (n * n) == 0) && V (⟨n, ⊥⟩, w) then some () else none
  have hcheck_comp : Computable₂ check := by
    have hbody : Computable₂ (fun (p : ℕ × ℕ) (w : List Bool) ↦
        cond ((w.length - q.eval (p.1 * p.1) == 0) && V (⟨p.1, ⊥⟩, w))
          (some ()) (none : Option Unit)) :=
      Computable.cond (Primrec.and.to_comp.comp
        (Primrec.beq.to_comp.comp (Primrec.nat_sub.to_comp.comp
          (Primrec.list_length.to_comp.comp Computable.snd)
          ((primrec_poly_eval q).to_comp.comp (Primrec.nat_mul.to_comp.comp
            (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.fst))))
          (Computable.const 0))
        (hV_comp.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)))
        (Computable.const (some ())) (Computable.const none)
    exact (Computable.option_bind ((Computable.decode (α := List Bool)).comp Computable.snd)
      hbody).of_eq fun ⟨n, m⟩ ↦ by
        cases hdm : Encodable.decode (α := List Bool) m <;> simp [check, hdm, Bool.cond_eq_ite]
  have hre_compl : REPred (fun n : ℕ ↦ n ∉ Nat.Partrec.diagonalHaltingSet) := by
    refine (Partrec.rfindOpt hcheck_comp).dom_re.of_eq fun n ↦ ?_
    change (Nat.rfindOpt (check n)).Dom ↔ (⟨n, ⊥⟩ : FinGraph) ∈ L
    rw [hVL ⟨n, ⊥⟩, henc_bot n, List.length_replicate, Nat.rfindOpt_dom]
    refine ⟨fun ⟨m, _, hm⟩ ↦ ?_, fun ⟨w, hlen, hVw⟩ ↦
      ⟨Encodable.encode w, (), by simp [check, Encodable.encodek, Nat.sub_eq_zero_of_le hlen, hVw]⟩⟩
    rcases hdm : Encodable.decode (α := List Bool) m with _ | w
    · simp [check, hdm] at hm
    · simp only [check, hdm, Option.bind_some, Option.mem_def] at hm; split_ifs at hm with hcond
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.sub_eq_zero_iff_le] at hcond; exact ⟨w, hcond⟩
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
    (ComputablePred.computable_iff_re_compl_re'.mpr
      ⟨Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred, hre_compl⟩)

end SeparationsAndSharpness

section SchaeferSedgwickStefankovicTheorem

/-- **Schaefer–Sedgwick–Štefankovič String-Graph $\mathrm{NP}$ Theorem** (2003): under the
canonical adjacency-matrix bit-string encoding `encodeFinGraph` on `FinGraph`, recognizing planar
string graphs (`stringGraphLanguage`), outer-string graphs (`outerStringGraphLanguage`), and
outer-$k$-string graphs (`outerKStringGraphLanguage k` for every `k : ℕ`) all belong to
`Computability.InNP`. -/
megatheorem schaeferSedgwickStefankovic_inNP :
    Computability.InNP encodeFinGraph stringGraphLanguage ∧
      Computability.InNP encodeFinGraph outerStringGraphLanguage ∧
      ∀ k : ℕ, Computability.InNP encodeFinGraph (outerKStringGraphLanguage k)

/-- Planar string-graph recognition (`stringGraphLanguage`) lies in `Computability.InNP`. -/
@[megatheorem_corollary] theorem inNP_stringGraphLanguage :
    Computability.InNP encodeFinGraph stringGraphLanguage := schaeferSedgwickStefankovic_inNP.1

/-- Outer-string-graph recognition (`outerStringGraphLanguage`) lies in `Computability.InNP`. -/
@[megatheorem_corollary] theorem inNP_outerStringGraphLanguage :
    Computability.InNP encodeFinGraph outerStringGraphLanguage :=
  schaeferSedgwickStefankovic_inNP.2.1

/-- For every `k : ℕ`, `outerKStringGraphLanguage k` lies in `Computability.InNP`. -/
@[megatheorem_corollary] theorem inNP_outerKStringGraphLanguage (k : ℕ) :
    Computability.InNP encodeFinGraph (outerKStringGraphLanguage k) :=
  schaeferSedgwickStefankovic_inNP.2.2 k

/-- Any $\mathrm{NP}$-hardness reduction to `stringGraphLanguage` upgrades to completeness. -/
@[megatheorem_corollary] theorem isNPComplete_stringGraphLanguage_of_isNPHard
    (h : Computability.IsNPHard encodeFinGraph stringGraphLanguage) :
    Computability.IsNPComplete encodeFinGraph stringGraphLanguage :=
  Computability.isNPComplete_iff.mpr ⟨inNP_stringGraphLanguage, h⟩

/-- Any $\mathrm{NP}$-hardness reduction to `outerStringGraphLanguage` upgrades to completeness. -/
@[megatheorem_corollary] theorem isNPComplete_outerStringGraphLanguage_of_isNPHard
    (h : Computability.IsNPHard encodeFinGraph outerStringGraphLanguage) :
    Computability.IsNPComplete encodeFinGraph outerStringGraphLanguage :=
  Computability.isNPComplete_iff.mpr ⟨inNP_outerStringGraphLanguage, h⟩

/-- Any $\mathrm{NP}$-hardness reduction to `outerKStringGraphLanguage k` gives completeness. -/
@[megatheorem_corollary] theorem isNPComplete_outerKStringGraphLanguage_of_isNPHard {k : ℕ}
    (h : Computability.IsNPHard encodeFinGraph (outerKStringGraphLanguage k)) :
    Computability.IsNPComplete encodeFinGraph (outerKStringGraphLanguage k) :=
  Computability.isNPComplete_iff.mpr ⟨inNP_outerKStringGraphLanguage k, h⟩

/-- Cook–Karp $\mathrm{P} = \mathrm{NP}$ transfer for planar string-graph recognition: assuming
`stringGraphLanguage` is $\mathrm{NP}$-hard, it lies in `Computability.InP encodeFinGraph` iff
`Computability.InP encodeFinGraph` and `Computability.InNP encodeFinGraph` coincide. -/
@[megatheorem_corollary] theorem inP_stringGraphLanguage_iff_eq_of_isNPHard
    (h : Computability.IsNPHard encodeFinGraph stringGraphLanguage) :
    Computability.InP encodeFinGraph stringGraphLanguage ↔
      {S : Set FinGraph | Computability.InP encodeFinGraph S} =
        {S : Set FinGraph | Computability.InNP encodeFinGraph S} :=
  (isNPComplete_stringGraphLanguage_of_isNPHard h).inP_iff_eq

end SchaeferSedgwickStefankovicTheorem

end SimpleGraph
