module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Lebesgue Covering Theorem and Cubical KKM Lemma

This module develops the unit $d$-cube $[0, 1]^d \subseteq \mathrm{Fin}\,d \to \mathbb{R}$,
its vertices, coordinate cube faces and smallest enclosing face, opposite faces, Lebesgue covers,
and cubical Knaster–Kuratowski–Mazurkiewicz (KKM) covers, and proves both the **Lebesgue
Covering Theorem** and the **Cubical KKM Lemma** unconditionally under standard Lean axioms from
Brouwer's fixed-point theorem (`TauCeti.brouwerFixedPoint_compactConvex_continuousOn`).

## Main declarations

- `CubicalKKM.unitCube`, `CubicalKKM.mem_unitCube_iff`, `CubicalKKM.isCompact_unitCube`,
  `CubicalKKM.convex_unitCube`, `CubicalKKM.unitCube_nonempty`: the unit $d$-cube $[0, 1]^d$
  and its basic topological and convex geometry.
- `CubicalKKM.vertexVec`, `CubicalKKM.IsCubeFace`, `CubicalKKM.smallestFace`: Boolean-indexed
  vertices, faces of $[0, 1]^d$, and the smallest face containing a point.
- `CubicalKKM.OppositeFaces`, `CubicalKKM.OnOppositeFaces`,
  `CubicalKKM.onOppositeFaces_iff_exists_oppositeFaces`,
  `CubicalKKM.onOppositeFaces_iff_dist_eq_one`,
  `CubicalKKM.onOppositeFaces_vertexVec_of_ne`: opposite-facet pairs and metric characterization
  under the $\ell^\infty$ metric on $\mathrm{Fin}\,d \to \mathbb{R}$.
- `CubicalKKM.IsLebesgueCover`, `CubicalKKM.lebesgue_covering_theorem`,
  `CubicalKKM.lebesgue_covering_theorem_finset`: Lebesgue's covering theorem asserting that any
  finite closed cover of $[0, 1]^d$ with no member meeting opposite faces has a point of
  multiplicity at least $d + 1$.
- `CubicalKKM.IsKKMCover`, `CubicalKKM.cubical_kkm_lemma`,
  `CubicalKKM.cubical_kkm_lemma_finset`: the cubical KKM lemma deduced via coordinatewise
  clamping, affine rescaling, and `lebesgue_covering_theorem`.
- `CubicalKKM.lebesgueCoverOneDim`, `CubicalKKM.brickWallCoverTwo`,
  `CubicalKKM.nonClosedCoverOneDim`, `CubicalKKM.singletonUnitCubeCover`,
  `CubicalKKM.degenerateKKMCover`: concrete non-vacuity, multiplicity-sharpness, and
  hypothesis-sharpness witnesses.

## References

* Jason Vander Woude, Peter Dixon, A. Pavan, Jamie Radcliffe, N. V. Vinodchandran, *Neighborhood
  Variants of the KKM Lemma, Lebesgue Covering Theorem, and Sperner's Lemma on the Cube*,
  arXiv:2306.12593 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace CubicalKKM

section UnitCubeAndVertices

/-- The unit $d$-cube $[0, 1]^d$ in $\mathrm{Fin}\,d \to \mathbb{R}$. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.Icc (0 : Fin d → ℝ) 1

/-- Unfolding identity for `unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = Set.Icc (0 : Fin d → ℝ) 1 := (rfl)

/-- Coordinatewise characterization of membership in `unitCube d`. -/
@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1 := by
  rw [unitCube_def, Set.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- Presentation of `unitCube d` as a product box `Set.pi Set.univ`. -/
theorem unitCube_eq_pi_Icc (d : ℕ) :
    unitCube d = Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
  ext x
  simp only [mem_unitCube_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]

/-- The origin belongs to `unitCube d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : Fin d → ℝ) ∈ unitCube d :=
  mem_unitCube_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The all-ones vector belongs to `unitCube d`. -/
theorem one_mem_unitCube (d : ℕ) : (1 : Fin d → ℝ) ∈ unitCube d :=
  mem_unitCube_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩

/-- The unit $d$-cube is nonempty. -/
theorem unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty :=
  ⟨0, zero_mem_unitCube d⟩

/-- The unit $d$-cube is closed. -/
theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := by
  rw [unitCube_eq_pi_Icc]
  exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- The unit $d$-cube is compact. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  rw [unitCube_eq_pi_Icc]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The unit $d$-cube is convex. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  rw [unitCube_def]
  exact convex_Icc (0 : Fin d → ℝ) 1

/-- The corner vertex of $[0, 1]^d$ associated with a Boolean label $v : \mathrm{Fin}\,d \to
\mathrm{Bool}$. -/
def vertexVec {d : ℕ} (v : Fin d → Bool) : Fin d → ℝ :=
  fun i ↦ if v i then 1 else 0

/-- Unfolding identity for `vertexVec`. -/
theorem vertexVec_def {d : ℕ} (v : Fin d → Bool) :
    vertexVec v = fun i ↦ if v i then 1 else 0 := (rfl)

/-- Coordinatewise evaluation of `vertexVec`. -/
@[simp, grind =]
theorem vertexVec_apply {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    vertexVec v i = if v i then 1 else 0 := (rfl)

/-- Every vertex `vertexVec v` lies in `unitCube d`. -/
theorem vertexVec_mem_unitCube {d : ℕ} (v : Fin d → Bool) :
    vertexVec v ∈ unitCube d :=
  mem_unitCube_iff.mpr fun i ↦ by cases hvi : v i <;> simp [hvi]

/-- The vertex embedding `vertexVec` is injective. -/
theorem vertexVec_injective {d : ℕ} : Function.Injective (@vertexVec d) := by
  intro u v huv; funext i; have hi := congrFun huv i
  cases hu : u i <;> cases hv : v i <;> simp_all

end UnitCubeAndVertices

section CubeFaces

/-- Predicate characterizing coordinate faces of the unit $d$-cube $[0, 1]^d$: products
$\prod_{i} S_i$ where each factor $S_i$ is $\{0\}$, $\{1\}$, or $[0, 1]$. -/
def IsCubeFace {d : ℕ} (F : Set (Fin d → ℝ)) : Prop :=
  ∃ S : Fin d → Set ℝ,
    (∀ i, S i = ({0} : Set ℝ) ∨ S i = ({1} : Set ℝ) ∨ S i = Set.Icc 0 1) ∧
      F = Set.pi Set.univ S

/-- Unfolding identity for `IsCubeFace`. -/
theorem isCubeFace_def {d : ℕ} (F : Set (Fin d → ℝ)) :
    IsCubeFace F = (∃ S : Fin d → Set ℝ,
      (∀ i, S i = ({0} : Set ℝ) ∨ S i = ({1} : Set ℝ) ∨ S i = Set.Icc 0 1) ∧
        F = Set.pi Set.univ S) := (rfl)

/-- Characterization of `IsCubeFace`. -/
theorem isCubeFace_iff {d : ℕ} {F : Set (Fin d → ℝ)} :
    IsCubeFace F ↔ ∃ S : Fin d → Set ℝ,
      (∀ i, S i = ({0} : Set ℝ) ∨ S i = ({1} : Set ℝ) ∨ S i = Set.Icc 0 1) ∧
        F = Set.pi Set.univ S := Iff.rfl

/-- Every cube face is contained in `unitCube d`. -/
theorem isCubeFace_subset_unitCube {d : ℕ} {F : Set (Fin d → ℝ)} (hF : IsCubeFace F) :
    F ⊆ unitCube d := by
  rcases hF with ⟨S, hS, rfl⟩
  intro x hx; refine mem_unitCube_iff.mpr fun i ↦ ?_; have hxi : x i ∈ S i := hx i trivial
  rcases hS i with h0 | h1 | hI
  · rw [h0] at hxi; rw [Set.mem_singleton_iff.mp hxi]; exact ⟨le_rfl, zero_le_one⟩
  · rw [h1] at hxi; rw [Set.mem_singleton_iff.mp hxi]; exact ⟨zero_le_one, le_rfl⟩
  · rw [hI] at hxi; exact hxi

/-- Every cube face is closed. -/
theorem isClosed_of_isCubeFace {d : ℕ} {F : Set (Fin d → ℝ)} (hF : IsCubeFace F) :
    IsClosed F := by
  rcases hF with ⟨S, hS, rfl⟩; refine isClosed_set_pi fun i _ ↦ ?_
  rcases hS i with h | h | h <;> rw [h]
  exacts [isClosed_singleton, isClosed_singleton, isClosed_Icc]

/-- Every cube face is compact. -/
theorem isCompact_of_isCubeFace {d : ℕ} {F : Set (Fin d → ℝ)} (hF : IsCubeFace F) :
    IsCompact F :=
  (isCompact_unitCube d).of_isClosed_subset
    (isClosed_of_isCubeFace hF) (isCubeFace_subset_unitCube hF)

/-- Every cube face is convex. -/
theorem convex_of_isCubeFace {d : ℕ} {F : Set (Fin d → ℝ)} (hF : IsCubeFace F) :
    Convex ℝ F := by
  rcases hF with ⟨S, hS, rfl⟩; refine convex_pi fun i _ ↦ ?_
  rcases hS i with h | h | h <;> rw [h]
  exacts [convex_singleton 0, convex_singleton 1, convex_Icc 0 1]

/-- Every cube face is nonempty. -/
theorem nonempty_of_isCubeFace {d : ℕ} {F : Set (Fin d → ℝ)} (hF : IsCubeFace F) :
    F.Nonempty := by
  classical
  rcases hF with ⟨S, hS, rfl⟩
  refine ⟨fun i ↦ if S i = {1} then 1 else 0, fun i _ ↦ ?_⟩
  rcases hS i with h0 | h1 | hI
  · have hne : S i ≠ ({1} : Set ℝ) := fun h ↦ by
      have : (0 : ℝ) ∈ ({1} : Set ℝ) := (h0.symm.trans h) ▸ Set.mem_singleton 0
      norm_num at this
    dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), h0]; exact Set.mem_singleton 0
  · dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), h1]; exact Set.mem_singleton 1
  · have hne : S i ≠ ({1} : Set ℝ) := fun h ↦ by
      have : (0 : ℝ) ∈ ({1} : Set ℝ) := (hI.symm.trans h) ▸ ⟨le_rfl, zero_le_one⟩
      norm_num at this
    dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hI]; exact ⟨le_rfl, zero_le_one⟩

/-- The entire cube `unitCube d` is a cube face. -/
theorem isCubeFace_unitCube (d : ℕ) : IsCubeFace (unitCube d) :=
  ⟨fun _ ↦ Set.Icc 0 1, fun _ ↦ Or.inr (Or.inr rfl), unitCube_eq_pi_Icc d⟩

/-- Every singleton vertex `{vertexVec v}` is a cube face. -/
theorem isCubeFace_singleton_vertex {d : ℕ} (v : Fin d → Bool) :
    IsCubeFace ({vertexVec v} : Set (Fin d → ℝ)) := by
  refine ⟨fun i ↦ if v i then {1} else {0}, fun i ↦ ?_, ?_⟩
  · cases hvi : v i <;> simp [hvi]
  · ext x; simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro rfl i; cases hvi : v i <;> simp [hvi]
    · intro hx; funext i; have hxi := hx i; cases hvi : v i <;> simp_all

/-- The zero-facet `{x ∈ unitCube d | x j = 0}` is a cube face. -/
theorem isCubeFace_facet_zero {d : ℕ} (j : Fin d) :
    IsCubeFace {x ∈ unitCube d | x j = 0} := by
  classical
  refine ⟨fun i ↦ if i = j then {0} else Set.Icc 0 1, fun i ↦ ?_, ?_⟩
  · by_cases hi : i = j <;> simp [hi]
  · ext x; simp only [Set.mem_ofPred_eq, mem_unitCube_iff, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨hx, hxj⟩ i
      by_cases hi : i = j
      · subst hi; simp [hxj]
      · simp [hi, hx i]
    · intro hx; refine ⟨fun i ↦ ?_, by simpa using hx j⟩; have hxi := hx i
      by_cases hi : i = j
      · simp only [hi, ↓reduceIte, Set.mem_singleton_iff] at hxi
        rw [hi, hxi]; exact ⟨le_rfl, zero_le_one⟩
      · simpa [hi] using hxi

/-- The one-facet `{x ∈ unitCube d | x j = 1}` is a cube face. -/
theorem isCubeFace_facet_one {d : ℕ} (j : Fin d) :
    IsCubeFace {x ∈ unitCube d | x j = 1} := by
  classical
  refine ⟨fun i ↦ if i = j then {1} else Set.Icc 0 1, fun i ↦ ?_, ?_⟩
  · by_cases hi : i = j <;> simp [hi]
  · ext x; simp only [Set.mem_ofPred_eq, mem_unitCube_iff, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨hx, hxj⟩ i
      by_cases hi : i = j
      · subst hi; simp [hxj]
      · simp [hi, hx i]
    · intro hx; refine ⟨fun i ↦ ?_, by simpa using hx j⟩; have hxi := hx i
      by_cases hi : i = j
      · simp only [hi, ↓reduceIte, Set.mem_singleton_iff] at hxi
        rw [hi, hxi]; exact ⟨zero_le_one, le_rfl⟩
      · simpa [hi] using hxi

/-- The smallest cube face containing $x \in \mathrm{Fin}\,d \to \mathbb{R}$. -/
noncomputable def smallestFace {d : ℕ} (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦ if x i = 0 then {0} else if x i = 1 then {1} else Set.Icc 0 1

/-- Unfolding identity for `smallestFace`. -/
theorem smallestFace_def {d : ℕ} (x : Fin d → ℝ) :
    smallestFace x = Set.pi Set.univ
      (fun i ↦ if x i = 0 then {0} else if x i = 1 then {1} else Set.Icc 0 1) := (rfl)

/-- Characterization of membership in `smallestFace x`. -/
@[simp, grind =]
theorem mem_smallestFace_iff {d : ℕ} {x y : Fin d → ℝ} :
    y ∈ smallestFace x ↔ (∀ i : Fin d, 0 ≤ y i ∧ y i ≤ 1) ∧
      (∀ i : Fin d, x i = 0 → y i = 0) ∧ (∀ i : Fin d, x i = 1 → y i = 1) := by
  rw [smallestFace_def]; simp only [Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro hy; refine ⟨fun i ↦ ?_, fun i hi0 ↦ ?_, fun i hi1 ↦ ?_⟩
    · have hyi := hy i
      split_ifs at hyi
      · rw [Set.mem_singleton_iff.mp hyi]; exact ⟨le_rfl, zero_le_one⟩
      · rw [Set.mem_singleton_iff.mp hyi]; exact ⟨zero_le_one, le_rfl⟩
      · exact hyi
    · have hyi := hy i; simp only [hi0, ↓reduceIte, Set.mem_singleton_iff] at hyi; exact hyi
    · have hyi := hy i
      simp only [hi1, one_ne_zero, ↓reduceIte, Set.mem_singleton_iff] at hyi; exact hyi
  · rintro ⟨hy01, hy0, hy1⟩ i
    by_cases hi0 : x i = 0
    · simp [hi0, hy0 i hi0]
    · by_cases hi1 : x i = 1
      · simp [hi1, hy1 i hi1]
      · simp [hi0, hi1, hy01 i]

/-- `smallestFace x` is a cube face for every $x$. -/
theorem isCubeFace_smallestFace {d : ℕ} (x : Fin d → ℝ) : IsCubeFace (smallestFace x) := by
  refine ⟨fun i ↦ if x i = 0 then {0} else if x i = 1 then {1} else Set.Icc 0 1,
    fun i ↦ ?_, smallestFace_def x⟩
  dsimp only; split_ifs; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

/-- Every point $x \in \mathrm{unitCube}\,d$ belongs to `smallestFace x`. -/
theorem mem_smallestFace_self {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    x ∈ smallestFace x :=
  mem_smallestFace_iff.mpr ⟨mem_unitCube_iff.mp hx, fun _ h ↦ h, fun _ h ↦ h⟩

/-- `smallestFace x` is the minimal cube face containing $x$. -/
theorem smallestFace_subset_of_mem {d : ℕ} {x : Fin d → ℝ} {F : Set (Fin d → ℝ)}
    (hF : IsCubeFace F) (hx : x ∈ F) : smallestFace x ⊆ F := by
  rcases hF with ⟨S, hS, rfl⟩; intro y hy; rw [mem_smallestFace_iff] at hy
  intro i _; have hxi : x i ∈ S i := hx i trivial
  rcases hS i with h0 | h1 | hI
  · rw [h0] at hxi ⊢; exact Set.mem_singleton_iff.mpr (hy.2.1 i (Set.mem_singleton_iff.mp hxi))
  · rw [h1] at hxi ⊢; exact Set.mem_singleton_iff.mpr (hy.2.2 i (Set.mem_singleton_iff.mp hxi))
  · rw [hI]; exact hy.1 i

/-- Characterization of which vertices lie in `smallestFace x`. -/
theorem vertexVec_mem_smallestFace_iff {d : ℕ} {x : Fin d → ℝ} {v : Fin d → Bool} :
    vertexVec v ∈ smallestFace x ↔
      ∀ i : Fin d, (x i = 0 → v i = false) ∧ (x i = 1 → v i = true) := by
  rw [mem_smallestFace_iff]
  constructor
  · rintro ⟨_, h0, h1⟩ i; refine ⟨fun hi0 ↦ ?_, fun hi1 ↦ ?_⟩
    · have hv := h0 i hi0; cases hvi : v i <;> simp_all
    · have hv := h1 i hi1; cases hvi : v i <;> simp_all
  · intro hv
    refine ⟨mem_unitCube_iff.mp (vertexVec_mem_unitCube v), fun i hi0 ↦ ?_, fun i hi1 ↦ ?_⟩
    · simp [(hv i).1 hi0]
    · simp [(hv i).2 hi1]

end CubeFaces

section OppositeFaces

/-- Two subsets $F, F' \subseteq \mathrm{Fin}\,d \to \mathbb{R}$ are opposite faces of
$[0, 1]^d$ if they are the zero-facet and one-facet along some coordinate $i$. -/
def OppositeFaces {d : ℕ} (F F' : Set (Fin d → ℝ)) : Prop :=
  ∃ i : Fin d,
    (F = {x ∈ unitCube d | x i = 0} ∧ F' = {x ∈ unitCube d | x i = 1}) ∨
    (F = {x ∈ unitCube d | x i = 1} ∧ F' = {x ∈ unitCube d | x i = 0})

/-- Unfolding identity for `OppositeFaces`. -/
theorem oppositeFaces_def {d : ℕ} (F F' : Set (Fin d → ℝ)) :
    OppositeFaces F F' = (∃ i : Fin d,
      (F = {x ∈ unitCube d | x i = 0} ∧ F' = {x ∈ unitCube d | x i = 1}) ∨
      (F = {x ∈ unitCube d | x i = 1} ∧ F' = {x ∈ unitCube d | x i = 0})) := (rfl)

/-- Characterization of `OppositeFaces`. -/
theorem oppositeFaces_iff {d : ℕ} {F F' : Set (Fin d → ℝ)} :
    OppositeFaces F F' ↔ ∃ i : Fin d,
      (F = {x ∈ unitCube d | x i = 0} ∧ F' = {x ∈ unitCube d | x i = 1}) ∨
      (F = {x ∈ unitCube d | x i = 1} ∧ F' = {x ∈ unitCube d | x i = 0}) := Iff.rfl

/-- `OppositeFaces` is symmetric. -/
theorem oppositeFaces_symm {d : ℕ} {F F' : Set (Fin d → ℝ)} (h : OppositeFaces F F') :
    OppositeFaces F' F := by
  rw [oppositeFaces_iff] at h ⊢
  rcases h with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩

/-- The zero-facet and one-facet in coordinate $i$ are opposite faces. -/
theorem oppositeFaces_facet_zero_facet_one {d : ℕ} (i : Fin d) :
    OppositeFaces {x ∈ unitCube d | x i = 0} {x ∈ unitCube d | x i = 1} :=
  ⟨i, Or.inl ⟨rfl, rfl⟩⟩

/-- The left member of an opposite-face pair is a cube face. -/
theorem isCubeFace_of_oppositeFaces_left {d : ℕ} {F F' : Set (Fin d → ℝ)}
    (h : OppositeFaces F F') : IsCubeFace F := by
  rw [oppositeFaces_iff] at h
  rcases h with ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
  · exact isCubeFace_facet_zero i
  · exact isCubeFace_facet_one i

/-- The right member of an opposite-face pair is a cube face. -/
theorem isCubeFace_of_oppositeFaces_right {d : ℕ} {F F' : Set (Fin d → ℝ)}
    (h : OppositeFaces F F') : IsCubeFace F' :=
  isCubeFace_of_oppositeFaces_left (oppositeFaces_symm h)

/-- Opposite faces are disjoint. -/
theorem disjoint_of_oppositeFaces {d : ℕ} {F F' : Set (Fin d → ℝ)} (h : OppositeFaces F F') :
    Disjoint F F' := by
  rw [oppositeFaces_iff] at h; rw [Set.disjoint_left]
  rintro x hxF hxF'
  rcases h with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> linarith [hxF.2, hxF'.2]

/-- Two points $x, y \in [0, 1]^d$ lie on opposite faces if some coordinate $i$ takes the
extremal values $0$ and $1$ at $x$ and $y$. -/
def OnOppositeFaces {d : ℕ} (x y : Fin d → ℝ) : Prop :=
  x ∈ unitCube d ∧ y ∈ unitCube d ∧
    ∃ i : Fin d, (x i = 0 ∧ y i = 1) ∨ (x i = 1 ∧ y i = 0)

/-- Unfolding identity for `OnOppositeFaces`. -/
theorem onOppositeFaces_def {d : ℕ} (x y : Fin d → ℝ) :
    OnOppositeFaces x y =
      (x ∈ unitCube d ∧ y ∈ unitCube d ∧
        ∃ i : Fin d, (x i = 0 ∧ y i = 1) ∨ (x i = 1 ∧ y i = 0)) := (rfl)

/-- Characterization of `OnOppositeFaces`. -/
theorem onOppositeFaces_iff {d : ℕ} {x y : Fin d → ℝ} :
    OnOppositeFaces x y ↔
      x ∈ unitCube d ∧ y ∈ unitCube d ∧
        ∃ i : Fin d, (x i = 0 ∧ y i = 1) ∨ (x i = 1 ∧ y i = 0) :=
  Iff.rfl

/-- `OnOppositeFaces` is symmetric. -/
theorem onOppositeFaces_symm {d : ℕ} {x y : Fin d → ℝ} (h : OnOppositeFaces x y) :
    OnOppositeFaces y x := by
  rw [onOppositeFaces_iff] at h ⊢
  rcases h with ⟨hx, hy, i, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩
  · exact ⟨hy, hx, i, Or.inr ⟨h1, h0⟩⟩
  · exact ⟨hy, hx, i, Or.inl ⟨h0, h1⟩⟩

/-- Two points lie on opposite faces if and only if they belong to a pair of `OppositeFaces`. -/
theorem onOppositeFaces_iff_exists_oppositeFaces {d : ℕ} {x y : Fin d → ℝ} :
    OnOppositeFaces x y ↔ ∃ F F', OppositeFaces F F' ∧ x ∈ F ∧ y ∈ F' := by
  rw [onOppositeFaces_iff]
  constructor
  · rintro ⟨hx, hy, i, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩
    · exact ⟨{z ∈ unitCube d | z i = 0}, {z ∈ unitCube d | z i = 1},
        ⟨i, Or.inl ⟨rfl, rfl⟩⟩, ⟨hx, h0⟩, ⟨hy, h1⟩⟩
    · exact ⟨{z ∈ unitCube d | z i = 1}, {z ∈ unitCube d | z i = 0},
        ⟨i, Or.inr ⟨rfl, rfl⟩⟩, ⟨hx, h1⟩, ⟨hy, h0⟩⟩
  · rintro ⟨F, F', hOpp, hx, hy⟩
    rw [oppositeFaces_iff] at hOpp
    rcases hOpp with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hx.1, hy.1, i, Or.inl ⟨hx.2, hy.2⟩⟩
    · exact ⟨hx.1, hy.1, i, Or.inr ⟨hx.2, hy.2⟩⟩

/-- Any two points in `unitCube d` are at $\ell^\infty$-distance at most $1$. -/
theorem dist_le_one_of_mem_unitCube {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) : dist x y ≤ 1 := by
  rw [dist_pi_le_iff zero_le_one]; intro i; rw [Real.dist_eq, abs_le]
  have hxi := mem_unitCube_iff.mp hx i; have hyi := mem_unitCube_iff.mp hy i
  constructor <;> linarith

/-- Two points on opposite faces of `unitCube d` have $\ell^\infty$-distance $1$. -/
theorem dist_eq_one_of_onOppositeFaces {d : ℕ} {x y : Fin d → ℝ}
    (h : OnOppositeFaces x y) : dist x y = 1 := by
  rw [onOppositeFaces_iff] at h
  rcases h with ⟨hx, hy, i, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩ <;>
    refine le_antisymm (dist_le_one_of_mem_unitCube hx hy) ?_
  · have hle := dist_le_pi_dist x y i
    have hd : dist (x i) (y i) = 1 := by rw [h0, h1, Real.dist_eq]; norm_num
    linarith
  · have hle := dist_le_pi_dist x y i
    have hd : dist (x i) (y i) = 1 := by rw [h1, h0, Real.dist_eq]; norm_num
    linarith

/-- Under the $\ell^\infty$ metric on `Fin d → ℝ`, two points $x, y \in \mathrm{unitCube}\,d$
lie on opposite faces if and only if $\mathrm{dist}(x, y) = 1$. -/
theorem onOppositeFaces_iff_dist_eq_one {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    OnOppositeFaces x y ↔ dist x y = 1 := by
  constructor
  · exact dist_eq_one_of_onOppositeFaces
  · intro hdist
    by_cases hd0 : d = 0
    · subst hd0; have hxy : x = y := Subsingleton.elim x y; subst hxy
      rw [dist_self] at hdist; norm_num at hdist
    · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd0)
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
      have hsup : dist x y = Finset.univ.sup' hne (fun i : Fin d ↦ dist (x i) (y i)) := by
        refine le_antisymm ?_ (Finset.sup'_le hne _ fun i _ ↦ dist_le_pi_dist x y i)
        rw [dist_pi_le_iff']
        exact fun i ↦ Finset.le_sup' (fun j ↦ dist (x j) (y j)) (Finset.mem_univ i)
      rw [hsup] at hdist
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin d ↦ dist (x i) (y i))
      have hdi : dist (x i) (y i) = 1 := hi.symm.trans hdist
      rw [Real.dist_eq] at hdi
      have hxi := mem_unitCube_iff.mp hx i; have hyi := mem_unitCube_iff.mp hy i
      refine ⟨hx, hy, i, ?_⟩
      rcases abs_cases (x i - y i) with ⟨hval, _⟩ | ⟨hval, _⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩

/-- Distinct Boolean-labeled vertices lie on opposite faces if and only if their labels
differ. -/
theorem onOppositeFaces_vertexVec_iff {d : ℕ} {u v : Fin d → Bool} :
    OnOppositeFaces (vertexVec u) (vertexVec v) ↔ u ≠ v := by
  rw [onOppositeFaces_iff]
  constructor
  · rintro ⟨_, _, i, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩ huv <;> subst huv <;> linarith
  · intro huv
    have hex : ∃ i : Fin d, u i ≠ v i := by by_contra h; push Not at h; exact huv (funext h)
    rcases hex with ⟨i, hi⟩
    refine ⟨vertexVec_mem_unitCube u, vertexVec_mem_unitCube v, i, ?_⟩
    cases hu : u i <;> cases hv : v i
    · exact absurd (hu.trans hv.symm) hi
    · exact Or.inl ⟨by simp [hu], by simp [hv]⟩
    · exact Or.inr ⟨by simp [hu], by simp [hv]⟩
    · exact absurd (hu.trans hv.symm) hi

/-- Distinct vertices `vertexVec u` and `vertexVec v` lie on opposite faces. -/
theorem onOppositeFaces_vertexVec_of_ne {d : ℕ} {u v : Fin d → Bool} (huv : u ≠ v) :
    OnOppositeFaces (vertexVec u) (vertexVec v) :=
  onOppositeFaces_vertexVec_iff.mpr huv

end OppositeFaces

section Covers

/-- A *Lebesgue cover* of $[0, 1]^d$ is a family of closed sets covering $[0, 1]^d$ such
that no single member contains two points on opposite faces. -/
def IsLebesgueCover {d : ℕ} {ι : Type*} (C : ι → Set (Fin d → ℝ)) : Prop :=
  (∀ i, IsClosed (C i)) ∧ unitCube d ⊆ ⋃ i, C i ∧
    ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ¬ OnOppositeFaces x y

/-- Unfolding identity for `IsLebesgueCover`. -/
theorem isLebesgueCover_def {d : ℕ} {ι : Type*} (C : ι → Set (Fin d → ℝ)) :
    IsLebesgueCover C = ((∀ i, IsClosed (C i)) ∧ unitCube d ⊆ ⋃ i, C i ∧
      ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ¬ OnOppositeFaces x y) := (rfl)

/-- Characterization of `IsLebesgueCover`. -/
theorem isLebesgueCover_iff {d : ℕ} {ι : Type*} {C : ι → Set (Fin d → ℝ)} :
    IsLebesgueCover C ↔ (∀ i, IsClosed (C i)) ∧ unitCube d ⊆ ⋃ i, C i ∧
      ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ¬ OnOppositeFaces x y := Iff.rfl

/-- A *cubical KKM cover* of $[0, 1]^d$ is a family of closed sets indexed by Boolean vertices
$v : \mathrm{Fin}\,d \to \mathrm{Bool}$ such that every cube face $F$ is covered by the sets
associated with vertices lying in $F$. -/
def IsKKMCover {d : ℕ} (C : (Fin d → Bool) → Set (Fin d → ℝ)) : Prop :=
  (∀ v, IsClosed (C v)) ∧
    ∀ F : Set (Fin d → ℝ), IsCubeFace F → F ⊆ ⋃ v ∈ {v : Fin d → Bool | vertexVec v ∈ F}, C v

/-- Unfolding identity for `IsKKMCover`. -/
theorem isKKMCover_def {d : ℕ} (C : (Fin d → Bool) → Set (Fin d → ℝ)) :
    IsKKMCover C = ((∀ v, IsClosed (C v)) ∧ ∀ F : Set (Fin d → ℝ), IsCubeFace F →
      F ⊆ ⋃ v ∈ {v : Fin d → Bool | vertexVec v ∈ F}, C v) := (rfl)

/-- Characterization of `IsKKMCover`. -/
theorem isKKMCover_iff {d : ℕ} {C : (Fin d → Bool) → Set (Fin d → ℝ)} :
    IsKKMCover C ↔ (∀ v, IsClosed (C v)) ∧ ∀ F : Set (Fin d → ℝ), IsCubeFace F →
      F ⊆ ⋃ v ∈ {v : Fin d → Bool | vertexVec v ∈ F}, C v := Iff.rfl

end Covers

section LebesgueCoveringTheorem

private lemma continuous_sup'_of_continuous {E α : Type*} [TopologicalSpace E]
    {s : Finset α} (hs : s.Nonempty) {f : α → E → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hsub : ∀ i ∈ t, Continuous (f i) := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hmem : a ∈ Finset.cons a t ha := Finset.mem_cons_self a t
    have heq : (fun x ↦ (Finset.cons a t ha).sup' (Finset.cons_nonempty ha)
          (fun i ↦ f i x)) = fun x ↦ max (f a x) (t.sup' ht fun i ↦ f i x) := by
      ext x; exact Finset.sup'_cons (H := ht) (f := fun i ↦ f i x)
    rw [heq]
    exact (hf a hmem).max (ih hsub)

private lemma continuousOn_sum_finset {X α E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {s : Finset α} {f : α → X → E} {S : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have hadd : ContinuousOn (fun x ↦ f a x + ∑ i ∈ t, f i x) S :=
      (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using hadd

private lemma exists_pos_min_on_compact {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {f : E → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ x ∈ K, 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ f x := by
  obtain ⟨x₀, hx₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne hf_cont.continuousOn
  exact ⟨f x₀, hf_pos x₀ hx₀, fun x hx ↦ hmin hx⟩

private lemma exists_pos_delta_for_lebesgue_cover {d : ℕ} [Nonempty (Fin d)]
    {I₀ : Type*} [Finite I₀] [Nonempty I₀]
    (D : I₀ → Set (Fin d → ℝ))
    (hD_closed : ∀ i, IsClosed (D i))
    (hD_ne : ∀ i, (D i).Nonempty)
    (hD_small : ∀ x ∈ unitCube d,
      ∀ s : Finset I₀, s.card = d + 1 → ∃ i ∈ s, x ∉ D i) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ s : Finset I₀, (hs : s.Nonempty) → s.card = d + 1 →
        ∀ x ∈ unitCube d, δ ≤ s.sup' hs (fun i ↦ Metric.infDist x (D i))) ∧
      (∀ i : I₀, ∀ j : Fin d, Disjoint (D i) {x ∈ unitCube d | x j = 0} →
        ∀ x ∈ {x ∈ unitCube d | x j = 0}, δ ≤ Metric.infDist x (D i)) ∧
      (∀ i : I₀, ∀ j : Fin d, Disjoint (D i) {x ∈ unitCube d | x j = 1} →
        ∀ x ∈ {x ∈ unitCube d | x j = 1}, δ ≤ Metric.infDist x (D i)) := by
  classical
  have : Fintype I₀ := Fintype.ofFinite I₀
  have h_sup : ∀ s : Finset I₀, ∃ m > 0, ∀ (hs : s.Nonempty), s.card = d + 1 →
      ∀ x ∈ unitCube d, m ≤ s.sup' hs (fun i ↦ Metric.infDist x (D i)) := by
    intro s
    by_cases hsc : s.card = d + 1
    · have hs : s.Nonempty := Finset.card_pos.mp (by omega)
      have hf_cont : Continuous (fun x ↦ s.sup' hs (fun i ↦ Metric.infDist x (D i))) :=
        continuous_sup'_of_continuous hs fun i _ ↦ Metric.continuous_infDist_pt (s := D i)
      have hf_pos : ∀ x ∈ unitCube d, 0 < s.sup' hs (fun i ↦ Metric.infDist x (D i)) := by
        intro x hx
        obtain ⟨i, his, hi_not⟩ := hD_small x hx s hsc
        have hi_pos : 0 < Metric.infDist x (D i) := by
          rw [← Metric.infDist_pos_iff_notMem_closure (hD_ne i), (hD_closed i).closure_eq]
          exact hi_not
        exact lt_of_lt_of_le hi_pos (Finset.le_sup' (fun k ↦ Metric.infDist x (D k)) his)
      obtain ⟨m, hm_pos, hm_le⟩ :=
        exists_pos_min_on_compact (isCompact_unitCube d) (unitCube_nonempty d) hf_cont hf_pos
      exact ⟨m, hm_pos, fun _ _ x hx ↦ hm_le x hx⟩
    · exact ⟨1, zero_lt_one, fun _ hbad ↦ absurd hbad hsc⟩
  have h_fac : ∀ (b : ℝ) (hb : b = 0 ∨ b = 1) (i : I₀) (j : Fin d), ∃ m > 0,
      Disjoint (D i) {x ∈ unitCube d | x j = b} →
        ∀ x ∈ {x ∈ unitCube d | x j = b}, m ≤ Metric.infDist x (D i) := by
    intro b hb i j
    by_cases hdisj : Disjoint (D i) {x ∈ unitCube d | x j = b}
    · have hface : IsCubeFace {x ∈ unitCube d | x j = b} := by
        rcases hb with rfl | rfl
        · exact isCubeFace_facet_zero j
        · exact isCubeFace_facet_one j
      have hf_pos : ∀ x ∈ {x ∈ unitCube d | x j = b}, 0 < Metric.infDist x (D i) := by
        intro x hx
        rw [← Metric.infDist_pos_iff_notMem_closure (hD_ne i), (hD_closed i).closure_eq]
        exact fun hxi ↦ Set.disjoint_left.mp hdisj hxi hx
      obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_min_on_compact
        (isCompact_of_isCubeFace hface) (nonempty_of_isCubeFace hface)
        (Metric.continuous_infDist_pt (s := D i)) hf_pos
      exact ⟨m, hm_pos, fun _ x hx ↦ hm_le x hx⟩
    · exact ⟨1, zero_lt_one, fun hbad ↦ absurd hbad hdisj⟩
  choose m_sup hm_sup_pos hm_sup_le using h_sup
  choose m_fac0 hm_fac0_pos hm_fac0_le using h_fac 0 (Or.inl rfl)
  choose m_fac1 hm_fac1_pos hm_fac1_le using h_fac 1 (Or.inr rfl)
  let δ₀ := (Finset.univ : Finset (Finset I₀)).inf' Finset.univ_nonempty m_sup
  let δ₁ := (Finset.univ : Finset (I₀ × Fin d)).inf' Finset.univ_nonempty (fun p ↦ m_fac0 p.1 p.2)
  let δ₂ := (Finset.univ : Finset (I₀ × Fin d)).inf' Finset.univ_nonempty (fun p ↦ m_fac1 p.1 p.2)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hm_sup_pos s
  have hδ₁_pos : 0 < δ₁ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hm_fac0_pos p.1 p.2
  have hδ₂_pos : 0 < δ₂ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hm_fac1_pos p.1 p.2
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀_pos (lt_min hδ₁_pos hδ₂_pos),
    fun s hs hsc x hx ↦ le_trans (min_le_left _ _)
      (le_trans (Finset.inf'_le m_sup (Finset.mem_univ s)) (hm_sup_le s hs hsc x hx)),
    fun i j hdisj x hx ↦ le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
      (le_trans (Finset.inf'_le (fun p : I₀ × Fin d ↦ m_fac0 p.1 p.2) (Finset.mem_univ (i, j)))
        (hm_fac0_le i j hdisj x hx))),
    fun i j hdisj x hx ↦ le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (Finset.inf'_le (fun p : I₀ × Fin d ↦ m_fac1 p.1 p.2) (Finset.mem_univ (i, j)))
        (hm_fac1_le i j hdisj x hx)))⟩

/-- **Lebesgue Covering Theorem**: if $\{C_i\}_{i \in \iota}$ is a finite Lebesgue cover of
$[0, 1]^d$, then some point $p \in [0, 1]^d$ belongs to at least $d + 1$ members $C_i$. -/
theorem lebesgue_covering_theorem {d : ℕ} {ι : Type*} [Finite ι]
    {C : ι → Set (Fin d → ℝ)} (hC : IsLebesgueCover C) :
    ∃ p ∈ unitCube d, d + 1 ≤ {i : ι | p ∈ C i}.encard := by
  classical
  rw [isLebesgueCover_iff] at hC
  rcases hC with ⟨hC_closed, hC_cov, hC_opp⟩
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hC_cov (zero_mem_unitCube 0))
    exact ⟨0, zero_mem_unitCube 0, Order.one_le_iff_pos.mpr (Set.encard_pos.mpr ⟨i₀, hi₀⟩)⟩
  · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
    by_contra h_contra
    push Not at h_contra
    let I₀ := {i : ι // (C i ∩ unitCube d).Nonempty}
    have : Fintype I₀ := Fintype.ofFinite I₀
    let D : I₀ → Set (Fin d → ℝ) := fun i ↦ C i.val ∩ unitCube d
    have hD_closed : ∀ i, IsClosed (D i) := fun i ↦ (hC_closed i.val).inter (isClosed_unitCube d)
    have hD_ne : ∀ i, (D i).Nonempty := fun i ↦ i.property
    obtain ⟨i_init, hi_init⟩ := Set.mem_iUnion.mp (hC_cov (zero_mem_unitCube d))
    have : Nonempty I₀ := ⟨⟨i_init, 0, hi_init, zero_mem_unitCube d⟩⟩
    have hD_cov : ∀ x ∈ unitCube d, ∃ i : I₀, x ∈ D i := fun x hx ↦
      let ⟨i, hi⟩ := Set.mem_iUnion.mp (hC_cov hx); ⟨⟨i, x, hi, hx⟩, hi, hx⟩
    have hD_small : ∀ x ∈ unitCube d,
        ∀ s : Finset I₀, s.card = d + 1 → ∃ i ∈ s, x ∉ D i := by
      intro x hx s hsc
      by_contra hall; push Not at hall
      have hsub : ((s.image Subtype.val : Finset ι) : Set ι) ⊆ {i : ι | x ∈ C i} := by
        intro i hi
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        exact (hall j hj).1
      have heq_card : (s.image Subtype.val).card = d + 1 := by
        rw [Finset.card_image_of_injective s Subtype.val_injective, hsc]
      have hle : ((d + 1 : ℕ) : ℕ∞) ≤ {i : ι | x ∈ C i}.encard := by
        calc
          ((d + 1 : ℕ) : ℕ∞) = ((s.image Subtype.val).card : ℕ∞) := by rw [heq_card]
          _ = ((s.image Subtype.val : Finset ι) : Set ι).encard := by
            rw [Set.encard_coe_eq_coe_finsetCard]
          _ ≤ {i : ι | x ∈ C i}.encard := Set.encard_le_encard hsub
      exact not_le_of_gt (h_contra x hx) (by simpa using hle)
    obtain ⟨δ, hδ_pos, hδ_sup, hδ_fac0, hδ_fac1⟩ :=
      exists_pos_delta_for_lebesgue_cover D hD_closed hD_ne hD_small
    let num : I₀ → (Fin d → ℝ) → ℝ := fun i x ↦ max 0 (δ - Metric.infDist x (D i))
    let denom : (Fin d → ℝ) → ℝ := fun x ↦ ∑ m : I₀, num m x
    let lam : I₀ → (Fin d → ℝ) → ℝ := fun i x ↦ num i x / denom x
    have hnum_cont : ∀ i, Continuous (num i) := fun i ↦
      continuous_const.max (continuous_const.sub (Metric.continuous_infDist_pt (s := D i)))
    have hnum_nn : ∀ i x, 0 ≤ num i x := fun _ _ ↦ le_max_left 0 _
    have hdenom_cont : ContinuousOn denom (unitCube d) :=
      continuousOn_sum_finset fun i _ ↦ (hnum_cont i).continuousOn
    have hdenom_pos : ∀ x ∈ unitCube d, δ ≤ denom x := by
      intro x hx
      obtain ⟨i₀, hi₀⟩ := hD_cov x hx
      have hval : num i₀ x = δ := by simp [num, Metric.infDist_zero_of_mem hi₀, hδ_pos.le]
      rw [← hval]
      exact Finset.single_le_sum (fun m _ ↦ hnum_nn m x) (Finset.mem_univ i₀)
    have hlam_cont : ∀ i, ContinuousOn (lam i) (unitCube d) := fun i ↦
      (hnum_cont i).continuousOn.div hdenom_cont
        fun x hx ↦ ne_of_gt (lt_of_lt_of_le hδ_pos (hdenom_pos x hx))
    have hlam_nn : ∀ x ∈ unitCube d, ∀ i, 0 ≤ lam i x := fun x hx i ↦
      div_nonneg (hnum_nn i x) (le_trans hδ_pos.le (hdenom_pos x hx))
    have hlam_sum : ∀ x ∈ unitCube d, ∑ i : I₀, lam i x = 1 := fun x hx ↦ by
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt (lt_of_lt_of_le hδ_pos (hdenom_pos x hx)))
    have hlam_pos_imp : ∀ x ∈ unitCube d, ∀ i, 0 < lam i x → Metric.infDist x (D i) < δ := by
      intro x hx i hpos
      have hnpos := (div_pos_iff_of_pos_right (lt_of_lt_of_le hδ_pos (hdenom_pos x hx))).mp hpos
      have hmax : 0 < δ - Metric.infDist x (D i) := by simpa [num] using hnpos
      linarith
    have hsupp_card : ∀ x ∈ unitCube d,
        (Finset.univ.filter (fun i : I₀ ↦ 0 < lam i x)).card ≤ d := by
      intro x hx
      by_contra hbig
      obtain ⟨s, hs_sub, hsc⟩ := Finset.exists_subset_card_eq (by omega :
        d + 1 ≤ (Finset.univ.filter (fun i : I₀ ↦ 0 < lam i x)).card)
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
      have hlt : s.sup' hs_ne (fun i ↦ Metric.infDist x (D i)) < δ :=
        (Finset.sup'_lt_iff hs_ne).mpr fun i his ↦
          hlam_pos_imp x hx i (Finset.mem_filter.mp (hs_sub his)).2
      exact not_le_of_gt hlt (hδ_sup s hs_ne hsc x hx)
    let w : I₀ → Fin d → ℝ := fun i j ↦
      if (D i ∩ {x ∈ unitCube d | x j = 0}).Nonempty then 0
      else if (D i ∩ {x ∈ unitCube d | x j = 1}).Nonempty then 1
      else 1 / 2
    have hw_mem : ∀ i, w i ∈ unitCube d := fun i ↦ mem_unitCube_iff.mpr fun j ↦ by
      dsimp only [w]; split_ifs <;> norm_num
    let g : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ ∑ i : I₀, lam i x • w i
    have hg_cont : ContinuousOn g (unitCube d) :=
      continuousOn_sum_finset fun i _ ↦ (hlam_cont i).smul continuousOn_const
    have hg_maps : Set.MapsTo g (unitCube d) (unitCube d) := fun x hx ↦
      (convex_unitCube d).sum_mem (fun i _ ↦ hlam_nn x hx i) (hlam_sum x hx) (fun i _ ↦ hw_mem i)
    have hg_fac0 : ∀ x ∈ unitCube d, ∀ j : Fin d, x j = 0 → g x j = 0 := by
      intro x hx j hxj
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hpos : 0 < lam i x
      · have hndisj : ¬ Disjoint (D i) {z ∈ unitCube d | z j = 0} := fun hdisj ↦
          not_le_of_gt (hlam_pos_imp x hx i hpos) (hδ_fac0 i j hdisj x ⟨hx, hxj⟩)
        rw [Set.not_disjoint_iff_nonempty_inter] at hndisj
        have hwij : w i j = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hndisj h
        rw [hwij, mul_zero]
      · rw [le_antisymm (not_lt.mp hpos) (hlam_nn x hx i), zero_mul]
    have hg_fac1 : ∀ x ∈ unitCube d, ∀ j : Fin d, x j = 1 → g x j = 1 := by
      intro x hx j hxj
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ i : I₀, lam i x * w i j = lam i x := by
        intro i
        by_cases hpos : 0 < lam i x
        · have hndisj1 : ¬ Disjoint (D i) {z ∈ unitCube d | z j = 1} := fun hdisj ↦
            not_le_of_gt (hlam_pos_imp x hx i hpos) (hδ_fac1 i j hdisj x ⟨hx, hxj⟩)
          rw [Set.not_disjoint_iff_nonempty_inter] at hndisj1
          have hdisj0 : ¬ (D i ∩ {z ∈ unitCube d | z j = 0}).Nonempty := by
            rintro ⟨a, haD, ha_cube, haj⟩
            obtain ⟨b, hbD, hb_cube, hbj⟩ := hndisj1
            exact hC_opp i.val a haD.1 b hbD.1 ⟨ha_cube, hb_cube, j, Or.inl ⟨haj, hbj⟩⟩
          have hwij : w i j = 1 := by
            dsimp only [w]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdisj0,
              ite_eq_left_iff.mpr fun h ↦ absurd hndisj1 h]
          rw [hwij, mul_one]
        · rw [le_antisymm (not_lt.mp hpos) (hlam_nn x hx i), zero_mul]
      simp_rw [hterm]; exact hlam_sum x hx
    have hg_sub_union :
        g '' unitCube d ⊆
          ⋃ s ∈ {s : Finset I₀ | s.card ≤ d},
            (affineSpan ℝ (s.image w : Set (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
      rintro _ ⟨x, hx, rfl⟩
      let s : Finset I₀ := Finset.univ.filter (fun i : I₀ ↦ 0 < lam i x)
      refine Set.mem_iUnion₂.mpr ⟨s, hsupp_card x hx, ?_⟩
      have hg_aff :
          g x = (Finset.univ : Finset I₀).affineCombination ℝ w (fun i ↦ lam i x) :=
        (Finset.affineCombination_eq_linear_combination
          Finset.univ w (fun i ↦ lam i x) (hlam_sum x hx)).symm
      rw [hg_aff]
      have himg : (s.image w : Set (Fin d → ℝ)) = w '' (s : Set I₀) := by simp
      rw [himg]
      refine affineCombination_mem_affineSpan_image (hlam_sum x hx) (fun i _ hi ↦ ?_) w
      have hnot : ¬ (0 < lam i x) := by simpa [s] using hi
      exact le_antisymm (not_lt.mp hnot) (hlam_nn x hx i)
    have hvol_zero : MeasureTheory.volume (g '' unitCube d) = 0 := by
      have : Nontrivial (Fin d → ℝ) :=
        Module.nontrivial_of_finrank_pos (by rw [Module.finrank_fin_fun]; exact hd_pos)
      refine MeasureTheory.measure_mono_null hg_sub_union ?_
      refine (MeasureTheory.measure_biUnion_null_iff (Set.to_countable _)).mpr fun s hs ↦ ?_
      have himg : (s.image w : Set (Fin d → ℝ)) = w '' (s : Set I₀) := by simp
      rw [himg]
      refine MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume _
        (affineSpan_image_ne_top_of_encard_le_finrank ℝ ?_ w)
      rw [Set.encard_coe_eq_coe_finsetCard, Module.finrank_fin_fun]
      exact Nat.cast_le.mpr hs
    let openBox : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1
    have hvol_box : MeasureTheory.volume openBox = 1 := by simp [openBox, Real.volume_pi_Ioo]
    have hex_y₀ : ∃ y₀ ∈ openBox, y₀ ∉ g '' unitCube d := by
      by_contra hsub; push Not at hsub
      have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
      rw [hvol_box, hvol_zero] at hle
      exact one_ne_zero (le_antisymm hle bot_le)
    obtain ⟨y₀, hy₀_box, hy₀_not⟩ := hex_y₀
    have hy₀_Ioo : ∀ j : Fin d, 0 < y₀ j ∧ y₀ j < 1 := fun j ↦ hy₀_box j trivial
    let α : (Fin d → ℝ) → ℝ := fun z ↦
      Finset.univ.sup' Finset.univ_nonempty
        (fun j ↦ max ((z j - y₀ j) / (1 - y₀ j)) ((y₀ j - z j) / y₀ j))
    have hα_cont : Continuous α :=
      continuous_sup'_of_continuous Finset.univ_nonempty fun j _ ↦
        (((continuous_apply j).sub continuous_const).div_const _).max
          ((continuous_const.sub (continuous_apply j)).div_const _)
    have hα_pos : ∀ z : Fin d → ℝ, z ≠ y₀ → 0 < α z := by
      intro z hne
      have hexj : ∃ j : Fin d, z j ≠ y₀ j := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨j, hj⟩ := hexj
      have hterm_pos : 0 < max ((z j - y₀ j) / (1 - y₀ j)) ((y₀ j - z j) / y₀ j) := by
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · exact lt_max_of_lt_right (div_pos (sub_pos.mpr hlt) (hy₀_Ioo j).1)
        · exact lt_max_of_lt_left (div_pos (sub_pos.mpr hgt) (sub_pos.mpr (hy₀_Ioo j).2))
      exact lt_of_lt_of_le hterm_pos
        (Finset.le_sup' (fun k ↦ max ((z k - y₀ k) / (1 - y₀ k)) ((y₀ k - z k) / y₀ k))
          (Finset.mem_univ j))
    have hα_le_one : ∀ z ∈ unitCube d, α z ≤ 1 := by
      intro z hz
      refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ max_le ?_ ?_
      · rw [div_le_one (sub_pos.mpr (hy₀_Ioo j).2)]; linarith [(mem_unitCube_iff.mp hz j).2]
      · rw [div_le_one (hy₀_Ioo j).1]; linarith [(mem_unitCube_iff.mp hz j).1]
    let r : (Fin d → ℝ) → (Fin d → ℝ) := fun z ↦ y₀ + (α z)⁻¹ • (z - y₀)
    have hr_cont : ContinuousOn r {z | α z ≠ 0} :=
      continuousOn_const.add
        ((hα_cont.continuousOn.inv₀ fun _ hz ↦ hz).smul (continuousOn_id.sub continuousOn_const))
    have hr_mem : ∀ z : Fin d → ℝ, 0 < α z → r z ∈ unitCube d := by
      intro z hpos
      refine mem_unitCube_iff.mpr fun j ↦ ?_
      have hj0 := (hy₀_Ioo j).1
      have hj1 : 0 < 1 - y₀ j := sub_pos.mpr (hy₀_Ioo j).2
      have hle : max ((z j - y₀ j) / (1 - y₀ j)) ((y₀ j - z j) / y₀ j) ≤ α z :=
        Finset.le_sup' (fun k ↦ max ((z k - y₀ k) / (1 - y₀ k)) ((y₀ k - z k) / y₀ k))
          (Finset.mem_univ j)
      have hbd1 := (div_le_iff₀ hj1).mp (le_trans (le_max_left _ _) hle)
      have hbd2 := (div_le_iff₀ hj0).mp (le_trans (le_max_right _ _) hle)
      change 0 ≤ y₀ j + (α z)⁻¹ * (z j - y₀ j) ∧ y₀ j + (α z)⁻¹ * (z j - y₀ j) ≤ 1
      constructor
      · have h1 := mul_le_mul_of_nonneg_left hbd2 (inv_nonneg.mpr hpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h1; linarith
      · have h2 := mul_le_mul_of_nonneg_left hbd1 (inv_nonneg.mpr hpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h2; linarith
    have hr_bdry : ∀ z : Fin d → ℝ, 0 < α z → ∃ j : Fin d, r z j = 0 ∨ r z j = 1 := by
      intro z hpos
      obtain ⟨j, -, hj_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun k ↦ max ((z k - y₀ k) / (1 - y₀ k)) ((y₀ k - z k) / y₀ k))
      refine ⟨j, ?_⟩
      change y₀ j + (α z)⁻¹ * (z j - y₀ j) = 0 ∨ y₀ j + (α z)⁻¹ * (z j - y₀ j) = 1
      rcases max_cases ((z j - y₀ j) / (1 - y₀ j)) ((y₀ j - z j) / y₀ j) with
        ⟨hmax, _⟩ | ⟨hmax, _⟩
      · right
        have hz_eq := (div_eq_iff (sub_pos.mpr (hy₀_Ioo j).2).ne').mp (hj_eq.trans hmax).symm
        rw [hz_eq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]; ring
      · left
        have hz_eq := (div_eq_iff (hy₀_Ioo j).1.ne').mp (hj_eq.trans hmax).symm
        have hz_neg : z j - y₀ j = -(α z * y₀ j) := by linarith
        rw [hz_neg, mul_neg, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]; ring
    have hr_fix_zero : ∀ z ∈ unitCube d, ∀ j : Fin d, z j = 0 → r z j = 0 := by
      intro z hz j hzj
      have hge : 1 ≤ α z := by
        have h1 : (y₀ j - z j) / y₀ j = 1 := by simp [hzj, div_self (hy₀_Ioo j).1.ne']
        have hle0 : (z j - y₀ j) / (1 - y₀ j) ≤ 0 := by
          rw [hzj, zero_sub]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hy₀_Ioo j).1.le)
            (sub_pos.mpr (hy₀_Ioo j).2).le
        calc 1 = max ((z j - y₀ j) / (1 - y₀ j)) ((y₀ j - z j) / y₀ j) := by
              rw [h1, max_eq_right (le_trans hle0 zero_le_one)]
          _ ≤ α z := Finset.le_sup'
              (fun k ↦ max ((z k - y₀ k) / (1 - y₀ k)) ((y₀ k - z k) / y₀ k)) (Finset.mem_univ j)
      have hα1 : α z = 1 := le_antisymm (hα_le_one z hz) hge
      change y₀ j + (α z)⁻¹ * (z j - y₀ j) = 0; rw [hα1, hzj]; ring
    have hr_fix_one : ∀ z ∈ unitCube d, ∀ j : Fin d, z j = 1 → r z j = 1 := by
      intro z hz j hzj
      have hge : 1 ≤ α z := by
        have h1 : (z j - y₀ j) / (1 - y₀ j) = 1 := by
          simp [hzj, div_self (sub_pos.mpr (hy₀_Ioo j).2).ne']
        have hle0 : (y₀ j - z j) / y₀ j ≤ 0 := by
          rw [hzj]
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy₀_Ioo j).2.le) (hy₀_Ioo j).1.le
        calc 1 = max ((z j - y₀ j) / (1 - y₀ j)) ((y₀ j - z j) / y₀ j) := by
              rw [h1, max_eq_left (le_trans hle0 zero_le_one)]
          _ ≤ α z := Finset.le_sup'
              (fun k ↦ max ((z k - y₀ k) / (1 - y₀ k)) ((y₀ k - z k) / y₀ k)) (Finset.mem_univ j)
      have hα1 : α z = 1 := le_antisymm (hα_le_one z hz) hge
      change y₀ j + (α z)⁻¹ * (z j - y₀ j) = 1; rw [hα1, hzj]; ring
    let h : (Fin d → ℝ) → (Fin d → ℝ) := fun x ↦ (1 : Fin d → ℝ) - r (g x)
    have hh_cont : ContinuousOn h (unitCube d) := continuousOn_const.sub
      (hr_cont.comp hg_cont fun x hx ↦ (hα_pos (g x) fun hgy ↦ hy₀_not ⟨x, hx, hgy⟩).ne')
    have hh_maps : Set.MapsTo h (unitCube d) (unitCube d) := fun x hx ↦ by
      have hrm := hr_mem (g x) (hα_pos (g x) fun hgy ↦ hy₀_not ⟨x, hx, hgy⟩)
      refine mem_unitCube_iff.mpr fun j ↦ ?_
      have hj := mem_unitCube_iff.mp hrm j
      change 0 ≤ 1 - r (g x) j ∧ 1 - r (g x) j ≤ 1
      constructor <;> linarith
    obtain ⟨x₀, hx₀_mem, hx₀_fix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
      (isCompact_unitCube d) (convex_unitCube d) (unitCube_nonempty d) hh_cont hh_maps
    obtain ⟨j, hj0 | hj1⟩ :=
      hr_bdry (g x₀) (hα_pos (g x₀) fun hgy ↦ hy₀_not ⟨x₀, hx₀_mem, hgy⟩)
    · have hx₀j : x₀ j = 1 := by
        have heq : 1 - r (g x₀) j = x₀ j := congrFun hx₀_fix.eq j; linarith
      linarith [hr_fix_one (g x₀) (hg_maps hx₀_mem) j (hg_fac1 x₀ hx₀_mem j hx₀j)]
    · have hx₀j : x₀ j = 0 := by
        have heq : 1 - r (g x₀) j = x₀ j := congrFun hx₀_fix.eq j; linarith
      linarith [hr_fix_zero (g x₀) (hg_maps hx₀_mem) j (hg_fac0 x₀ hx₀_mem j hx₀j)]

/-- Finset version of the **Lebesgue Covering Theorem**. -/
theorem lebesgue_covering_theorem_finset {d : ℕ} {ι : Type*} [Finite ι]
    {C : ι → Set (Fin d → ℝ)} (hC : IsLebesgueCover C) :
    ∃ p ∈ unitCube d, ∃ s : Finset ι, d + 1 ≤ s.card ∧ ∀ i ∈ s, p ∈ C i := by
  classical
  obtain ⟨p, hp, hcard⟩ := lebesgue_covering_theorem hC
  have hfin : {i : ι | p ∈ C i}.Finite := Set.toFinite _
  refine ⟨p, hp, hfin.toFinset, ?_, fun i hi ↦ (hfin.mem_toFinset).mp hi⟩
  rw [hfin.encard_eq_coe_toFinset_card] at hcard
  exact Nat.cast_le.mp hcard

end LebesgueCoveringTheorem

section CubicalKKMLemma

private noncomputable def clamp01 (t : ℝ) : ℝ :=
  max 0 (min 1 t)

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp01_mem (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

private lemma clamp01_eq_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  rw [clamp01, min_eq_right (le_trans ht zero_le_one), max_eq_left ht]

private lemma clamp01_eq_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  rw [clamp01, min_eq_left ht, max_eq_right zero_le_one]

/-- **Cubical KKM Lemma** (Kuhn–Komiya): if $\{C_v\}_{v : \mathrm{Fin}\,d \to \mathrm{Bool}}$
is a cubical KKM cover of $[0, 1]^d$, then some point $p \in [0, 1]^d$ belongs to at least
$d + 1$ members $C_v$. -/
theorem cubical_kkm_lemma {d : ℕ} {C : (Fin d → Bool) → Set (Fin d → ℝ)}
    (hC : IsKKMCover C) :
    ∃ p ∈ unitCube d, d + 1 ≤ {v : Fin d → Bool | p ∈ C v}.encard := by
  classical
  rw [isKKMCover_iff] at hC
  rcases hC with ⟨hC_closed, hC_cov⟩
  have h_sel : ∀ x : Fin d → ℝ, ∃ v : Fin d → Bool,
      x ∈ unitCube d → vertexVec v ∈ smallestFace x ∧ x ∈ C v := by
    intro x
    by_cases hx : x ∈ unitCube d
    · have hsub := hC_cov (smallestFace x) (isCubeFace_smallestFace x)
      obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp (hsub (mem_smallestFace_self hx))
      exact ⟨v, fun _ ↦ ⟨hv, hxv⟩⟩
    · exact ⟨fun _ ↦ false, fun hbad ↦ absurd hbad hx⟩
  choose χ hχ using h_sel
  let π : (Fin d → ℝ) → (Fin d → ℝ) := fun y i ↦ clamp01 (y i)
  let σ : (Fin d → ℝ) → (Fin d → ℝ) := fun u i ↦ 3 * u i - 1
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun u ↦ π (σ u)
  have hf_cont : Continuous f := continuous_pi fun i ↦
    continuous_clamp01.comp ((continuous_const.mul (continuous_apply i)).sub continuous_const)
  have hf_mem : ∀ u, f u ∈ unitCube d := fun u ↦ mem_unitCube_iff.mpr fun i ↦ clamp01_mem _
  let γ : (Fin d → ℝ) → (Fin d → Bool) := fun u ↦ χ (f u)
  let K : (Fin d → Bool) → Set (Fin d → ℝ) := fun v ↦ closure ((γ ⁻¹' {v}) ∩ unitCube d)
  have h_le_two_thirds : ∀ v i, v i = false → ∀ u ∈ K v, u i ≤ 2 / 3 := by
    intro v i hvi u hu
    have hbd : (γ ⁻¹' {v}) ∩ unitCube d ⊆ {z : Fin d → ℝ | z i ≤ 2 / 3} := by
      rintro z ⟨hzγ, _⟩
      by_contra hgt
      have hgt' : ¬ (z i ≤ 2 / 3) := hgt
      have h1 : 1 ≤ σ z i := by change 1 ≤ 3 * z i - 1; linarith [not_le.mp hgt']
      have htrue : γ z i = true :=
        (vertexVec_mem_smallestFace_iff.mp (hχ (f z) (hf_mem z)).1 i).2
          (clamp01_eq_one_of_one_le h1)
      have hveq : γ z = v := hzγ
      rw [hveq, hvi] at htrue; cases htrue
    exact closure_minimal hbd (isClosed_le (continuous_apply i) continuous_const) hu
  have h_one_third_le : ∀ v i, v i = true → ∀ u ∈ K v, 1 / 3 ≤ u i := by
    intro v i hvi u hu
    have hbd : (γ ⁻¹' {v}) ∩ unitCube d ⊆ {z : Fin d → ℝ | 1 / 3 ≤ z i} := by
      rintro z ⟨hzγ, _⟩
      by_contra hlt
      have hlt' : ¬ (1 / 3 ≤ z i) := hlt
      have h0 : σ z i ≤ 0 := by change 3 * z i - 1 ≤ 0; linarith [not_le.mp hlt']
      have hfalse : γ z i = false :=
        (vertexVec_mem_smallestFace_iff.mp (hχ (f z) (hf_mem z)).1 i).1
          (clamp01_eq_zero_of_le_zero h0)
      have hveq : γ z = v := hzγ
      rw [hveq, hvi] at hfalse; cases hfalse
    exact closure_minimal hbd (isClosed_le continuous_const (continuous_apply i)) hu
  have hK_leb : IsLebesgueCover K := by
    refine ⟨fun _ ↦ isClosed_closure,
      fun u hu ↦ Set.mem_iUnion.mpr ⟨γ u, subset_closure ⟨rfl, hu⟩⟩, ?_⟩
    intro v u hu u' hu' hOpp
    rw [onOppositeFaces_iff] at hOpp
    rcases hOpp with ⟨_, _, i, ⟨hu0, hu'1⟩ | ⟨hu1, hu'0⟩⟩ <;> cases hv : v i
    · linarith [h_le_two_thirds v i hv u' hu']
    · linarith [h_one_third_le v i hv u hu]
    · linarith [h_le_two_thirds v i hv u hu]
    · linarith [h_one_third_le v i hv u' hu']
  obtain ⟨q, _, hq_card⟩ := lebesgue_covering_theorem hK_leb
  refine ⟨f q, hf_mem q, le_trans hq_card (Set.encard_le_encard fun v hv ↦ ?_)⟩
  have hsub_cl : f '' K v ⊆ closure (f '' ((γ ⁻¹' {v}) ∩ unitCube d)) :=
    image_closure_subset_closure_image hf_cont
  have himg_sub : f '' ((γ ⁻¹' {v}) ∩ unitCube d) ⊆ C v := by
    rintro _ ⟨z, ⟨hzγ, _⟩, rfl⟩
    have hveq : χ (f z) = v := hzγ
    rw [← hveq]
    exact (hχ (f z) (hf_mem z)).2
  exact closure_minimal himg_sub (hC_closed v) (hsub_cl ⟨q, hv, rfl⟩)

/-- Finset version of the **Cubical KKM Lemma**. -/
theorem cubical_kkm_lemma_finset {d : ℕ} {C : (Fin d → Bool) → Set (Fin d → ℝ)}
    (hC : IsKKMCover C) :
    ∃ p ∈ unitCube d, ∃ s : Finset (Fin d → Bool), d + 1 ≤ s.card ∧ ∀ v ∈ s, p ∈ C v := by
  classical
  obtain ⟨p, hp, hcard⟩ := cubical_kkm_lemma hC
  have hfin : {v : Fin d → Bool | p ∈ C v}.Finite := Set.toFinite _
  refine ⟨p, hp, hfin.toFinset, ?_, fun v hv ↦ (hfin.mem_toFinset).mp hv⟩
  rw [hfin.encard_eq_coe_toFinset_card] at hcard
  exact Nat.cast_le.mp hcard

end CubicalKKMLemma

section Witnesses

/-- One-dimensional closed cover of $[0, 1]$ by $[0, 1/2]$ and $[1/2, 1]$. -/
def lebesgueCoverOneDim (v : Fin 1 → Bool) : Set (Fin 1 → ℝ) :=
  {x ∈ unitCube 1 | if v 0 then 1 / 2 ≤ x 0 else x 0 ≤ 1 / 2}

/-- Unfolding identity for `lebesgueCoverOneDim`. -/
theorem lebesgueCoverOneDim_def (v : Fin 1 → Bool) :
    lebesgueCoverOneDim v =
      {x ∈ unitCube 1 | if v 0 then 1 / 2 ≤ x 0 else x 0 ≤ 1 / 2} := (rfl)

/-- `lebesgueCoverOneDim` is a Lebesgue cover of $[0, 1]^1$. -/
theorem isLebesgueCover_lebesgueCoverOneDim : IsLebesgueCover lebesgueCoverOneDim := by
  refine ⟨fun v ↦ ?_, fun x hx ↦ Set.mem_iUnion.mpr ?_, fun v x hx y hy hOpp ↦ ?_⟩
  · rw [lebesgueCoverOneDim_def]
    cases hv : v 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isClosed_unitCube 1).inter (isClosed_le (continuous_apply 0) continuous_const)
    · simp only [↓reduceIte]
      exact (isClosed_unitCube 1).inter (isClosed_le continuous_const (continuous_apply 0))
  · by_cases hle : x 0 ≤ 1 / 2
    · exact ⟨fun _ ↦ false, hx, hle⟩
    · exact ⟨fun _ ↦ true, hx, le_of_not_ge hle⟩
  · rw [lebesgueCoverOneDim_def] at hx hy; rw [onOppositeFaces_iff] at hOpp
    rcases hOpp with ⟨_, _, i, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩ <;>
      have hi : i = 0 := Subsingleton.elim i 0 <;> subst hi <;>
      cases hv : v 0 <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at hx hy <;>
      rcases hx with ⟨_, hx0⟩ <;> rcases hy with ⟨_, hy0⟩ <;> linarith

/-- `lebesgueCoverOneDim` is a cubical KKM cover of $[0, 1]^1$. -/
theorem isKKMCover_lebesgueCoverOneDim : IsKKMCover lebesgueCoverOneDim := by
  refine ⟨(isLebesgueCover_lebesgueCoverOneDim).1, fun F hF x hx ↦ ?_⟩
  rcases hF with ⟨S, hS, rfl⟩
  have hx_mem : x ∈ unitCube 1 := isCubeFace_subset_unitCube ⟨S, hS, rfl⟩ hx
  have hx0 : x 0 ∈ S 0 := hx 0 trivial
  have mk_mem : ∀ (v : Fin 1 → Bool),
      (x 0 = 0 → v 0 = false) → (x 0 = 1 → v 0 = true) →
      vertexVec v ∈ Set.pi Set.univ S := by
    intro v hv0 hv1 i _
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rcases hS 0 with h0 | h1 | hI
    · rw [h0] at hx0 ⊢; simp [hv0 (Set.mem_singleton_iff.mp hx0)]
    · rw [h1] at hx0 ⊢; simp [hv1 (Set.mem_singleton_iff.mp hx0)]
    · rw [hI]; exact mem_unitCube_iff.mp (vertexVec_mem_unitCube v) 0
  by_cases hle : x 0 ≤ 1 / 2
  · exact Set.mem_iUnion₂.mpr ⟨fun _ ↦ false, mk_mem _ (fun _ ↦ rfl) (fun h ↦ by linarith),
      by rw [lebesgueCoverOneDim_def]; exact ⟨hx_mem, hle⟩⟩
  · exact Set.mem_iUnion₂.mpr ⟨fun _ ↦ true, mk_mem _ (fun h ↦ by linarith) (fun _ ↦ rfl),
      by rw [lebesgueCoverOneDim_def]; exact ⟨hx_mem, le_of_not_ge hle⟩⟩

/-- Both sets of `lebesgueCoverOneDim` contain the midpoint $1/2$, achieving multiplicity
$2 = 1 + 1$. -/
theorem encard_lebesgueCoverOneDim_midpoint :
    {v : Fin 1 → Bool | (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ lebesgueCoverOneDim v}.encard = 2 := by
  have heq :
      {v : Fin 1 → Bool | (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ lebesgueCoverOneDim v} = Set.univ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, lebesgueCoverOneDim_def,
      mem_unitCube_iff]
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
    cases v 0 <;> norm_num
  rw [heq, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fun,
    Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-- Two-dimensional brick-wall closed cover of $[0, 1]^2$:
$B_{(0,0)} = [0, 1/2] \times [0, 2/3]$, $B_{(0,1)} = [0, 1/2] \times [2/3, 1]$,
$B_{(1,0)} = [1/2, 1] \times [0, 1/3]$, $B_{(1,1)} = [1/2, 1] \times [1/3, 1]$. -/
def brickWallCoverTwo (v : Fin 2 → Bool) : Set (Fin 2 → ℝ) :=
  {x ∈ unitCube 2 |
    (if v 0 then 1 / 2 ≤ x 0 else x 0 ≤ 1 / 2) ∧
    (if v 0 then (if v 1 then 1 / 3 ≤ x 1 else x 1 ≤ 1 / 3)
     else (if v 1 then 2 / 3 ≤ x 1 else x 1 ≤ 2 / 3))}

/-- Unfolding identity for `brickWallCoverTwo`. -/
theorem brickWallCoverTwo_def (v : Fin 2 → Bool) :
    brickWallCoverTwo v =
      {x ∈ unitCube 2 |
        (if v 0 then 1 / 2 ≤ x 0 else x 0 ≤ 1 / 2) ∧
        (if v 0 then (if v 1 then 1 / 3 ≤ x 1 else x 1 ≤ 1 / 3)
         else (if v 1 then 2 / 3 ≤ x 1 else x 1 ≤ 2 / 3))} := (rfl)

/-- `brickWallCoverTwo` is a Lebesgue cover of $[0, 1]^2$. -/
theorem isLebesgueCover_brickWallCoverTwo : IsLebesgueCover brickWallCoverTwo := by
  refine ⟨fun v ↦ ?_, fun x hx ↦ Set.mem_iUnion.mpr ?_, fun v x hx y hy hOpp ↦ ?_⟩
  · rw [brickWallCoverTwo_def]
    cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (isClosed_unitCube 2).inter ((isClosed_le (continuous_apply 0) continuous_const).inter
        (isClosed_le (continuous_apply 1) continuous_const))
    · exact (isClosed_unitCube 2).inter ((isClosed_le (continuous_apply 0) continuous_const).inter
        (isClosed_le continuous_const (continuous_apply 1)))
    · exact (isClosed_unitCube 2).inter ((isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 1) continuous_const))
    · exact (isClosed_unitCube 2).inter ((isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le continuous_const (continuous_apply 1)))
  · by_cases hx0 : x 0 ≤ 1 / 2
    · by_cases hx1 : x 1 ≤ 2 / 3
      · exact ⟨fun _ ↦ false, by rw [brickWallCoverTwo_def]; exact ⟨hx, hx0, hx1⟩⟩
      · exact ⟨fun i ↦ if i = 0 then false else true,
          by rw [brickWallCoverTwo_def]; exact ⟨hx, hx0, le_of_not_ge hx1⟩⟩
    · by_cases hx1 : x 1 ≤ 1 / 3
      · exact ⟨fun i ↦ if i = 0 then true else false,
          by rw [brickWallCoverTwo_def]; exact ⟨hx, le_of_not_ge hx0, hx1⟩⟩
      · exact ⟨fun _ ↦ true,
          by rw [brickWallCoverTwo_def]; exact ⟨hx, le_of_not_ge hx0, le_of_not_ge hx1⟩⟩
  · rw [brickWallCoverTwo_def] at hx hy; rw [onOppositeFaces_iff] at hOpp
    rcases hOpp with ⟨_, _, i, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩ <;>
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      cases hv0 : v 0 <;> cases hv1 : v 1 <;>
      simp only [hv0, hv1, Bool.false_eq_true, ↓reduceIte] at hx hy <;>
      rcases hx with ⟨_, hx0, hx1⟩ <;> rcases hy with ⟨_, hy0, hy1⟩ <;> linarith

/-- `brickWallCoverTwo` is a cubical KKM cover of $[0, 1]^2$. -/
theorem isKKMCover_brickWallCoverTwo : IsKKMCover brickWallCoverTwo := by
  refine ⟨(isLebesgueCover_brickWallCoverTwo).1, fun F hF x hx ↦ ?_⟩
  rcases hF with ⟨S, hS, rfl⟩
  have hx_mem : x ∈ unitCube 2 := isCubeFace_subset_unitCube ⟨S, hS, rfl⟩ hx
  have hx0 : x 0 ∈ S 0 := hx 0 trivial; have hx1 : x 1 ∈ S 1 := hx 1 trivial
  have mem_S : ∀ (v : Fin 2 → Bool),
      (x 0 = 0 → v 0 = false) → (x 0 = 1 → v 0 = true) →
      (x 1 = 0 → v 1 = false) → (x 1 = 1 → v 1 = true) →
      vertexVec v ∈ Set.pi Set.univ S := by
    intro v h0z h0o h1z h1o i _
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rcases hS 0 with h0 | h1 | hI
      · rw [h0] at hx0 ⊢; simp [h0z (Set.mem_singleton_iff.mp hx0)]
      · rw [h1] at hx0 ⊢; simp [h0o (Set.mem_singleton_iff.mp hx0)]
      · rw [hI]; exact mem_unitCube_iff.mp (vertexVec_mem_unitCube v) 0
    · rcases hS 1 with h0 | h1 | hI
      · rw [h0] at hx1 ⊢; simp [h1z (Set.mem_singleton_iff.mp hx1)]
      · rw [h1] at hx1 ⊢; simp [h1o (Set.mem_singleton_iff.mp hx1)]
      · rw [hI]; exact mem_unitCube_iff.mp (vertexVec_mem_unitCube v) 1
  by_cases h0 : x 0 ≤ 1 / 2
  · by_cases h1 : x 1 ≤ 2 / 3
    · refine Set.mem_iUnion₂.mpr ⟨fun _ ↦ false,
        mem_S _ (fun _ ↦ rfl) (fun h ↦ by linarith) (fun _ ↦ rfl) (fun h ↦ by linarith), ?_⟩
      rw [brickWallCoverTwo_def]; exact ⟨hx_mem, h0, h1⟩
    · refine Set.mem_iUnion₂.mpr ⟨fun i ↦ if i = 0 then false else true,
        mem_S _ (fun _ ↦ rfl) (fun h ↦ by linarith) (fun h ↦ by linarith) (fun _ ↦ rfl), ?_⟩
      rw [brickWallCoverTwo_def]; exact ⟨hx_mem, h0, le_of_not_ge h1⟩
  · by_cases h1 : x 1 ≤ 1 / 3
    · refine Set.mem_iUnion₂.mpr ⟨fun i ↦ if i = 0 then true else false,
        mem_S _ (fun h ↦ by linarith) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ by linarith), ?_⟩
      rw [brickWallCoverTwo_def]; exact ⟨hx_mem, le_of_not_ge h0, h1⟩
    · refine Set.mem_iUnion₂.mpr ⟨fun _ ↦ true,
        mem_S _ (fun h ↦ by linarith) (fun _ ↦ rfl) (fun h ↦ by linarith) (fun _ ↦ rfl), ?_⟩
      rw [brickWallCoverTwo_def]; exact ⟨hx_mem, le_of_not_ge h0, le_of_not_ge h1⟩

/-- The point $(1/2, 1/3)$ lies in $3 = 2 + 1$ members of `brickWallCoverTwo`. -/
theorem exists_three_brickWallCoverTwo :
    let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1 / 3
    p ∈ unitCube 2 ∧ {v : Fin 2 → Bool | p ∈ brickWallCoverTwo v}.encard = 3 := by
  let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1 / 3
  refine ⟨mem_unitCube_iff.mpr fun i ↦ by fin_cases i <;> norm_num [p], ?_⟩
  let v₀₀ : Fin 2 → Bool := fun _ ↦ false
  let v₁₀ : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
  let v₁₁ : Fin 2 → Bool := fun _ ↦ true
  have heq : {v : Fin 2 → Bool | p ∈ brickWallCoverTwo v} = {v₀₀, v₁₀, v₁₁} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      brickWallCoverTwo_def, mem_unitCube_iff]
    constructor
    · rintro ⟨_, h0, h1⟩
      cases hv0 : v 0 <;> cases hv1 : v 1 <;>
        simp only [hv0, hv1, Bool.false_eq_true, ↓reduceIte] at h0 h1
      · left; ext i; fin_cases i <;> simp [v₀₀, hv0, hv1]
      · simp [p] at h1; norm_num at h1
      · right; left; ext i; fin_cases i <;> simp [v₁₀, hv0, hv1]
      · right; right; ext i; fin_cases i <;> simp [v₁₁, hv0, hv1]
    · rintro (rfl | rfl | rfl) <;>
        refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], ?_⟩ <;>
        simp [v₀₀, v₁₀, v₁₁, p]; norm_num
  rw [heq]
  have hne0 : v₀₀ ≠ v₁₀ := fun h ↦ by have := congrFun h 0; simp [v₀₀, v₁₀] at this
  have hne1 : v₀₀ ≠ v₁₁ := fun h ↦ by have := congrFun h 0; simp [v₀₀, v₁₁] at this
  have hne2 : v₁₀ ≠ v₁₁ := fun h ↦ by have := congrFun h 1; simp [v₁₀, v₁₁] at this
  have hnot : v₀₀ ∉ ({v₁₀, v₁₁} : Set (Fin 2 → Bool)) := fun h ↦ by
    rcases h with h | h
    · exact hne0 h
    · exact hne1 h
  rw [Set.encard_insert_of_notMem hnot, Set.encard_insert_of_notMem hne2, Set.encard_singleton]
  norm_num

/-- Every point of $[0, 1]^2$ lies in at most $3 = 2 + 1$ members of `brickWallCoverTwo`,
witnessing tightness of the multiplicity bound $d + 1$. -/
theorem encard_brickWallCoverTwo_le_three (p : Fin 2 → ℝ) :
    {v : Fin 2 → Bool | p ∈ brickWallCoverTwo v}.encard ≤ 3 := by
  classical
  let v₀₁ : Fin 2 → Bool := fun i ↦ if i = 0 then false else true
  let v₁₀ : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
  have hdisj : ¬ (p ∈ brickWallCoverTwo v₀₁ ∧ p ∈ brickWallCoverTwo v₁₀) := by
    rintro ⟨hx01, hx10⟩; rw [brickWallCoverTwo_def] at hx01 hx10
    rcases hx01 with ⟨_, _, h1⟩; rcases hx10 with ⟨_, _, h2⟩
    simp [v₀₁] at h1; simp [v₁₀] at h2; linarith
  have hsub :
      {v : Fin 2 → Bool | p ∈ brickWallCoverTwo v} ⊆
        (if p ∈ brickWallCoverTwo v₀₁ then (Set.univ \ {v₁₀}) else (Set.univ \ {v₀₁})) := by
    intro v hv
    have hv' : p ∈ brickWallCoverTwo v := hv
    split_ifs with h01
    · refine ⟨Set.mem_univ v, fun hv10 ↦ ?_⟩
      have hveq : v = v₁₀ := hv10
      subst hveq
      exact hdisj ⟨h01, hv'⟩
    · refine ⟨Set.mem_univ v, fun hv01 ↦ ?_⟩
      have hveq : v = v₀₁ := hv01
      subst hveq
      exact h01 hv'
  refine le_trans (Set.encard_le_encard hsub) ?_
  split_ifs <;>
    · rw [Set.encard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ _)) (Set.finite_singleton _),
        Set.encard_univ, Set.encard_singleton, ENat.card_eq_coe_natCard, Nat.card_fun,
        Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_fin]
      norm_num

/-- Non-closed cover of $[0, 1]^1$ by $[0, 1)$ and $\{1\}$: shows `IsClosed` cannot be omitted
from either `lebesgue_covering_theorem` or `cubical_kkm_lemma`. -/
def nonClosedCoverOneDim (v : Fin 1 → Bool) : Set (Fin 1 → ℝ) :=
  if v 0 then {fun _ ↦ 1} else {x ∈ unitCube 1 | x 0 < 1}

/-- Unfolding identity for `nonClosedCoverOneDim`. -/
theorem nonClosedCoverOneDim_def (v : Fin 1 → Bool) :
    nonClosedCoverOneDim v =
      if v 0 then {fun _ ↦ 1} else {x ∈ unitCube 1 | x 0 < 1} := (rfl)

/-- The set `nonClosedCoverOneDim (fun _ ↦ false)` is not closed. -/
theorem not_isClosed_nonClosedCoverOneDim_false :
    ¬ IsClosed (nonClosedCoverOneDim (fun _ ↦ false)) := by
  intro hcl
  have h1_mem : (1 : Fin 1 → ℝ) ∈ closure (nonClosedCoverOneDim (fun _ ↦ false)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    refine ⟨fun _ ↦ 1 - δ, ?_, ?_⟩
    · rw [nonClosedCoverOneDim_def]
      exact ⟨mem_unitCube_iff.mpr fun _ ↦ ⟨by linarith, by linarith⟩, by linarith⟩
    · rw [dist_pi_lt_iff hε]
      intro i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      rw [Pi.one_apply, Real.dist_eq, abs_lt]; constructor <;> linarith
  rw [hcl.closure_eq, nonClosedCoverOneDim_def] at h1_mem
  exact lt_irrefl 1 h1_mem.2

/-- `nonClosedCoverOneDim` covers `unitCube 1`. -/
theorem unitCube_subset_nonClosedCoverOneDim :
    unitCube 1 ⊆ ⋃ v, nonClosedCoverOneDim v := by
  intro x hx
  by_cases hx1 : x 0 = 1
  · refine Set.mem_iUnion.mpr ⟨fun _ ↦ true, ?_⟩
    rw [nonClosedCoverOneDim_def]; simp only [↓reduceIte, Set.mem_singleton_iff]
    funext i; rw [Subsingleton.elim i 0, hx1]
  · refine Set.mem_iUnion.mpr ⟨fun _ ↦ false, ?_⟩
    rw [nonClosedCoverOneDim_def]; exact ⟨hx, lt_of_le_of_ne (mem_unitCube_iff.mp hx 0).2 hx1⟩

/-- No member of `nonClosedCoverOneDim` meets opposite faces of $[0, 1]^1$. -/
theorem not_onOppositeFaces_nonClosedCoverOneDim :
    ∀ v, ∀ x ∈ nonClosedCoverOneDim v, ∀ y ∈ nonClosedCoverOneDim v, ¬ OnOppositeFaces x y := by
  intro v x hx y hy hOpp
  rw [nonClosedCoverOneDim_def] at hx hy; rw [onOppositeFaces_iff] at hOpp
  rcases hOpp with ⟨_, _, i, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩
  all_goals
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    cases hv : v 0 <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at hx hy
  · linarith [hy.2]
  · have := congrFun hx 0; linarith
  · linarith [hx.2]
  · have := congrFun hy 0; linarith

/-- Every cube face of $[0, 1]^1$ is covered by the `nonClosedCoverOneDim` sets of its
vertices. -/
theorem face_subset_nonClosedCoverOneDim :
    ∀ F : Set (Fin 1 → ℝ), IsCubeFace F →
      F ⊆ ⋃ v ∈ {v : Fin 1 → Bool | vertexVec v ∈ F}, nonClosedCoverOneDim v := by
  rintro F ⟨S, hS, rfl⟩ x hx
  have hx_mem : x ∈ unitCube 1 := isCubeFace_subset_unitCube ⟨S, hS, rfl⟩ hx
  have hx0 : x 0 ∈ S 0 := hx 0 trivial
  have mk_mem : ∀ (v : Fin 1 → Bool),
      (x 0 = 0 → v 0 = false) → (x 0 = 1 → v 0 = true) →
      vertexVec v ∈ Set.pi Set.univ S := by
    intro v hv0 hv1 i _; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rcases hS 0 with h0 | h1 | hI
    · rw [h0] at hx0 ⊢; simp [hv0 (Set.mem_singleton_iff.mp hx0)]
    · rw [h1] at hx0 ⊢; simp [hv1 (Set.mem_singleton_iff.mp hx0)]
    · rw [hI]; exact mem_unitCube_iff.mp (vertexVec_mem_unitCube v) 0
  by_cases hx1 : x 0 = 1
  · refine Set.mem_iUnion₂.mpr ⟨fun _ ↦ true, mk_mem _ (fun h ↦ by linarith) (fun _ ↦ rfl), ?_⟩
    rw [nonClosedCoverOneDim_def]; simp only [↓reduceIte, Set.mem_singleton_iff]
    funext i; rw [Subsingleton.elim i 0, hx1]
  · refine Set.mem_iUnion₂.mpr ⟨fun _ ↦ false, mk_mem _ (fun _ ↦ rfl) (fun h ↦ absurd h hx1), ?_⟩
    rw [nonClosedCoverOneDim_def]
    exact ⟨hx_mem, lt_of_le_of_ne (mem_unitCube_iff.mp hx_mem 0).2 hx1⟩

/-- Every point of $[0, 1]^1$ lies in at most $1 < 2$ set of `nonClosedCoverOneDim`. -/
theorem encard_nonClosedCoverOneDim_eq_one {p : Fin 1 → ℝ} (hp : p ∈ unitCube 1) :
    {v : Fin 1 → Bool | p ∈ nonClosedCoverOneDim v}.encard = 1 := by
  by_cases hp1 : p 0 = 1
  · have heq : {v : Fin 1 → Bool | p ∈ nonClosedCoverOneDim v} = {fun _ ↦ true} := by
      ext v; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, nonClosedCoverOneDim_def]
      cases hv : v 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      · exact ⟨fun h ↦ absurd hp1 h.2.ne, fun h ↦ by have := congrFun h 0; simp [hv] at this⟩
      · have hpeq : p = fun _ ↦ 1 := funext fun i ↦ by rw [Subsingleton.elim i 0, hp1]
        exact ⟨fun _ ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, hv], fun _ ↦ hpeq⟩
    rw [heq, Set.encard_singleton]
  · have heq : {v : Fin 1 → Bool | p ∈ nonClosedCoverOneDim v} = {fun _ ↦ false} := by
      ext v; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, nonClosedCoverOneDim_def]
      cases hv : v 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      · exact ⟨fun _ ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, hv],
          fun _ ↦ ⟨hp, lt_of_le_of_ne (mem_unitCube_iff.mp hp 0).2 hp1⟩⟩
      · exact ⟨fun h ↦ absurd (congrFun h 0) hp1,
          fun h ↦ by have := congrFun h 0; simp [hv] at this⟩
    rw [heq, Set.encard_singleton]

/-- Single-set closed cover of $[0, 1]^1$ by `unitCube 1` itself: shows the opposite-faces
hypothesis cannot be omitted from `lebesgue_covering_theorem`. -/
def singletonUnitCubeCover : Unit → Set (Fin 1 → ℝ) := fun _ ↦ unitCube 1

/-- Unfolding identity for `singletonUnitCubeCover`. -/
theorem singletonUnitCubeCover_def :
    singletonUnitCubeCover = (fun _ : Unit ↦ unitCube 1) := (rfl)

/-- Every member of `singletonUnitCubeCover` is closed. -/
theorem isClosed_singletonUnitCubeCover (u : Unit) : IsClosed (singletonUnitCubeCover u) :=
  isClosed_unitCube 1

/-- `singletonUnitCubeCover` covers `unitCube 1`. -/
theorem unitCube_subset_singletonUnitCubeCover :
    unitCube 1 ⊆ ⋃ u, singletonUnitCubeCover u :=
  Set.subset_iUnion singletonUnitCubeCover ()

/-- `singletonUnitCubeCover` fails `IsLebesgueCover` because its single member contains $0$ and
$1$. -/
theorem not_isLebesgueCover_singletonUnitCubeCover :
    ¬ IsLebesgueCover singletonUnitCubeCover := fun hC ↦
  hC.2.2 () 0 (zero_mem_unitCube 1) 1 (one_mem_unitCube 1)
    ⟨zero_mem_unitCube 1, one_mem_unitCube 1, 0, Or.inl ⟨rfl, rfl⟩⟩

/-- Every point of $[0, 1]^1$ lies in exactly $1 < 2$ set of `singletonUnitCubeCover`. -/
theorem encard_singletonUnitCubeCover_eq_one {p : Fin 1 → ℝ} (hp : p ∈ unitCube 1) :
    {u : Unit | p ∈ singletonUnitCubeCover u}.encard = 1 := by
  have heq : {u : Unit | p ∈ singletonUnitCubeCover u} = {()} := by
    ext u; simp [singletonUnitCubeCover_def, hp]
  rw [heq, Set.encard_singleton]

/-- Degenerate closed cover of $[0, 1]^1$ placing all of $[0, 1]^1$ into the $0$-label and
$\emptyset$ into the $1$-label: shows the face-covering hypothesis cannot be omitted from
`cubical_kkm_lemma`. -/
def degenerateKKMCover (v : Fin 1 → Bool) : Set (Fin 1 → ℝ) :=
  if v 0 then ∅ else unitCube 1

/-- Unfolding identity for `degenerateKKMCover`. -/
theorem degenerateKKMCover_def (v : Fin 1 → Bool) :
    degenerateKKMCover v = if v 0 then ∅ else unitCube 1 := (rfl)

/-- Every member of `degenerateKKMCover` is closed. -/
theorem isClosed_degenerateKKMCover (v : Fin 1 → Bool) : IsClosed (degenerateKKMCover v) := by
  rw [degenerateKKMCover_def]; split_ifs; exacts [isClosed_empty, isClosed_unitCube 1]

/-- `degenerateKKMCover` covers `unitCube 1`. -/
theorem unitCube_subset_degenerateKKMCover :
    unitCube 1 ⊆ ⋃ v, degenerateKKMCover v := fun _ hx ↦
  Set.mem_iUnion.mpr ⟨fun _ ↦ false, by rw [degenerateKKMCover_def]; simpa using hx⟩

/-- `degenerateKKMCover` fails `IsKKMCover` at the vertex face $\{1\}$. -/
theorem not_isKKMCover_degenerateKKMCover : ¬ IsKKMCover degenerateKKMCover := by
  intro hC
  have hsub := hC.2 {vertexVec (fun _ : Fin 1 ↦ true)} (isCubeFace_singleton_vertex _)
  obtain ⟨v, hv, hvmem⟩ := Set.mem_iUnion₂.mp (hsub (Set.mem_singleton _))
  have hv_eq : v = (fun _ ↦ true) := vertexVec_injective (Set.mem_singleton_iff.mp hv)
  subst hv_eq; rw [degenerateKKMCover_def] at hvmem; simp at hvmem

/-- Every point of $[0, 1]^1$ lies in exactly $1 < 2$ set of `degenerateKKMCover`. -/
theorem encard_degenerateKKMCover_eq_one {p : Fin 1 → ℝ} (hp : p ∈ unitCube 1) :
    {v : Fin 1 → Bool | p ∈ degenerateKKMCover v}.encard = 1 := by
  have heq : {v : Fin 1 → Bool | p ∈ degenerateKKMCover v} = {fun _ ↦ false} := by
    ext v; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, degenerateKKMCover_def]
    cases hv : v 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_empty_iff_false,
      false_iff]
    · exact ⟨fun _ ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, hv], fun _ ↦ hp⟩
    · intro h; have := congrFun h 0; simp [hv] at this
  rw [heq, Set.encard_singleton]

end Witnesses

end CubicalKKM
