/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Multiset.Lattice

import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Indexed Persistence Diagrams and Extended Bottleneck Distance

Indexed persistence points $(b, d, k) \in \mathbb{R} \times (\mathbb{R} \cup \{\infty\}) \times
\kappa$ and persistence diagrams as finite multisets thereof (Cohen-Steiner–Edelsbrunner–Harer),
the extended $\ell_\infty$ distance on $\mathbb{R} \cup \{\infty\}$ and on indexed persistence
points, the extended distance to the diagonal $\Delta = \{(t, t) \mid t \in \mathbb{R}\}$, partial
matchings and their bottleneck cost, the extended bottleneck distance $d_{\mathrm{B}}$ with its
extended pseudometric laws (reflexivity, symmetry, and triangle inequality via inductive matching
composition), bijection upper bounds, diagonal-insertion stability, and exact evaluations on
empty, singleton, essential (`death = ⊤`), and index-mismatched diagrams.

This module complements `AlgebraicTopology.PlanarDiagramSpace`
(`PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace`),
`AlgebraicTopology.planarBottleneckDist`
(`PaperLib.AlgebraicTopology.PersistentHomology.PlanarBottleneck.Basic`, `DiagramSpace`), and
`AlgebraicTopology.bijectionBottleneckDist`
(`PaperLib.AlgebraicTopology.PersistentHomology.BottleneckMatching.Distance`), which operate on
finite planar diagrams in `ℝ × ℝ` via `PEquiv` diagonal padding and fixed-index bijections, by
supporting explicit `WithTop ℝ` death times (`⊤` for essential features), arbitrary index labels
`κ`, and arbitrary finite multisets without diagonal pre-padding. All proofs use standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Metric.PersistencePoint`: indexed persistence point `(birth, death, index)` in
  `ℝ × WithTop ℝ × κ`, with predicates `isFinite`, `isAboveDiagonal`, `isStrictlyAboveDiagonal`,
  and extended lifetime `persistence`.
- `Metric.PersistenceDiagram`: finite multiset of indexed persistence points, with `reindex`.
- `Metric.withTopRealEDist`, `Metric.PersistencePoint.edist`, `Metric.PersistencePoint.diagEDist`:
  extended distances on `WithTop ℝ`, indexed persistence points, and distance to the diagonal.
- `Metric.PersistenceMatching`, `Metric.PersistenceMatching.empty`,
  `Metric.PersistenceMatching.refl`, `Metric.PersistenceMatching.symm`,
  `Metric.PersistenceMatching.consLeft`, `Metric.PersistenceMatching.consRight`,
  `Metric.PersistenceMatching.cost`: partial matchings between indexed persistence diagrams and
  their bottleneck cost.
- `Metric.bottleneckDist`: extended bottleneck distance `d_B(D₁, D₂)` in `ENNReal`.

## Main results

- `Metric.withTopRealEDist_self`, `Metric.withTopRealEDist_comm`,
  `Metric.withTopRealEDist_triangle`, `Metric.withTopRealEDist_eq_zero_iff`: extended metric laws
  on `WithTop ℝ`.
- `Metric.PersistencePoint.edist_self`, `Metric.PersistencePoint.edist_comm`,
  `Metric.PersistencePoint.edist_triangle`, `Metric.PersistencePoint.edist_eq_zero_iff`,
  `Metric.PersistencePoint.diagEDist_le_edist_add_diagEDist`,
  `Metric.PersistencePoint.diagEDist_le_diagEDist_add_edist`: extended metric and diagonal
  triangle-compatibility laws on indexed persistence points.
- `Metric.PersistenceMatching.cost_le_iff`, `Metric.PersistenceMatching.cost_refl`,
  `Metric.PersistenceMatching.cost_symm`, `Metric.PersistenceMatching.cost_consLeft_le`,
  `Metric.PersistenceMatching.cost_consRight_le`,
  `Metric.PersistenceMatching.exists_comp_cost_le`: cost characterizations and inductive matching
  composition.
- `Metric.bottleneckDist_self`, `Metric.bottleneckDist_comm`, `Metric.bottleneckDist_triangle`:
  extended pseudometric laws for `Metric.bottleneckDist`.
- `Metric.bottleneckDist_le_of_bijection`, `Metric.bottleneckDist_cons_le`,
  `Metric.bottleneckDist_cons_right_le`, `Metric.bottleneckDist_le_sup_diagEDist`: bijection
  upper bounds and diagonal-insertion stability.
- `Metric.bottleneckDist_zero_zero`, `Metric.bottleneckDist_singleton_zero`,
  `Metric.bottleneckDist_singleton_top_zero`, `Metric.bottleneckDist_singleton_index_ne_top`:
  exact bottleneck distances on empty, singleton, essential, and index-mismatched diagrams.

## References

- D. Cohen-Steiner, H. Edelsbrunner, and J. Harer, *Stability of Persistence Diagrams*, Discrete
  & Computational Geometry **37** (2007), 103–120 (online 2006), doi:10.1007/s00454-006-1276-5.
- H. Edelsbrunner and J. Harer, *Computational Topology: An Introduction*, American Mathematical
  Society, Providence, RI, 2010, ISBN 978-0-8218-4925-5.
* Donald Woukeng, *Persistent homology of Morse decomposition in Markov chains based on
  combinatorial multivector fields*, arXiv:2503.22308 (2025) (source licensed under CC BY 4.0).

## Tags

persistence diagram, bottleneck distance, extended pseudometric, topological data analysis
-/

public section

namespace Metric

/-! ### Indexed Persistence Points and Persistence Diagrams -/

/-- A point `(birth, death, index)` in an indexed persistence diagram, allowing infinite death
`death = ⊤` for essential features alongside finite deaths `(d : WithTop ℝ)`. -/
@[ext]
structure PersistencePoint (κ : Type*) where
  /-- Birth time of the topological feature. -/
  birth : ℝ
  /-- Death time of the topological feature, or `⊤` for an essential feature. -/
  death : WithTop ℝ
  /-- Auxiliary label or homological degree indexing the feature. -/
  index : κ

namespace PersistencePoint

variable {κ : Type*}

/-- A persistence point is finite when its death time is not `⊤`. -/
def isFinite (p : PersistencePoint κ) : Prop := p.death ≠ ⊤

/-- Unfolding lemma for `PersistencePoint.isFinite`. -/
theorem isFinite_def (p : PersistencePoint κ) : p.isFinite ↔ p.death ≠ ⊤ := Iff.rfl

/-- Extended lifetime `death - birth` in `ENNReal` (`⊤` when `death = ⊤`, and
`ENNReal.ofReal (d - birth)` when `death = (d : WithTop ℝ)`). -/
noncomputable def persistence (p : PersistencePoint κ) : ENNReal :=
  match p.death with
  | ⊤ => ⊤
  | (d : ℝ) => ENNReal.ofReal (d - p.birth)

/-- Definitional unfolding lemma for `PersistencePoint.persistence`. -/
theorem persistence_def (p : PersistencePoint κ) :
    p.persistence = match p.death with
      | ⊤ => ⊤
      | (d : ℝ) => ENNReal.ofReal (d - p.birth) := by rfl

/-- An essential persistence point (`death = ⊤`) has infinite persistence. -/
@[simp]
theorem persistence_of_death_eq_top {p : PersistencePoint κ} (h : p.death = ⊤) :
    p.persistence = ⊤ := by simp [persistence_def, h]

/-- A finite persistence point (`death = d`) has persistence `ENNReal.ofReal (d - p.birth)`. -/
@[simp]
theorem persistence_of_death_eq_coe {p : PersistencePoint κ} {d : ℝ} (h : p.death = d) :
    p.persistence = ENNReal.ofReal (d - p.birth) := by simp [persistence_def, h]

/-- A persistence point lies on or above the diagonal when `birth ≤ death` in `WithTop ℝ`. -/
def isAboveDiagonal (p : PersistencePoint κ) : Prop := (p.birth : WithTop ℝ) ≤ p.death

/-- Unfolding lemma for `PersistencePoint.isAboveDiagonal`. -/
theorem isAboveDiagonal_def (p : PersistencePoint κ) :
    p.isAboveDiagonal ↔ (p.birth : WithTop ℝ) ≤ p.death := Iff.rfl

/-- A persistence point lies strictly above the diagonal when `birth < death` in `WithTop ℝ`. -/
def isStrictlyAboveDiagonal (p : PersistencePoint κ) : Prop := (p.birth : WithTop ℝ) < p.death

/-- Unfolding lemma for `PersistencePoint.isStrictlyAboveDiagonal`. -/
theorem isStrictlyAboveDiagonal_def (p : PersistencePoint κ) :
    p.isStrictlyAboveDiagonal ↔ (p.birth : WithTop ℝ) < p.death := Iff.rfl

end PersistencePoint

/-- A persistence diagram indexed by `κ` is a finite multiset of indexed persistence points. -/
abbrev PersistenceDiagram (κ : Type*) := Multiset (PersistencePoint κ)

namespace PersistenceDiagram

/-- Reindex all points of a persistence diagram along a map `f : κ₁ → κ₂`. -/
def reindex {κ₁ κ₂ : Type*} (f : κ₁ → κ₂) (D : PersistenceDiagram κ₁) : PersistenceDiagram κ₂ :=
  D.map fun p ↦ ⟨p.birth, p.death, f p.index⟩

/-- Unfolding lemma for `PersistenceDiagram.reindex`. -/
theorem reindex_def {κ₁ κ₂ : Type*} (f : κ₁ → κ₂) (D : PersistenceDiagram κ₁) :
    reindex f D = D.map fun p ↦ ⟨p.birth, p.death, f p.index⟩ := by rfl

/-- Reindexing the empty persistence diagram yields the empty diagram. -/
@[simp]
theorem reindex_zero {κ₁ κ₂ : Type*} (f : κ₁ → κ₂) :
    reindex f (0 : PersistenceDiagram κ₁) = 0 := by rfl

/-- Reindexing distributes over inserting a point into a persistence diagram. -/
@[simp]
theorem reindex_cons {κ₁ κ₂ : Type*} (f : κ₁ → κ₂) (p : PersistencePoint κ₁)
    (D : PersistenceDiagram κ₁) :
    reindex f (p ::ₘ D) = ⟨p.birth, p.death, f p.index⟩ ::ₘ reindex f D :=
  Multiset.map_cons _ _ _

end PersistenceDiagram

/-! ### Extended Distances on `WithTop ℝ`, Persistence Points, and the Diagonal -/

/-- Extended Euclidean distance on `WithTop ℝ`, setting `dist ⊤ ⊤ = 0`, `dist a b = |a - b|`
for finite `a, b : ℝ`, and `⊤` between `⊤` and any finite real. -/
noncomputable def withTopRealEDist : WithTop ℝ → WithTop ℝ → ENNReal
  | ⊤, ⊤ => 0
  | (a : ℝ), (b : ℝ) => ENNReal.ofReal |a - b|
  | ⊤, (_ : ℝ) => ⊤
  | (_ : ℝ), ⊤ => ⊤

/-- The extended Euclidean distance from `⊤` to itself is `0`. -/
theorem withTopRealEDist_top_top : withTopRealEDist ⊤ ⊤ = 0 := by rfl

/-- The extended Euclidean distance between finite reals `a` and `b` is `ENNReal.ofReal |a - b|`. -/
@[simp] theorem withTopRealEDist_coe_coe (a b : ℝ) :
    withTopRealEDist (a : WithTop ℝ) (b : WithTop ℝ) = ENNReal.ofReal |a - b| := by rfl

/-- The extended Euclidean distance from `⊤` to any finite real is `⊤`. -/
@[simp] theorem withTopRealEDist_top_coe (b : ℝ) :
    withTopRealEDist ⊤ (b : WithTop ℝ) = ⊤ := by rfl

/-- The extended Euclidean distance from any finite real to `⊤` is `⊤`. -/
@[simp] theorem withTopRealEDist_coe_top (a : ℝ) :
    withTopRealEDist (a : WithTop ℝ) ⊤ = ⊤ := by rfl

/-- Reflexivity of `withTopRealEDist`. -/
@[simp] theorem withTopRealEDist_self (x : WithTop ℝ) : withTopRealEDist x x = 0 := by
  cases x <;> simp [withTopRealEDist_top_top]

/-- Symmetry of `withTopRealEDist`. -/
theorem withTopRealEDist_comm (x y : WithTop ℝ) :
    withTopRealEDist x y = withTopRealEDist y x := by
  cases x <;> cases y <;> simp [abs_sub_comm]

/-- Triangle inequality for `withTopRealEDist`. -/
theorem withTopRealEDist_triangle (x y z : WithTop ℝ) :
    withTopRealEDist x z ≤ withTopRealEDist x y + withTopRealEDist y z := by
  cases x <;> cases y <;> cases z <;> simp only [withTopRealEDist_top_top,
    withTopRealEDist_coe_coe, withTopRealEDist_top_coe, withTopRealEDist_coe_top,
    zero_le, le_top, top_add, add_top]
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

/-- Definiteness of `withTopRealEDist`: distance vanishes if and only if the points agree. -/
theorem withTopRealEDist_eq_zero_iff {x y : WithTop ℝ} :
    withTopRealEDist x y = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [ENNReal.ofReal_eq_zero, sub_eq_zero]

namespace PersistencePoint

variable {κ : Type*}

/-- Extended $\ell_\infty$ distance between two indexed persistence points: equals
`max |p.birth - q.birth| (withTopRealEDist p.death q.death)` when `p.index = q.index`, and `⊤`
otherwise. -/
noncomputable def edist (p q : PersistencePoint κ) : ENNReal := by
  classical
  exact if p.index = q.index then
    max (ENNReal.ofReal |p.birth - q.birth|) (withTopRealEDist p.death q.death)
  else
    ⊤

/-- Definitional unfolding lemma for `PersistencePoint.edist`. -/
theorem edist_def (p q : PersistencePoint κ) :
    p.edist q = by
      classical
      exact if p.index = q.index then
        max (ENNReal.ofReal |p.birth - q.birth|) (withTopRealEDist p.death q.death)
      else
        ⊤ := by rfl

/-- When two persistence points share the same index, `edist` equals the $\ell_\infty$ distance
between their `(birth, death)` coordinates. -/
theorem edist_of_index_eq {p q : PersistencePoint κ} (h : p.index = q.index) :
    p.edist q = max (ENNReal.ofReal |p.birth - q.birth|) (withTopRealEDist p.death q.death) := by
  classical
  simp [edist_def, h]

/-- Two persistence points with distinct indices lie at extended distance `⊤`. -/
theorem edist_of_index_ne {p q : PersistencePoint κ} (h : p.index ≠ q.index) :
    p.edist q = ⊤ := by
  classical
  simp [edist_def, h]

/-- Reflexivity of `PersistencePoint.edist`. -/
@[simp] theorem edist_self (p : PersistencePoint κ) : p.edist p = 0 := by
  simp [edist_of_index_eq rfl]

/-- Symmetry of `PersistencePoint.edist`. -/
theorem edist_comm (p q : PersistencePoint κ) : p.edist q = q.edist p := by
  by_cases h : p.index = q.index
  · rw [edist_of_index_eq h, edist_of_index_eq h.symm, abs_sub_comm, withTopRealEDist_comm]
  · rw [edist_of_index_ne h, edist_of_index_ne (Ne.symm h)]

/-- Triangle inequality for `PersistencePoint.edist`. -/
theorem edist_triangle (p q r : PersistencePoint κ) :
    p.edist r ≤ p.edist q + q.edist r := by
  by_cases hpq : p.index = q.index
  · by_cases hqr : q.index = r.index
    · rw [edist_of_index_eq (hpq.trans hqr), edist_of_index_eq hpq, edist_of_index_eq hqr]
      refine max_le ?_ ?_
      · calc
          ENNReal.ofReal |p.birth - r.birth|
            ≤ ENNReal.ofReal (|p.birth - q.birth| + |q.birth - r.birth|) :=
              ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
          _ = ENNReal.ofReal |p.birth - q.birth| + ENNReal.ofReal |q.birth - r.birth| :=
              ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
          _ ≤ max (ENNReal.ofReal |p.birth - q.birth|) (withTopRealEDist p.death q.death) +
                max (ENNReal.ofReal |q.birth - r.birth|) (withTopRealEDist q.death r.death) :=
              add_le_add (le_max_left _ _) (le_max_left _ _)
      · calc
          withTopRealEDist p.death r.death
            ≤ withTopRealEDist p.death q.death + withTopRealEDist q.death r.death :=
              withTopRealEDist_triangle _ _ _
          _ ≤ max (ENNReal.ofReal |p.birth - q.birth|) (withTopRealEDist p.death q.death) +
                max (ENNReal.ofReal |q.birth - r.birth|) (withTopRealEDist q.death r.death) :=
              add_le_add (le_max_right _ _) (le_max_right _ _)
    · rw [edist_of_index_ne hqr, add_top]
      exact le_top
  · rw [edist_of_index_ne hpq, top_add]
    exact le_top

/-- Definiteness of `PersistencePoint.edist`: distance vanishes if and only if the points agree. -/
theorem edist_eq_zero_iff {p q : PersistencePoint κ} :
    p.edist q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ edist_self p⟩
  by_cases hidx : p.index = q.index
  · rw [edist_of_index_eq hidx] at h
    have h1 : ENNReal.ofReal |p.birth - q.birth| = 0 :=
      nonpos_iff_eq_zero.mp ((le_max_left _ _).trans_eq h)
    have h2 : withTopRealEDist p.death q.death = 0 :=
      nonpos_iff_eq_zero.mp ((le_max_right _ _).trans_eq h)
    rw [ENNReal.ofReal_eq_zero] at h1
    rw [withTopRealEDist_eq_zero_iff] at h2
    ext
    · exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
    · exact h2
    · exact hidx
  · rw [edist_of_index_ne hidx] at h
    exact absurd h ENNReal.top_ne_zero

/-- Extended $\ell_\infty$ distance from `p` to the diagonal `{(t, t) | t : ℝ}`, equal to
`|d - p.birth| / 2` when `p.death = (d : WithTop ℝ)` and `⊤` when `p.death = ⊤`. -/
noncomputable def diagEDist (p : PersistencePoint κ) : ENNReal :=
  match p.death with
  | ⊤ => ⊤
  | (d : ℝ) => ENNReal.ofReal (|d - p.birth| / 2)

/-- Definitional unfolding lemma for `PersistencePoint.diagEDist`. -/
theorem diagEDist_def (p : PersistencePoint κ) :
    p.diagEDist = match p.death with
      | ⊤ => ⊤
      | (d : ℝ) => ENNReal.ofReal (|d - p.birth| / 2) := by rfl

/-- An essential persistence point (`death = ⊤`) lies at distance `⊤` from the diagonal. -/
@[simp] theorem diagEDist_top (b : ℝ) (k : κ) :
    (⟨b, ⊤, k⟩ : PersistencePoint κ).diagEDist = ⊤ := by rfl

/-- A finite persistence point `(b, d, k)` lies at diagonal distance `ENNReal.ofReal (|d - b| / 2)`.
-/
@[simp] theorem diagEDist_coe (b d : ℝ) (k : κ) :
    (⟨b, (d : WithTop ℝ), k⟩ : PersistencePoint κ).diagEDist =
      ENNReal.ofReal (|d - b| / 2) := by rfl

/-- Triangle compatibility between point distance and distance to the diagonal: matching `p` to `q`
and `q` to the diagonal costs at least `p.diagEDist`. -/
theorem diagEDist_le_edist_add_diagEDist (p q : PersistencePoint κ) :
    p.diagEDist ≤ p.edist q + q.diagEDist := by
  by_cases hidx : p.index = q.index
  · rw [edist_of_index_eq hidx]
    rcases p with ⟨b₁, d₁, k₁⟩
    rcases q with ⟨b₂, d₂, k₂⟩
    cases d₁ <;> cases d₂ <;> simp only [diagEDist_top, diagEDist_coe, withTopRealEDist_top_top,
      withTopRealEDist_top_coe, withTopRealEDist_coe_top, withTopRealEDist_coe_coe,
      le_top, top_add, add_top, max_top_right]
    rename_i d₁ d₂
    rw [← ENNReal.ofReal_max,
      ← ENNReal.ofReal_add (le_max_of_le_left (abs_nonneg _)) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |d₁ - b₁| ≤ |d₁ - d₂| + |d₂ - b₁| := abs_sub_le d₁ d₂ b₁
    have h2 : |d₂ - b₁| ≤ |d₂ - b₂| + |b₂ - b₁| := abs_sub_le d₂ b₂ b₁
    have h3 : |b₂ - b₁| = |b₁ - b₂| := abs_sub_comm b₂ b₁
    have h4 : |b₁ - b₂| ≤ max |b₁ - b₂| |d₁ - d₂| := le_max_left _ _
    have h5 : |d₁ - d₂| ≤ max |b₁ - b₂| |d₁ - d₂| := le_max_right _ _
    linarith
  · rw [edist_of_index_ne hidx, top_add]
    exact le_top

/-- Symmetric triangle compatibility between diagonal distance and point distance. -/
theorem diagEDist_le_diagEDist_add_edist (p q : PersistencePoint κ) :
    q.diagEDist ≤ p.diagEDist + p.edist q := by
  rw [add_comm, edist_comm]
  exact q.diagEDist_le_edist_add_diagEDist p

end PersistencePoint

/-! ### Partial Matchings and Bottleneck Distance -/

/-- A partial matching between two indexed persistence diagrams `D₁` and `D₂` is a finite
multiset of matched pairs whose first coordinates form a submultiset of `D₁` and whose second
coordinates form a submultiset of `D₂`. -/
structure PersistenceMatching {κ : Type*} (D₁ D₂ : PersistenceDiagram κ) where
  /-- Multiset of matched point pairs between `D₁` and `D₂`. -/
  pairs : Multiset (PersistencePoint κ × PersistencePoint κ)
  /-- Matched left endpoints form a submultiset of `D₁`. -/
  fst_le : pairs.map Prod.fst ≤ D₁
  /-- Matched right endpoints form a submultiset of `D₂`. -/
  snd_le : pairs.map Prod.snd ≤ D₂

namespace PersistenceMatching

variable {κ : Type*}

/-- The empty partial matching leaving every point of `D₁` and `D₂` unmatched. -/
def empty (D₁ D₂ : PersistenceDiagram κ) : PersistenceMatching D₁ D₂ where
  pairs := 0
  fst_le := Multiset.zero_le _
  snd_le := Multiset.zero_le _

instance (D₁ D₂ : PersistenceDiagram κ) : Inhabited (PersistenceMatching D₁ D₂) :=
  ⟨empty D₁ D₂⟩

/-- The identity matching pairing every point of `D` with itself. -/
def refl (D : PersistenceDiagram κ) : PersistenceMatching D D where
  pairs := D.map fun p ↦ (p, p)
  fst_le := by simp
  snd_le := by simp

/-- Swap the orientation of a partial matching from `D₁`–`D₂` to `D₂`–`D₁`. -/
def symm {D₁ D₂ : PersistenceDiagram κ} (M : PersistenceMatching D₁ D₂) :
    PersistenceMatching D₂ D₁ where
  pairs := M.pairs.map Prod.swap
  fst_le := by simpa [Function.comp_def] using M.snd_le
  snd_le := by simpa [Function.comp_def] using M.fst_le

/-- Reversing a partial matching twice recovers the original matching. -/
@[simp]
theorem symm_symm {D₁ D₂ : PersistenceDiagram κ} (M : PersistenceMatching D₁ D₂) :
    M.symm.symm = M := by
  cases M
  simp [symm]

/-- Extend a matching `M : PersistenceMatching D₁ D₂` to `(p ::ₘ D₁)` by leaving `p` unmatched. -/
def consLeft {D₁ D₂ : PersistenceDiagram κ} (p : PersistencePoint κ)
    (M : PersistenceMatching D₁ D₂) : PersistenceMatching (p ::ₘ D₁) D₂ where
  pairs := M.pairs
  fst_le := M.fst_le.trans (Multiset.le_cons_self _ _)
  snd_le := M.snd_le

/-- Extend a matching `M : PersistenceMatching D₁ D₂` to `(q ::ₘ D₂)` by leaving `q` unmatched. -/
def consRight {D₁ D₂ : PersistenceDiagram κ} (q : PersistencePoint κ)
    (M : PersistenceMatching D₁ D₂) : PersistenceMatching D₁ (q ::ₘ D₂) where
  pairs := M.pairs
  fst_le := M.fst_le
  snd_le := M.snd_le.trans (Multiset.le_cons_self _ _)

/-- Bottleneck cost of a partial matching: the supremum of `edist` over matched pairs and
`diagEDist` over unmatched points in `D₁` and `D₂`. -/
noncomputable def cost {D₁ D₂ : PersistenceDiagram κ}
    (M : PersistenceMatching D₁ D₂) : ENNReal :=
  let _ := Classical.decEq (PersistencePoint κ)
  max ((M.pairs.map fun pq ↦ pq.1.edist pq.2).sup)
    (max (((D₁ - M.pairs.map Prod.fst).map PersistencePoint.diagEDist).sup)
      (((D₂ - M.pairs.map Prod.snd).map PersistencePoint.diagEDist).sup))

/-- Definitional unfolding lemma for `PersistenceMatching.cost`. -/
theorem cost_def {D₁ D₂ : PersistenceDiagram κ}
    (M : PersistenceMatching D₁ D₂) :
    M.cost = max ((M.pairs.map fun pq ↦ pq.1.edist pq.2).sup)
      (max (((let _ := Classical.decEq (PersistencePoint κ);
          D₁ - M.pairs.map Prod.fst).map PersistencePoint.diagEDist).sup)
        (((let _ := Classical.decEq (PersistencePoint κ);
          D₂ - M.pairs.map Prod.snd).map PersistencePoint.diagEDist).sup)) := by rfl

/-- Characterization of `M.cost ≤ c` in terms of pair distances and unmatched diagonal
distances. -/
theorem cost_le_iff {D₁ D₂ : PersistenceDiagram κ}
    (M : PersistenceMatching D₁ D₂) (c : ENNReal) :
    M.cost ≤ c ↔
      (∀ pq ∈ M.pairs, pq.1.edist pq.2 ≤ c) ∧
      (∀ x ∈ (let _ := Classical.decEq (PersistencePoint κ); D₁ - M.pairs.map Prod.fst),
        x.diagEDist ≤ c) ∧
      (∀ y ∈ (let _ := Classical.decEq (PersistencePoint κ); D₂ - M.pairs.map Prod.snd),
        y.diagEDist ≤ c) := by
  let _ := Classical.decEq (PersistencePoint κ)
  simp only [cost_def, max_le_iff, Multiset.sup_le, Multiset.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

/-- The identity matching on `D` has cost `0`. -/
@[simp]
theorem cost_refl (D : PersistenceDiagram κ) : (refl D).cost = 0 := by
  let _ := Classical.decEq (PersistencePoint κ)
  rw [← nonpos_iff_eq_zero, cost_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro pq hpq
    rcases Multiset.mem_map.mp hpq with ⟨p, _, rfl⟩
    simp
  · intro x hx
    simp [refl] at hx
  · intro y hy
    simp [refl] at hy

private theorem cost_symm_le {D₁ D₂ : PersistenceDiagram κ} (M : PersistenceMatching D₁ D₂) :
    M.symm.cost ≤ M.cost := by
  let _ := Classical.decEq (PersistencePoint κ)
  rw [cost_le_iff]
  obtain ⟨h1, h2, h3⟩ := (M.cost_le_iff M.cost).mp le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro pq hpq
    rcases Multiset.mem_map.mp hpq with ⟨ab, hab, rfl⟩
    rw [Prod.snd_swap, Prod.fst_swap, PersistencePoint.edist_comm]
    exact h1 ab hab
  · intro x hx
    have hx' : x ∈ D₂ - M.pairs.map Prod.snd := by
      simpa [symm, Function.comp_def] using hx
    exact h3 x hx'
  · intro y hy
    have hy' : y ∈ D₁ - M.pairs.map Prod.fst := by
      simpa [symm, Function.comp_def] using hy
    exact h2 y hy'

/-- Reversing the orientation of a partial matching preserves its bottleneck cost. -/
@[simp]
theorem cost_symm {D₁ D₂ : PersistenceDiagram κ} (M : PersistenceMatching D₁ D₂) :
    M.symm.cost = M.cost :=
  le_antisymm (cost_symm_le M) (by simpa [symm_symm] using cost_symm_le M.symm)

/-- Leaving an inserted left point `p` unmatched raises the cost to at most
`max p.diagEDist M.cost`. -/
theorem cost_consLeft_le {D₁ D₂ : PersistenceDiagram κ} (p : PersistencePoint κ)
    (M : PersistenceMatching D₁ D₂) :
    (M.consLeft p).cost ≤ max p.diagEDist M.cost := by
  let _ := Classical.decEq (PersistencePoint κ)
  rw [cost_le_iff]
  obtain ⟨h1, h2, h3⟩ := (M.cost_le_iff M.cost).mp le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro pq hpq
    exact (h1 pq hpq).trans (le_max_right _ _)
  · intro x hx
    have hsub : (p ::ₘ D₁) - M.pairs.map Prod.fst = p ::ₘ (D₁ - M.pairs.map Prod.fst) :=
      Multiset.cons_sub_of_le p M.fst_le
    rw [consLeft, hsub, Multiset.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (h2 x hx).trans (le_max_right _ _)
  · intro y hy
    exact (h3 y hy).trans (le_max_right _ _)

/-- Leaving an inserted right point `q` unmatched raises the cost to at most
`max q.diagEDist M.cost`. -/
theorem cost_consRight_le {D₁ D₂ : PersistenceDiagram κ} (q : PersistencePoint κ)
    (M : PersistenceMatching D₁ D₂) :
    (M.consRight q).cost ≤ max q.diagEDist M.cost := by
  have h := cost_consLeft_le q M.symm
  rw [cost_symm] at h
  have hsym : (M.consRight q).symm = M.symm.consLeft q := by cases M; rfl
  rwa [← cost_symm (M.consRight q), hsym]

private theorem exists_compose_pairs {c₁ c₂ : ENNReal}
    {P₁₂ P₂₃ : Multiset (PersistencePoint κ × PersistencePoint κ)} :
    ∀ {D₂ : PersistenceDiagram κ},
      P₁₂.map Prod.snd ≤ D₂ →
      P₂₃.map Prod.fst ≤ D₂ →
      (∀ pq ∈ P₁₂, pq.1.edist pq.2 ≤ c₁) →
      (∀ qr ∈ P₂₃, qr.1.edist qr.2 ≤ c₂) →
      (∀ y ∈ (let _ := Classical.decEq (PersistencePoint κ); D₂ - P₁₂.map Prod.snd),
        y ∈ P₂₃.map Prod.fst → y.diagEDist ≤ c₁) →
      (∀ y ∈ (let _ := Classical.decEq (PersistencePoint κ); D₂ - P₂₃.map Prod.fst),
        y.diagEDist ≤ c₂) →
      ∃ P₁₃ : Multiset (PersistencePoint κ × PersistencePoint κ),
        P₁₃.map Prod.fst ≤ P₁₂.map Prod.fst ∧
        P₁₃.map Prod.snd ≤ P₂₃.map Prod.snd ∧
        (∀ pr ∈ P₁₃, pr.1.edist pr.2 ≤ c₁ + c₂) ∧
        (∀ x ∈ (let _ := Classical.decEq (PersistencePoint κ);
          P₁₂.map Prod.fst - P₁₃.map Prod.fst), x.diagEDist ≤ c₁ + c₂) ∧
        (∀ z ∈ (let _ := Classical.decEq (PersistencePoint κ);
          P₂₃.map Prod.snd - P₁₃.map Prod.snd), z.diagEDist ≤ c₁ + c₂) := by
  let _ := Classical.decEq (PersistencePoint κ)
  induction P₁₂ using Multiset.induction_on generalizing P₂₃ with
  | empty =>
    -- Step 1: Base case (`P₁₂ = 0`); leave all right endpoints unmatched via diagonal triangle.
    intro D₂ _ h_fst _ hP₂₃ hU₁ _
    refine ⟨0, le_rfl, Multiset.zero_le _, by simp, by simp, ?_⟩
    intro z hz
    rw [Multiset.map_zero, Multiset.sub_zero, Multiset.mem_map] at hz
    rcases hz with ⟨⟨y, z⟩, hyz, rfl⟩
    have hy_mem : y ∈ P₂₃.map Prod.fst := Multiset.mem_map_of_mem Prod.fst hyz
    have hy_D₂ : y ∈ D₂ := Multiset.mem_of_le h_fst hy_mem
    exact (y.diagEDist_le_diagEDist_add_edist z).trans
      (add_le_add (hU₁ y (by simpa using hy_D₂) hy_mem) (hP₂₃ (y, z) hyz))
  | cons ab P₁₂ ih =>
    rcases ab with ⟨x, y⟩
    intro D₂ h_snd h_fst hP₁₂ hP₂₃ hU₁ hU₂
    rw [Multiset.map_cons] at h_snd
    have hy_D₂ : y ∈ D₂ := Multiset.mem_of_le h_snd (Multiset.mem_cons_self y _)
    have hxy : x.edist y ≤ c₁ := hP₁₂ (x, y) (Multiset.mem_cons_self _ _)
    have hP₁₂' : ∀ pq ∈ P₁₂, pq.1.edist pq.2 ≤ c₁ :=
      fun pq hpq ↦ hP₁₂ pq (Multiset.mem_cons_of_mem hpq)
    by_cases hy_fst : y ∈ P₂₃.map Prod.fst
    · -- Step 2a: `y` is matched to some `z` in `P₂₃`; compose `(x, y)` with `(y, z)`.
      rcases Multiset.mem_map.mp hy_fst with ⟨⟨y', z⟩, hyz, hy'_eq⟩
      dsimp only at hy'_eq
      subst y'
      set P₂₃' := P₂₃.erase (y, z)
      have hP₂₃_eq : (y, z) ::ₘ P₂₃' = P₂₃ := Multiset.cons_erase hyz
      have hD₂_eq : y ::ₘ D₂.erase y = D₂ := Multiset.cons_erase hy_D₂
      have h_snd' : P₁₂.map Prod.snd ≤ D₂.erase y :=
        (Multiset.cons_le_cons_iff y).mp (hD₂_eq.symm ▸ h_snd)
      have h_fst' : P₂₃'.map Prod.fst ≤ D₂.erase y :=
        (Multiset.cons_le_cons_iff y).mp (by
          change (y, z).1 ::ₘ P₂₃'.map Prod.fst ≤ y ::ₘ D₂.erase y
          rwa [← Multiset.map_cons, hP₂₃_eq, hD₂_eq])
      have hP₂₃' : ∀ qr ∈ P₂₃', qr.1.edist qr.2 ≤ c₂ :=
        fun qr hqr ↦ hP₂₃ qr (Multiset.mem_of_mem_erase hqr)
      have hU₁' : ∀ w ∈ D₂.erase y - P₁₂.map Prod.snd,
          w ∈ P₂₃'.map Prod.fst → w.diagEDist ≤ c₁ := by
        intro w hw hw_fst
        have hsub : D₂.erase y - P₁₂.map Prod.snd =
            D₂ - ((x, y) ::ₘ P₁₂).map Prod.snd := by
          rw [Multiset.map_cons, Multiset.sub_cons]
        rw [hsub] at hw
        have hw_fst' : w ∈ P₂₃.map Prod.fst := by
          rw [← hP₂₃_eq, Multiset.map_cons]
          exact Multiset.mem_cons_of_mem hw_fst
        exact hU₁ w hw hw_fst'
      have hU₂' : ∀ w ∈ D₂.erase y - P₂₃'.map Prod.fst, w.diagEDist ≤ c₂ := by
        intro w hw
        have hsub : D₂.erase y - P₂₃'.map Prod.fst = D₂ - P₂₃.map Prod.fst := by
          rw [← hP₂₃_eq, Multiset.map_cons, Multiset.sub_cons]
        rw [hsub] at hw
        exact hU₂ w hw
      obtain ⟨P₁₃', h1, h2, h3, h4, h5⟩ := ih h_snd' h_fst' hP₁₂' hP₂₃' hU₁' hU₂'
      refine ⟨(x, z) ::ₘ P₁₃', ?_, ?_, ?_, ?_, ?_⟩
      · simpa using Multiset.cons_le_cons x h1
      · rw [← hP₂₃_eq]
        simpa using Multiset.cons_le_cons z h2
      · intro pr hpr
        rw [Multiset.mem_cons] at hpr
        rcases hpr with rfl | hpr
        · exact (x.edist_triangle y z).trans (add_le_add hxy (hP₂₃ (y, z) hyz))
        · exact h3 pr hpr
      · intro w hw
        rw [Multiset.map_cons, Multiset.map_cons, Multiset.sub_cons, Multiset.erase_cons_head] at hw
        exact h4 w hw
      · intro w hw
        rw [← hP₂₃_eq, Multiset.map_cons, Multiset.map_cons, Multiset.sub_cons,
          Multiset.erase_cons_head] at hw
        exact h5 w hw
    · -- Step 2b: `y` is unmatched in `P₂₃`; send `x` to the diagonal via `y`.
      have hy_unmatched : y ∈ D₂ - P₂₃.map Prod.fst := by
        rw [Multiset.mem_sub, Multiset.count_eq_zero_of_notMem hy_fst]
        exact Multiset.count_pos.mpr hy_D₂
      have hy_diag : y.diagEDist ≤ c₂ := hU₂ y hy_unmatched
      have hx_diag : x.diagEDist ≤ c₁ + c₂ :=
        (x.diagEDist_le_edist_add_diagEDist y).trans (add_le_add hxy hy_diag)
      have h_snd' : P₁₂.map Prod.snd ≤ D₂ := (Multiset.le_cons_self _ _).trans h_snd
      have hU₁' : ∀ w ∈ D₂ - P₁₂.map Prod.snd,
          w ∈ P₂₃.map Prod.fst → w.diagEDist ≤ c₁ := by
        intro w hw hw_fst
        have hwy : w ≠ y := fun h ↦ hy_fst (h ▸ hw_fst)
        have hw_sub : w ∈ D₂ - ((x, y) ::ₘ P₁₂).map Prod.snd := by
          rw [Multiset.mem_sub] at hw
          rw [Multiset.mem_sub, Multiset.map_cons]
          simpa [Multiset.count_cons_of_ne hwy] using hw
        exact hU₁ w hw_sub hw_fst
      obtain ⟨P₁₃', h1, h2, h3, h4, h5⟩ := ih h_snd' h_fst hP₁₂' hP₂₃ hU₁' hU₂
      refine ⟨P₁₃', h1.trans ((Multiset.map_cons _ _ _).symm ▸ Multiset.le_cons_self _ _),
        h2, h3, ?_, h5⟩
      intro w hw
      have hsub : ((x, y) ::ₘ P₁₂).map Prod.fst - P₁₃'.map Prod.fst =
          x ::ₘ (P₁₂.map Prod.fst - P₁₃'.map Prod.fst) := by
        rw [Multiset.map_cons]
        exact Multiset.cons_sub_of_le x h1
      rw [hsub, Multiset.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hx_diag
      · exact h4 w hw

/-- Inductive composition of two partial matchings `M₁₂` and `M₂₃` through `D₂`, yielding a
partial matching `M₁₃` between `D₁` and `D₃` of cost at most `M₁₂.cost + M₂₃.cost`. -/
theorem exists_comp_cost_le {D₁ D₂ D₃ : PersistenceDiagram κ}
    (M₁₂ : PersistenceMatching D₁ D₂) (M₂₃ : PersistenceMatching D₂ D₃) :
    ∃ M₁₃ : PersistenceMatching D₁ D₃, M₁₃.cost ≤ M₁₂.cost + M₂₃.cost := by
  let _ := Classical.decEq (PersistencePoint κ)
  obtain ⟨h12, h1, h2a⟩ := (M₁₂.cost_le_iff M₁₂.cost).mp le_rfl
  obtain ⟨h23, h2b, h3⟩ := (M₂₃.cost_le_iff M₂₃.cost).mp le_rfl
  obtain ⟨P₁₃, h_fst, h_snd, h_pairs, h_left, h_right⟩ :=
    exists_compose_pairs M₁₂.snd_le M₂₃.fst_le h12 h23 (fun y hy _ ↦ h2a y hy) h2b
  refine ⟨⟨P₁₃, h_fst.trans M₁₂.fst_le, h_snd.trans M₂₃.snd_le⟩, ?_⟩
  rw [cost_le_iff]
  refine ⟨h_pairs, ?_, ?_⟩
  · intro x hx
    have hsplit : D₁ - P₁₃.map Prod.fst =
        (D₁ - M₁₂.pairs.map Prod.fst) + (M₁₂.pairs.map Prod.fst - P₁₃.map Prod.fst) :=
      (tsub_add_tsub_cancel M₁₂.fst_le h_fst).symm
    rw [hsplit, Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact (h1 x hx).trans le_self_add
    · exact h_left x hx
  · intro z hz
    have hsplit : D₃ - P₁₃.map Prod.snd =
        (D₃ - M₂₃.pairs.map Prod.snd) + (M₂₃.pairs.map Prod.snd - P₁₃.map Prod.snd) :=
      (tsub_add_tsub_cancel M₂₃.snd_le h_snd).symm
    rw [hsplit, Multiset.mem_add] at hz
    rcases hz with hz | hz
    · exact (h3 z hz).trans le_add_self
    · exact h_right z hz

end PersistenceMatching

/-! ### Extended Bottleneck Distance and Stability Properties -/

section BottleneckDistance

variable {κ : Type*}

/-- The extended bottleneck distance `d_B(D₁, D₂)` between two indexed persistence diagrams,
defined as the infimum of `M.cost` over all partial matchings `M : PersistenceMatching D₁ D₂`. -/
noncomputable def bottleneckDist (D₁ D₂ : PersistenceDiagram κ) : ENNReal :=
  ⨅ M : PersistenceMatching D₁ D₂, M.cost

/-- Definitional unfolding lemma for `bottleneckDist`. -/
theorem bottleneckDist_def (D₁ D₂ : PersistenceDiagram κ) :
    bottleneckDist D₁ D₂ = ⨅ M : PersistenceMatching D₁ D₂, M.cost := by rfl

/-- The extended bottleneck distance is bounded above by the cost of any partial matching. -/
theorem bottleneckDist_le_cost {D₁ D₂ : PersistenceDiagram κ}
    (M : PersistenceMatching D₁ D₂) : bottleneckDist D₁ D₂ ≤ M.cost := iInf_le _ M

/-- Existence of a partial matching of cost at most `c` implies `bottleneckDist D₁ D₂ ≤ c`. -/
theorem bottleneckDist_le_of_exists {D₁ D₂ : PersistenceDiagram κ} {c : ENNReal}
    (h : ∃ M : PersistenceMatching D₁ D₂, M.cost ≤ c) : bottleneckDist D₁ D₂ ≤ c := by
  rcases h with ⟨M, hM⟩
  exact (bottleneckDist_le_cost M).trans hM

/-- Lower bound characterization for `bottleneckDist`: `c ≤ bottleneckDist D₁ D₂` holds if and
only if every partial matching has cost at least `c`. -/
theorem le_bottleneckDist_iff {D₁ D₂ : PersistenceDiagram κ} {c : ENNReal} :
    c ≤ bottleneckDist D₁ D₂ ↔ ∀ M : PersistenceMatching D₁ D₂, c ≤ M.cost := le_iInf_iff

/-- Reflexivity of the extended bottleneck distance. -/
@[simp]
theorem bottleneckDist_self (D : PersistenceDiagram κ) : bottleneckDist D D = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (bottleneckDist_le_cost (PersistenceMatching.refl D)).trans_eq
    (PersistenceMatching.cost_refl D)

/-- Symmetry of the extended bottleneck distance. -/
theorem bottleneckDist_comm (D₁ D₂ : PersistenceDiagram κ) :
    bottleneckDist D₁ D₂ = bottleneckDist D₂ D₁ := by
  have h : ∀ A B : PersistenceDiagram κ, bottleneckDist A B ≤ bottleneckDist B A := fun A B ↦
    le_iInf fun M ↦ (bottleneckDist_le_cost M.symm).trans_eq (PersistenceMatching.cost_symm M)
  exact le_antisymm (h D₁ D₂) (h D₂ D₁)

/-- Triangle inequality for the extended bottleneck distance on indexed persistence diagrams. -/
theorem bottleneckDist_triangle (D₁ D₂ D₃ : PersistenceDiagram κ) :
    bottleneckDist D₁ D₃ ≤ bottleneckDist D₁ D₂ + bottleneckDist D₂ D₃ := by
  by_cases htop : bottleneckDist D₁ D₂ + bottleneckDist D₂ D₃ = ⊤
  · rw [htop]; exact le_top
  · have h12_ne : bottleneckDist D₁ D₂ ≠ ⊤ := fun h ↦ htop (by simp [h])
    have h23_ne : bottleneckDist D₂ D₃ ≠ ⊤ := fun h ↦ htop (by simp [h])
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε2 : (0 : ENNReal) < (ε : ENNReal) / 2 :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
    have h12_lt : bottleneckDist D₁ D₂ < bottleneckDist D₁ D₂ + (ε : ENNReal) / 2 :=
      ENNReal.lt_add_right h12_ne hε2.ne'
    have h23_lt : bottleneckDist D₂ D₃ < bottleneckDist D₂ D₃ + (ε : ENNReal) / 2 :=
      ENNReal.lt_add_right h23_ne hε2.ne'
    obtain ⟨M₁₂, hM₁₂⟩ := iInf_lt_iff.mp h12_lt
    obtain ⟨M₂₃, hM₂₃⟩ := iInf_lt_iff.mp h23_lt
    obtain ⟨M₁₃, hM₁₃⟩ := M₁₂.exists_comp_cost_le M₂₃
    calc
      bottleneckDist D₁ D₃ ≤ M₁₃.cost := bottleneckDist_le_cost M₁₃
      _ ≤ M₁₂.cost + M₂₃.cost := hM₁₃
      _ ≤ (bottleneckDist D₁ D₂ + (ε : ENNReal) / 2) +
            (bottleneckDist D₂ D₃ + (ε : ENNReal) / 2) :=
          add_le_add hM₁₂.le hM₂₃.le
      _ = bottleneckDist D₁ D₂ + bottleneckDist D₂ D₃ + ε := by
          rw [add_assoc, add_left_comm ((ε : ENNReal) / 2), ← add_assoc, ENNReal.add_halves]

/-- Bijection upper bound: if `p, q : Fin n → PersistencePoint κ` satisfy
`(p i).edist (q (e i)) ≤ c` for a permutation `e : Equiv.Perm (Fin n)`, then
`bottleneckDist (List.ofFn p) (List.ofFn q) ≤ c`. -/
theorem bottleneckDist_le_of_bijection {n : ℕ} (p q : Fin n → PersistencePoint κ)
    (e : Equiv.Perm (Fin n)) {c : ENNReal}
    (h : ∀ i : Fin n, (p i).edist (q (e i)) ≤ c) :
    bottleneckDist (List.ofFn p : PersistenceDiagram κ)
      (List.ofFn q : PersistenceDiagram κ) ≤ c := by
  let _ := Classical.decEq (PersistencePoint κ)
  let pairs : Multiset (PersistencePoint κ × PersistencePoint κ) :=
    (List.ofFn fun i : Fin n ↦ (p i, q (e i)) : Multiset _)
  have hfst : pairs.map Prod.fst = (List.ofFn p : Multiset _) := by
    simp [pairs, Multiset.map_coe, List.map_ofFn, Function.comp_def]
  have hsnd : pairs.map Prod.snd = (List.ofFn q : Multiset _) := by
    have hcomp : pairs.map Prod.snd = (List.ofFn (q ∘ e) : Multiset _) := by
      simp [pairs, Multiset.map_coe, List.map_ofFn, Function.comp_def]
    rw [hcomp]
    exact Quot.sound (e.ofFn_comp_perm q)
  let M : PersistenceMatching (List.ofFn p : PersistenceDiagram κ)
      (List.ofFn q : PersistenceDiagram κ) :=
    { pairs := pairs, fst_le := hfst.le, snd_le := hsnd.le }
  refine (bottleneckDist_le_cost M).trans ?_
  rw [PersistenceMatching.cost_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro pq hpq
    rw [Multiset.mem_coe, List.mem_ofFn] at hpq
    rcases hpq with ⟨i, rfl⟩
    exact h i
  · intro x hx; simp [M, hfst] at hx
  · intro y hy; simp [M, hsnd] at hy

/-- Diagonal-insertion stability on the left: adding a point `p` with `p.diagEDist ≤ c` increases
the bottleneck distance to at most `max c (bottleneckDist D₁ D₂)`. -/
theorem bottleneckDist_cons_le (p : PersistencePoint κ) (D₁ D₂ : PersistenceDiagram κ)
    {c : ENNReal} (hp : p.diagEDist ≤ c) :
    bottleneckDist (p ::ₘ D₁) D₂ ≤ max c (bottleneckDist D₁ D₂) := by
  have hle : bottleneckDist (p ::ₘ D₁) D₂ ≤ ⨅ M : PersistenceMatching D₁ D₂, c ⊔ M.cost :=
    le_iInf fun M ↦ (bottleneckDist_le_cost (M.consLeft p)).trans
      ((M.cost_consLeft_le p).trans (max_le_max_right _ hp))
  exact hle.trans_eq (sup_iInf_eq c (fun M : PersistenceMatching D₁ D₂ ↦ M.cost)).symm

/-- Diagonal-insertion stability on the right: adding a point `q` with `q.diagEDist ≤ c` increases
the bottleneck distance to at most `max c (bottleneckDist D₁ D₂)`. -/
theorem bottleneckDist_cons_right_le (D₁ : PersistenceDiagram κ) (q : PersistencePoint κ)
    (D₂ : PersistenceDiagram κ) {c : ENNReal} (hq : q.diagEDist ≤ c) :
    bottleneckDist D₁ (q ::ₘ D₂) ≤ max c (bottleneckDist D₁ D₂) := by
  rw [bottleneckDist_comm D₁ (q ::ₘ D₂), bottleneckDist_comm D₁ D₂]
  exact bottleneckDist_cons_le q D₂ D₁ hq

/-- The empty matching bounds `bottleneckDist D₁ D₂` by the maximum diagonal distance of all
points in `D₁` and `D₂`. -/
theorem bottleneckDist_le_sup_diagEDist (D₁ D₂ : PersistenceDiagram κ) :
    bottleneckDist D₁ D₂ ≤
      max ((D₁.map PersistencePoint.diagEDist).sup)
        ((D₂.map PersistencePoint.diagEDist).sup) := by
  refine (bottleneckDist_le_cost (PersistenceMatching.empty D₁ D₂)).trans ?_
  let _ := Classical.decEq (PersistencePoint κ)
  simp [PersistenceMatching.cost_def, PersistenceMatching.empty]

/-! ### Exact Evaluations on Benchmark Diagrams -/

/-- The extended bottleneck distance from the empty diagram `0` to itself is `0`. -/
theorem bottleneckDist_zero_zero : bottleneckDist (0 : PersistenceDiagram κ) 0 = 0 :=
  bottleneckDist_self 0

/-- The bottleneck distance from a singleton diagram `{p}` to the empty diagram `0` equals the
extended diagonal distance `p.diagEDist`. -/
theorem bottleneckDist_singleton_zero (p : PersistencePoint κ) :
    bottleneckDist ({p} : PersistenceDiagram κ) 0 = p.diagEDist := by
  apply le_antisymm
  · simpa using bottleneckDist_cons_le p 0 0 le_rfl
  · rw [le_bottleneckDist_iff]
    intro M
    have hpairs : M.pairs = 0 := by
      have hsnd := M.snd_le
      rw [nonpos_iff_eq_zero, Multiset.map_eq_zero] at hsnd
      exact hsnd
    let _ := Classical.decEq (PersistencePoint κ)
    rw [PersistenceMatching.cost_def, hpairs]
    simp

/-- An essential feature (`death = ⊤`) lies at extended bottleneck distance `⊤` from the empty
diagram, while remaining at distance `0` from itself. -/
theorem bottleneckDist_singleton_top_zero (b : ℝ) (k : κ) :
    bottleneckDist ({⟨b, ⊤, k⟩} : PersistenceDiagram κ) 0 = ⊤ := by
  simp [bottleneckDist_singleton_zero]

/-- Two essential features with distinct indices lie at extended bottleneck distance `⊤`. -/
theorem bottleneckDist_singleton_index_ne_top {b₁ b₂ : ℝ} {k₁ k₂ : κ} (hk : k₁ ≠ k₂) :
    bottleneckDist ({⟨b₁, ⊤, k₁⟩} : PersistenceDiagram κ) {⟨b₂, ⊤, k₂⟩} = ⊤ := by
  rw [eq_top_iff, le_bottleneckDist_iff]
  intro M
  let _ := Classical.decEq (PersistencePoint κ)
  by_cases hp : M.pairs = 0
  · rw [PersistenceMatching.cost_def, hp]; simp
  · obtain ⟨ab, hab⟩ := Multiset.exists_mem_of_ne_zero hp
    have ha : ab.1 = ⟨b₁, ⊤, k₁⟩ :=
      Multiset.mem_singleton.mp (Multiset.mem_of_le M.fst_le (Multiset.mem_map_of_mem _ hab))
    have hb : ab.2 = ⟨b₂, ⊤, k₂⟩ :=
      Multiset.mem_singleton.mp (Multiset.mem_of_le M.snd_le (Multiset.mem_map_of_mem _ hab))
    have hed : ab.1.edist ab.2 = ⊤ := by
      rw [ha, hb]; exact PersistencePoint.edist_of_index_ne hk
    have hle : ab.1.edist ab.2 ≤ M.cost := by
      rw [PersistenceMatching.cost_def]
      refine (Multiset.le_sup ?_).trans (le_max_left _ _)
      exact Multiset.mem_map_of_mem _ hab
    rwa [hed] at hle

end BottleneckDistance

end Metric
