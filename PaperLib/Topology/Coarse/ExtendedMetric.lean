/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Coarse.AsymptoticDimension
public import PaperLib.Topology.Coarse.Maps

import PaperLib.Topology.Coarse.Invariance

/-!
# Extended-Metric Quasi-Isometries, Discrete Extended Metrics, and Partition Dimension

This module extends the coarse asymptotic dimension framework of `PaperLib.Topology.Coarse` to
general pseudo-extended metric spaces (`PseudoEMetricSpace X`), allowing infinite distances between
distinct coarse connected components. All results are proved unconditionally under standard Lean
axioms.

1. **Extended-metric quasi-isometries**: `PaperLib.EMetric.IsQuasiIsometricEmbedding`,
   `PaperLib.EMetric.IsQuasiIsometry`, and `PaperLib.EMetric.IsQuasiIsometric` on
   `[PseudoEMetricSpace X]` and `[PseudoEMetricSpace Y]`, together with projection/monotonicity API,
   finite-component preservation, equivalence-relation properties (`refl`, `symm`, `trans`), and
   composition closure.
2. **Coarse-structure bridges and asymptotic-dimension invariance**: every
   `PaperLib.EMetric.IsQuasiIsometricEmbedding` is a `CoarseSpace.IsCoarseEmbedding` for
   `CoarseSpace.ofPseudoEMetricSpace`, and every `PaperLib.EMetric.IsQuasiIsometry` is a
   `CoarseSpace.IsCoarseEquiv`, yielding invariance of `CoarseSpace.HasAsymptoticDimLE` and
   `CoarseSpace.asymptoticDim`.
3. **Discrete `WithTop ℕ`-valued extended metrics**: `PaperLib.PseudoEMetricSpace.ofENatDist` lifts
   any symmetric triangle-inequality-satisfying `ℕ∞`-valued distance `d : X → X → ℕ∞` with
   `d x x = 0` to a canonical `PseudoEMetricSpace X` with `edist x y = (d x y).toENNReal`.
4. **Partition characterization of asymptotic dimension and finite unions**:
   `PaperLib.CoarseSpace.hasAsymptoticDimLE_of_forall_bounded_partition` characterizes
   `CoarseSpace.HasAsymptoticDimLE n X` on `ofPseudoEMetricSpace X` via uniformly bounded covers
   whose closed `s`-balls (`s ≥ 1`) meet at most `n + 1` members, alongside
   `PaperLib.CoarseSpace.hasAsymptoticDimLESet_iUnion_finset` for `Finset`-indexed unions.

## Main definitions

* `PaperLib.EMetric.IsQuasiIsometricEmbedding`: `(a, b)`-quasi-isometric embedding between
  pseudo-extended metric spaces.
* `PaperLib.EMetric.IsQuasiIsometry`: `(a, b, R)`-quasi-isometry (`IsQuasiIsometricEmbedding` with
  `R`-coarsely surjective image).
* `PaperLib.EMetric.IsQuasiIsometric`: existence of a quasi-isometry between two pseudo-extended
  metric spaces.
* `PaperLib.PseudoEMetricSpace.ofENatDist`: canonical `PseudoEMetricSpace` induced by a
  `WithTop ℕ`-valued extended metric.

## Main results

* `PaperLib.EMetric.IsQuasiIsometricEmbedding.mono`,
  `PaperLib.EMetric.IsQuasiIsometricEmbedding.edist_lt_top_iff`,
  `PaperLib.EMetric.IsQuasiIsometricEmbedding.edist_eq_top_iff`,
  `PaperLib.EMetric.IsQuasiIsometricEmbedding.comp`,
  `PaperLib.EMetric.IsQuasiIsometry.mono`, `PaperLib.EMetric.IsQuasiIsometry.comp`.
* `PaperLib.EMetric.IsQuasiIsometricEmbedding.isCoarseEmbedding`,
  `PaperLib.EMetric.IsQuasiIsometry.isCoarselyDense_range`,
  `PaperLib.EMetric.IsQuasiIsometry.isCoarseEquiv`.
* `PaperLib.EMetric.IsQuasiIsometry.hasAsymptoticDimLE_iff`,
  `PaperLib.EMetric.IsQuasiIsometry.asymptoticDim_eq`.
* `PaperLib.EMetric.IsQuasiIsometric.hasAsymptoticDimLE_iff`,
  `PaperLib.EMetric.IsQuasiIsometric.asymptoticDim_eq`.
* `PaperLib.EMetric.IsQuasiIsometric.refl`, `PaperLib.EMetric.IsQuasiIsometric.symm`,
  `PaperLib.EMetric.IsQuasiIsometric.trans`.
* `PaperLib.PseudoEMetricSpace.edist_ofENatDist`.
* `PaperLib.CoarseSpace.hasAsymptoticDimLE_of_forall_bounded_partition`,
  `PaperLib.CoarseSpace.hasAsymptoticDimLESet_iUnion_finset`.
* `PaperLib.EMetric.isQuasiIsometricEmbedding_sumInl_int`,
  `PaperLib.EMetric.not_isQuasiIsometricEmbedding_nat_unit`.

## References

* M. Gromov, *Asymptotic invariants of infinite groups*, in *Geometric Group Theory, Vol. 2*,
  London Math. Soc. Lecture Note Ser. 182, Cambridge Univ. Press, 1993, Section 1.E.
* J. Roe, *Lectures on Coarse Geometry*, University Lecture Series 31, Amer. Math. Soc., 2003,
  Chapters 1 and 9.
* Ruijun Wang, *Finite Borel asymptotic dimension of bounded-to-one commutative monoid actions*,
  arXiv:2609.17177 (2026) (source licensed under CC BY 4.0).

## Tags

quasi-isometry, extended metric, coarse space, asymptotic dimension
-/

public section

open Set Function
open scoped SetRel NNReal ENNReal

namespace PaperLib

namespace EMetric

section Definitions

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

/-- A map `f : X → Y` between pseudo-extended metric spaces is an `(a, b)`-quasi-isometric
embedding (`a, b : ℝ≥0`) if `1 ≤ a` and both `edist (f x) (f x') ≤ a * edist x x' + b` and
`edist x x' ≤ a * edist (f x) (f x') + b` hold for all `x, x' : X`. -/
@[expose]
def IsQuasiIsometricEmbedding (a b : ℝ≥0) (f : X → Y) : Prop :=
  1 ≤ a ∧ ∀ x x' : X,
    edist (f x) (f x') ≤ (a : ℝ≥0∞) * edist x x' + b ∧
      edist x x' ≤ (a : ℝ≥0∞) * edist (f x) (f x') + b

/-- Definitional unfolding of `PaperLib.EMetric.IsQuasiIsometricEmbedding`. -/
theorem isQuasiIsometricEmbedding_def (a b : ℝ≥0) (f : X → Y) :
    IsQuasiIsometricEmbedding a b f ↔
      1 ≤ a ∧ ∀ x x' : X,
        edist (f x) (f x') ≤ (a : ℝ≥0∞) * edist x x' + b ∧
          edist x x' ≤ (a : ℝ≥0∞) * edist (f x) (f x') + b :=
  .rfl

/-- Logical characterization of `PaperLib.EMetric.IsQuasiIsometricEmbedding`. -/
theorem isQuasiIsometricEmbedding_iff {a b : ℝ≥0} {f : X → Y} :
    IsQuasiIsometricEmbedding a b f ↔
      1 ≤ a ∧ ∀ x x' : X,
        edist (f x) (f x') ≤ (a : ℝ≥0∞) * edist x x' + b ∧
          edist x x' ≤ (a : ℝ≥0∞) * edist (f x) (f x') + b :=
  .rfl

/-- The multiplicative constant of a quasi-isometric embedding satisfies `1 ≤ a`. -/
theorem IsQuasiIsometricEmbedding.one_le {a b : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding a b f) : 1 ≤ a :=
  hf.1

/-- Upper distance distortion bound of a quasi-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.edist_map_le {a b : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding a b f) (x x' : X) :
    edist (f x) (f x') ≤ (a : ℝ≥0∞) * edist x x' + b :=
  (hf.2 x x').1

/-- Lower distance distortion bound of a quasi-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.le_edist_map {a b : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding a b f) (x x' : X) :
    edist x x' ≤ (a : ℝ≥0∞) * edist (f x) (f x') + b :=
  (hf.2 x x').2

/-- The identity map on a pseudo-extended metric space is a `(1, 0)`-quasi-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.id : IsQuasiIsometricEmbedding 1 0 (id : X → X) :=
  ⟨le_rfl, fun _ _ ↦ by simp⟩

/-- Monotonicity of `IsQuasiIsometricEmbedding` in the distortion constants `(a, b)`. -/
theorem IsQuasiIsometricEmbedding.mono {a a' b b' : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding a b f) (ha : a ≤ a') (hb : b ≤ b') :
    IsQuasiIsometricEmbedding a' b' f :=
  ⟨hf.1.trans ha, fun x x' ↦
    ⟨(hf.edist_map_le x x').trans (by gcongr), (hf.le_edist_map x x').trans (by gcongr)⟩⟩

/-- Quasi-isometric embeddings preserve and reflect finite extended distances. -/
theorem IsQuasiIsometricEmbedding.edist_lt_top_iff {a b : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding a b f) (x x' : X) :
    edist (f x) (f x') < ⊤ ↔ edist x x' < ⊤ := by
  constructor <;> intro h
  · exact (hf.le_edist_map x x').trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top h, ENNReal.coe_lt_top⟩)
  · exact (hf.edist_map_le x x').trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top h, ENNReal.coe_lt_top⟩)

/-- Quasi-isometric embeddings preserve and reflect infinite extended distances. -/
theorem IsQuasiIsometricEmbedding.edist_eq_top_iff {a b : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding a b f) (x x' : X) :
    edist (f x) (f x') = ⊤ ↔ edist x x' = ⊤ := by
  simp only [← not_lt_top_iff, hf.edist_lt_top_iff]

/-- A map `f : X → Y` between pseudo-extended metric spaces is an `(a, b, R)`-quasi-isometry
(`a, b, R : ℝ≥0`) if it is an `(a, b)`-quasi-isometric embedding whose image is `R`-coarsely
surjective (`∀ y : Y, ∃ x : X, edist (f x) y ≤ R`). -/
@[expose]
def IsQuasiIsometry (a b R : ℝ≥0) (f : X → Y) : Prop :=
  IsQuasiIsometricEmbedding a b f ∧ ∀ y : Y, ∃ x : X, edist (f x) y ≤ R

/-- Definitional unfolding of `PaperLib.EMetric.IsQuasiIsometry`. -/
theorem isQuasiIsometry_def (a b R : ℝ≥0) (f : X → Y) :
    IsQuasiIsometry a b R f ↔
      IsQuasiIsometricEmbedding a b f ∧ ∀ y : Y, ∃ x : X, edist (f x) y ≤ R :=
  .rfl

/-- Logical characterization of `PaperLib.EMetric.IsQuasiIsometry`. -/
theorem isQuasiIsometry_iff {a b R : ℝ≥0} {f : X → Y} :
    IsQuasiIsometry a b R f ↔
      IsQuasiIsometricEmbedding a b f ∧ ∀ y : Y, ∃ x : X, edist (f x) y ≤ R :=
  .rfl

/-- An `(a, b, R)`-quasi-isometry is an `(a, b)`-quasi-isometric embedding. -/
theorem IsQuasiIsometry.isQuasiIsometricEmbedding {a b R : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometry a b R f) : IsQuasiIsometricEmbedding a b f :=
  hf.1

/-- Coarse surjectivity of an `(a, b, R)`-quasi-isometry. -/
theorem IsQuasiIsometry.exists_edist_le {a b R : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometry a b R f) (y : Y) : ∃ x : X, edist (f x) y ≤ R :=
  hf.2 y

/-- Monotonicity of `IsQuasiIsometry` in `(a, b, R)`. -/
theorem IsQuasiIsometry.mono {a a' b b' R R' : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometry a b R f) (ha : a ≤ a') (hb : b ≤ b') (hR : R ≤ R') :
    IsQuasiIsometry a' b' R' f :=
  ⟨hf.1.mono ha hb, fun y ↦
    let ⟨x, hx⟩ := hf.2 y
    ⟨x, hx.trans (ENNReal.coe_le_coe.mpr hR)⟩⟩

variable (X Y) in
/-- Two pseudo-extended metric spaces `X` and `Y` are quasi-isometric if there exist constants
`a, b, R : ℝ≥0` and an `(a, b, R)`-quasi-isometry `f : X → Y`. -/
@[expose]
def IsQuasiIsometric : Prop :=
  ∃ (a b R : ℝ≥0) (f : X → Y), IsQuasiIsometry a b R f

/-- Definitional unfolding of `PaperLib.EMetric.IsQuasiIsometric`. -/
theorem isQuasiIsometric_def :
    IsQuasiIsometric X Y ↔ ∃ (a b R : ℝ≥0) (f : X → Y), IsQuasiIsometry a b R f :=
  .rfl

/-- Logical characterization of `PaperLib.EMetric.IsQuasiIsometric`. -/
theorem isQuasiIsometric_iff :
    IsQuasiIsometric X Y ↔ ∃ (a b R : ℝ≥0) (f : X → Y), IsQuasiIsometry a b R f :=
  .rfl

/-- An `(a, b, R)`-quasi-isometry `f : X → Y` witnesses `IsQuasiIsometric X Y`. -/
theorem IsQuasiIsometry.isQuasiIsometric {a b R : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometry a b R f) : IsQuasiIsometric X Y :=
  ⟨a, b, R, f, hf⟩

/-- The identity map on a pseudo-extended metric space is a `(1, 0, 0)`-quasi-isometry. -/
theorem isQuasiIsometry_id : IsQuasiIsometry 1 0 0 (id : X → X) :=
  ⟨IsQuasiIsometricEmbedding.id, fun y ↦ ⟨y, by simp⟩⟩

/-- Every `(a, b)`-quasi-isometric embedding between pseudo-extended metric spaces is a coarse
embedding with respect to `CoarseSpace.ofPseudoEMetricSpace`. -/
theorem IsQuasiIsometricEmbedding.isCoarseEmbedding {a b : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding a b f) :
    @CoarseSpace.IsCoarseEmbedding X Y
      (CoarseSpace.ofPseudoEMetricSpace X) (CoarseSpace.ofPseudoEMetricSpace Y) f := by
  refine (@CoarseSpace.isCoarseEmbedding_iff X Y
    (CoarseSpace.ofPseudoEMetricSpace X) (CoarseSpace.ofPseudoEMetricSpace Y) f).mpr ⟨?_, ?_⟩
  · intro E hE
    rcases CoarseSpace.isControlled_ofPseudoEMetricSpace_iff.mp hE with ⟨C, hC⟩
    refine CoarseSpace.isControlled_ofPseudoEMetricSpace_iff.mpr ⟨a * C + b, ?_⟩
    rintro _ ⟨⟨x, x'⟩, hxx', rfl⟩
    have h1 := hf.edist_map_le x x'
    have h2 : edist x x' ≤ C := hC _ hxx'
    calc edist (f x) (f x')
        ≤ (a : ℝ≥0∞) * edist x x' + b := h1
      _ ≤ (a : ℝ≥0∞) * C + b := by gcongr
      _ = ((a * C + b : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
  · intro F hF
    rcases CoarseSpace.isControlled_ofPseudoEMetricSpace_iff.mp hF with ⟨C, hC⟩
    refine CoarseSpace.isControlled_ofPseudoEMetricSpace_iff.mpr ⟨a * C + b, ?_⟩
    intro p hp
    have h1 := hf.le_edist_map p.1 p.2
    have h2 : edist (f p.1) (f p.2) ≤ C := hC _ hp
    calc edist p.1 p.2
        ≤ (a : ℝ≥0∞) * edist (f p.1) (f p.2) + b := h1
      _ ≤ (a : ℝ≥0∞) * C + b := by gcongr
      _ = ((a * C + b : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl

/-- The range of an `(a, b, R)`-quasi-isometry is coarsely dense in
`CoarseSpace.ofPseudoEMetricSpace Y`. -/
theorem IsQuasiIsometry.isCoarselyDense_range {a b R : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometry a b R f) :
    @CoarseSpace.IsCoarselyDense Y (CoarseSpace.ofPseudoEMetricSpace Y) (Set.range f) := by
  refine (@CoarseSpace.isCoarselyDense_def Y (CoarseSpace.ofPseudoEMetricSpace Y)
    (Set.range f)).mpr ⟨{p : Y × Y | edist p.1 p.2 ≤ R},
      CoarseSpace.isControlled_ofPseudoEMetricSpace_iff.mpr ⟨R, fun _ hp ↦ hp⟩, ?_⟩
  refine Set.eq_univ_of_forall fun y ↦ ?_
  obtain ⟨x, hx⟩ := hf.exists_edist_le y
  exact ⟨f x, ⟨x, rfl⟩, hx⟩

/-- Every `(a, b, R)`-quasi-isometry between pseudo-extended metric spaces is a coarse equivalence
with respect to `CoarseSpace.ofPseudoEMetricSpace`. -/
theorem IsQuasiIsometry.isCoarseEquiv {a b R : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometry a b R f) :
    @CoarseSpace.IsCoarseEquiv X Y
      (CoarseSpace.ofPseudoEMetricSpace X) (CoarseSpace.ofPseudoEMetricSpace Y) f :=
  (@CoarseSpace.isCoarseEquiv_iff_isCoarseEmbedding_and_isCoarselyDense X Y
    (CoarseSpace.ofPseudoEMetricSpace X) (CoarseSpace.ofPseudoEMetricSpace Y) f).mpr
    ⟨hf.1.isCoarseEmbedding, hf.isCoarselyDense_range⟩

/-- Quasi-isometries preserve and reflect `CoarseSpace.HasAsymptoticDimLE n` on pseudo-extended
metric spaces. -/
theorem IsQuasiIsometry.hasAsymptoticDimLE_iff {a b R : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometry a b R f) {n : ℕ} :
    @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoEMetricSpace X) ↔
      @CoarseSpace.HasAsymptoticDimLE n Y (CoarseSpace.ofPseudoEMetricSpace Y) :=
  @CoarseSpace.IsCoarseEquiv.hasAsymptoticDimLE_iff X Y
    (CoarseSpace.ofPseudoEMetricSpace X) (CoarseSpace.ofPseudoEMetricSpace Y) f
    hf.isCoarseEquiv n

/-- Quasi-isometries preserve `CoarseSpace.asymptoticDim` on pseudo-extended metric spaces. -/
theorem IsQuasiIsometry.asymptoticDim_eq {a b R : ℝ≥0} {f : X → Y}
    (hf : IsQuasiIsometry a b R f) :
    @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoEMetricSpace X) =
      @CoarseSpace.asymptoticDim Y (CoarseSpace.ofPseudoEMetricSpace Y) :=
  @CoarseSpace.IsCoarseEquiv.asymptoticDim_eq X Y
    (CoarseSpace.ofPseudoEMetricSpace X) (CoarseSpace.ofPseudoEMetricSpace Y) f
    hf.isCoarseEquiv

/-- Composition of extended-metric quasi-isometric embeddings. -/
theorem IsQuasiIsometricEmbedding.comp {a₁ b₁ a₂ b₂ : ℝ≥0} {g : Y → Z} {f : X → Y}
    (hg : IsQuasiIsometricEmbedding a₂ b₂ g) (hf : IsQuasiIsometricEmbedding a₁ b₁ f) :
    IsQuasiIsometricEmbedding (a₂ * a₁) (max (a₂ * b₁ + b₂) (a₁ * b₂ + b₁)) (g ∘ f) := by
  let B : ℝ≥0 := max (a₂ * b₁ + b₂) (a₁ * b₂ + b₁)
  refine ⟨one_le_mul_of_one_le_of_one_le hg.1 hf.1, fun x x' ↦ ⟨?_, ?_⟩⟩
  · have hB₁ : ((a₂ * b₁ + b₂ : ℝ≥0) : ℝ≥0∞) ≤ B :=
      ENNReal.coe_le_coe.mpr (le_max_left _ _)
    have h1 := hg.edist_map_le (f x) (f x')
    have h2 := hf.edist_map_le x x'
    calc edist (g (f x)) (g (f x'))
        ≤ (a₂ : ℝ≥0∞) * edist (f x) (f x') + b₂ := h1
      _ ≤ (a₂ : ℝ≥0∞) * ((a₁ : ℝ≥0∞) * edist x x' + b₁) + b₂ := by gcongr
      _ = ((a₂ * a₁ : ℝ≥0) : ℝ≥0∞) * edist x x' + ((a₂ * b₁ + b₂ : ℝ≥0) : ℝ≥0∞) := by
          push_cast; ring
      _ ≤ ((a₂ * a₁ : ℝ≥0) : ℝ≥0∞) * edist x x' + B := by gcongr
  · have hB₂ : ((a₁ * b₂ + b₁ : ℝ≥0) : ℝ≥0∞) ≤ B :=
      ENNReal.coe_le_coe.mpr (le_max_right _ _)
    have h1 := hf.le_edist_map x x'
    have h2 := hg.le_edist_map (f x) (f x')
    calc edist x x'
        ≤ (a₁ : ℝ≥0∞) * edist (f x) (f x') + b₁ := h1
      _ ≤ (a₁ : ℝ≥0∞) * ((a₂ : ℝ≥0∞) * edist (g (f x)) (g (f x')) + b₂) + b₁ := by gcongr
      _ = ((a₂ * a₁ : ℝ≥0) : ℝ≥0∞) * edist (g (f x)) (g (f x')) +
            ((a₁ * b₂ + b₁ : ℝ≥0) : ℝ≥0∞) := by
          push_cast; ring
      _ ≤ ((a₂ * a₁ : ℝ≥0) : ℝ≥0∞) * edist (g (f x)) (g (f x')) + B := by gcongr

/-- Composition of extended-metric quasi-isometries. -/
theorem IsQuasiIsometry.comp {a₁ b₁ R₁ a₂ b₂ R₂ : ℝ≥0} {g : Y → Z} {f : X → Y}
    (hg : IsQuasiIsometry a₂ b₂ R₂ g) (hf : IsQuasiIsometry a₁ b₁ R₁ f) :
    IsQuasiIsometry (a₂ * a₁) (max (a₂ * b₁ + b₂) (a₁ * b₂ + b₁)) (a₂ * R₁ + b₂ + R₂)
      (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun z ↦ ?_⟩
  obtain ⟨y, hy⟩ := hg.exists_edist_le z
  obtain ⟨x, hx⟩ := hf.exists_edist_le y
  refine ⟨x, (edist_triangle (g (f x)) (g y) z).trans ?_⟩
  have h1 : edist (g (f x)) (g y) ≤ (a₂ : ℝ≥0∞) * R₁ + b₂ :=
    (hg.1.edist_map_le (f x) y).trans (by gcongr)
  calc edist (g (f x)) (g y) + edist (g y) z
      ≤ ((a₂ : ℝ≥0∞) * R₁ + b₂) + R₂ := by gcongr
    _ = ((a₂ * R₁ + b₂ + R₂ : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl

private lemma edist_le_edist_add_two_mul {M : Type*} [PseudoEMetricSpace M]
    {u u' v v' : M} {R : ℝ≥0∞} (hu : edist u u' ≤ R) (hv : edist v v' ≤ R) :
    edist u v ≤ edist u' v' + 2 * R := by
  have hv' : edist v' v ≤ R := edist_comm v' v ▸ hv
  calc edist u v
      ≤ edist u u' + edist u' v := edist_triangle u u' v
    _ ≤ edist u u' + (edist u' v' + edist v' v) := by gcongr; exact edist_triangle u' v' v
    _ ≤ R + (edist u' v' + R) := by gcongr
    _ = edist u' v' + 2 * R := by ring

/-- Reflexivity of `PaperLib.EMetric.IsQuasiIsometric`. -/
@[refl]
theorem IsQuasiIsometric.refl : IsQuasiIsometric X X :=
  ⟨1, 0, 0, id, isQuasiIsometry_id⟩

/-- Symmetry of `PaperLib.EMetric.IsQuasiIsometric`. -/
@[symm]
theorem IsQuasiIsometric.symm (h : IsQuasiIsometric X Y) : IsQuasiIsometric Y X := by
  obtain ⟨a, b, R, f, hf⟩ := h
  let g : Y → X := fun y ↦ Classical.choose (hf.2 y)
  have hg_spec : ∀ y : Y, edist (f (g y)) y ≤ R := fun y ↦ Classical.choose_spec (hf.2 y)
  have ha : (1 : ℝ≥0∞) ≤ a := by exact_mod_cast hf.1.1
  refine ⟨a, a * (2 * R) + b, a * R + b, g, ⟨hf.1.1, fun y y' ↦ ⟨?_, ?_⟩⟩, fun x ↦ ?_⟩
  · -- Step 1: bound `edist (g y) (g y')` via `f (g y)` and `f (g y')`.
    have hfg : edist (f (g y)) (f (g y')) ≤ edist y y' + 2 * (R : ℝ≥0∞) :=
      edist_le_edist_add_two_mul (hg_spec y) (hg_spec y')
    calc edist (g y) (g y')
        ≤ (a : ℝ≥0∞) * edist (f (g y)) (f (g y')) + b := hf.1.le_edist_map (g y) (g y')
      _ ≤ (a : ℝ≥0∞) * (edist y y' + 2 * (R : ℝ≥0∞)) + b := by gcongr
      _ = (a : ℝ≥0∞) * edist y y' + ((a * (2 * R) + b : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
  · -- Step 2: bound `edist y y'` via `f (g y)` and `f (g y')`.
    have hyy' : edist y y' ≤ edist (f (g y)) (f (g y')) + 2 * (R : ℝ≥0∞) :=
      edist_le_edist_add_two_mul
        (edist_comm y (f (g y)) ▸ hg_spec y) (edist_comm y' (f (g y')) ▸ hg_spec y')
    have h2R : 2 * (R : ℝ≥0∞) ≤ (a : ℝ≥0∞) * (2 * (R : ℝ≥0∞)) :=
      le_mul_of_one_le_left zero_le ha
    calc edist y y'
        ≤ edist (f (g y)) (f (g y')) + 2 * (R : ℝ≥0∞) := hyy'
      _ ≤ ((a : ℝ≥0∞) * edist (g y) (g y') + b) + 2 * (R : ℝ≥0∞) :=
          add_le_add_left (hf.1.edist_map_le (g y) (g y')) _
      _ = (a : ℝ≥0∞) * edist (g y) (g y') + (2 * (R : ℝ≥0∞) + b) := by ring
      _ ≤ (a : ℝ≥0∞) * edist (g y) (g y') + ((a : ℝ≥0∞) * (2 * (R : ℝ≥0∞)) + b) := by gcongr
      _ = (a : ℝ≥0∞) * edist (g y) (g y') + ((a * (2 * R) + b : ℝ≥0) : ℝ≥0∞) := by
          push_cast; ring
  · -- Step 3: coarse surjectivity of `g` at `f x`.
    refine ⟨f x, ?_⟩
    have hgx := hg_spec (f x)
    calc edist (g (f x)) x
        ≤ (a : ℝ≥0∞) * edist (f (g (f x))) (f x) + b := hf.1.le_edist_map (g (f x)) x
      _ ≤ (a : ℝ≥0∞) * R + b := by gcongr
      _ = ((a * R + b : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl

/-- Transitivity of `PaperLib.EMetric.IsQuasiIsometric`. -/
@[trans]
theorem IsQuasiIsometric.trans (h₁ : IsQuasiIsometric X Y) (h₂ : IsQuasiIsometric Y Z) :
    IsQuasiIsometric X Z := by
  obtain ⟨a₁, b₁, R₁, f, hf⟩ := h₁
  obtain ⟨a₂, b₂, R₂, g, hg⟩ := h₂
  exact ⟨_, _, _, g ∘ f, hg.comp hf⟩

/-- Existence of a quasi-isometry between pseudo-extended metric spaces preserves
`CoarseSpace.HasAsymptoticDimLE n`. -/
theorem IsQuasiIsometric.hasAsymptoticDimLE_iff (h : IsQuasiIsometric X Y) {n : ℕ} :
    @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoEMetricSpace X) ↔
      @CoarseSpace.HasAsymptoticDimLE n Y (CoarseSpace.ofPseudoEMetricSpace Y) := by
  obtain ⟨_, _, _, _, hf⟩ := h
  exact hf.hasAsymptoticDimLE_iff

/-- Existence of a quasi-isometry between pseudo-extended metric spaces preserves
`CoarseSpace.asymptoticDim`. -/
theorem IsQuasiIsometric.asymptoticDim_eq (h : IsQuasiIsometric X Y) :
    @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoEMetricSpace X) =
      @CoarseSpace.asymptoticDim Y (CoarseSpace.ofPseudoEMetricSpace Y) := by
  obtain ⟨_, _, _, _, hf⟩ := h
  exact hf.asymptoticDim_eq

end Definitions

end EMetric

namespace PseudoEMetricSpace

/-- Construct a `PseudoEMetricSpace` from a `WithTop ℕ`-valued distance `d : X → X → ℕ∞` satisfying
reflexivity, symmetry, and the triangle inequality. -/
@[expose, instance_reducible]
noncomputable def ofENatDist {X : Type*} (d : X → X → ℕ∞) (hrefl : ∀ x, d x x = 0)
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z) :
    _root_.PseudoEMetricSpace X where
  edist x y := (d x y).toENNReal
  edist_self x := by simp [hrefl x]
  edist_comm x y := by simp [hsymm x y]
  edist_triangle x y z := by
    calc (d x z).toENNReal
        ≤ (d x y + d y z).toENNReal := ENat.toENNReal_mono (htri x y z)
      _ = (d x y).toENNReal + (d y z).toENNReal := ENat.toENNReal_add (d x y) (d y z)

/-- Evaluation of `edist` in `PaperLib.PseudoEMetricSpace.ofENatDist`. -/
@[simp]
theorem edist_ofENatDist {X : Type*} (d : X → X → ℕ∞) (hrefl : ∀ x, d x x = 0)
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z) (x y : X) :
    @edist X (ofENatDist d hrefl hsymm htri).toEDist x y = (d x y).toENNReal :=
  rfl

end PseudoEMetricSpace

namespace CoarseSpace

section PartitionAndFiniteUnions

open _root_.CoarseSpace

/-- **Partition sufficiency for extended-metric asymptotic dimension**: if for every integer
`s ≥ 1`, a pseudo-extended metric space `X` admits a uniformly bounded cover `P` (`edist ≤ D`
within each member) such that every closed ball `{y | edist x y ≤ s}` meets at most `n + 1` members
of `P`, then `X` has `CoarseSpace.HasAsymptoticDimLE n X` in
`CoarseSpace.ofPseudoEMetricSpace X`. -/
theorem hasAsymptoticDimLE_of_forall_bounded_partition {X : Type*} [PseudoEMetricSpace X] {n : ℕ}
    (h : ∀ s : ℕ, 1 ≤ s → ∃ (D : ℝ≥0) (P : Set (Set X)),
      (∀ x : X, ∃ U ∈ P, x ∈ U) ∧
      (∀ U ∈ P, ∀ x ∈ U, ∀ y ∈ U, edist x y ≤ D) ∧
      (∀ x : X,
        ({U ∈ P | ({y : X | edist x y ≤ (s : ℝ≥0∞)} ∩ U).Nonempty} : Set (Set X)).encard ≤
          (n + 1 : ℕ∞))) :
    @HasAsymptoticDimLE n X (ofPseudoEMetricSpace X) := by
  intro E hE
  rcases isControlled_ofPseudoEMetricSpace_iff.mp hE with ⟨R, hR⟩
  let s : ℕ := max 1 (Nat.ceil (R : ℝ))
  have hs1 : 1 ≤ s := le_max_left _ _
  have hRs : (R : ℝ≥0∞) ≤ (s : ℝ≥0∞) := by
    have hRceil : (R : ℝ) ≤ (Nat.ceil (R : ℝ) : ℝ) := Nat.le_ceil (R : ℝ)
    have hRs_real : (R : ℝ) ≤ (s : ℝ) :=
      hRceil.trans (Nat.cast_le.mpr (le_max_right _ _))
    calc (R : ℝ≥0∞) = ENNReal.ofReal (R : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (s : ℝ) := ENNReal.ofReal_le_ofReal hRs_real
      _ = (s : ℝ≥0∞) := ENNReal.ofReal_natCast s
  obtain ⟨D, P, hCov, hDiam, hBall⟩ := h s hs1
  refine ⟨P, ?_, ?_, ?_⟩
  · refine isControlled_ofPseudoEMetricSpace_iff.mpr ⟨D, ?_⟩
    rintro ⟨x, y⟩ hxy
    rcases mem_iUnion.mp hxy with ⟨⟨U, hU⟩, hx, hy⟩
    exact hDiam U hU x hx y hy
  · intro x
    let S₁ : Set P :=
      {U : P | (SetRel.image E {x} ∩ (U : Set X)).Nonempty}
    let S₂ : Set (Set X) := {U ∈ P | ({y : X | edist x y ≤ (s : ℝ≥0∞)} ∩ U).Nonempty}
    have himg : (Subtype.val : P → Set X) '' S₁ ⊆ S₂ := by
      rintro _ ⟨⟨U, hU⟩, ⟨y, hyE, hyU⟩, rfl⟩
      refine ⟨hU, y, ?_, hyU⟩
      have hxyE : (x, y) ∈ E := by simpa [SetRel.mem_image] using hyE
      exact (hR (x, y) hxyE).trans hRs
    have hinj : Function.Injective (Subtype.val : P → Set X) := Subtype.val_injective
    calc S₁.encard
        = ((Subtype.val : P → Set X) '' S₁).encard := (hinj.encard_image S₁).symm
      _ ≤ S₂.encard := Set.encard_mono himg
      _ ≤ n + 1 := hBall x
  · intro x _
    obtain ⟨U, hU, hxU⟩ := hCov x
    exact mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩

/-- **Finite-union theorem for asymptotic dimension** (`Finset` form): if a finite family of subsets
`{A i | i ∈ I}` of a coarse space `X` all satisfy `HasAsymptoticDimLESet n (A i)`, then their
union `⋃ i ∈ I, A i` also satisfies `HasAsymptoticDimLESet n`. -/
theorem hasAsymptoticDimLESet_iUnion_finset {X ι : Type*} [_root_.CoarseSpace X] {n : ℕ}
    (I : Finset ι) (A : ι → Set X) (hA : ∀ i ∈ I, HasAsymptoticDimLESet n (A i)) :
    HasAsymptoticDimLESet n (⋃ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using (asymptoticDimSet_le_natCast_iff (n := n) (Y := (∅ : Set X))).mp (by simp)
  | @insert a s _ ih =>
    have hunion : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext x; simp
    rw [hunion]
    exact (hA a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

end PartitionAndFiniteUnions

end CoarseSpace

namespace EMetric

/-- Positive witness: `ℤ` embeds into the two-component discrete extended metric space `ℤ ⊕ ℤ` via
`Sum.inl` as a `(1, 0)`-quasi-isometric embedding. -/
theorem isQuasiIsometricEmbedding_sumInl_int :
    @IsQuasiIsometricEmbedding ℤ (ℤ ⊕ ℤ)
      (PseudoMetricSpace.toPseudoEMetricSpace)
      (PaperLib.PseudoEMetricSpace.ofENatDist
        (fun a b : ℤ ⊕ ℤ ↦ match a, b with
          | Sum.inl x, Sum.inl y => (Int.natAbs (x - y) : ℕ∞)
          | Sum.inr x, Sum.inr y => (Int.natAbs (x - y) : ℕ∞)
          | _, _ => ⊤)
        (fun a ↦ by cases a <;> simp)
        (fun a b ↦ by
          cases a <;> cases b <;> simp only [ENat.natCast_inj] <;> omega)
        (fun a b c ↦ by
          cases a <;> cases b <;> cases c <;> simp only [top_add, add_top, le_top]
          · norm_cast; omega
          · norm_cast; omega))
      1 0 Sum.inl := by
  refine ⟨le_rfl, fun x x' ↦ ?_⟩
  simp only [PaperLib.PseudoEMetricSpace.edist_ofENatDist, ENNReal.coe_one, one_mul,
    ENNReal.coe_zero, add_zero]
  have h : edist x x' = ((Int.natAbs (x - x') : ℕ∞)).toENNReal := by
    rw [edist_dist, Int.dist_eq]
    have habs : |(x : ℝ) - (x' : ℝ)| = (Int.natAbs (x - x') : ℝ) := by
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs, ENNReal.ofReal_natCast]
    simp
  rw [h]
  exact ⟨le_rfl, le_rfl⟩

/-- Negative witness: `ℕ` with the standard metric does not admit any quasi-isometric embedding
into `Unit`. -/
theorem not_isQuasiIsometricEmbedding_nat_unit :
    ¬ ∃ (a b : ℝ≥0) (f : ℕ → Unit), IsQuasiIsometricEmbedding a b f := by
  rintro ⟨a, b, f, _, hf⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (b : ℝ)
  have hle := (hf 0 n).2
  have hunit : edist (f 0) (f n) = 0 := Subsingleton.elim (f 0) (f n) ▸ edist_self _
  rw [hunit, mul_zero, zero_add] at hle
  have h0n : edist (0 : ℕ) n = (n : ℝ≥0∞) := by
    rw [edist_dist, Nat.dist_eq]
    simp [ENNReal.ofReal_natCast]
  rw [h0n] at hle
  have hn_le : (n : ℝ) ≤ (b : ℝ) := by
    have hle' : ((n : ℝ≥0) : ℝ≥0∞) ≤ (b : ℝ≥0∞) := by simpa using hle
    exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hle')
  exact hn.not_ge hn_le

end EMetric

end PaperLib
