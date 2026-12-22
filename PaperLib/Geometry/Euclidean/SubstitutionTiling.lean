module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Path
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph

import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Euclidean Tiles, Patches, Decorations, and Substitution Tilings

Foundations (following Sadun, *Topology of Tiling Spaces*) for finite
substitution tilings in `EuclideanSpace ℝ (Fin n)`:

* **Euclidean tiles (`EuclideanGeometry.EuclideanTile`)**: subsets of `EuclideanSpace ℝ (Fin n)`
  homeomorphic to the closed unit ball equipped with a label in `L : Type*`, including
  coordinate-box tiles (`EuclideanGeometry.boxTile`), translations (`EuclideanTile.translate`),
  and nonzero dilations (`EuclideanTile.scale`), together with translation cancellation for
  nonempty bounded sets (`EuclideanGeometry.vadd_eq_vadd_iff_of_isBounded`).
* **Patches (`EuclideanGeometry.TilePatch`)**: finite tile collections whose union of supports is
  homeomorphic to the closed unit ball and whose tile interiors are pairwise disjoint, preserved
  under translations and nonzero dilations.
* **Tile decorations (`EuclideanGeometry.TileDecoration`)**: simple paths in a tile's support
  connecting distinct boundary/vertex points, equivariant under translations and nonzero dilations.
* **Substitutions and `k`-supertiles (`EuclideanGeometry.TileSubstitution`)**: finite labeled
  protosets with expansion factor `λ > 1` satisfying `supp (μ p) = λ • supp p`, well-defined
  extensions `TileSubstitution.extend` on translated prototiles, and recursive `k`-supertile
  patches `TileSubstitution.supertilePatch` preserving patch validity and scaled supports.
* **Concrete example**: dyadic 1D interval bisection substitution
  (`EuclideanGeometry.dyadicIntervalSub`).

## Main declarations

* `EuclideanGeometry.EuclideanTile`, `EuclideanGeometry.boxSet`, `EuclideanGeometry.boxTile`,
  `EuclideanGeometry.EuclideanTile.translate`, `EuclideanGeometry.EuclideanTile.scale`.
* `EuclideanGeometry.vadd_eq_vadd_iff_of_isBounded`,
  `EuclideanGeometry.EuclideanTile.translate_eq_translate_iff`.
* `EuclideanGeometry.TilePatch`, `EuclideanGeometry.TilePatch.support`,
  `EuclideanGeometry.TilePatch.singleton`, `EuclideanGeometry.TilePatch.translate`,
  `EuclideanGeometry.TilePatch.scale`.
* `EuclideanGeometry.TileDecoration`, `EuclideanGeometry.TileDecoration.translate`,
  `EuclideanGeometry.TileDecoration.scale`.
* `EuclideanGeometry.TileSubstitution`, `EuclideanGeometry.TileSubstitution.extend`,
  `EuclideanGeometry.TileSubstitution.supertilePatch`,
  `EuclideanGeometry.TileSubstitution.support_supertilePatch`.
* `EuclideanGeometry.dyadicUnitTile`, `EuclideanGeometry.dyadicIntervalSub`,
  `EuclideanGeometry.support_supertilePatch_dyadicIntervalSub`.

## References

* Mustafa Ismail Ozkaraca, *The Fibonacci Space-Filling Curve*, arXiv:2406.05583 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

open Metric Set
open scoped Pointwise

/-! ### 1. Euclidean tiles, boxes, translations, and dilations -/

section Tiles

/-- A Euclidean tile in `ℝ^n` (`EuclideanSpace ℝ (Fin n)`) consists of a support set homeomorphic
to the closed unit ball together with a distinguishing label in `L`. -/
@[ext]
structure EuclideanTile (n : ℕ) (L : Type*) where
  /-- The underlying point set in `EuclideanSpace ℝ (Fin n)`. -/
  support : Set (EuclideanSpace ℝ (Fin n))
  /-- The tile label distinguishing identical geometric supports. -/
  label : L
  /-- Existence of a homeomorphism onto the closed unit ball in `EuclideanSpace ℝ (Fin n)`. -/
  homeomorphClosedBall :
    Nonempty (support ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

namespace EuclideanTile

variable {n : ℕ} {L : Type*}

/-- Every Euclidean tile has a nonempty support. -/
theorem nonempty (t : EuclideanTile n L) : t.support.Nonempty := by
  obtain ⟨e⟩ := t.homeomorphClosedBall
  obtain ⟨x, hx⟩ := e.symm ⟨0, mem_closedBall_self zero_le_one⟩
  exact ⟨x, hx⟩

/-- Every Euclidean tile has a compact support. -/
theorem isCompact (t : EuclideanTile n L) : IsCompact t.support := by
  obtain ⟨e⟩ := t.homeomorphClosedBall
  have hcb : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_closedBall 0 1
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp hcb
  exact isCompact_iff_compactSpace.mpr e.symm.compactSpace

/-- Every Euclidean tile has a closed support. -/
theorem isClosed (t : EuclideanTile n L) : IsClosed t.support :=
  t.isCompact.isClosed

/-- Every Euclidean tile has a bounded support. -/
theorem isBounded (t : EuclideanTile n L) : Bornology.IsBounded t.support :=
  t.isCompact.isBounded

/-- Translating a Euclidean tile by `x : EuclideanSpace ℝ (Fin n)` shifts its support by `+ x`
while preserving its label. -/
noncomputable def translate (x : EuclideanSpace ℝ (Fin n)) (t : EuclideanTile n L) :
    EuclideanTile n L where
  support := (fun p ↦ p + x) '' t.support
  label := t.label
  homeomorphClosedBall := by
    obtain ⟨e⟩ := t.homeomorphClosedBall
    exact ⟨((Homeomorph.addRight x).image t.support).symm.trans e⟩

/-- Support formula for `EuclideanTile.translate`. -/
@[simp, grind =]
theorem support_translate (x : EuclideanSpace ℝ (Fin n)) (t : EuclideanTile n L) :
    (t.translate x).support = (fun p ↦ p + x) '' t.support := by
  rfl

/-- Pointwise translation formula in terms of `+ᵥ`. -/
theorem support_translate_eq_vadd (x : EuclideanSpace ℝ (Fin n)) (t : EuclideanTile n L) :
    (t.translate x).support = x +ᵥ t.support := by
  ext p
  simp only [support_translate, Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ ⟨q, hq, add_comm x q ▸ hqp⟩,
    fun ⟨q, hq, hqp⟩ ↦ ⟨q, hq, add_comm q x ▸ hqp⟩⟩

/-- Label preservation for `EuclideanTile.translate`. -/
@[simp, grind =]
theorem label_translate (x : EuclideanSpace ℝ (Fin n)) (t : EuclideanTile n L) :
    (t.translate x).label = t.label := by
  rfl

/-- Translating by `0` leaves a Euclidean tile unchanged. -/
@[simp]
theorem translate_zero (t : EuclideanTile n L) : t.translate 0 = t := by
  ext p <;> simp

/-- Successive translations add their shift vectors. -/
theorem translate_translate (x y : EuclideanSpace ℝ (Fin n)) (t : EuclideanTile n L) :
    (t.translate x).translate y = t.translate (x + y) := by
  ext p
  · simp [add_assoc]
  · simp

/-- Translating by a fixed vector `x` is injective on Euclidean tiles. -/
theorem translate_injective (x : EuclideanSpace ℝ (Fin n)) :
    Function.Injective (translate x : EuclideanTile n L → EuclideanTile n L) := by
  intro t₁ t₂ h
  ext p
  · have hp := Set.ext_iff.mp (congrArg EuclideanTile.support h) (p + x)
    simpa [Set.mem_image] using hp
  · simpa [label_translate] using congrArg EuclideanTile.label h

/-- Translation as an embedding on `EuclideanTile n L`. -/
noncomputable def translateEmbedding (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanTile n L ↪ EuclideanTile n L :=
  ⟨translate x, translate_injective x⟩

/-- Evaluation lemma for `EuclideanTile.translateEmbedding`. -/
@[simp]
theorem translateEmbedding_apply (x : EuclideanSpace ℝ (Fin n)) (t : EuclideanTile n L) :
    translateEmbedding x t = t.translate x := by
  rfl

/-- Scaling a Euclidean tile by a nonzero real `c` scales its support by `c • ·` while
preserving its label. -/
noncomputable def scale {c : ℝ} (hc : c ≠ 0) (t : EuclideanTile n L) : EuclideanTile n L where
  support := c • t.support
  label := t.label
  homeomorphClosedBall := by
    obtain ⟨e⟩ := t.homeomorphClosedBall
    have heq : c • t.support = (Homeomorph.smulOfNeZero c hc) '' t.support := by
      ext p; simp [Set.mem_smul_set]
    rw [heq]
    exact ⟨((Homeomorph.smulOfNeZero c hc).image t.support).symm.trans e⟩

/-- Support formula for `EuclideanTile.scale`. -/
@[simp, grind =]
theorem support_scale {c : ℝ} (hc : c ≠ 0) (t : EuclideanTile n L) :
    (t.scale hc).support = c • t.support := by
  rfl

/-- Label preservation for `EuclideanTile.scale`. -/
@[simp, grind =]
theorem label_scale {c : ℝ} (hc : c ≠ 0) (t : EuclideanTile n L) :
    (t.scale hc).label = t.label := by
  rfl

/-- Scaling by `1` leaves a Euclidean tile unchanged. -/
@[simp]
theorem scale_one (t : EuclideanTile n L) : t.scale one_ne_zero = t := by
  ext p <;> simp

/-- Scaling distributes over translation: `c • (t + x) = (c • t) + (c • x)`. -/
theorem scale_translate {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin n))
    (t : EuclideanTile n L) :
    (t.translate x).scale hc = (t.scale hc).translate (c • x) := by
  ext p
  · simp only [support_scale, support_translate, Set.mem_smul_set, Set.mem_image]
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨c • r, ⟨r, hr, rfl⟩, by simp [smul_add]⟩
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r + x, ⟨r, hr, rfl⟩, by simp [smul_add]⟩
  · simp

/-- Scaling by a nonzero real `c` is injective on Euclidean tiles. -/
theorem scale_injective {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (scale hc : EuclideanTile n L → EuclideanTile n L) := by
  intro t₁ t₂ h
  ext p
  · have hp := Set.ext_iff.mp (congrArg EuclideanTile.support h) (c • p)
    simpa [support_scale, Set.mem_smul_set, smul_right_inj hc] using hp
  · simpa [label_scale] using congrArg EuclideanTile.label h

/-- Scaling by a nonzero real `c` as an embedding on `EuclideanTile n L`. -/
noncomputable def scaleEmbedding {c : ℝ} (hc : c ≠ 0) :
    EuclideanTile n L ↪ EuclideanTile n L :=
  ⟨scale hc, scale_injective hc⟩

/-- Evaluation lemma for `EuclideanTile.scaleEmbedding`. -/
@[simp]
theorem scaleEmbedding_apply {c : ℝ} (hc : c ≠ 0) (t : EuclideanTile n L) :
    scaleEmbedding hc t = t.scale hc := by
  rfl

end EuclideanTile

/-! ### 2. Axis-aligned coordinate boxes and bounded-set translation cancellation -/

/-- Closed axis-aligned box `∏ i, [a i, b i]` in `EuclideanSpace ℝ (Fin n)`. -/
def boxSet {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (a i) (b i)}

/-- Definitional expansion of `EuclideanGeometry.boxSet`. -/
theorem boxSet_def {n : ℕ} (a b : Fin n → ℝ) :
    boxSet a b = {x | ∀ i : Fin n, x i ∈ Set.Icc (a i) (b i)} := by
  rfl

/-- Coordinatewise membership characterization of `EuclideanGeometry.boxSet`. -/
theorem mem_boxSet_iff {n : ℕ} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxSet a b ↔ ∀ i : Fin n, x i ∈ Set.Icc (a i) (b i) := Iff.rfl

/-- Every `boxSet` in `EuclideanSpace ℝ (Fin n)` is convex. -/
theorem convex_boxSet {n : ℕ} (a b : Fin n → ℝ) : Convex ℝ (boxSet a b) := by
  intro x hx y hy u v hu hv huv i
  exact convex_Icc (a i) (b i) (hx i) (hy i) hu hv huv

/-- Every `boxSet` in `EuclideanSpace ℝ (Fin n)` is compact. -/
theorem isCompact_boxSet {n : ℕ} (a b : Fin n → ℝ) : IsCompact (boxSet a b) := by
  let S : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Set.Icc (a i) (b i)
  have hS : IsCompact S := isCompact_univ_pi fun i ↦ isCompact_Icc
  have him : boxSet a b = (EuclideanSpace.equiv (Fin n) ℝ).symm '' S := by
    ext x
    simp only [mem_boxSet_iff, Set.mem_image, S, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hx
      exact ⟨EuclideanSpace.equiv (Fin n) ℝ x, hx,
        (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply x⟩
    · rintro ⟨f, hf, rfl⟩ i
      exact hf i
  rw [him]
  exact hS.image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

/-- When `∀ i, a i < b i`, the interior of `boxSet a b` is nonempty. -/
theorem interior_boxSet_nonempty {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i) :
    (interior (boxSet a b)).Nonempty := by
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i))
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Ioo).preimage
      (EuclideanSpace.equiv (Fin n) ℝ).continuous
  have hU_sub : U ⊆ boxSet a b := fun x hx i ↦ Ioo_subset_Icc_self (hx i trivial)
  let mid : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (a i + b i) / 2
  have hmid : mid ∈ U := fun i _ ↦ by
    change (a i + b i) / 2 ∈ Set.Ioo (a i) (b i)
    exact ⟨left_lt_add_div_two.mpr (hab i), add_div_two_lt_right.mpr (hab i)⟩
  exact ⟨mid, interior_maximal hU_sub hU_open hmid⟩

/-- Exact interior of `boxSet a b`: the open box `∏ i, (a i, b i)`. -/
theorem interior_boxSet {n : ℕ} (a b : Fin n → ℝ) :
    interior (boxSet a b) = {x | ∀ i : Fin n, x i ∈ Set.Ioo (a i) (b i)} := by
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i))
  have hU_eq : U = {x | ∀ i : Fin n, x i ∈ Set.Ioo (a i) (b i)} := by
    ext x
    simp only [U, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
    rfl
  rw [← hU_eq]
  apply Subset.antisymm
  · intro x hx
    rw [mem_interior_iff_mem_nhds] at hx
    rcases Metric.mem_nhds_iff.mp hx with ⟨ε, hε, hball⟩
    intro i _
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    let e_i : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i (1 : ℝ)
    have hlo : x - δ • e_i ∈ ball x ε := by
      rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ_pos.le, PiLp.norm_single, norm_one, mul_one]
      exact half_lt_self hε
    have hhi : x + δ • e_i ∈ ball x ε := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ_pos.le, PiLp.norm_single, norm_one, mul_one]
      exact half_lt_self hε
    have h1 := (hball hlo) i
    have h2 := (hball hhi) i
    have hei : e_i i = 1 := by simp [e_i]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hei, mul_one,
      Set.mem_Icc] at h1 h2
    change a i < x i ∧ x i < b i
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  · have hU_open : IsOpen U :=
      (isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Ioo).preimage
        (EuclideanSpace.equiv (Fin n) ℝ).continuous
    have hU_sub : U ⊆ boxSet a b := fun x hx i ↦ Ioo_subset_Icc_self (hx i trivial)
    exact interior_maximal hU_sub hU_open

/-- Every nondegenerate axis-aligned box `boxSet a b` (`∀ i, a i < b i`) together with a label
in `L` forms a `EuclideanTile`. -/
noncomputable def boxTile {n : ℕ} {L : Type*} {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (label : L) : EuclideanTile n L where
  support := boxSet a b
  label := label
  homeomorphClosedBall :=
    TauCeti.nonempty_homeomorph_closedBall_of_convex (convex_boxSet a b)
      (isCompact_boxSet a b) (interior_boxSet_nonempty hab) rfl

/-- Support of `EuclideanGeometry.boxTile`. -/
@[simp, grind =]
theorem support_boxTile {n : ℕ} {L : Type*} {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (label : L) : (boxTile hab label).support = boxSet a b := by
  rfl

/-- Label of `EuclideanGeometry.boxTile`. -/
@[simp, grind =]
theorem label_boxTile {n : ℕ} {L : Type*} {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (label : L) : (boxTile hab label).label = label := by
  rfl

/-- In any normed real vector space `E`, if a nonempty bounded set `s` satisfies
`x +ᵥ s = y +ᵥ s`, then `x = y`. -/
theorem vadd_eq_vadd_iff_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hne : s.Nonempty) (hbdd : Bornology.IsBounded s) {x y : E} :
    x +ᵥ s = y +ᵥ s ↔ x = y := by
  refine ⟨fun hxy ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne_xy
  let v : E := x - y
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne_xy
  have h1 : v +ᵥ s = s := by
    have := congrArg ((-y) +ᵥ ·) hxy
    simpa [vadd_vadd, neg_add_eq_sub, v] using this
  have hshift : ∀ k : ℕ, (k : ℝ) • v +ᵥ s = s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← vadd_vadd, h1, ih]
  obtain ⟨p, hp⟩ := hne
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall p
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  obtain ⟨k, hk⟩ := exists_nat_gt (R / ‖v‖)
  have hmem : (k : ℝ) • v + p ∈ s := by
    rw [← hshift k]
    exact Set.vadd_mem_vadd_set hp
  have hdist : dist ((k : ℝ) • v + p) p ≤ R := hR hmem
  rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_natCast] at hdist
  have hle : (k : ℝ) ≤ R / ‖v‖ := (le_div_iff₀ hpos).mpr hdist
  linarith

/-- Two translations of the same `EuclideanTile` coincide iff their translation vectors match. -/
@[simp]
theorem EuclideanTile.translate_eq_translate_iff {n : ℕ} {L : Type*} (t : EuclideanTile n L)
    {x y : EuclideanSpace ℝ (Fin n)} : t.translate x = t.translate y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hs := congrArg EuclideanTile.support h
  rw [t.support_translate_eq_vadd, t.support_translate_eq_vadd] at hs
  exact (vadd_eq_vadd_iff_of_isBounded t.nonempty t.isBounded).mp hs

end Tiles

/-! ### 3. Tile patches and decorations -/

section Patches

/-- A `TilePatch` in `ℝ^n` is a finite collection of `EuclideanTile`s whose combined support is
homeomorphic to the closed unit ball and whose tile interiors are pairwise disjoint. -/
@[ext]
structure TilePatch (n : ℕ) (L : Type*) where
  /-- Finite collection of tiles making up the patch. -/
  tiles : Finset (EuclideanTile n L)
  /-- The union of tile supports is homeomorphic to the closed unit ball. -/
  union_homeomorphClosedBall :
    Nonempty ((⋃ t ∈ tiles, t.support : Set (EuclideanSpace ℝ (Fin n))) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  /-- Distinct tiles in the patch have disjoint interiors. -/
  pairwiseDisjoint_interior :
    Set.Pairwise (tiles : Set (EuclideanTile n L))
      (fun p q ↦ Disjoint (interior p.support) (interior q.support))

namespace TilePatch

variable {n : ℕ} {L : Type*}

/-- The support `⋃ t ∈ P.tiles, t.support` of a `TilePatch`. -/
def support (P : TilePatch n L) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ t ∈ P.tiles, t.support

/-- Definitional equality for `TilePatch.support`. -/
theorem support_def (P : TilePatch n L) :
    P.support = ⋃ t ∈ P.tiles, t.support := by
  rfl

/-- Membership characterization for `TilePatch.support`. -/
theorem mem_support_iff {P : TilePatch n L} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.support ↔ ∃ t ∈ P.tiles, x ∈ t.support := by
  simp [support]

/-- Every single tile forms a singleton `TilePatch`. -/
def singleton (t : EuclideanTile n L) : TilePatch n L where
  tiles := {t}
  union_homeomorphClosedBall := by
    have heq : (⋃ s ∈ ({t} : Finset (EuclideanTile n L)), s.support) = t.support := by simp
    rw [heq]
    exact t.homeomorphClosedBall
  pairwiseDisjoint_interior := by simp

/-- Tiles of a singleton patch. -/
@[simp]
theorem tiles_singleton (t : EuclideanTile n L) : (singleton t).tiles = {t} := by
  rfl

/-- Support of a singleton patch. -/
@[simp]
theorem support_singleton (t : EuclideanTile n L) : (singleton t).support = t.support := by
  simp [singleton, support]

private lemma interior_addRight_image {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    interior ((fun p ↦ p + x) '' s) = (fun p ↦ p + x) '' interior s :=
  ((Homeomorph.addRight x).image_interior s).symm

private lemma interior_smulOfNeZero_image {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    interior (c • s) = c • interior s := by
  have heq1 : c • s = (Homeomorph.smulOfNeZero c hc) '' s := by ext p; simp [Set.mem_smul_set]
  have heq2 : c • interior s = (Homeomorph.smulOfNeZero c hc) '' interior s := by
    ext p; simp [Set.mem_smul_set]
  rw [heq1, heq2]
  exact ((Homeomorph.smulOfNeZero c hc).image_interior s).symm

private lemma disjoint_smul_set {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {s t : Set (EuclideanSpace ℝ (Fin n))} (h : Disjoint s t) :
    Disjoint (c • s) (c • t) := by
  rw [Set.disjoint_left] at h ⊢
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hxy : y = x := by
    have := congrArg (c⁻¹ • ·) hyx
    simpa [smul_smul, hc] using this
  exact h hx (hxy ▸ hy)

/-- Translating every tile of a patch `P` by `x` produces a translated `TilePatch`. -/
noncomputable def translate (x : EuclideanSpace ℝ (Fin n)) (P : TilePatch n L) :
    TilePatch n L where
  tiles := P.tiles.map (EuclideanTile.translateEmbedding x)
  union_homeomorphClosedBall := by
    have him : (⋃ t ∈ P.tiles.map (EuclideanTile.translateEmbedding x), t.support) =
        (Homeomorph.addRight x) '' P.support := by
      ext p
      simp only [Set.mem_iUnion, Finset.mem_map, EuclideanTile.translateEmbedding_apply,
        Set.mem_image, mem_support_iff, Homeomorph.coe_addRight]
      constructor
      · rintro ⟨t, ⟨s, hs, rfl⟩, q, hq, rfl⟩
        exact ⟨q, ⟨s, hs, hq⟩, rfl⟩
      · rintro ⟨q, ⟨s, hs, hq⟩, rfl⟩
        exact ⟨s.translate x, ⟨s, hs, rfl⟩, q, hq, rfl⟩
    rw [him]
    obtain ⟨e⟩ := P.union_homeomorphClosedBall
    exact ⟨((Homeomorph.addRight x).image P.support).symm.trans e⟩
  pairwiseDisjoint_interior := by
    intro t₁ ht₁ t₂ ht₂ hne
    rcases Finset.mem_map.mp ht₁ with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_map.mp ht₂ with ⟨s₂, hs₂, rfl⟩
    have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (congrArg _ h)
    have hdisj := P.pairwiseDisjoint_interior hs₁ hs₂ hs_ne
    simp only [EuclideanTile.translateEmbedding_apply, EuclideanTile.support_translate,
      interior_addRight_image]
    change Disjoint ((Homeomorph.addRight x) '' interior s₁.support)
      ((Homeomorph.addRight x) '' interior s₂.support)
    exact (Set.disjoint_image_iff (Homeomorph.addRight x).injective).mpr hdisj

/-- Membership characterization of `(P.translate x).tiles`. -/
theorem mem_translate_tiles_iff {x : EuclideanSpace ℝ (Fin n)} {P : TilePatch n L}
    {t : EuclideanTile n L} :
    t ∈ (P.translate x).tiles ↔ ∃ s ∈ P.tiles, s.translate x = t := by
  simp [translate]

/-- Support of `TilePatch.translate`. -/
@[simp, grind =]
theorem support_translate (x : EuclideanSpace ℝ (Fin n)) (P : TilePatch n L) :
    (P.translate x).support = (fun p ↦ p + x) '' P.support := by
  ext p
  simp only [mem_support_iff, mem_translate_tiles_iff, Set.mem_image]
  constructor
  · rintro ⟨t, ⟨s, hs, rfl⟩, ⟨q, hq, rfl⟩⟩
    exact ⟨q, ⟨s, hs, hq⟩, rfl⟩
  · rintro ⟨q, ⟨s, hs, hq⟩, rfl⟩
    exact ⟨s.translate x, ⟨s, hs, rfl⟩, ⟨q, hq, rfl⟩⟩

/-- Translating a patch by `0` leaves it unchanged. -/
@[simp]
theorem translate_zero (P : TilePatch n L) : P.translate 0 = P := by
  ext t
  simp [mem_translate_tiles_iff]

/-- Scaling every tile of a patch `P` by nonzero `c : ℝ` produces a scaled `TilePatch`. -/
noncomputable def scale {c : ℝ} (hc : c ≠ 0) (P : TilePatch n L) : TilePatch n L where
  tiles := P.tiles.map (EuclideanTile.scaleEmbedding hc)
  union_homeomorphClosedBall := by
    have him : (⋃ t ∈ P.tiles.map (EuclideanTile.scaleEmbedding hc), t.support) =
        (Homeomorph.smulOfNeZero c hc) '' P.support := by
      ext p
      simp only [Set.mem_iUnion, Finset.mem_map, EuclideanTile.scaleEmbedding_apply,
        Set.mem_image, mem_support_iff, Homeomorph.smulOfNeZero_apply]
      constructor
      · rintro ⟨t, ⟨s, hs, rfl⟩, q, hq, rfl⟩
        exact ⟨q, ⟨s, hs, hq⟩, rfl⟩
      · rintro ⟨q, ⟨s, hs, hq⟩, rfl⟩
        exact ⟨s.scale hc, ⟨s, hs, rfl⟩, q, hq, rfl⟩
    rw [him]
    obtain ⟨e⟩ := P.union_homeomorphClosedBall
    exact ⟨((Homeomorph.smulOfNeZero c hc).image P.support).symm.trans e⟩
  pairwiseDisjoint_interior := by
    intro t₁ ht₁ t₂ ht₂ hne
    rcases Finset.mem_map.mp ht₁ with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_map.mp ht₂ with ⟨s₂, hs₂, rfl⟩
    have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (congrArg _ h)
    have hdisj := P.pairwiseDisjoint_interior hs₁ hs₂ hs_ne
    simp only [EuclideanTile.scaleEmbedding_apply, EuclideanTile.support_scale,
      interior_smulOfNeZero_image hc]
    exact disjoint_smul_set hc hdisj

/-- Membership characterization of `(P.scale hc).tiles`. -/
theorem mem_scale_tiles_iff {c : ℝ} (hc : c ≠ 0) {P : TilePatch n L} {t : EuclideanTile n L} :
    t ∈ (P.scale hc).tiles ↔ ∃ s ∈ P.tiles, s.scale hc = t := by
  simp [scale]

/-- Support of `TilePatch.scale`. -/
@[simp, grind =]
theorem support_scale {c : ℝ} (hc : c ≠ 0) (P : TilePatch n L) :
    (P.scale hc).support = c • P.support := by
  ext p
  simp only [mem_support_iff, mem_scale_tiles_iff, Set.mem_smul_set]
  constructor
  · rintro ⟨t, ⟨s, hs, rfl⟩, ⟨q, hq, rfl⟩⟩
    exact ⟨q, ⟨s, hs, hq⟩, rfl⟩
  · rintro ⟨q, ⟨s, hs, hq⟩, rfl⟩
    exact ⟨s.scale hc, ⟨s, hs, rfl⟩, ⟨q, hq, rfl⟩⟩

end TilePatch

/-- A simple decoration curve on a `EuclideanTile` `t` relative to a vertex set `V` is an
injective continuous path inside `t.support` joining two distinct vertices in `V`. -/
structure TileDecoration {n : ℕ} {L : Type*} (t : EuclideanTile n L)
    (V : Set (EuclideanSpace ℝ (Fin n))) where
  /-- Starting endpoint of the curve. -/
  startPt : EuclideanSpace ℝ (Fin n)
  /-- Terminal endpoint of the curve. -/
  endPt : EuclideanSpace ℝ (Fin n)
  /-- Underlying continuous path in `EuclideanSpace ℝ (Fin n)`. -/
  toPath : Path startPt endPt
  /-- Starting endpoint lies in the vertex set `V`. -/
  start_mem : startPt ∈ V
  /-- Terminal endpoint lies in the vertex set `V`. -/
  end_mem : endPt ∈ V
  /-- Endpoints are distinct vertices. -/
  endpoints_ne : startPt ≠ endPt
  /-- The image of the path is contained in `t.support`. -/
  range_subset : Set.range toPath ⊆ t.support
  /-- The path is simple (injective on `unitInterval`). -/
  injective : Function.Injective toPath

namespace TileDecoration

variable {n : ℕ} {L : Type*}

/-- Translating a decoration along with its tile by `x`. -/
noncomputable def translate {t : EuclideanTile n L} {V : Set (EuclideanSpace ℝ (Fin n))}
    (d : TileDecoration t V) (x : EuclideanSpace ℝ (Fin n)) :
    TileDecoration (t.translate x) ((fun p ↦ p + x) '' V) where
  startPt := d.startPt + x
  endPt := d.endPt + x
  toPath := d.toPath.map (Homeomorph.addRight x).continuous
  start_mem := ⟨d.startPt, d.start_mem, rfl⟩
  end_mem := ⟨d.endPt, d.end_mem, rfl⟩
  endpoints_ne := fun h ↦ d.endpoints_ne (add_right_cancel h)
  range_subset := by
    rintro _ ⟨u, rfl⟩
    exact ⟨d.toPath u, d.range_subset ⟨u, rfl⟩, rfl⟩
  injective := fun _ _ h ↦ d.injective ((Homeomorph.addRight x).injective h)

/-- Scaling a decoration along with its tile by nonzero `c`. -/
noncomputable def scale {t : EuclideanTile n L} {V : Set (EuclideanSpace ℝ (Fin n))}
    (d : TileDecoration t V) {c : ℝ} (hc : c ≠ 0) :
    TileDecoration (t.scale hc) (c • V) where
  startPt := c • d.startPt
  endPt := c • d.endPt
  toPath := d.toPath.map (Homeomorph.smulOfNeZero c hc).continuous
  start_mem := ⟨d.startPt, d.start_mem, rfl⟩
  end_mem := ⟨d.endPt, d.end_mem, rfl⟩
  endpoints_ne := fun h ↦ d.endpoints_ne (by
    have := congrArg (c⁻¹ • ·) h
    simpa [smul_smul, hc] using this)
  range_subset := by
    rintro _ ⟨u, rfl⟩
    exact ⟨d.toPath u, d.range_subset ⟨u, rfl⟩, rfl⟩
  injective := fun _ _ h ↦ d.injective ((Homeomorph.smulOfNeZero c hc).injective h)

end TileDecoration

end Patches

/-! ### 4. Substitution rules and `k`-supertiles -/

section Substitutions

/-- A Euclidean substitution rule over a finite protoset `protoset` in `EuclideanSpace ℝ (Fin n)`
with expansion factor `factor > 1`, assigning to each prototile `p` a patch `rule p` of
translated prototiles whose union of supports equals `factor • p.support`. -/
structure TileSubstitution (n : ℕ) (L : Type*) where
  /-- Finite set of base prototiles. -/
  protoset : Finset (EuclideanTile n L)
  /-- Distinct prototiles carry distinct labels, ensuring unique prototile identification. -/
  label_injOn : Set.InjOn EuclideanTile.label (protoset : Set (EuclideanTile n L))
  /-- Expansion factor `λ > 1`. -/
  factor : ℝ
  /-- Strict expansion hypothesis `1 < factor`. -/
  one_lt_factor : 1 < factor
  /-- Substitution map sending prototiles to patches. -/
  rule : EuclideanTile n L → TilePatch n L
  /-- Scaling compatibility: `supp (rule p) = factor • supp p`. -/
  support_rule : ∀ p ∈ protoset, (rule p).support = factor • p.support
  /-- Every tile in `rule p` is a translate of a tile in `protoset`. -/
  tiles_mem :
    ∀ p ∈ protoset, ∀ t ∈ (rule p).tiles, ∃ q ∈ protoset, ∃ x, t = q.translate x

namespace TileSubstitution

variable {n : ℕ} {L : Type*} (μ : TileSubstitution n L)

/-- The expansion factor of a `TileSubstitution` is nonzero. -/
theorem factor_ne_zero : μ.factor ≠ 0 := (zero_lt_one.trans μ.one_lt_factor).ne'

/-- Every natural power of the expansion factor of a `TileSubstitution` is nonzero. -/
theorem factor_pow_ne_zero (k : ℕ) : μ.factor ^ k ≠ 0 := pow_ne_zero k μ.factor_ne_zero

/-- Unique recovery of `(q, x)` from `t = q.translate x` with `q ∈ μ.protoset`. -/
theorem eq_of_translate_eq {q₁ q₂ : EuclideanTile n L} (hq₁ : q₁ ∈ μ.protoset)
    (hq₂ : q₂ ∈ μ.protoset) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (heq : q₁.translate x₁ = q₂.translate x₂) : q₁ = q₂ ∧ x₁ = x₂ := by
  have hlbl : q₁.label = q₂.label := by
    simpa [EuclideanTile.label_translate] using congrArg EuclideanTile.label heq
  have hq : q₁ = q₂ := μ.label_injOn hq₁ hq₂ hlbl
  subst hq
  exact ⟨rfl, (q₁.translate_eq_translate_iff).mp heq⟩

/-- Extension `μ'` of `μ` to all translates `p + x` of prototiles `p ∈ μ.protoset`, mapping
`p.translate x` to `(μ.rule p).translate (μ.factor • x)`. -/
noncomputable def extend (t : EuclideanTile n L) : TilePatch n L := by
  classical
  exact if h : ∃ p ∈ μ.protoset, ∃ x : EuclideanSpace ℝ (Fin n), t = p.translate x then
    let p := Classical.choose h
    let x := Classical.choose (Classical.choose_spec h).2
    (μ.rule p).translate (μ.factor • x)
  else
    TilePatch.singleton t

/-- Extension formula on translated prototiles: `μ'(p + x) = μ(p) + λ • x`. -/
theorem extend_translate {p : EuclideanTile n L} (hp : p ∈ μ.protoset)
    (x : EuclideanSpace ℝ (Fin n)) :
    μ.extend (p.translate x) = (μ.rule p).translate (μ.factor • x) := by
  classical
  have hex : ∃ q ∈ μ.protoset, ∃ y : EuclideanSpace ℝ (Fin n),
      p.translate x = q.translate y := ⟨p, hp, x, rfl⟩
  let q := Classical.choose hex
  have hq_mem : q ∈ μ.protoset := (Classical.choose_spec hex).1
  let y := Classical.choose (Classical.choose_spec hex).2
  have hy_eq : p.translate x = q.translate y :=
    Classical.choose_spec (Classical.choose_spec hex).2
  obtain ⟨hpq, hxy⟩ := μ.eq_of_translate_eq hp hq_mem hy_eq
  simp only [extend, hex, ↓reduceDIte]
  change (μ.rule q).translate (μ.factor • y) = (μ.rule p).translate (μ.factor • x)
  rw [← hxy, ← hpq]

/-- Extension on an unshifted prototile `p ∈ μ.protoset` equals `μ.rule p`. -/
theorem extend_self {p : EuclideanTile n L} (hp : p ∈ μ.protoset) :
    μ.extend p = μ.rule p := by
  have h := μ.extend_translate hp 0
  simp only [EuclideanTile.translate_zero, smul_zero, TilePatch.translate_zero] at h
  exact h

/-- Support compatibility for `μ.extend` on any translated prototile. -/
theorem support_extend_of_translate {p : EuclideanTile n L} (hp : p ∈ μ.protoset)
    (x : EuclideanSpace ℝ (Fin n)) :
    (μ.extend (p.translate x)).support = μ.factor • (p.translate x).support := by
  rw [μ.extend_translate hp x, TilePatch.support_translate, μ.support_rule p hp]
  ext z
  simp only [Set.mem_image, Set.mem_smul_set, EuclideanTile.support_translate]
  constructor
  · rintro ⟨w, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q + x, ⟨q, hq, rfl⟩, by simp [smul_add]⟩
  · rintro ⟨w, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨μ.factor • q, ⟨q, hq, rfl⟩, by simp [smul_add]⟩

/-- Tiles in `μ.extend (p.translate x)` are translates of prototiles in `μ.protoset`. -/
theorem tiles_extend_of_translate {p : EuclideanTile n L} (hp : p ∈ μ.protoset)
    (x : EuclideanSpace ℝ (Fin n)) {s : EuclideanTile n L}
    (hs : s ∈ (μ.extend (p.translate x)).tiles) :
    ∃ q ∈ μ.protoset, ∃ y, s = q.translate y := by
  rw [μ.extend_translate hp x, TilePatch.mem_translate_tiles_iff] at hs
  rcases hs with ⟨t, ht, rfl⟩
  rcases μ.tiles_mem p hp t ht with ⟨q, hq, z, rfl⟩
  exact ⟨q, hq, z + μ.factor • x, q.translate_translate z (μ.factor • x)⟩

private noncomputable def supertileData (k : ℕ) {p : EuclideanTile n L} (hp : p ∈ μ.protoset) :
    {P : TilePatch n L //
      P.support = (μ.factor ^ k) • p.support ∧
      ∀ t ∈ P.tiles, ∃ q ∈ μ.protoset, ∃ x, t = q.translate x} := by
  induction k with
  | zero =>
    refine ⟨TilePatch.singleton p, ?_, ?_⟩
    · simp
    · intro t ht
      rw [TilePatch.tiles_singleton, Finset.mem_singleton] at ht
      exact ⟨p, hp, 0, by simp [ht]⟩
  | succ k ih =>
    classical
    rcases ih with ⟨Pk, hsupp_k, hmem_k⟩
    let tilesNext : Finset (EuclideanTile n L) :=
      Pk.tiles.biUnion fun t ↦ (μ.extend t).tiles
    have hsupp_next :
        (⋃ t ∈ tilesNext, t.support) = (μ.factor ^ (k + 1)) • p.support := by
      have hsub : ∀ t ∈ Pk.tiles, (μ.extend t).support = μ.factor • t.support := by
        intro t ht
        rcases hmem_k t ht with ⟨q, hq, x, rfl⟩
        exact μ.support_extend_of_translate hq x
      calc (⋃ t ∈ tilesNext, t.support)
          = ⋃ t ∈ Pk.tiles, (μ.extend t).support := by
              ext z
              simp only [tilesNext, Set.mem_iUnion, Finset.mem_biUnion,
                TilePatch.mem_support_iff]
              exact ⟨fun ⟨s, ⟨t, ht, hs⟩, hz⟩ ↦ ⟨t, ht, s, hs, hz⟩,
                fun ⟨t, ht, s, hs, hz⟩ ↦ ⟨s, ⟨t, ht, hs⟩, hz⟩⟩
        _ = ⋃ t ∈ Pk.tiles, μ.factor • t.support := Set.iUnion₂_congr hsub
        _ = μ.factor • Pk.support := by
              ext z
              simp only [Set.mem_iUnion, Set.mem_smul_set, TilePatch.mem_support_iff]
              exact ⟨fun ⟨t, ht, w, hw, hzw⟩ ↦ ⟨w, ⟨t, ht, hw⟩, hzw⟩,
                fun ⟨w, ⟨t, ht, hw⟩, hzw⟩ ↦ ⟨t, ht, w, hw, hzw⟩⟩
        _ = μ.factor • ((μ.factor ^ k) • p.support) := by rw [hsupp_k]
        _ = (μ.factor ^ (k + 1)) • p.support := by rw [pow_succ', mul_smul]
    have hunion_homeo :
        Nonempty ((⋃ t ∈ tilesNext, t.support) ≃ₜ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [hsupp_next]
      have heq : (μ.factor ^ (k + 1)) • p.support =
          (Homeomorph.smulOfNeZero (μ.factor ^ (k + 1)) (μ.factor_pow_ne_zero (k + 1))) ''
            p.support := by
        ext z; simp [Set.mem_smul_set]
      rw [heq]
      obtain ⟨e⟩ := p.homeomorphClosedBall
      exact ⟨((Homeomorph.smulOfNeZero _ (μ.factor_pow_ne_zero (k + 1))).image
        p.support).symm.trans e⟩
    have hdisj_next :
        Set.Pairwise (tilesNext : Set (EuclideanTile n L))
          (fun s₁ s₂ ↦ Disjoint (interior s₁.support) (interior s₂.support)) := by
      intro s₁ hs₁ s₂ hs₂ hs_ne
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hs₁) with ⟨t₁, ht₁, hs₁_ext⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hs₂) with ⟨t₂, ht₂, hs₂_ext⟩
      by_cases ht_eq : t₁ = t₂
      · subst ht_eq
        exact (μ.extend t₁).pairwiseDisjoint_interior hs₁_ext hs₂_ext hs_ne
      · have hsub1 : s₁.support ⊆ μ.factor • t₁.support := by
          rcases hmem_k t₁ ht₁ with ⟨q₁, hq₁, x₁, rfl⟩
          rw [← μ.support_extend_of_translate hq₁ x₁]
          intro z hz
          exact TilePatch.mem_support_iff.mpr ⟨s₁, hs₁_ext, hz⟩
        have hsub2 : s₂.support ⊆ μ.factor • t₂.support := by
          rcases hmem_k t₂ ht₂ with ⟨q₂, hq₂, x₂, rfl⟩
          rw [← μ.support_extend_of_translate hq₂ x₂]
          intro z hz
          exact TilePatch.mem_support_iff.mpr ⟨s₂, hs₂_ext, hz⟩
        have hi1 : interior s₁.support ⊆ μ.factor • interior t₁.support := by
          rw [← TilePatch.interior_smulOfNeZero_image (μ.factor_ne_zero) t₁.support]
          exact interior_mono hsub1
        have hi2 : interior s₂.support ⊆ μ.factor • interior t₂.support := by
          rw [← TilePatch.interior_smulOfNeZero_image (μ.factor_ne_zero) t₂.support]
          exact interior_mono hsub2
        have hdt := Pk.pairwiseDisjoint_interior ht₁ ht₂ ht_eq
        have hdm := TilePatch.disjoint_smul_set μ.factor_ne_zero hdt
        exact hdm.mono hi1 hi2
    refine ⟨⟨tilesNext, hunion_homeo, hdisj_next⟩, hsupp_next, fun s hs ↦ ?_⟩
    rcases Finset.mem_biUnion.mp hs with ⟨t, ht, hs_ext⟩
    rcases hmem_k t ht with ⟨q, hq, x, rfl⟩
    exact μ.tiles_extend_of_translate hq x hs_ext

/-- The `k`-supertile patch `μ^k(p)` for a prototile `p ∈ μ.protoset` (defaulting to the
singleton patch `{p}` if `p ∉ μ.protoset`). -/
noncomputable def supertilePatch (k : ℕ) (p : EuclideanTile n L) : TilePatch n L := by
  classical
  exact if hp : p ∈ μ.protoset then (μ.supertileData k hp).val else TilePatch.singleton p

/-- The `0`-supertile `μ^0(p)` is the singleton patch `{p}`. -/
@[simp]
theorem supertilePatch_zero (p : EuclideanTile n L) :
    μ.supertilePatch 0 p = TilePatch.singleton p := by
  by_cases hp : p ∈ μ.protoset
  · simp [supertilePatch, hp, supertileData]
  · simp [supertilePatch, hp]

/-- Recursive tile-union characterization of `(μ.supertilePatch (k + 1) p).tiles` for
`p ∈ μ.protoset`. -/
theorem tiles_supertilePatch_succ (k : ℕ) {p : EuclideanTile n L} (hp : p ∈ μ.protoset) :
    (μ.supertilePatch (k + 1) p).tiles = by
      classical
      exact (μ.supertilePatch k p).tiles.biUnion fun t ↦ (μ.extend t).tiles := by
  classical
  simp [supertilePatch, hp, supertileData]

/-- Membership characterization of `(μ.supertilePatch (k + 1) p).tiles` for `p ∈ μ.protoset`. -/
theorem mem_tiles_supertilePatch_succ {k : ℕ} {p : EuclideanTile n L} (hp : p ∈ μ.protoset)
    {s : EuclideanTile n L} :
    s ∈ (μ.supertilePatch (k + 1) p).tiles ↔
      ∃ t ∈ (μ.supertilePatch k p).tiles, s ∈ (μ.extend t).tiles := by
  classical
  rw [μ.tiles_supertilePatch_succ k hp, Finset.mem_biUnion]

/-- Scaled support formula: `supp (μ^k(p)) = μ.factor ^ k • supp p` for `p ∈ μ.protoset`. -/
@[simp]
theorem support_supertilePatch (k : ℕ) {p : EuclideanTile n L} (hp : p ∈ μ.protoset) :
    (μ.supertilePatch k p).support = (μ.factor ^ k) • p.support := by
  simp only [supertilePatch, hp, ↓reduceDIte]
  exact (μ.supertileData k hp).property.1

/-- Every tile of a `k`-supertile `μ^k(p)` (`p ∈ μ.protoset`) is a translate of a prototile in
`μ.protoset`. -/
theorem tiles_supertilePatch_subset_translate (k : ℕ) {p : EuclideanTile n L}
    (hp : p ∈ μ.protoset) {t : EuclideanTile n L} (ht : t ∈ (μ.supertilePatch k p).tiles) :
    ∃ q ∈ μ.protoset, ∃ x, t = q.translate x := by
  simp only [supertilePatch, hp, ↓reduceDIte] at ht
  exact (μ.supertileData k hp).property.2 t ht

end TileSubstitution

end Substitutions

/-! ### 5. Concrete example: dyadic interval bisection substitution -/

section DyadicExample

/-- Unit-interval base prototile `[0, 1]` in `EuclideanSpace ℝ (Fin 1)` with unit label `()`. -/
noncomputable def dyadicUnitTile : EuclideanTile 1 Unit :=
  boxTile (fun _ : Fin 1 ↦ zero_lt_one) ()

private noncomputable def dyadicShift : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ (1 : ℝ)

private lemma dyadicShift_apply (i : Fin 1) : dyadicShift i = 1 :=
  congrFun ((EuclideanSpace.equiv (Fin 1) ℝ).apply_symm_apply fun _ ↦ (1 : ℝ)) i

private lemma support_dyadicUnitTile_translate_one :
    (dyadicUnitTile.translate dyadicShift).support =
      boxSet (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 2) := by
  ext x
  simp only [dyadicUnitTile, EuclideanTile.support_translate, support_boxTile,
    Set.mem_image, mem_boxSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have hyi := hy i
    simp only [PiLp.add_apply, dyadicShift_apply]
    exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
  · intro hx
    refine ⟨x - dyadicShift, fun i ↦ ?_, sub_add_cancel x dyadicShift⟩
    have hxi := hx i
    simp only [PiLp.sub_apply, dyadicShift_apply]
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

private lemma dyadicUnitTile_ne_translate :
    dyadicUnitTile ≠ dyadicUnitTile.translate dyadicShift := by
  intro heq
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ dyadicUnitTile.support := by
    simp [dyadicUnitTile, mem_boxSet_iff]
  rw [heq, support_dyadicUnitTile_translate_one, mem_boxSet_iff] at h0
  have := (h0 0).1
  norm_num at this

private noncomputable def dyadicTiles : Finset (EuclideanTile 1 Unit) :=
  Finset.cons dyadicUnitTile {dyadicUnitTile.translate dyadicShift}
    (by simp [dyadicUnitTile_ne_translate])

private lemma mem_dyadicTiles_iff (t : EuclideanTile 1 Unit) :
    t ∈ dyadicTiles ↔ t = dyadicUnitTile ∨ t = dyadicUnitTile.translate dyadicShift := by
  simp [dyadicTiles]

private lemma iUnion_dyadicTiles_support :
    (⋃ t ∈ dyadicTiles, t.support) = boxSet (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 2) := by
  ext x
  simp only [Set.mem_iUnion, mem_dyadicTiles_iff]
  constructor
  · rintro ⟨t, rfl | rfl, hx⟩ i
    · have hxi := (mem_boxSet_iff.mp hx) i
      exact ⟨hxi.1, hxi.2.trans (by norm_num)⟩
    · rw [support_dyadicUnitTile_translate_one, mem_boxSet_iff] at hx
      have hxi := hx i
      exact ⟨(by norm_num : (0 : ℝ) ≤ 1).trans hxi.1, hxi.2⟩
  · intro hx
    have hx0 := (mem_boxSet_iff.mp hx) 0
    by_cases h1 : x 0 ≤ 1
    · refine ⟨dyadicUnitTile, Or.inl rfl, ?_⟩
      intro i
      rw [Subsingleton.elim i 0]
      exact ⟨hx0.1, h1⟩
    · refine ⟨dyadicUnitTile.translate dyadicShift, Or.inr rfl, ?_⟩
      rw [support_dyadicUnitTile_translate_one, mem_boxSet_iff]
      intro i
      rw [Subsingleton.elim i 0]
      exact ⟨(not_le.mp h1).le, hx0.2⟩

private noncomputable def dyadicPatch : TilePatch 1 Unit where
  tiles := dyadicTiles
  union_homeomorphClosedBall := by
    rw [iUnion_dyadicTiles_support]
    exact TauCeti.nonempty_homeomorph_closedBall_of_convex
      (convex_boxSet _ _) (isCompact_boxSet _ _)
      (interior_boxSet_nonempty (fun _ ↦ by norm_num)) rfl
  pairwiseDisjoint_interior := by
    have hdisj : Disjoint (interior dyadicUnitTile.support)
        (interior (dyadicUnitTile.translate dyadicShift).support) := by
      rw [support_dyadicUnitTile_translate_one, dyadicUnitTile, support_boxTile,
        interior_boxSet, interior_boxSet]
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have h1 := (hx1 0).2
      have h2 := (hx2 0).1
      linarith
    intro a ha b hb hab
    rw [Finset.mem_coe, mem_dyadicTiles_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hab

/-- Concrete 1D dyadic bisection substitution with prototile `[0, 1]` and expansion factor `2`. -/
noncomputable def dyadicIntervalSub : TileSubstitution 1 Unit where
  protoset := {dyadicUnitTile}
  label_injOn := by
    rw [Finset.coe_singleton]
    exact Set.injOn_singleton _ _
  factor := 2
  one_lt_factor := one_lt_two
  rule _ := dyadicPatch
  support_rule p hp := by
    rw [Finset.mem_singleton] at hp
    subst hp
    have hsup : dyadicPatch.support = boxSet (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 2) := by
      rw [TilePatch.support_def]
      exact iUnion_dyadicTiles_support
    rw [hsup]
    ext x
    simp only [mem_boxSet_iff, Set.mem_Icc, Set.mem_smul_set, dyadicUnitTile, support_boxTile]
    constructor
    · intro hx
      refine ⟨(2 : ℝ)⁻¹ • x, fun i ↦ ?_, by simp⟩
      have hxi := hx i
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    · rintro ⟨y, hy, rfl⟩ i
      have hyi := hy i
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
  tiles_mem p hp t ht := by
    change t ∈ dyadicTiles at ht
    rw [mem_dyadicTiles_iff] at ht
    rcases ht with rfl | rfl
    · exact ⟨dyadicUnitTile, Finset.mem_singleton_self _, 0, by simp⟩
    · exact ⟨dyadicUnitTile, Finset.mem_singleton_self _, dyadicShift, rfl⟩

/-- The `k`-supertile of the dyadic interval bisection has support `[0, 2^k]`. -/
theorem support_supertilePatch_dyadicIntervalSub (k : ℕ) :
    (dyadicIntervalSub.supertilePatch k dyadicUnitTile).support =
      boxSet (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ (2 : ℝ) ^ k) := by
  have hp : dyadicUnitTile ∈ dyadicIntervalSub.protoset := by
    simp [dyadicIntervalSub]
  rw [dyadicIntervalSub.support_supertilePatch k hp]
  ext x
  simp only [dyadicUnitTile, support_boxTile, Set.mem_smul_set, mem_boxSet_iff, Set.mem_Icc]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  change (∃ y, (∀ i : Fin 1, 0 ≤ y i ∧ y i ≤ 1) ∧ (2 : ℝ) ^ k • y = x) ↔
    ∀ i : Fin 1, 0 ≤ x i ∧ x i ≤ (2 : ℝ) ^ k
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have hyi := hy i
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg h2pos.le hyi.1, by nlinarith [hyi.2]⟩
  · intro hx
    refine ⟨((2 : ℝ) ^ k)⁻¹ • x, fun i ↦ ?_, smul_inv_smul₀ h2pos.ne' x⟩
    have hxi := hx i
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg (inv_nonneg.mpr h2pos.le) hxi.1,
      (inv_mul_le_one₀ h2pos).mpr hxi.2⟩

end DyadicExample

end EuclideanGeometry
