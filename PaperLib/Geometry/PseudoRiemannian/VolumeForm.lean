/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.HyperbolicQuadric
public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Oriented Pseudo-Riemannian Volume Forms and Metric Contractions

For a finite-dimensional real vector space `(V, g, o)` equipped with a nondegenerate symmetric
bilinear form `g` of negative index `s = QuadraticMap.sigNeg g.toQuadraticMap` and an
orientation `o`, this module constructs the canonical oriented pseudo-Riemannian Levi-Civita volume
form `LinearMap.BilinForm.volumeForm` (and its continuous upgrade `volumeFormL`), proves basis
independence and uniqueness on positively oriented pseudo-orthonormal bases, establishes the
signed Gram determinant identity `ε(u) ε(v) = (-1)^s det(g(uᵢ, vⱼ))` and its `1`-, `2`-, and
`3`-index metric contractions, lifts `volumeForm` to a smooth top-degree differential form
`ContMDiffNondegenerateMetric.volumeForm` on any oriented pseudo-Riemannian manifold `(M, g, o)`,
and provides concrete Minkowski, Euclidean, and neutral signature witnesses.

## Main declarations

- `LinearMap.BilinForm.volumeForm`, `LinearMap.BilinForm.volumeFormL`: algebraic and continuous
  oriented pseudo-Riemannian volume forms on `(V, g, o)`.
- `LinearMap.BilinForm.volumeForm_apply_basis`, `volumeForm_apply_pseudoOrthonormal`,
  `eq_volumeForm_of_pseudoOrthonormal`, `volumeForm_neg_orientation`,
  `volumeForm_apply_ne_zero_iff`, `volumeForm_sq_eq_abs_det`: basis characterization, uniqueness,
  orientation reversal, and nonvanishing.
- `LinearMap.BilinForm.exists_pseudoOrthonormalBasis_orientation_eq`, `volumeForm_mul_volumeForm`,
  `sum_volumeForm_one_contraction`, `sum_volumeForm_two_contraction`,
  `sum_volumeForm_three_contraction`: Sylvester pseudo-orthonormal basis existence, determinant
  product identity, and `1`-, `2`-, `3`-index metric contraction formulas.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.roughVolumeForm`,
  `exists_eventually_roughVolumeForm_chartLocalFrame_eq`, `isSmoothForm_roughVolumeForm`,
  `volumeForm`, `volumeForm_apply`, `volumeForm_neg_orientation`, `volumeForm_mul_volumeForm`:
  smooth pseudo-Riemannian manifold volume form and chart-density sign relation.

## References

* Damianos Iosifidis, *Solving Linear Tensor Equations II: Including Parity Odd Terms in
  $4$-dimensions*, arXiv:2112.07975 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Manifold Matrix Topology
open Bundle FiberBundle Module QuadraticMap

noncomputable section

namespace LinearMap.BilinForm

section AlgebraicVolumeForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private lemma orient_ite_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (o : Orientation ℝ V ι) :
    (by classical exact if b.orientation = -o then (1 : ℝ) else -1 : ℝ) =
      -(by classical exact if b.orientation = o then (1 : ℝ) else -1 : ℝ) := by
  classical
  by_cases h : b.orientation = o
  · rw [h, ite_eq_left rfl, ite_eq_right (Module.Ray.ne_neg_self o)]
  · rcases b.orientation_eq_or_eq_neg o with h1 | h2
    · exact False.elim (h h1.symm)
    · have heq : b.orientation = -o := by
        rw [h2, neg_neg]
      rw [ite_eq_right h, ite_eq_left heq, neg_neg]

/-- The **oriented pseudo-Riemannian Levi-Civita volume form** of a bilinear form `g` on a
finite-dimensional real space `V` of dimension `n` with orientation `o`. -/
def volumeForm (g : LinearMap.BilinForm ℝ V) {n : ℕ} (hn : Module.finrank ℝ V = n)
    (o : Orientation ℝ V (Fin n)) : V [⋀^Fin n]→ₗ[ℝ] ℝ :=
  let b₀ := Module.finBasisOfFinrankEq ℝ V hn
  ((by classical exact if b₀.orientation = o then (1 : ℝ) else -1) *
    Real.sqrt |(Matrix.of fun i j ↦ g (b₀ i) (b₀ j)).det|) • b₀.det

/-- Definitional unfolding of `LinearMap.BilinForm.volumeForm`. -/
theorem volumeForm_def (g : LinearMap.BilinForm ℝ V) {n : ℕ} (hn : Module.finrank ℝ V = n)
    (o : Orientation ℝ V (Fin n)) :
    g.volumeForm hn o =
      let b₀ := Module.finBasisOfFinrankEq ℝ V hn
      ((by classical exact if b₀.orientation = o then (1 : ℝ) else -1) *
        Real.sqrt |(Matrix.of fun i j ↦ g (b₀ i) (b₀ j)).det|) • b₀.det :=
  rfl

omit [FiniteDimensional ℝ V] in
private lemma gram_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) (b : Module.Basis ι ℝ V) :
    (Matrix.of fun i j ↦ g (b i) (b j)).det ≠ 0 := by
  have hmat : (Matrix.of fun i j ↦ g (b i) (b j)) = LinearMap.BilinForm.toMatrix b g := by
    ext i j; simp [LinearMap.BilinForm.toMatrix_apply]
  rw [hmat]
  exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hnd

/-- Evaluation of `volumeForm` on any basis `b : Module.Basis (Fin n) ℝ V` equals
`± √|det(g(bᵢ, bⱼ))|`, with `+` if and only if `b.orientation = o`. -/
theorem volumeForm_apply_basis (g : LinearMap.BilinForm ℝ V) {n : ℕ} (hn : Module.finrank ℝ V = n)
    (o : Orientation ℝ V (Fin n)) (b : Module.Basis (Fin n) ℝ V) :
    g.volumeForm hn o b =
      (by classical exact if b.orientation = o then (1 : ℝ) else -1) *
        Real.sqrt |(Matrix.of fun i j ↦ g (b i) (b j)).det| := by
  classical
  let b₀ := Module.finBasisOfFinrankEq ℝ V hn
  change ((by classical exact if b₀.orientation = o then (1 : ℝ) else -1) *
      Real.sqrt |(Matrix.of fun i j ↦ g (b₀ i) (b₀ j)).det|) * b₀.det b = _
  rcases n with _ | m
  · have hb : b.orientation = positiveOrientation := b.orientation_isEmpty
    have hb₀ : b₀.orientation = positiveOrientation := b₀.orientation_isEmpty
    have hdet : b₀.det b = 1 := by
      rw [Module.Basis.det_apply]
      exact Matrix.det_isEmpty
    have hg0 : (Matrix.of fun i j ↦ g (b₀ i) (b₀ j)).det = 1 := Matrix.det_isEmpty
    have hg1 : (Matrix.of fun i j ↦ g (b i) (b j)).det = 1 := Matrix.det_isEmpty
    rw [hdet, hg0, hg1, hb, hb₀]
    simp
  · have hgram : (Matrix.of fun i j ↦ g (b i) (b j)) =
        (b₀.toMatrix b)ᵀ * (Matrix.of fun i j ↦ g (b₀ i) (b₀ j)) * (b₀.toMatrix b) := by
      have h1 : (Matrix.of fun i j ↦ g (b i) (b j)) = LinearMap.BilinForm.toMatrix b g := by
        ext i j; simp [LinearMap.BilinForm.toMatrix_apply]
      have h2 : (Matrix.of fun i j ↦ g (b₀ i) (b₀ j)) = LinearMap.BilinForm.toMatrix b₀ g := by
        ext i j; simp [LinearMap.BilinForm.toMatrix_apply]
      rw [h1, h2]
      exact (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b₀ b g).symm
    have hdetG : (Matrix.of fun i j ↦ g (b i) (b j)).det =
        (b₀.det b) ^ 2 * (Matrix.of fun i j ↦ g (b₀ i) (b₀ j)).det := by
      rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← Module.Basis.det_apply]
      ring
    have hsqrt : Real.sqrt |(Matrix.of fun i j ↦ g (b i) (b j)).det| =
        |b₀.det b| * Real.sqrt |(Matrix.of fun i j ↦ g (b₀ i) (b₀ j)).det| := by
      rw [hdetG, abs_mul, abs_pow, sq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have hne : b₀.det b ≠ 0 := (b₀.isUnit_det b).ne_zero
    have hpos : b.orientation = b₀.orientation ↔ 0 < b₀.det b := by
      rw [eq_comm, Module.Basis.orientation_eq_iff_det_pos]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hne_o : b.orientation ≠ b₀.orientation := fun he ↦ absurd (hpos.1 he) (not_lt.2 hlt.le)
      have hflip : b.orientation = -b₀.orientation := by
        rcases b₀.orientation_eq_or_eq_neg b.orientation with h1 | h2
        · exact absurd h1 hne_o
        · exact h2
      have hsign' :
          (by classical exact if b.orientation = o then (1 : ℝ) else -1 : ℝ) =
            -(by classical exact if b₀.orientation = o then (1 : ℝ) else -1 : ℝ) := by
        rw [hflip]
        rcases b₀.orientation_eq_or_eq_neg o with h1 | h2
        · have heq : b₀.orientation = o := h1.symm
          have hne' : -b₀.orientation ≠ o := by
            rw [heq]; exact (Module.Ray.ne_neg_self o).symm
          rw [ite_eq_right hne', ite_eq_left heq]
        · have heq : -b₀.orientation = o := h2.symm
          have hne' : b₀.orientation ≠ o := by
            intro hbo
            rw [hbo] at h2
            exact Module.Ray.ne_neg_self o h2
          rw [ite_eq_left heq, ite_eq_right hne', neg_neg]
      have habs : |b₀.det b| = -(b₀.det b) := abs_of_neg hlt
      rw [hsqrt, habs, hsign']
      ring
    · have heq : b.orientation = b₀.orientation := hpos.2 hgt
      have habs : |b₀.det b| = b₀.det b := abs_of_pos hgt
      rw [hsqrt, habs, heq]
      ring

/-- Evaluation of `volumeForm` on a positively oriented basis. -/
theorem volumeForm_apply_basis_of_pos (g : LinearMap.BilinForm ℝ V) {n : ℕ}
    (hn : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n))
    {b : Module.Basis (Fin n) ℝ V} (hb : b.orientation = o) :
    g.volumeForm hn o b = Real.sqrt |(Matrix.of fun i j ↦ g (b i) (b j)).det| := by
  classical
  rw [g.volumeForm_apply_basis hn o b, ite_eq_left hb, one_mul]

/-- Evaluation of `volumeForm` on a negatively oriented basis. -/
theorem volumeForm_apply_basis_of_neg (g : LinearMap.BilinForm ℝ V) {n : ℕ}
    (hn : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n))
    {b : Module.Basis (Fin n) ℝ V} (hb : b.orientation ≠ o) :
    g.volumeForm hn o b = -Real.sqrt |(Matrix.of fun i j ↦ g (b i) (b j)).det| := by
  classical
  rw [g.volumeForm_apply_basis hn o b, ite_eq_right hb, neg_one_mul]

/-- On any positively oriented `g`-pseudo-orthonormal basis `b`, `volumeForm` evaluates to `1`. -/
theorem volumeForm_apply_pseudoOrthonormal (g : LinearMap.BilinForm ℝ V) {n : ℕ}
    (hn : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n))
    {b : Module.Basis (Fin n) ℝ V} (hb_or : b.orientation = o) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) :
    g.volumeForm hn o b = 1 := by
  rw [g.volumeForm_apply_basis_of_pos hn o hb_or]
  have hmat : (Matrix.of fun i j ↦ g (b i) (b j)) = Matrix.diagonal ε := by
    ext i j; simp [hb i j, Matrix.diagonal_apply]
  rw [hmat, Matrix.det_diagonal]
  have hprod : |∏ i : Fin n, ε i| = 1 := by
    have hsq : (∏ i : Fin n, ε i) ^ 2 = 1 := by
      rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ ↦ hε i
    have h := sq_eq_one_iff.1 hsq
    rcases h with h1 | h1 <;> simp [h1]
  rw [hprod, Real.sqrt_one]

/-- Uniqueness of `volumeForm`: any alternating `n`-form taking value `1` on a positively oriented
`g`-pseudo-orthonormal basis equals `g.volumeForm hn o`. -/
theorem eq_volumeForm_of_pseudoOrthonormal (g : LinearMap.BilinForm ℝ V) {n : ℕ}
    (hn : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n))
    (φ : V [⋀^Fin n]→ₗ[ℝ] ℝ) {b : Module.Basis (Fin n) ℝ V} (hb_or : b.orientation = o)
    (ε : Fin n → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (hφ : φ b = 1) :
    φ = g.volumeForm hn o := by
  ext v
  rw [φ.eq_smul_basis_det b, (g.volumeForm hn o).eq_smul_basis_det b]
  simp [hφ, g.volumeForm_apply_pseudoOrthonormal hn o hb_or ε hε hb]

/-- Reversing the orientation negates `volumeForm`. -/
@[simp] theorem volumeForm_neg_orientation (g : LinearMap.BilinForm ℝ V) {n : ℕ}
    (hn : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n)) :
    g.volumeForm hn (-o) = -g.volumeForm hn o := by
  ext v
  simp only [volumeForm_def, _root_.neg_apply, smul_apply, smul_eq_mul]
  rw [orient_ite_neg]
  ring

/-- `volumeForm` vanishes on `v` iff `v` is linearly dependent, provided `g` is nondegenerate. -/
theorem volumeForm_apply_ne_zero_iff (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    {n : ℕ} (hn : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n)) (v : Fin n → V) :
    g.volumeForm hn o v ≠ 0 ↔ LinearIndependent ℝ v := by
  let b₀ := Module.finBasisOfFinrankEq ℝ V hn
  have hdet0 : (Matrix.of fun i j ↦ g (b₀ i) (b₀ j)).det ≠ 0 :=
    g.gram_det_ne_zero hnd b₀
  have hsqrt : Real.sqrt |(Matrix.of fun i j ↦ g (b₀ i) (b₀ j)).det| ≠ 0 :=
    (Real.sqrt_pos.2 (abs_pos.2 hdet0)).ne'
  have hsgn : (by classical exact if b₀.orientation = o then (1 : ℝ) else -1 : ℝ) ≠ 0 := by
    classical
    split_ifs <;> norm_num
  rw [volumeForm_def]
  simp only [smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hli ↦ ⟨⟨hsgn, hsqrt⟩, ?_⟩⟩
  · by_contra hdep
    exact h (b₀.det.map_linearDependent v hdep)
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hdet1 : b₀.det v = 1 := by
        rw [Module.Basis.det_apply]
        exact Matrix.det_isEmpty
      rw [hdet1]
      exact one_ne_zero
    · have _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      have hcard : Fintype.card (Fin n) = Module.finrank ℝ V := by simp [hn]
      have hb_is := Module.Basis.is_basis_iff_det b₀ (v := v)
      have hunit : IsUnit (b₀.det v) := hb_is.1 ⟨hli, hli.span_eq_top_of_card_eq_finrank hcard⟩
      exact hunit.ne_zero

/-- Square of `volumeForm` equals `|det(g(vᵢ, vⱼ))|` for any tuple `v : Fin n → V`. -/
theorem volumeForm_sq_eq_abs_det (g : LinearMap.BilinForm ℝ V) {n : ℕ}
    (hn : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n)) (v : Fin n → V) :
    g.volumeForm hn o v ^ 2 = |(Matrix.of fun i j ↦ g (v i) (v j)).det| := by
  let b₀ := Module.finBasisOfFinrankEq ℝ V hn
  have hval : g.volumeForm hn o v = g.volumeForm hn o b₀ * b₀.det v := by
    conv_lhs => rw [(g.volumeForm hn o).eq_smul_basis_det b₀]
    simp
  have hgram : (Matrix.of fun i j ↦ g (v i) (v j)) =
      (Matrix.of fun i j ↦ b₀.repr (v j) i)ᵀ * (Matrix.of fun i j ↦ g (b₀ i) (b₀ j)) *
        (Matrix.of fun i j ↦ b₀.repr (v j) i) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hvi : v i = ∑ k, b₀.repr (v i) k • b₀ k := (b₀.sum_repr (v i)).symm
    have hvj : v j = ∑ l, b₀.repr (v j) l • b₀ l := (b₀.sum_repr (v j)).symm
    conv_lhs => rw [hvi, hvj]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hdet : (Matrix.of fun i j ↦ g (v i) (v j)).det =
      b₀.det v ^ 2 * (Matrix.of fun i j ↦ g (b₀ i) (b₀ j)).det := by
    rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hbd : (Matrix.of fun i j ↦ b₀.repr (v j) i).det = b₀.det v := by
      rw [Module.Basis.det_apply]; rfl
    rw [hbd]; ring
  rw [hval, mul_pow, g.volumeForm_apply_basis hn o b₀, mul_pow]
  have hsgn : (by classical exact if b₀.orientation = o then (1 : ℝ) else -1 : ℝ) ^ 2 = 1 := by
    classical
    split_ifs <;> norm_num
  rw [hsgn, one_mul, Real.sq_sqrt (abs_nonneg _), hdet, abs_mul, abs_pow, sq_abs, mul_comm]

end AlgebraicVolumeForm

section SylvesterAndDeterminant

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (g : LinearMap.BilinForm ℝ V)

omit [FiniteDimensional ℝ V] in
/-- Over `ℝ`, a symmetric nondegenerate bilinear form has nondegenerate quadratic form. -/
theorem toQuadraticMap_nondegenerate (hg : g.IsSymm) (hnd : g.Nondegenerate) :
    g.toQuadraticMap.Nondegenerate := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [QuadraticMap.mem_radical_iff'] at hx
  refine hnd.1 x fun y ↦ ?_
  have hy : g.toQuadraticMap (x + y) - g.toQuadraticMap x - g.toQuadraticMap y = 0 := by
    rw [hx.2 y, hx.1, sub_zero, sub_self]
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply,
    hg.eq y x] at hy
  linarith

/-- For any positive-dimensional real space `(V, g, o)` with symmetric nondegenerate `g`, there
exists a positively oriented `g`-pseudo-orthonormal basis `(b, ε)` realizing `sigNeg`. -/
theorem exists_pseudoOrthonormalBasis_orientation_eq (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {n : ℕ} (hn_pos : 0 < n) (hn : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n)) :
    ∃ (b : Module.Basis (Fin n) ℝ V) (ε : Fin n → ℝ),
      b.orientation = o ∧ (∀ i, ε i ^ 2 = 1) ∧
        (∀ i j, g (b i) (b j) = if i = j then ε i else 0) ∧
        (∏ i : Fin n, ε i) = (-1 : ℝ) ^ sigNeg g.toQuadraticMap := by
  let hQ : g.toQuadraticMap.Nondegenerate := g.toQuadraticMap_nondegenerate hg hnd
  obtain ⟨e⟩ := QuadraticForm.equivalent_weightedSumSquares_ite_lt_sigNeg g.toQuadraticMap hQ
  let η : Fin n → ℝ := fun i ↦ if (i : ℕ) < sigNeg g.toQuadraticMap then -1 else 1
  have hη : ∀ i, η i ^ 2 = 1 := fun i ↦ by dsimp [η]; split_ifs <;> norm_num
  have hcard_lt : {i : Fin n | (i : ℕ) < sigNeg g.toQuadraticMap}.ncard =
      sigNeg g.toQuadraticMap := by
    have hle : sigNeg g.toQuadraticMap ≤ n := by
      rw [← hn, ← sigPos_neg]
      exact sigPos_le_finrank (-g.toQuadraticMap)
    have hset : ({i : Fin n | (i : ℕ) < sigNeg g.toQuadraticMap} : Set (Fin n)) =
        (Fin.castLE hle) '' Set.univ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      refine ⟨fun hi ↦ ⟨⟨i, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      rw [← hj]; exact j.isLt
    rw [hset, Set.ncard_image_of_injective _ (Fin.castLE_injective hle), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hprod : (∏ i : Fin n, η i) = (-1 : ℝ) ^ sigNeg g.toQuadraticMap := by
    have hsplit : (∏ i : Fin n, η i) =
        ∏ i : Fin n, if (i : ℕ) < sigNeg g.toQuadraticMap then (-1 : ℝ) else 1 := rfl
    rw [hsplit, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [← Set.ncard_coe_finset]
    have hcoe : ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < sigNeg g.toQuadraticMap :
        Finset (Fin n)) : Set (Fin n)) = {i : Fin n | (i : ℕ) < sigNeg g.toQuadraticMap} := by
      ext i; simp
    rw [hcoe]
    exact hcard_lt
  let f : (Fin (Module.finrank ℝ V) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (finCongr hn.symm)
  let b₁ : Module.Basis (Fin n) ℝ V :=
    (Pi.basisFun ℝ (Fin n)).map (f.symm.trans e.symm.toLinearEquiv)
  have hb₁ : ∀ i j, g (b₁ i) (b₁ j) = if i = j then η i else 0 := by
    intro i j
    have hpol (u v : V) : g u v =
        (g.toQuadraticMap (u + v) - g.toQuadraticMap u - g.toQuadraticMap v) / 2 := by
      simp only [LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply, hg.eq v u]
      ring
    have heval (x : Fin n → ℝ) : g.toQuadraticMap (e.symm (f.symm x)) =
        ∑ k : Fin n, η k * x k ^ 2 := by
      rw [e.symm.map_app]
      simp only [QuadraticMap.weightedSumSquares_apply, f, LinearEquiv.funCongrLeft_symm,
        LinearEquiv.funCongrLeft_apply]
      rw [← Equiv.sum_comp (finCongr hn)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [η, smul_eq_mul, mul_comm, _root_.sq]
    have hbi (k : Fin n) : b₁ k = e.symm (f.symm (Pi.single k 1)) := by
      simp [b₁, Pi.basisFun_apply]
    rw [hpol, hbi i, hbi j, ← map_add, ← f.symm.map_add, heval, heval, heval]
    by_cases hij : i = j
    · subst hij
      have h1 : (∑ k : Fin n, η k *
          ((Pi.single i (1 : ℝ) : Fin n → ℝ) + (Pi.single i (1 : ℝ) : Fin n → ℝ)) k ^ 2) =
          4 * η i := by
        rw [Finset.sum_eq_single i]
        · simp; ring
        · intro k _ hki; simp [Pi.single_eq_of_ne hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have h2 : (∑ k : Fin n, η k * (Pi.single i (1 : ℝ) : Fin n → ℝ) k ^ 2) = η i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Pi.single_eq_of_ne hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [ite_eq_left rfl, h1, h2]; ring
    · have h1 : (∑ k : Fin n, η k *
          ((Pi.single i (1 : ℝ) : Fin n → ℝ) + (Pi.single j (1 : ℝ) : Fin n → ℝ)) k ^ 2) =
          η i + η j := by
        have hs := Finset.sum_add_sum_compl {i, j}
          (fun k ↦ η k *
            ((Pi.single i (1 : ℝ) : Fin n → ℝ) + (Pi.single j (1 : ℝ) : Fin n → ℝ)) k ^ 2)
        have hcomp : ∑ k ∈ ({i, j} : Finset (Fin n))ᶜ,
            η k * ((Pi.single i (1 : ℝ) : Fin n → ℝ) +
              (Pi.single j (1 : ℝ) : Fin n → ℝ)) k ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]
        rw [← hs, hcomp, add_zero, Finset.sum_pair hij]
        simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]
      have h2 (m : Fin n) :
          (∑ k : Fin n, η k * (Pi.single m (1 : ℝ) : Fin n → ℝ) k ^ 2) = η m := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [Pi.single_eq_of_ne hkm]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      rw [ite_eq_right hij, h1, h2 i, h2 j]; ring
  rcases b₁.orientation_eq_or_eq_neg o with heq | hneg
  · exact ⟨b₁, η, heq.symm, hη, hb₁, hprod⟩
  · let w : Fin n → ℝˣ := fun i ↦ if i = ⟨0, hn_pos⟩ then -1 else 1
    let b₂ := b₁.unitsSMul w
    have hprod_w : (∏ i : Fin n, (w i : ℝ)) = -1 := by
      rw [Finset.prod_eq_single ⟨0, hn_pos⟩]
      · simp [w]
      · intro j _ hj; simp [w, hj]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hprod_u : (∏ i : Fin n, w i) = -1 := by
      ext; simpa using hprod_w
    have hb₂_or : b₂.orientation = o := by
      rw [Module.Basis.orientation_unitsSMul, hprod_u, inv_neg, inv_one, hneg]
      simp
    refine ⟨b₂, η, hb₂_or, hη, fun i j ↦ ?_, hprod⟩
    simp only [b₂, Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hb₁ i j]
    by_cases hij : i = j
    · subst hij
      have hwi : ((w i : ℝ) * (w i : ℝ)) = 1 := by
        dsimp [w]; split_ifs <;> norm_num
      simp only [↓reduceIte]
      linear_combination η i * hwi
    · simp [hij]

/-- **Determinant product identity for `volumeForm`**: for every symmetric nondegenerate `g`,
orientation `o`, and `n`-tuples `u, v : Fin n → V`,
`ε(u) * ε(v) = (-1) ^ sigNeg(g) * det(g(uᵢ, vⱼ))`. -/
theorem volumeForm_mul_volumeForm (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {n : ℕ} (hn : Module.finrank ℝ V = n) (o : Orientation ℝ V (Fin n)) (u v : Fin n → V) :
    g.volumeForm hn o u * g.volumeForm hn o v =
      (-1 : ℝ) ^ sigNeg g.toQuadraticMap *
        (Matrix.of fun i j ↦ g (u i) (v j)).det := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hsig : sigNeg g.toQuadraticMap = 0 := by
      have hle : sigNeg g.toQuadraticMap ≤ Module.finrank ℝ V := by
        rw [← sigPos_neg]; exact sigPos_le_finrank (-g.toQuadraticMap)
      omega
    have hdet : (Matrix.of fun i j : Fin 0 ↦ g (u i) (v j)).det = 1 := Matrix.det_isEmpty
    have hdetu : (Matrix.of fun i j : Fin 0 ↦ g (u i) (u j)).det = 1 := Matrix.det_isEmpty
    have huv : u = v := Subsingleton.elim u v
    have hsq : g.volumeForm hn o u ^ 2 = 1 := by
      rw [g.volumeForm_sq_eq_abs_det hn o u, hdetu, abs_one]
    rw [hsig, pow_zero, one_mul, hdet, ← huv, ← _root_.sq, hsq]
  · obtain ⟨b, ε, hb_or, hε, hb, hprod⟩ :=
      g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd hn_pos hn o
    have hvu : g.volumeForm hn o u = b.det u := by
      conv_lhs => rw [(g.volumeForm hn o).eq_smul_basis_det b]
      rw [g.volumeForm_apply_pseudoOrthonormal hn o hb_or ε hε hb, one_smul]
    have hvv : g.volumeForm hn o v = b.det v := by
      conv_lhs => rw [(g.volumeForm hn o).eq_smul_basis_det b]
      rw [g.volumeForm_apply_pseudoOrthonormal hn o hb_or ε hε hb, one_smul]
    let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ b.repr (u i) k
    let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j ↦ b.repr (v j) k
    have hgram : (Matrix.of fun i j ↦ g (u i) (v j)) = U * Matrix.diagonal ε * W := by
      ext i j
      have hui : u i = ∑ k, b.repr (u i) k • b k := (b.sum_repr (u i)).symm
      have hvj : v j = ∑ l, b.repr (v j) l • b l := (b.sum_repr (v j)).symm
      simp only [Matrix.of_apply, Matrix.mul_apply, U, W]
      conv_lhs => rw [hui, hvj]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
      · simp [hb k k, Matrix.diagonal_apply_eq]; ring
      · intro l _ hlk; simp [Matrix.diagonal_apply_ne _ hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro l _ hlk; simp [hb l k, hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hU : U.det = b.det u := by
      rw [← Matrix.det_transpose, Module.Basis.det_apply]; rfl
    have hW : W.det = b.det v := by
      rw [Module.Basis.det_apply]; rfl
    have hneg_sq : (-1 : ℝ) ^ sigNeg g.toQuadraticMap * (-1 : ℝ) ^ sigNeg g.toQuadraticMap = 1 := by
      rw [← mul_pow]; norm_num
    rw [hvu, hvv, hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hU, hW, hprod]
    linear_combination -(b.det u * b.det v) * hneg_sq

end SylvesterAndDeterminant

section Contractions

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (g : LinearMap.BilinForm ℝ V)

omit [FiniteDimensional ℝ V] in
/-- The contracted pairing `∑ k, g (d k) (b k)` equals `finrank ℝ V`. -/
theorem sum_apply_dualBasis_self (hnd : g.Nondegenerate)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) :
    ∑ k : ι, g (g.dualBasis hnd b k) (b k) = (Module.finrank ℝ V : ℝ) := by
  have h1 : ∀ k : ι, g (g.dualBasis hnd b k) (b k) = 1 := fun k ↦ by
    simp [g.apply_dualBasis_left hnd b k k]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Module.finrank_eq_card_basis b]

omit [FiniteDimensional ℝ V] in
/-- Dual-basis completeness identity: `∑ k, g u (b k) * g (d k) v = g u v`. -/
theorem sum_apply_mul_apply_dualBasis (hnd : g.Nondegenerate)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (u v : V) :
    ∑ k : ι, g u (b k) * g (g.dualBasis hnd b k) v = g u v := by
  have hu : ∑ k : ι, g u (b k) • g.dualBasis hnd b k = u := by
    conv_rhs => rw [← (g.dualBasis hnd b).sum_repr u]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [dualBasis_repr_apply]
  conv_rhs => rw [← hu]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

private lemma det_updateCol_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    {ι : Type*} (s : Finset ι) (j₀ : Fin m) (f : ι → Fin m → ℝ) :
    (∑ k ∈ s, (M.updateCol j₀ (f k)).det) =
      (M.updateCol j₀ (fun i ↦ ∑ k ∈ s, f k i)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (fun _ : Fin m ↦ (0 : ℝ)) = (0 : ℝ) • (0 : Fin m → ℝ) := by
      ext i; simp
    rw [h0, Matrix.det_updateCol_smul, zero_mul]
  | insert a s ha ih =>
    have hsum : (fun i ↦ ∑ k ∈ insert a s, f k i) = f a + (fun i ↦ ∑ k ∈ s, f k i) := by
      ext i; simp [Finset.sum_insert ha]
    rw [Finset.sum_insert ha, ih, hsum, Matrix.det_updateCol_add]

private lemma det_updateCol_smul {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (j₀ : Fin m) (c : ℝ) (f : Fin m → ℝ) :
    (M.updateCol j₀ (fun i ↦ c * f i)).det = c * (M.updateCol j₀ f).det := by
  have h : (fun i ↦ c * f i) = c • f := rfl
  rw [h, Matrix.det_updateCol_smul]

omit [FiniteDimensional ℝ V] in
/-- Single-step cofactor contraction for Gram determinants: contracting the `0`-th row and column
against a dual-basis pair `(d k, b k)` multiplies the remaining `m × m` Gram determinant by
`(finrank ℝ V - m)`. -/
theorem sum_det_cons_dualBasis (hnd : g.Nondegenerate)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) {m : ℕ} (u v : Fin m → V) :
    ∑ k : ι, (Matrix.of fun i j : Fin (m + 1) ↦
      g ((Fin.cons (g.dualBasis hnd b k) u : Fin (m + 1) → V) i)
        ((Fin.cons (b k) v : Fin (m + 1) → V) j)).det =
      ((Module.finrank ℝ V : ℝ) - m) * (Matrix.of fun i j : Fin m ↦ g (u i) (v j)).det := by
  classical
  cases m with
  | zero =>
    have hdet0 : (Matrix.of fun i j : Fin 0 ↦ g (u i) (v j)).det = 1 := Matrix.det_isEmpty
    have hdet1 (k : ι) :
        (Matrix.of fun i j : Fin 1 ↦
          g ((Fin.cons (g.dualBasis hnd b k) u : Fin 1 → V) i)
            ((Fin.cons (b k) v : Fin 1 → V) j)).det = g (g.dualBasis hnd b k) (b k) := by
      rw [Matrix.det_unique]
      rfl
    simp_rw [hdet1]
    rw [g.sum_apply_dualBasis_self hnd b, hdet0]
    simp
  | succ p =>
    let d := g.dualBasis hnd b
    let G : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.of fun i j ↦ g (u i) (v j)
    let M (k : ι) : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ :=
      Matrix.of fun i j ↦
        g ((Fin.cons (d k) u : Fin (p + 2) → V) i) ((Fin.cons (b k) v : Fin (p + 2) → V) j)
    have hexp (k : ι) : (M k).det =
        g (d k) (b k) * G.det + ∑ j : Fin (p + 1), (-1 : ℝ) ^ (1 + (j : ℕ)) * g (d k) (v j) *
          (Matrix.submatrix (M k) Fin.succ (Fin.succAbove j.succ)).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      congr 1
      · have hsub0 : Matrix.submatrix (M k) Fin.succ (Fin.succAbove 0) = G := by
          ext i j; simp [M, G]
        have h00 : M k 0 0 = g (d k) (b k) := rfl
        rw [hsub0, h00, Fin.val_zero, pow_zero, one_mul]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h0j : M k 0 j.succ = g (d k) (v j) := rfl
        rw [h0j, Fin.val_succ, add_comm (j : ℕ) 1, mul_assoc]
    have hsum : ∑ k : ι, (M k).det =
        ∑ k : ι, (g (d k) (b k) * G.det + ∑ j : Fin (p + 1),
          (-1 : ℝ) ^ (1 + (j : ℕ)) * g (d k) (v j) *
            (Matrix.submatrix (M k) Fin.succ (Fin.succAbove j.succ)).det) :=
      Finset.sum_congr rfl fun k _ ↦ hexp k
    change ∑ k : ι, (M k).det = _
    rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, g.sum_apply_dualBasis_self hnd b,
      Finset.sum_comm]
    have hcol (j : Fin (p + 1)) :
        (∑ k : ι, (-1 : ℝ) ^ (1 + (j : ℕ)) * g (d k) (v j) *
          (Matrix.submatrix (M k) Fin.succ (Fin.succAbove j.succ)).det) = -G.det := by
      let Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
        Matrix.of fun i c ↦ Fin.cases (0 : ℝ) (fun c' ↦ g (u i) (v (j.succAbove c'))) c
      have hupd (k : ι) :
          Matrix.submatrix (M k) Fin.succ (Fin.succAbove j.succ) =
            Q.updateCol 0 (fun i ↦ g (u i) (b k)) := by
        ext i c
        cases c using Fin.cases with
        | zero =>
          simp [M, Q]
        | succ c' =>
          simp [M, Q, Fin.succ_succAbove_succ]
      have hupd' (k : ι) :
          (-1 : ℝ) ^ (1 + (j : ℕ)) * g (d k) (v j) *
            (Matrix.submatrix (M k) Fin.succ (Fin.succAbove j.succ)).det =
            (-1 : ℝ) ^ (1 + (j : ℕ)) *
              (Q.updateCol 0 (fun i ↦ g (d k) (v j) * g (u i) (b k))).det := by
        rw [hupd k, det_updateCol_smul]
        ring
      simp_rw [hupd', ← Finset.mul_sum, det_updateCol_sum]
      have hsum_col :
          (fun i ↦ ∑ k : ι, g (d k) (v j) * g (u i) (b k)) = fun i ↦ g (u i) (v j) := by
        funext i
        simpa only [mul_comm] using g.sum_apply_mul_apply_dualBasis hnd b (u i) (v j)
      rw [hsum_col]
      let R := Q.updateCol 0 (fun i ↦ g (u i) (v j))
      have hperm : R = Matrix.submatrix G _root_.id (Fin.cycleRange j).symm := by
        ext i c
        dsimp only [R, Q, Matrix.submatrix_apply, _root_.id_eq, G, Matrix.of_apply]
        cases c using Fin.cases with
        | zero =>
          have h0 : (Fin.cycleRange j).symm 0 = j :=
            (Equiv.symm_apply_eq (Fin.cycleRange j)).2 (Fin.cycleRange_self j).symm
          simp [h0]
        | succ c' =>
          simp only [Matrix.updateCol_apply, Fin.succ_ne_zero, ↓reduceIte, Matrix.of_apply,
            Fin.cases_succ]
          congr 2
          refine ((Equiv.symm_apply_eq (Fin.cycleRange j)).2 ?_).symm
          by_cases hlt : (c' : ℕ) < (j : ℕ)
          · have hlt' : c'.castSucc < j := hlt
            rw [Fin.succAbove_of_castSucc_lt j c' hlt', Fin.cycleRange_of_lt hlt']
            ext
            have hval : ((c'.castSucc : Fin (p + 1)) : ℕ) + 1 < p + 1 := by omega
            rw [Fin.val_add_one_of_lt' hval]
            simp
          · have hge : j ≤ c'.castSucc := not_lt.mp hlt
            have hgt : j < c'.succ := lt_of_le_of_lt hge (Fin.castSucc_lt_succ (i := c'))
            rw [Fin.succAbove_of_le_castSucc j c' hge, Fin.cycleRange_of_gt hgt]
      have hdetR : R.det = (-1 : ℝ) ^ (j : ℕ) * G.det := by
        have hsymm : (Fin.cycleRange j).symm = (Fin.cycleRange j)⁻¹ := rfl
        rw [hperm, Matrix.det_permute', hsymm, Equiv.Perm.sign_inv, Fin.sign_cycleRange]
        simp
      rw [hdetR]
      have hsign : (-1 : ℝ) ^ (1 + (j : ℕ)) * (-1 : ℝ) ^ (j : ℕ) = -1 := by
        rw [← pow_add, show 1 + (j : ℕ) + (j : ℕ) = 1 + 2 * (j : ℕ) by ring, pow_add, pow_mul]
        norm_num
      linear_combination G.det * hsign
    simp_rw [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- **1-index metric contraction of `volumeForm`** in dimension `m + 1`:
`∑ k, ε(d_k, u₁, …, uₘ) * ε(b_k, v₁, …, vₘ) = (-1)^s det(g(uᵢ, vⱼ))`. -/
theorem sum_volumeForm_one_contraction (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {m : ℕ} (hn : Module.finrank ℝ V = m + 1) (o : Orientation ℝ V (Fin (m + 1)))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (u v : Fin m → V) :
    ∑ k : ι, g.volumeForm hn o (Fin.cons (g.dualBasis hnd b k) u) *
        g.volumeForm hn o (Fin.cons (b k) v) =
      (-1 : ℝ) ^ sigNeg g.toQuadraticMap *
        (Matrix.of fun i j ↦ g (u i) (v j)).det := by
  simp_rw [g.volumeForm_mul_volumeForm hg hnd hn o, ← Finset.mul_sum]
  rw [g.sum_det_cons_dualBasis hnd b u v, hn]
  push_cast
  ring

/-- **2-index metric contraction of `volumeForm`** in dimension `m + 2`:
`∑ k l, ε(d_k, d_l, u₁, …, uₘ) * ε(b_k, b_l, v₁, …, vₘ) = 2 * (-1)^s det(g(uᵢ, vⱼ))`. -/
theorem sum_volumeForm_two_contraction (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {m : ℕ} (hn : Module.finrank ℝ V = m + 2) (o : Orientation ℝ V (Fin (m + 2)))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (u v : Fin m → V) :
    ∑ k : ι, ∑ l : ι,
        g.volumeForm hn o (Fin.cons (g.dualBasis hnd b k) (Fin.cons (g.dualBasis hnd b l) u)) *
        g.volumeForm hn o (Fin.cons (b k) (Fin.cons (b l) v)) =
      2 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap *
        (Matrix.of fun i j ↦ g (u i) (v j)).det := by
  have h1 (l : ι) :
      ∑ k : ι,
        g.volumeForm hn o (Fin.cons (g.dualBasis hnd b k) (Fin.cons (g.dualBasis hnd b l) u)) *
        g.volumeForm hn o (Fin.cons (b k) (Fin.cons (b l) v)) =
        (-1 : ℝ) ^ sigNeg g.toQuadraticMap *
          (Matrix.of fun i j : Fin (m + 1) ↦
            g ((Fin.cons (g.dualBasis hnd b l) u : Fin (m + 1) → V) i)
              ((Fin.cons (b l) v : Fin (m + 1) → V) j)).det :=
    g.sum_volumeForm_one_contraction hg hnd hn o b (Fin.cons (g.dualBasis hnd b l) u)
      (Fin.cons (b l) v)
  rw [Finset.sum_comm]
  simp_rw [h1, ← Finset.mul_sum, g.sum_det_cons_dualBasis hnd b u v, hn]
  push_cast
  ring

/-- **3-index metric contraction of `volumeForm`** in dimension `m + 3`:
`∑ k l p, ε(d_k, d_l, d_p, u) * ε(b_k, b_l, b_p, v) = 6 * (-1)^s det(g(uᵢ, vⱼ))`. -/
theorem sum_volumeForm_three_contraction (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {m : ℕ} (hn : Module.finrank ℝ V = m + 3) (o : Orientation ℝ V (Fin (m + 3)))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (u v : Fin m → V) :
    ∑ k : ι, ∑ l : ι, ∑ p : ι,
        g.volumeForm hn o
          (Fin.cons (g.dualBasis hnd b k) (Fin.cons (g.dualBasis hnd b l)
            (Fin.cons (g.dualBasis hnd b p) u))) *
        g.volumeForm hn o
          (Fin.cons (b k) (Fin.cons (b l) (Fin.cons (b p) v))) =
      6 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap *
        (Matrix.of fun i j ↦ g (u i) (v j)).det := by
  have h2 (p : ι) :
      ∑ k : ι, ∑ l : ι,
        g.volumeForm hn o
          (Fin.cons (g.dualBasis hnd b k) (Fin.cons (g.dualBasis hnd b l)
            (Fin.cons (g.dualBasis hnd b p) u))) *
        g.volumeForm hn o
          (Fin.cons (b k) (Fin.cons (b l) (Fin.cons (b p) v))) =
        2 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap *
          (Matrix.of fun i j : Fin (m + 1) ↦
            g ((Fin.cons (g.dualBasis hnd b p) u : Fin (m + 1) → V) i)
              ((Fin.cons (b p) v : Fin (m + 1) → V) j)).det :=
    g.sum_volumeForm_two_contraction hg hnd hn o b
      (Fin.cons (g.dualBasis hnd b p) u) (Fin.cons (b p) v)
  calc ∑ k : ι, ∑ l : ι, ∑ p : ι, _
      = ∑ k : ι, ∑ p : ι, ∑ l : ι, _ := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ p : ι, ∑ k : ι, ∑ l : ι, _ := Finset.sum_comm
    _ = ∑ p : ι, 2 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap *
          (Matrix.of fun i j : Fin (m + 1) ↦
            g ((Fin.cons (g.dualBasis hnd b p) u : Fin (m + 1) → V) i)
              ((Fin.cons (b p) v : Fin (m + 1) → V) j)).det := by
          refine Finset.sum_congr rfl fun p _ ↦ h2 p
    _ = _ := by
          rw [← Finset.mul_sum, g.sum_det_cons_dualBasis hnd b u v, hn]
          push_cast; ring

end Contractions

section ContinuousVolumeForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  (g : LinearMap.BilinForm ℝ V) {n : ℕ} (hn : Module.finrank ℝ V = n)
  (o : Orientation ℝ V (Fin n))

/-- Continuous alternating upgrade of `LinearMap.BilinForm.volumeForm`. -/
def volumeFormL : V [⋀^Fin n]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap (g.volumeForm hn o)

@[simp, grind =] theorem volumeFormL_apply (v : Fin n → V) :
    g.volumeFormL hn o v = g.volumeForm hn o v := by
  simp [volumeFormL]

@[simp] theorem volumeFormL_neg_orientation :
    g.volumeFormL hn (-o) = -g.volumeFormL hn o := by
  ext v; simp

end ContinuousVolumeForm

end LinearMap.BilinForm

/-! ### Smooth Manifold Pseudo-Riemannian Volume Form -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section ManifoldVolumeForm

open scoped ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {m : ℕ}

/-- Pointwise rough pseudo-Riemannian volume form of `(g, o)` on `M`. -/
def roughVolumeForm (o : TauCeti.Manifold.Orientation I M (Fin m)) :
    TauCeti.RoughForm I M ℝ m :=
  fun x ↦ LinearMap.BilinForm.volumeFormL (g x).toBilinForm
    ((o.finrank_tangentSpace_eq x).trans (Fintype.card_fin m)) (o.orientationAt x)

/-- Definitional unfolding of `ContMDiffNondegenerateMetric.roughVolumeForm`. -/
theorem roughVolumeForm_def (o : TauCeti.Manifold.Orientation I M (Fin m)) (x : M) :
    g.roughVolumeForm o x =
      LinearMap.BilinForm.volumeFormL (g x).toBilinForm
        ((o.finrank_tangentSpace_eq x).trans (Fintype.card_fin m)) (o.orientationAt x) := rfl

@[simp, grind =] theorem roughVolumeForm_apply
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (x : M) (v : Fin m → TangentSpace I x) :
    g.roughVolumeForm o x v =
      LinearMap.BilinForm.volumeForm (g x).toBilinForm
        ((o.finrank_tangentSpace_eq x).trans (Fintype.card_fin m)) (o.orientationAt x) v := by
  simp [roughVolumeForm]

private theorem roughVolumeForm_basisAt
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (σ : Fin (Module.finrank ℝ E) ≃ Fin m) {x y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    g.roughVolumeForm o y
      ((trivializationAt E (TangentSpace I) x).basisAt ((Module.finBasis ℝ E).reindex σ) hy) =
      by
        classical
        exact if ((Module.finBasis ℝ E).reindex σ).orientation =
            (trivializationAt E (TangentSpace I) x).mapOrientation (Fin m) hy (o.orientationAt y)
          then g.chartVolumeDensity x y
          else -g.chartVolumeDensity x y := by
  classical
  set e := trivializationAt E (TangentSpace I) x
  set b := (Module.finBasis ℝ E).reindex σ
  have hbi (i : Fin m) :
      e.basisAt b hy i = Riemannian.Tensor.chartLocalFrame (I := I) x (σ.symm i) y := by
    have h1 := congrFun (Riemannian.Tensor.coe_basisAt_reindex_eq_chartLocalFrame σ x hy) i
    simpa [b, Trivialization.basisAt, Module.Basis.reindex_apply] using h1
  have hdet : (Matrix.of fun i j ↦ (g y).toBilinForm (e.basisAt b hy i) (e.basisAt b hy j)).det =
      (g.chartGramMatrix x y).det := by
    have heq : (Matrix.of fun i j ↦ (g y).toBilinForm (e.basisAt b hy i) (e.basisAt b hy j)) =
        Matrix.submatrix (g.chartGramMatrix x y) σ.symm σ.symm := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, ContinuousLinearMap.toBilinForm_apply,
        chartGramMatrix_apply, hbi i, hbi j]
    rw [heq, Matrix.det_submatrix_equiv_self]
  have hor : (e.basisAt b hy).orientation = o.orientationAt y ↔
      b.orientation = e.mapOrientation (Fin m) hy (o.orientationAt y) := by
    rw [Trivialization.basisAt, Module.Basis.orientation_map, Trivialization.mapOrientation_apply,
      ← Orientation.map_symm, Equiv.symm_apply_eq]
  rw [roughVolumeForm_apply,
    LinearMap.BilinForm.volumeForm_apply_basis (g y).toBilinForm
      ((o.finrank_tangentSpace_eq y).trans (Fintype.card_fin m)) (o.orientationAt y)
      (e.basisAt b hy),
    hdet, g.chartVolumeDensity_def x y]
  split_ifs with h1 h2 h2
  · simp
  · exact False.elim (h2 (hor.1 h1))
  · exact False.elim (h1 (hor.2 h2))
  · simp

/-- Near any point `x`, `g.roughVolumeForm o` evaluated on the chart local frame equals
`± g.chartVolumeDensity x y` with a locally constant sign. -/
theorem exists_eventually_roughVolumeForm_chartLocalFrame_eq
    (o : TauCeti.Manifold.Orientation I M (Fin m))
    (σ : Fin (Module.finrank ℝ E) ≃ Fin m) (x : M) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ᶠ y in 𝓝 x,
      g.roughVolumeForm o y (fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) x (σ.symm i) y) =
        c * g.chartVolumeDensity x y := by
  classical
  set e := trivializationAt E (TangentSpace I) x
  set b := (Module.finBasis ℝ E).reindex σ
  have hm : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hframe (y : M) (hy : y ∈ e.baseSet) :
      (fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) x (σ.symm i) y) = e.basisAt b hy := by
    funext i
    have h1 := congrFun (Riemannian.Tensor.coe_basisAt_reindex_eq_chartLocalFrame σ x hy) i
    simpa [b, Trivialization.basisAt, Module.Basis.reindex_apply] using h1.symm
  have hconst := o.toVectorBundleOrientation.eventually_mapOrientation_eq (by simp [hm]) e hx
  simp only [TauCeti.Manifold.Orientation.toVectorBundleOrientation_apply] at hconst
  by_cases hP : b.orientation = e.mapOrientation (Fin m) hx (o.orientationAt x)
  · refine ⟨1, Or.inl rfl, ?_⟩
    filter_upwards [hconst, e.open_baseSet.mem_nhds hx] with y hy hyb
    rw [hframe y hyb, g.roughVolumeForm_basisAt o σ hyb, hy hyb, ite_eq_left hP, one_mul]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    filter_upwards [hconst, e.open_baseSet.mem_nhds hx] with y hy hyb
    rw [hframe y hyb, g.roughVolumeForm_basisAt o σ hyb, hy hyb, ite_eq_right hP, neg_one_mul]

/-- The oriented pseudo-Riemannian volume form is smooth (`C^∞`). -/
theorem isSmoothForm_roughVolumeForm (o : TauCeti.Manifold.Orientation I M (Fin m)) :
    TauCeti.IsSmoothForm I ∞ (g.roughVolumeForm o) := by
  classical
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  set e := trivializationAt E (TangentSpace I) x
  have hm : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
  let σ : Fin (Module.finrank ℝ E) ≃ Fin m := finCongr hm
  let b : Module.Basis (Fin m) ℝ E := (Module.finBasis ℝ E).reindex σ
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hbase : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds hx
  have hval (y : M) : g.roughVolumeForm o y (e.symmL ℝ y ∘ v) =
      g.roughVolumeForm o y (fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) x (σ.symm i) y) *
        b.det v := by
    have h := ContinuousAlternatingMap.apply_eq_det_mul
      ((g.roughVolumeForm o y).compContinuousLinearMap (e.symmL ℝ y)) b v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply] at h
    rw [h, mul_comm]
    congr 2
    funext i
    rw [Function.comp_apply, Module.Basis.reindex_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL]
  have hρ : ContMDiffAt I 𝓘(ℝ) ∞ (g.chartVolumeDensity x) x :=
    (g.contMDiffOn_chartVolumeDensity x).contMDiffAt hbase
  obtain ⟨c, -, hc⟩ := g.exists_eventually_roughVolumeForm_chartLocalFrame_eq o σ x
  refine (((contMDiffAt_const (c := c)).mul hρ).mul
    (contMDiffAt_const (c := b.det v))).congr_of_eventuallyEq ?_
  filter_upwards [hc] with y hy
  rw [Pi.mul_apply, Pi.mul_apply, hval y, hy]

/-- The smooth oriented **pseudo-Riemannian volume form** of `(g, o)` on `M`. -/
def volumeForm (o : TauCeti.Manifold.Orientation I M (Fin m)) : TauCeti.SmoothForm I M ℝ m :=
  ⟨g.roughVolumeForm o, (g.isSmoothForm_roughVolumeForm o).mem_smoothBundleForms⟩

@[simp, grind =] theorem volumeForm_apply (o : TauCeti.Manifold.Orientation I M (Fin m))
    (x : M) (v : Fin m → TangentSpace I x) :
    (g.volumeForm o).val x v =
      LinearMap.BilinForm.volumeForm (g x).toBilinForm
        ((o.finrank_tangentSpace_eq x).trans (Fintype.card_fin m)) (o.orientationAt x) v := by
  simp [volumeForm]

@[simp] theorem volumeForm_neg_orientation (o : TauCeti.Manifold.Orientation I M (Fin m)) :
    g.volumeForm (-o) = -g.volumeForm o := by
  ext x v
  simp only [volumeForm_apply, TauCeti.Manifold.Orientation.orientationAt_neg,
    LinearMap.BilinForm.volumeForm_neg_orientation, _root_.neg_apply,
    TauCeti.SmoothForm.neg_toRoughForm, Pi.neg_apply]

/-- Pointwise determinant product identity for the smooth manifold volume form. -/
theorem volumeForm_mul_volumeForm (o : TauCeti.Manifold.Orientation I M (Fin m))
    (x : M) (u v : Fin m → TangentSpace I x) :
    (g.volumeForm o).val x u * (g.volumeForm o).val x v =
      (-1 : ℝ) ^ sigNeg (g x).toBilinForm.toQuadraticMap *
        (Matrix.of fun i j ↦ g x (u i) (v j)).det := by
  simpa only [volumeForm_apply, ContinuousLinearMap.toBilinForm_apply] using
    LinearMap.BilinForm.volumeForm_mul_volumeForm (g x).toBilinForm (g.symm x) (g.nondegenerate x)
      ((o.finrank_tangentSpace_eq x).trans (Fintype.card_fin m)) (o.orientationAt x) u v

end ManifoldVolumeForm

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### Concrete Minkowski, Euclidean, and Neutral Signature Witnesses -/

namespace PseudoEuclidean

private lemma toQuadraticMap_signedBilinForm {m : ℕ} (ε : Fin m → ℝ) :
    (signedBilinForm ε).toQuadraticMap =
      QuadraticMap.weightedSumSquares ℝ ε := by
  ext v
  simp [signedBilinForm_apply, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, mul_assoc]

/-- Signature separation witness on `Fin 4 → ℝ`: for the Lorentzian metric `pseudoEuclideanSign 4 1`
(signature `(3, 1)`), `sigNeg = 1` and `ε(e) * ε(e) = -det(g(eᵢ, eⱼ))`, whereas for the Euclidean
metric `pseudoEuclideanSign 4 0` (`s = 0`) and neutral metric `e42Sign` (`s = 2`),
`ε(e) * ε(e) = +det(g(eᵢ, eⱼ))`. -/
theorem volumeForm_signature_separation_witnesses :
    let e := Pi.basisFun ℝ (Fin 4)
    let gL := signedBilinForm (pseudoEuclideanSign 4 1)
    let gE := signedBilinForm (pseudoEuclideanSign 4 0)
    let gN := signedBilinForm e42Sign
    sigNeg gL.toQuadraticMap = 1 ∧
      sigNeg gE.toQuadraticMap = 0 ∧
      sigNeg gN.toQuadraticMap = 2 ∧
      gL.volumeForm (Module.finrank_fin_fun ℝ) e.orientation e *
        gL.volumeForm (Module.finrank_fin_fun ℝ) e.orientation e =
        -(Matrix.of fun i j ↦ gL (e i) (e j)).det ∧
      gE.volumeForm (Module.finrank_fin_fun ℝ) e.orientation e *
        gE.volumeForm (Module.finrank_fin_fun ℝ) e.orientation e =
        (Matrix.of fun i j ↦ gE (e i) (e j)).det := by
  intro e gL gE gN
  have hsigL : sigNeg gL.toQuadraticMap = 1 := by
    rw [show gL = signedBilinForm (pseudoEuclideanSign 4 1) from rfl,
      toQuadraticMap_signedBilinForm, QuadraticForm.sigNeg_weightedSumSquares]
    have hset : {i : Fin 4 | pseudoEuclideanSign 4 1 i < 0} = {3} := by
      ext i; fin_cases i <;> simp [pseudoEuclideanSign_apply]
    rw [hset, Set.ncard_singleton]
  have hsigE : sigNeg gE.toQuadraticMap = 0 := by
    rw [show gE = signedBilinForm (pseudoEuclideanSign 4 0) from rfl,
      toQuadraticMap_signedBilinForm, QuadraticForm.sigNeg_weightedSumSquares]
    have hset : {i : Fin 4 | pseudoEuclideanSign 4 0 i < 0} = ∅ := by
      ext i; fin_cases i <;> simp [pseudoEuclideanSign_apply]
    rw [hset, Set.ncard_empty]
  have hsigN : sigNeg gN.toQuadraticMap = 2 := by
    rw [show gN = signedBilinForm e42Sign from rfl,
      toQuadraticMap_signedBilinForm, QuadraticForm.sigNeg_weightedSumSquares]
    have hset : {i : Fin 4 | e42Sign i < 0} = {2, 3} := by
      ext i; fin_cases i <;> simp
    rw [hset, Set.ncard_pair (by decide)]
  refine ⟨hsigL, hsigE, hsigN, ?_, ?_⟩
  · rw [gL.volumeForm_mul_volumeForm (isSymm_signedBilinForm _)
      (nondegenerate_signedBilinForm (isCausalSignVec_pseudoEuclideanSign 4 1))
      (Module.finrank_fin_fun ℝ) e.orientation e e, hsigL]
    norm_num
  · rw [gE.volumeForm_mul_volumeForm (isSymm_signedBilinForm _)
      (nondegenerate_signedBilinForm (isCausalSignVec_pseudoEuclideanSign 4 0))
      (Module.finrank_fin_fun ℝ) e.orientation e e, hsigE]
    norm_num

end PseudoEuclidean

end
