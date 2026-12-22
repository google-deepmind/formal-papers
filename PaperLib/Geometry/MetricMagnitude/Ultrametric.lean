module

public import PaperLib.Geometry.MetricMagnitude.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Nonnegative Weightings and Leinster's Ultrametric Magnitude Theorem

This module develops nonnegative weightings for real square matrices (`Matrix.HasNonnegWeighting`)
and finite subsets of pseudo-metric spaces (`Metric.HasNonnegWeightingAt`,
`Metric.HasNonnegWeighting`), showing that symmetric nonnegative weightings guarantee
`Matrix.HasMagnitude`, `Metric.HasMetricMag`, and magnitude $\ge 1$ on nonempty spaces, together
with isometry invariance and finite-type `Finset.univ` conveniences. It then proves Leinster's
Ultrametric Magnitude Theorem under standard Lean axioms: every finite ultrametric space $X$
admits a nonnegative unit-scale weighting, and when $X$ is nonempty,
$1 \le \mathrm{Mag}(X) \le \exp(\mathrm{diam}(X))$.

## Main declarations

* `Matrix.HasNonnegWeighting`, `Matrix.hasNonnegWeighting_def`, `Matrix.hasNonnegWeighting_iff`,
  `Matrix.IsSymm.hasMagnitude_of_hasNonnegWeighting`, `Matrix.hasNonnegWeighting_submatrix_equiv`,
  `Matrix.hasNonnegWeighting_of_isEmpty`.
* `Metric.HasNonnegWeightingAt`, `Metric.hasNonnegWeightingAt_def`,
  `Metric.hasNonnegWeightingAt_iff`, `Metric.hasNonnegWeightingAt_iff_exists_isWeightingVector`,
  `Metric.HasNonnegWeighting`, `Metric.hasNonnegWeighting_def`,
  `Metric.hasNonnegWeighting_iff_hasNonnegWeightingAt_one`,
  `Metric.hasNonnegWeighting_iff_exists_isWeightingVector`,
  `Metric.HasNonnegWeightingAt.hasMetricMagAt`, `Metric.HasNonnegWeighting.hasMetricMag`,
  `Metric.one_le_finiteMagAt_of_hasNonnegWeightingAt`,
  `Metric.one_le_finiteMag_of_hasNonnegWeighting`, `Isometry.hasNonnegWeightingAt_map`,
  `Isometry.hasNonnegWeighting_map`.
* `Metric.hasNonnegWeighting_univ_iff`, `Metric.finiteMag_univ_eq_sum`,
  `IsometryEquiv.hasNonnegWeighting_univ_iff`, `IsometryEquiv.finiteMag_univ_eq`.
* `Metric.hasNonnegWeighting_of_isUltrametricDist`,
  `Metric.one_le_finiteMag_univ_of_isUltrametricDist`,
  `Metric.finiteMag_univ_le_exp_diam_of_isUltrametricDist`,
  `Metric.hasNonnegWeighting_finset_of_isUltrametricDist`.
* `Matrix.notNonnegWeightableMatrix`, `Matrix.hasMagnitude_notNonnegWeightableMatrix`,
  `Matrix.not_hasNonnegWeighting_notNonnegWeightableMatrix`,
  `Metric.TwoPointUltrametric`, `Metric.hasNonnegWeighting_twoPointUltrametric`,
  `Metric.finiteMag_twoPointUltrametric_bounds`.

## Source correspondence

* Standalone theory following Leinster (*The magnitude of metric spaces*, Section 2.4).

## References

* Yuki Hiyoshi, *Continuity of the magnitude for finite metric spaces with nonnegative
  weightings*, arXiv:2608.30365 (2026) (source licensed under CC BY 4.0).
-/

public section

open PaperLib

namespace Matrix

/-! ### Nonnegative matrix weightings -/

section NonnegWeighting

variable {α : Type*} [Fintype α]

/-- A real square matrix `A` admits a *nonnegative weighting* if there exists an entrywise
nonnegative vector `w : α → ℝ` with `A.IsWeighting w`. -/
@[expose] def HasNonnegWeighting (A : Matrix α α ℝ) : Prop :=
  ∃ w : α → ℝ, (∀ i, 0 ≤ w i) ∧ A.IsWeighting w

/-- Definitional unfolding of `Matrix.HasNonnegWeighting`. -/
lemma hasNonnegWeighting_def (A : Matrix α α ℝ) :
    A.HasNonnegWeighting ↔ ∃ w : α → ℝ, (∀ i, 0 ≤ w i) ∧ A.IsWeighting w :=
  Iff.rfl

/-- Characterization of `Matrix.HasNonnegWeighting`. -/
@[simp, grind =]
lemma hasNonnegWeighting_iff (A : Matrix α α ℝ) :
    A.HasNonnegWeighting ↔ ∃ w : α → ℝ, (∀ i, 0 ≤ w i) ∧ A.IsWeighting w :=
  Iff.rfl

/-- Any symmetric real matrix admitting a nonnegative weighting has magnitude. -/
theorem IsSymm.hasMagnitude_of_hasNonnegWeighting {A : Matrix α α ℝ} (hA : A.IsSymm)
    (hw : A.HasNonnegWeighting) : A.HasMagnitude := by
  obtain ⟨w, _, hw⟩ := (hasNonnegWeighting_iff A).mp hw
  exact hA.hasMagnitude_iff_exists_isWeighting.mpr ⟨w, hw⟩

/-- Every square real matrix indexed by an empty type admits a nonnegative weighting. -/
theorem hasNonnegWeighting_of_isEmpty [IsEmpty α] (A : Matrix α α ℝ) :
    A.HasNonnegWeighting :=
  ⟨0, fun i ↦ isEmptyElim i, by rw [isWeighting_iff, funext_iff]; exact isEmptyElim⟩

end NonnegWeighting

private lemma isWeighting_submatrix_comp {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) {A : Matrix α α ℝ} {w : α → ℝ} (hw : A.IsWeighting w) :
    (A.submatrix e e).IsWeighting (w ∘ e) := by
  rw [isWeighting_iff_sum]; intro i
  have hrow := (isWeighting_iff_sum A w).mp hw (e i)
  rw [← e.sum_comp fun j ↦ A (e i) j * w j] at hrow
  simpa [Matrix.submatrix_apply] using hrow

/-- Reindexing a real square matrix by an equivalence preserves `Matrix.HasNonnegWeighting`. -/
theorem hasNonnegWeighting_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (A : Matrix α α ℝ) :
    (A.submatrix e e).HasNonnegWeighting ↔ A.HasNonnegWeighting := by
  rw [hasNonnegWeighting_iff, hasNonnegWeighting_iff]
  refine ⟨fun ⟨w, hw0, hw⟩ ↦ ⟨w ∘ e.symm, fun i ↦ hw0 (e.symm i), ?_⟩,
    fun ⟨w, hw0, hw⟩ ↦ ⟨w ∘ e, fun j ↦ hw0 (e j), isWeighting_submatrix_comp e hw⟩⟩
  rw [isWeighting_iff_sum]; intro i
  have hrow := (isWeighting_iff_sum _ w).mp hw (e.symm i)
  rw [← e.sum_comp fun j ↦ A i j * (w ∘ e.symm) j]
  simpa [Matrix.submatrix_apply] using hrow

/-! ### Sharpness witness: `HasMagnitude` does not imply `HasNonnegWeighting` -/

/-- The $2 \times 2$ real matrix $\begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$, which has
magnitude (unique weighting $(-1, 1)$) but no nonnegative weighting. -/
@[expose] noncomputable def notNonnegWeightableMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 3 else 4)

/-- `Matrix.notNonnegWeightableMatrix` has magnitude (`Matrix.HasMagnitude`). -/
theorem hasMagnitude_notNonnegWeightableMatrix : notNonnegWeightableMatrix.HasMagnitude := by
  rw [hasMagnitude_iff]
  refine ⟨⟨fun i ↦ if i = 0 then -1 else 1, ?_⟩,
    ⟨fun i ↦ if i = 0 then -1 / 2 else 1 / 2, ?_⟩⟩
  · rw [isWeighting_iff_sum]; intro i; rw [Fin.sum_univ_two]
    fin_cases i <;> simp [notNonnegWeightableMatrix] <;> norm_num
  · rw [isCoweighting_iff_sum]; intro j; rw [Fin.sum_univ_two]
    fin_cases j <;> simp [notNonnegWeightableMatrix] <;> norm_num

/-- Sharpness witness: `Matrix.notNonnegWeightableMatrix` does not admit a nonnegative
weighting. -/
theorem not_hasNonnegWeighting_notNonnegWeightableMatrix :
    ¬ notNonnegWeightableMatrix.HasNonnegWeighting := by
  intro hw
  obtain ⟨w, hw0, hw_vec⟩ := (hasNonnegWeighting_iff notNonnegWeightableMatrix).mp hw
  have h0 := (isWeighting_iff_sum notNonnegWeightableMatrix w).mp hw_vec 0
  have h1 := (isWeighting_iff_sum notNonnegWeightableMatrix w).mp hw_vec 1
  rw [Fin.sum_univ_two] at h0 h1
  simp [notNonnegWeightableMatrix] at h0 h1
  have hw0_le : 0 ≤ w 0 := hw0 0
  linarith

end Matrix

namespace Metric

/-! ### Nonnegative metric weightings and finite-space conveniences -/

section NonnegMetricWeighting

variable {M : Type*} [PseudoMetricSpace M]

/-- Predicate expressing that `F : Finset M` admits a nonnegative weighting at scale `t : ℝ`. -/
@[expose] def HasNonnegWeightingAt (F : Finset M) (t : ℝ) : Prop :=
  (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t))).HasNonnegWeighting

/-- Definitional unfolding of `Metric.HasNonnegWeightingAt`. -/
lemma hasNonnegWeightingAt_def (F : Finset M) (t : ℝ) :
    HasNonnegWeightingAt F t ↔
      (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t))).HasNonnegWeighting :=
  Iff.rfl

/-- Characterization of `Metric.HasNonnegWeightingAt` via `Matrix.HasNonnegWeighting`. -/
@[simp, grind =]
lemma hasNonnegWeightingAt_iff (F : Finset M) (t : ℝ) :
    HasNonnegWeightingAt F t ↔
      (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t))).HasNonnegWeighting :=
  Iff.rfl

/-- `HasNonnegWeightingAt F t` holds iff there exists an entrywise nonnegative weighting vector
on `↥F` at scale `e^{-t}`. -/
theorem hasNonnegWeightingAt_iff_exists_isWeightingVector (F : Finset M) (t : ℝ) :
    HasNonnegWeightingAt F t ↔
      ∃ w : ↥F → ℝ,
        (∀ x, 0 ≤ w x) ∧ MagnitudeHomology.IsWeightingVector (Real.exp (-t)) w := by
  rw [hasNonnegWeightingAt_def, Matrix.hasNonnegWeighting_iff]
  simp only [isWeighting_similarityMatrix_iff]

/-- Predicate expressing that `F : Finset M` admits a nonnegative weighting at unit scale
`t = 1`. -/
@[expose] def HasNonnegWeighting (F : Finset M) : Prop :=
  HasNonnegWeightingAt F 1

/-- Definitional unfolding of `Metric.HasNonnegWeighting`. -/
lemma hasNonnegWeighting_def (F : Finset M) :
    HasNonnegWeighting F ↔ HasNonnegWeightingAt F 1 :=
  Iff.rfl

/-- `Metric.HasNonnegWeighting F` agrees with `Metric.HasNonnegWeightingAt F 1`. -/
@[simp]
lemma hasNonnegWeighting_iff_hasNonnegWeightingAt_one (F : Finset M) :
    HasNonnegWeighting F ↔ HasNonnegWeightingAt F 1 :=
  Iff.rfl

/-- `HasNonnegWeighting F` holds iff there exists an entrywise nonnegative weighting vector on
`↥F` at unit scale `e^{-1}`. -/
theorem hasNonnegWeighting_iff_exists_isWeightingVector (F : Finset M) :
    HasNonnegWeighting F ↔
      ∃ w : ↥F → ℝ,
        (∀ x, 0 ≤ w x) ∧ MagnitudeHomology.IsWeightingVector (Real.exp (-1)) w :=
  hasNonnegWeightingAt_iff_exists_isWeightingVector F 1

/-- If `F : Finset M` admits a nonnegative weighting at scale `t`, then `F` has magnitude at
scale `t`. -/
theorem HasNonnegWeightingAt.hasMetricMagAt {F : Finset M} {t : ℝ}
    (hw : HasNonnegWeightingAt F t) : HasMetricMagAt F t :=
  (MagnitudeHomology.isSymm_similarityMatrix (↥F)
    (Real.exp (-t))).hasMagnitude_of_hasNonnegWeighting hw

/-- If `F : Finset M` admits a nonnegative weighting at unit scale, then `F` has unit-scale
metric magnitude. -/
theorem HasNonnegWeighting.hasMetricMag {F : Finset M} (hw : HasNonnegWeighting F) :
    HasMetricMag F :=
  hw.hasMetricMagAt

/-- Any nonempty finite subset admitting a nonnegative weighting at scale `t ≥ 0` has scale-`t`
magnitude at least `1`. -/
theorem one_le_finiteMagAt_of_hasNonnegWeightingAt {F : Finset M} {t : ℝ}
    (hF : F.Nonempty) (ht : 0 ≤ t) (hw : HasNonnegWeightingAt F t) :
    1 ≤ finiteMagAt F t := by
  obtain ⟨w, hw0, hw_vec⟩ := (hasNonnegWeightingAt_iff_exists_isWeightingVector F t).mp hw
  rw [finiteMagAt_eq_sum_of_isWeightingVector hw_vec]
  obtain ⟨x₀, hx₀⟩ := hF
  have hrow := (MagnitudeHomology.isWeightingVector_iff_sum).mp hw_vec ⟨x₀, hx₀⟩
  calc
    (1 : ℝ) = ∑ y : ↥F, Real.exp (-t) ^ dist (⟨x₀, hx₀⟩ : ↥F) y * w y := hrow.symm
    _ ≤ ∑ y : ↥F, w y := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hpow_le : Real.exp (-t) ^ dist (⟨x₀, hx₀⟩ : ↥F) y ≤ 1 := by
        rw [← Real.exp_mul, show -t * dist (⟨x₀, hx₀⟩ : ↥F) y =
          -(t * dist (⟨x₀, hx₀⟩ : ↥F) y) by ring]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht dist_nonneg))
      exact mul_le_of_le_one_left (hw0 y) hpow_le

/-- Any nonempty finite subset admitting a nonnegative weighting has unit-scale magnitude at
least `1`. -/
theorem one_le_finiteMag_of_hasNonnegWeighting {F : Finset M} (hF : F.Nonempty)
    (hw : HasNonnegWeighting F) : 1 ≤ finiteMag F :=
  one_le_finiteMagAt_of_hasNonnegWeightingAt hF zero_le_one hw

end NonnegMetricWeighting

section IsometryAndUniv

private noncomputable def mapSubtypeEquiv {M N : Type*} (f : M ↪ N) (F : Finset M) :
    ↥F ≃ ↥(F.map f) where
  toFun x := ⟨f x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨(Finset.mem_map.mp y.property).choose, (Finset.mem_map.mp y.property).choose_spec.1⟩
  left_inv x := Subtype.ext <| f.injective <|
    (Finset.mem_map.mp (Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩)).choose_spec.2
  right_inv y := Subtype.ext (Finset.mem_map.mp y.property).choose_spec.2

private lemma similarityMatrix_map_submatrix {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {f : M → N} (hf : Isometry f) (hf_inj : Function.Injective f)
    (F : Finset M) (q : ℝ) :
    (MagnitudeHomology.similarityMatrix (↥(F.map ⟨f, hf_inj⟩)) q).submatrix
      (mapSubtypeEquiv ⟨f, hf_inj⟩ F) (mapSubtypeEquiv ⟨f, hf_inj⟩ F) =
      MagnitudeHomology.similarityMatrix (↥F) q := by
  ext x y; simp only [Matrix.submatrix_apply, MagnitudeHomology.similarityMatrix_apply]
  exact congrArg (q ^ ·) (hf.dist_eq x.val y.val)

/-- Isometric embeddings preserve `Metric.HasNonnegWeightingAt`. -/
theorem _root_.Isometry.hasNonnegWeightingAt_map {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {f : M → N} (hf : Isometry f) (hf_inj : Function.Injective f)
    (F : Finset M) (t : ℝ) :
    HasNonnegWeightingAt (F.map ⟨f, hf_inj⟩) t ↔ HasNonnegWeightingAt F t := by
  rw [hasNonnegWeightingAt_def, hasNonnegWeightingAt_def,
    ← similarityMatrix_map_submatrix hf hf_inj F]
  exact (Matrix.hasNonnegWeighting_submatrix_equiv (mapSubtypeEquiv ⟨f, hf_inj⟩ F) _).symm

/-- Isometric embeddings preserve `Metric.HasNonnegWeighting`. -/
theorem _root_.Isometry.hasNonnegWeighting_map {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {f : M → N} (hf : Isometry f) (hf_inj : Function.Injective f)
    (F : Finset M) :
    HasNonnegWeighting (F.map ⟨f, hf_inj⟩) ↔ HasNonnegWeighting F :=
  hf.hasNonnegWeightingAt_map hf_inj F 1

private def univSubtypeEquiv (X : Type*) [Fintype X] :
    ↥(Finset.univ : Finset X) ≃ X where
  toFun x := x.val
  invFun x := ⟨x, Finset.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma isWeightingVector_univ_iff {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (q : ℝ) (w : X → ℝ) :
    MagnitudeHomology.IsWeightingVector (X := ↥(Finset.univ : Finset X)) q
      (fun x ↦ w x.val) ↔ MagnitudeHomology.IsWeightingVector q w := by
  rw [MagnitudeHomology.isWeightingVector_iff_sum, MagnitudeHomology.isWeightingVector_iff_sum]
  simp only [Subtype.dist_eq]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · exact ((univSubtypeEquiv X).sum_comp (fun y ↦ q ^ dist x y * w y)).symm.trans
      (h ⟨x, Finset.mem_univ x⟩)
  · exact ((univSubtypeEquiv X).sum_comp (fun y ↦ q ^ dist x.val y * w y)).trans (h x.val)

/-- Characterization of `Metric.HasNonnegWeighting (Finset.univ : Finset X)` in terms of
weighting vectors on `X`. -/
theorem hasNonnegWeighting_univ_iff {X : Type*} [PseudoMetricSpace X] [Fintype X] :
    HasNonnegWeighting (Finset.univ : Finset X) ↔
      ∃ w : X → ℝ,
        (∀ x, 0 ≤ w x) ∧ MagnitudeHomology.IsWeightingVector (Real.exp (-1)) w := by
  rw [hasNonnegWeighting_iff_exists_isWeightingVector]
  refine ⟨fun ⟨w, hw0, hw⟩ ↦ ⟨fun x ↦ w ⟨x, Finset.mem_univ x⟩,
    fun x ↦ hw0 ⟨x, Finset.mem_univ x⟩, (isWeightingVector_univ_iff _ _).mp hw⟩,
    fun ⟨w, hw0, hw⟩ ↦ ⟨fun x ↦ w x.val, fun x ↦ hw0 x.val,
    (isWeightingVector_univ_iff _ _).mpr hw⟩⟩

/-- Any unit-scale weighting vector `w` on a finite pseudo-metric space `X` computes
`Metric.finiteMag (Finset.univ : Finset X)`. -/
theorem finiteMag_univ_eq_sum {X : Type*} [PseudoMetricSpace X] [Fintype X] {w : X → ℝ}
    (hw : MagnitudeHomology.IsWeightingVector (Real.exp (-1)) w) :
    finiteMag (Finset.univ : Finset X) = ∑ x : X, w x := by
  rw [finiteMag_eq_sum_of_isWeightingVector ((isWeightingVector_univ_iff _ _).mpr hw)]
  exact (univSubtypeEquiv X).sum_comp w

private lemma finset_univ_map_isometryEquiv {X Y : Type*} [PseudoMetricSpace X] [Fintype X]
    [PseudoMetricSpace Y] [Fintype Y] (e : X ≃ᵢ Y) :
    (Finset.univ : Finset X).map ⟨e, e.injective⟩ = (Finset.univ : Finset Y) := by
  ext y
  simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, iff_true]
  exact ⟨e.symm y, e.apply_symm_apply y⟩

/-- Isometric equivalences between finite pseudo-metric spaces preserve
`Metric.HasNonnegWeighting (Finset.univ : Finset _)`. -/
theorem _root_.IsometryEquiv.hasNonnegWeighting_univ_iff {X Y : Type*} [PseudoMetricSpace X]
    [Fintype X] [PseudoMetricSpace Y] [Fintype Y] (e : X ≃ᵢ Y) :
    HasNonnegWeighting (Finset.univ : Finset X) ↔
      HasNonnegWeighting (Finset.univ : Finset Y) := by
  have h := e.isometry.hasNonnegWeighting_map e.injective (Finset.univ : Finset X)
  rw [finset_univ_map_isometryEquiv e] at h
  exact h.symm

/-- Isometric equivalences between finite pseudo-metric spaces preserve
`Metric.finiteMag (Finset.univ : Finset _)`. -/
theorem _root_.IsometryEquiv.finiteMag_univ_eq {X Y : Type*} [PseudoMetricSpace X]
    [Fintype X] [PseudoMetricSpace Y] [Fintype Y] (e : X ≃ᵢ Y) :
    finiteMag (Finset.univ : Finset X) = finiteMag (Finset.univ : Finset Y) := by
  have h := e.isometry.finiteMag_map e.injective (Finset.univ : Finset X)
  rw [finset_univ_map_isometryEquiv e] at h
  exact h.symm

end IsometryAndUniv

/-! ### Leinster's Ultrametric Magnitude Theorem -/

section UltrametricMagnitude

private def ultrametricBallSetoid (X : Type*) [PseudoMetricSpace X] [IsUltrametricDist X]
    {D₀ : ℝ} (hD₀ : 0 < D₀) : Setoid X where
  r x y := dist x y < D₀
  iseqv :=
    { refl := fun x ↦ by rw [dist_self]; exact hD₀
      symm := fun h ↦ by rw [dist_comm]; exact h
      trans := fun hxy hyz ↦ (dist_triangle_max _ _ _).trans_lt (max_lt hxy hyz) }

private lemma card_fiber_lt_of_ne {X : Type*} [Fintype X] (S : Setoid X) (q : Quotient S)
    [DecidablePred fun x : X ↦ Quotient.mk S x = q] {z : X}
    (hz : Quotient.mk S z ≠ q) :
    Fintype.card {x : X // Quotient.mk S x = q} < Fintype.card X := by
  rw [Fintype.card_subtype]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq
  have hmem : z ∈ Finset.univ.filter (fun x : X ↦ Quotient.mk S x = q) := by
    rw [heq]; exact Finset.mem_univ z
  exact hz (Finset.mem_filter.mp hmem).2

private lemma dist_eq_of_mk_ne {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
    {D₀ : ℝ} (hD₀ : 0 < D₀) (hmax : ∀ x y : X, dist x y ≤ D₀) {x y : X}
    (hne : Quotient.mk (ultrametricBallSetoid X hD₀) x ≠
      Quotient.mk (ultrametricBallSetoid X hD₀) y) :
    dist x y = D₀ :=
  le_antisymm (hmax x y) (not_lt.mp fun hlt ↦ hne (Quotient.sound hlt))

private lemma fiber_weight_eq {X : Type*} (S : Setoid X)
    (c : Quotient S → ℝ)
    (v : ∀ q : Quotient S, {x : X // Quotient.mk S x = q} → ℝ)
    (q : Quotient S) (a : {x : X // Quotient.mk S x = q}) :
    c (Quotient.mk S a.val) * v (Quotient.mk S a.val) ⟨a.val, rfl⟩ = c q * v q a := by
  rcases a with ⟨x, rfl⟩; rfl

private lemma exists_max_dist_pair (X : Type*) [PseudoMetricSpace X] [Finite X]
    [Nonempty X] :
    ∃ x₁ x₂ : X, 0 ≤ dist x₁ x₂ ∧ ∀ x y : X, dist x y ≤ dist x₁ x₂ := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let P : Finset (X × X) := Finset.univ ×ˢ Finset.univ
  have hP : P.Nonempty := ⟨(x₀, x₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  let S : Finset ℝ := P.image fun p : X × X ↦ dist p.1 p.2
  have hS : S.Nonempty := hP.image _
  obtain ⟨p, _, hpmax⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
  refine ⟨p.1, p.2, dist_nonneg, fun x y ↦ ?_⟩
  rw [hpmax]
  exact Finset.le_max' S _ (Finset.mem_image.mpr
    ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)

private theorem exists_nonneg_weighting_ultrametric_aux :
    ∀ n : ℕ, ∀ (X : Type*) [PseudoMetricSpace X] [IsUltrametricDist X] [Fintype X]
      [Nonempty X], Fintype.card X ≤ n →
      ∀ D : ℝ, (∀ x y : X, dist x y ≤ D) →
      ∃ w : X → ℝ,
        (∀ x, 0 ≤ w x) ∧
        MagnitudeHomology.IsWeightingVector (Real.exp (-1)) w ∧
        1 ≤ ∑ x : X, w x ∧
        ∑ x : X, w x ≤ Real.exp D ∧
        (0 < D → (∀ x y : X, dist x y < D) → ∑ x : X, w x < Real.exp D) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X _ _ _ _ hcard D hD_le
    classical
    obtain ⟨x₁, x₂, hD₀_nonneg, hmax⟩ := exists_max_dist_pair X
    set D₀ : ℝ := dist x₁ x₂
    have hD₀_le_D : D₀ ≤ D := hD_le x₁ x₂
    rcases eq_or_lt_of_le hD₀_nonneg with hD₀_zero | hD₀_pos
    · obtain ⟨x₀⟩ := ‹Nonempty X›
      let w : X → ℝ := fun x ↦ if x = x₀ then 1 else 0
      refine ⟨w, fun x ↦ by by_cases hx : x = x₀ <;> simp [w, hx], ?_, ?_, ?_, ?_⟩
      · rw [MagnitudeHomology.isWeightingVector_iff_sum]
        intro x
        rw [Fintype.sum_eq_single x₀ (fun y hy ↦ by simp [w, hy])]
        have hdist : dist x x₀ = 0 :=
          le_antisymm ((hmax x x₀).trans hD₀_zero.symm.le) dist_nonneg
        simp [w, hdist]
      · simp [w]
      · simp only [w, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Real.one_le_exp (hD₀_nonneg.trans hD₀_le_D)
      · intro hD_pos _
        simp only [w, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Real.one_lt_exp_iff.mpr hD_pos
    · have hD₀_pos' : 0 < D₀ := hD₀_pos
      let S : Setoid X := ultrametricBallSetoid X hD₀_pos'
      let Q : Type _ := Quotient S
      let C : Q → Type _ := fun q ↦ {x : X // Quotient.mk S x = q}
      have hC_ne : ∀ q : Q, Nonempty (C q) := fun q ↦ Quotient.inductionOn q fun x ↦ ⟨⟨x, rfl⟩⟩
      have hC_lt_dist : ∀ (q : Q) (a b : C q), dist a b < D₀ := by
        intro q a b
        rw [Subtype.dist_eq]
        exact Quotient.exact (a.property.trans b.property.symm)
      have hC_card_lt : ∀ q : Q, Fintype.card (C q) < Fintype.card X := by
        intro q
        by_cases hq1 : Quotient.mk S x₁ = q
        · have hq2 : Quotient.mk S x₂ ≠ q := by
            intro h2
            have hlt : dist x₁ x₂ < D₀ := Quotient.exact (hq1.trans h2.symm)
            exact lt_irrefl D₀ hlt
          exact card_fiber_lt_of_ne S q hq2
        · exact card_fiber_lt_of_ne S q hq1
      have hsub_ex : ∀ q : Q, ∃ vq : C q → ℝ,
          (∀ a, 0 ≤ vq a) ∧
          MagnitudeHomology.IsWeightingVector (Real.exp (-1)) vq ∧
          1 ≤ ∑ a : C q, vq a ∧
          ∑ a : C q, vq a < Real.exp D₀ := by
        intro q
        have : Nonempty (C q) := hC_ne q
        obtain ⟨vq, hv0, hvw, hv1, _, hvlt⟩ :=
          ih (Fintype.card (C q)) (Nat.lt_of_lt_of_le (hC_card_lt q) hcard)
            (C q) le_rfl D₀ (fun a b ↦ (hC_lt_dist q a b).le)
        exact ⟨vq, hv0, hvw, hv1, hvlt hD₀_pos' (hC_lt_dist q)⟩
      let v : ∀ q : Q, C q → ℝ := fun q ↦ (hsub_ex q).choose
      have hv0 : ∀ q a, 0 ≤ v q a := fun q ↦ (hsub_ex q).choose_spec.1
      have hvw : ∀ q, MagnitudeHomology.IsWeightingVector (Real.exp (-1)) (v q) :=
        fun q ↦ (hsub_ex q).choose_spec.2.1
      have hv1 : ∀ q, 1 ≤ ∑ a : C q, v q a := fun q ↦ (hsub_ex q).choose_spec.2.2.1
      have hvlt : ∀ q, ∑ a : C q, v q a < Real.exp D₀ := fun q ↦ (hsub_ex q).choose_spec.2.2.2
      let M : Q → ℝ := fun q ↦ ∑ a : C q, v q a
      have hdenom_pos : ∀ q : Q, 0 < 1 - Real.exp (-D₀) * M q := by
        intro q
        have hmul_lt : Real.exp (-D₀) * M q < 1 := by
          calc Real.exp (-D₀) * M q
              < Real.exp (-D₀) * Real.exp D₀ :=
                mul_lt_mul_of_pos_left (hvlt q) (Real.exp_pos (-D₀))
            _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linarith
      have hdenom_le : ∀ q : Q, 1 - Real.exp (-D₀) * M q ≤ 1 - Real.exp (-D₀) := by
        intro q
        have hexp_le : Real.exp (-D₀) ≤ Real.exp (-D₀) * M q :=
          le_mul_of_one_le_right (Real.exp_pos (-D₀)).le (hv1 q)
        linarith
      have hone_sub_pos : 0 < 1 - Real.exp (-D₀) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hD₀_pos'))
      let α : Q → ℝ := fun q ↦ M q / (1 - Real.exp (-D₀) * M q)
      have hα_pos : ∀ q : Q, 0 < α q := fun q ↦
        div_pos (by linarith [hv1 q]) (hdenom_pos q)
      have hα_lower : ∀ q : Q, (1 - Real.exp (-D₀))⁻¹ ≤ α q := fun q ↦
        calc (1 - Real.exp (-D₀))⁻¹
            ≤ (1 - Real.exp (-D₀) * M q)⁻¹ := inv_anti₀ (hdenom_pos q) (hdenom_le q)
          _ = 1 / (1 - Real.exp (-D₀) * M q) := (one_div _).symm
          _ ≤ M q / (1 - Real.exp (-D₀) * M q) :=
              div_le_div_of_nonneg_right (hv1 q) (hdenom_pos q).le
      let A : ℝ := ∑ q : Q, α q
      have hA_lower : 2 * (1 - Real.exp (-D₀))⁻¹ ≤ A := by
        let q₁ : Q := Quotient.mk S x₁
        let q₂ : Q := Quotient.mk S x₂
        have hq₁₂ : q₁ ≠ q₂ := fun h ↦
          absurd (Quotient.exact h : dist x₁ x₂ < D₀) (lt_irrefl D₀)
        have hpair_le : α q₁ + α q₂ ≤ A := by
          rw [← Finset.sum_pair hq₁₂]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun q _ _ ↦ (hα_pos q).le
        linarith [hα_lower q₁, hα_lower q₂]
      have hA_pos : 0 < A := by
        have h2 : 0 < 2 * (1 - Real.exp (-D₀))⁻¹ :=
          mul_pos two_pos (inv_pos.mpr hone_sub_pos)
        linarith
      have hbig_pos : 0 < 1 + Real.exp (-D₀) * A := by positivity
      let c : Q → ℝ := fun q ↦ ((1 + Real.exp (-D₀) * A) * (1 - Real.exp (-D₀) * M q))⁻¹
      have hc_pos : ∀ q : Q, 0 < c q := fun q ↦ inv_pos.mpr (mul_pos hbig_pos (hdenom_pos q))
      let w : X → ℝ := fun x ↦ c (Quotient.mk S x) * v (Quotient.mk S x) ⟨x, rfl⟩
      have hsum_w : ∑ x : X, w x = A / (1 + Real.exp (-D₀) * A) := by
        rw [← Fintype.sum_fiberwise (Quotient.mk S) w]
        have hfiber : ∀ q : Q, ∑ a : C q, w a.val = α q / (1 + Real.exp (-D₀) * A) := by
          intro q
          have hcongr : ∑ a : C q, w a.val = ∑ a : C q, c q * v q a :=
            Finset.sum_congr rfl fun a _ ↦ fiber_weight_eq S c v q a
          rw [hcongr, ← Finset.mul_sum]
          change c q * M q = α q / (1 + Real.exp (-D₀) * A)
          dsimp [c, α]
          field_simp [hbig_pos.ne', (hdenom_pos q).ne']
        rw [Finset.sum_congr rfl fun q _ ↦ hfiber q]
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rfl
      have hone_le_sum : 1 ≤ ∑ x : X, w x := by
        rw [hsum_w, one_le_div hbig_pos]
        have hmul_one : 1 ≤ A * (1 - Real.exp (-D₀)) := by
          calc (1 : ℝ) ≤ 2 := by norm_num
            _ = (2 * (1 - Real.exp (-D₀))⁻¹) * (1 - Real.exp (-D₀)) := by
                field_simp [hone_sub_pos.ne']
            _ ≤ A * (1 - Real.exp (-D₀)) :=
                mul_le_mul_of_nonneg_right hA_lower hone_sub_pos.le
        linarith
      have hsum_lt_exp : ∑ x : X, w x < Real.exp D₀ := by
        rw [hsum_w]
        have hEA_pos : 0 < Real.exp (-D₀) * A := mul_pos (Real.exp_pos (-D₀)) hA_pos
        calc A / (1 + Real.exp (-D₀) * A)
            < A / (Real.exp (-D₀) * A) :=
              div_lt_div_of_pos_left hA_pos hEA_pos (lt_one_add _)
          _ = Real.exp D₀ := by
              rw [Real.exp_neg]
              field_simp [hA_pos.ne', (Real.exp_pos D₀).ne']
      refine ⟨w, fun x ↦ mul_nonneg (hc_pos _).le (hv0 _ _), ?_, hone_le_sum,
        hsum_lt_exp.le.trans (Real.exp_le_exp.mpr hD₀_le_D), ?_⟩
      · rw [MagnitudeHomology.isWeightingVector_iff_sum]
        intro x
        let q₀ : Q := Quotient.mk S x
        rw [← Fintype.sum_fiberwise (Quotient.mk S) (fun y ↦ Real.exp (-1) ^ dist x y * w y)]
        have hterm : ∀ q : Q,
            (∑ a : C q, Real.exp (-1) ^ dist x a.val * w a.val) =
              if q = q₀ then c q₀
              else Real.exp (-D₀) * α q / (1 + Real.exp (-D₀) * A) := by
          intro q
          have hcongr : (∑ a : C q, Real.exp (-1) ^ dist x a.val * w a.val) =
              ∑ a : C q, Real.exp (-1) ^ dist x a.val * (c q * v q a) :=
            Finset.sum_congr rfl fun a _ ↦ by
              dsimp [w]
              rw [fiber_weight_eq S c v q a]
          rw [hcongr]
          split_ifs with hq
          · have hweight_q :=
              (MagnitudeHomology.isWeightingVector_iff_sum).mp (hvw q) ⟨x, hq.symm⟩
            have hmul : (∑ a : C q, Real.exp (-1) ^ dist x a.val * (c q * v q a)) =
                c q * ∑ a : C q, Real.exp (-1) ^ dist (⟨x, hq.symm⟩ : C q) a * v q a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Subtype.dist_eq]
              ring
            rw [hmul, hweight_q, mul_one, hq]
          · have hdist_eq : ∀ a : C q, Real.exp (-1) ^ dist x a.val = Real.exp (-D₀) := by
              intro a
              have hne : Quotient.mk S x ≠ Quotient.mk S a.val := by
                rw [a.property]; exact Ne.symm hq
              rw [dist_eq_of_mk_ne hD₀_pos' hmax hne, ← Real.exp_mul]
              congr 1; ring
            have hmul : (∑ a : C q, Real.exp (-1) ^ dist x a.val * (c q * v q a)) =
                Real.exp (-D₀) * c q * ∑ a : C q, v q a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [hdist_eq a]
              ring
            rw [hmul]
            change Real.exp (-D₀) * c q * M q =
              Real.exp (-D₀) * α q / (1 + Real.exp (-D₀) * A)
            dsimp [c, α]
            field_simp [hbig_pos.ne', (hdenom_pos q).ne']
        rw [Finset.sum_congr rfl fun q _ ↦ hterm q]
        change (∑ q ∈ (Finset.univ : Finset Q),
            if q = q₀ then c q₀ else Real.exp (-D₀) * α q / (1 + Real.exp (-D₀) * A)) = 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀), ite_eq_left rfl]
        have herase_congr :
            (∑ q ∈ Finset.univ.erase q₀,
              if q = q₀ then c q₀ else Real.exp (-D₀) * α q / (1 + Real.exp (-D₀) * A)) =
            (∑ q ∈ Finset.univ.erase q₀, α q) *
              (Real.exp (-D₀) / (1 + Real.exp (-D₀) * A)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [ite_eq_right (Finset.mem_erase.mp hq).1]
          ring
        have herase_sum : (∑ q ∈ Finset.univ.erase q₀, α q) = A - α q₀ := by
          have hsplit := Finset.add_sum_erase Finset.univ α (Finset.mem_univ q₀)
          change α q₀ + ∑ q ∈ Finset.univ.erase q₀, α q = A at hsplit
          linarith
        rw [herase_congr, herase_sum]
        dsimp [c, α]
        field_simp [hbig_pos.ne', (hdenom_pos q₀).ne']
        ring
      · intro _ hD_lt
        exact hsum_lt_exp.trans (Real.exp_lt_exp.mpr (hD_lt x₁ x₂))

/-- **Leinster's Ultrametric Magnitude Theorem (existence of nonnegative weightings)**: every finite
ultrametric pseudo-metric space admits an entrywise nonnegative unit-scale weighting. -/
theorem hasNonnegWeighting_of_isUltrametricDist (X : Type*) [PseudoMetricSpace X]
    [IsUltrametricDist X] [Fintype X] :
    HasNonnegWeighting (Finset.univ : Finset X) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · exact Matrix.hasNonnegWeighting_of_isEmpty _
  · obtain ⟨w, hw0, hw, _, _, _⟩ :=
      exists_nonneg_weighting_ultrametric_aux (Fintype.card X) X le_rfl
        (Metric.diam (Set.univ : Set X))
        (fun x y ↦ Metric.dist_le_diam_of_mem Set.finite_univ.isBounded
          (Set.mem_univ x) (Set.mem_univ y))
    exact (hasNonnegWeighting_univ_iff (X := X)).mpr ⟨w, hw0, hw⟩

/-- Every nonempty finite ultrametric pseudo-metric space has unit-scale magnitude at least `1`. -/
theorem one_le_finiteMag_univ_of_isUltrametricDist (X : Type*) [PseudoMetricSpace X]
    [IsUltrametricDist X] [Fintype X] [Nonempty X] :
    1 ≤ finiteMag (Finset.univ : Finset X) :=
  one_le_finiteMag_of_hasNonnegWeighting Finset.univ_nonempty
    (hasNonnegWeighting_of_isUltrametricDist X)

/-- Every nonempty finite ultrametric pseudo-metric space has unit-scale magnitude bounded above
by `exp (diam X)`. -/
theorem finiteMag_univ_le_exp_diam_of_isUltrametricDist (X : Type*) [PseudoMetricSpace X]
    [IsUltrametricDist X] [Fintype X] [Nonempty X] :
    finiteMag (Finset.univ : Finset X) ≤ Real.exp (Metric.diam (Set.univ : Set X)) := by
  obtain ⟨w, _, hw, _, hle, _⟩ :=
    exists_nonneg_weighting_ultrametric_aux (Fintype.card X) X le_rfl
      (Metric.diam (Set.univ : Set X))
      (fun x y ↦ Metric.dist_le_diam_of_mem Set.finite_univ.isBounded
        (Set.mem_univ x) (Set.mem_univ y))
  rw [finiteMag_univ_eq_sum hw]
  exact hle

/-- Every finite subset of an ultrametric pseudo-metric space admits a nonnegative unit-scale
weighting. -/
theorem hasNonnegWeighting_finset_of_isUltrametricDist {M : Type*} [PseudoMetricSpace M]
    [IsUltrametricDist M] (F : Finset M) : HasNonnegWeighting F :=
  (hasNonnegWeighting_iff_exists_isWeightingVector F).mpr
    ((hasNonnegWeighting_univ_iff (X := ↥F)).mp (hasNonnegWeighting_of_isUltrametricDist ↥F))

end UltrametricMagnitude

/-! ### Concrete ultrametric witness -/

section UltrametricWitness

/-- Concrete two-point ultrametric space `{false, true}` with unit discrete distance. -/
@[ext]
structure TwoPointUltrametric where
  /-- Boolean coordinate indexing the two points. -/
  val : Bool
  deriving DecidableEq, Fintype

namespace TwoPointUltrametric

/-- `TwoPointUltrametric` is nonempty. -/
instance instNonempty : Nonempty TwoPointUltrametric :=
  ⟨⟨false⟩⟩

/-- `TwoPointUltrametric` has two distinct points `⟨false⟩` and `⟨true⟩`. -/
instance instNontrivial : Nontrivial TwoPointUltrametric :=
  ⟨⟨false⟩, ⟨true⟩, by decide⟩

/-- Discrete unit-distance metric space structure on `TwoPointUltrametric`. -/
noncomputable instance instMetricSpace : MetricSpace TwoPointUltrametric where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, Ne.symm]
  dist_triangle x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;>
      simp_all
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp [hne] at h

/-- `TwoPointUltrametric` satisfies the ultrametric inequality. -/
instance instIsUltrametricDist : IsUltrametricDist TwoPointUltrametric where
  dist_triangle_max x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;>
      simp_all [dist]

end TwoPointUltrametric

/-- Positive non-vacuity witness: `TwoPointUltrametric` admits a nonnegative weighting. -/
theorem hasNonnegWeighting_twoPointUltrametric :
    HasNonnegWeighting (Finset.univ : Finset TwoPointUltrametric) :=
  hasNonnegWeighting_of_isUltrametricDist TwoPointUltrametric

/-- Positive magnitude-bounds witness: `TwoPointUltrametric` satisfies
`1 ≤ Mag(X) ≤ exp (diam X)`. -/
theorem finiteMag_twoPointUltrametric_bounds :
    1 ≤ finiteMag (Finset.univ : Finset TwoPointUltrametric) ∧
      finiteMag (Finset.univ : Finset TwoPointUltrametric) ≤
        Real.exp (Metric.diam (Set.univ : Set TwoPointUltrametric)) :=
  ⟨one_le_finiteMag_univ_of_isUltrametricDist TwoPointUltrametric,
    finiteMag_univ_le_exp_diam_of_isUltrametricDist TwoPointUltrametric⟩

end UltrametricWitness

end Metric
