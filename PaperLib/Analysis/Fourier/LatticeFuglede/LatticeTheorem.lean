module

public import PaperLib.Analysis.Fourier.LatticeFuglede.Basic

import Mathlib.Analysis.Fourier.AddCircleMulti
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fuglede's Lattice Theorem and Linear Change-of-Variables Invariance

Proves $\mathrm{GL}_d(\mathbb{R})$ linear change-of-variables invariance of translational tilings,
exponential orthogonal systems, and exponential orthogonal bases on `EuclideanSpace ℝ (Fin d)`,
establishes the $\mathbb{Z}^d$ base case via periodic folding and torus Fourier uniqueness, and
deduces Fuglede's 1974 Lattice Theorem for arbitrary full-rank lattices $A \mathbb{Z}^d$ and dual
lattices $A^{-\mathsf{T}} \mathbb{Z}^d$.

1. **Fixed-translate tilings and matrix lattices**:
   `MeasureTheory.IsTranslationalTileWith`, equivalence with `IsTranslationalTile` and
   `TilesAtLevelAE`, translation/null-set invariance, `MeasureTheory.matrixLattice`, and
   `MeasureTheory.dualMatrixLattice`.
2. **General linear invariance (`ContinuousLinearEquiv` and `GL_d(ℝ)`)**:
   invariance of `IsTranslationalTileWith`, `IsTranslationalTile`, `IsExponentialOrthogonal`,
   `IsExponentialOrthogonalBasis`, and `IsSpectralSet` under `L : ℝ^d ≃L[ℝ] ℝ^d` (pairing `L`
   on the domain/tiling side with `(L.symm : ℝ^d →L[ℝ] ℝ^d).adjoint` on the frequency side) and
   invertible real matrices `A : Matrix (Fin d) (Fin d) ℝ` (`A.det ≠ 0`).
3. **$\mathbb{Z}^d$ base case**:
   `MeasureTheory.isTranslationalTileWith_zLattice_iff_isExponentialOrthogonalBasis` comparing
   $\mathbb{Z}^d$-tilings and $\mathbb{Z}^d$-exponential orthogonal bases via fundamental-domain
   folding, `unitCubeIcoExpHilbertBasis`, and finite-measure uniqueness on `UnitAddTorus (Fin d)`.
4. **Fuglede's Lattice Theorem**:
   `MeasureTheory.isTranslationalTileWith_image_zLattice_iff` and
   `MeasureTheory.isTranslationalTileWith_matrixLattice_iff_isExponentialOrthogonalBasis_dual`.
5. **Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`**:
   $2I_2$ dilates $[0,1)^2$ to $[0,2)^2$, which tiles along $2\mathbb{Z}^2$ and has dual spectrum
   $\frac{1}{2}\mathbb{Z}^2$; by contrast, $[0,1)^2$ neither tiles along $2\mathbb{Z}^2$ nor
   admits $\frac{1}{2}\mathbb{Z}^2$ as an exponential orthogonal basis.

## Main declarations

* `MeasureTheory.IsTranslationalTileWith`, `MeasureTheory.isTranslationalTileWith_def`,
  `MeasureTheory.isTranslationalTileWith_iff`,
  `MeasureTheory.IsTranslationalTileWith.isTranslationalTile`,
  `MeasureTheory.isTranslationalTile_iff_exists_isTranslationalTileWith`,
  `MeasureTheory.isTranslationalTileWith_iff_tilesAtLevelAE_indicator`,
  `MeasureTheory.not_isTranslationalTileWith_empty_left`,
  `MeasureTheory.IsTranslationalTileWith.vadd_left`,
  `MeasureTheory.IsTranslationalTileWith.vadd_right`
* `MeasureTheory.matrixLattice`, `MeasureTheory.matrixLattice_def`,
  `MeasureTheory.mem_matrixLattice_iff`, `MeasureTheory.matrixLattice_one`,
  `MeasureTheory.dualMatrixLattice`, `MeasureTheory.dualMatrixLattice_def`,
  `MeasureTheory.dualMatrixLattice_one`, `MeasureTheory.dualMatrixLattice_dual_of_det_ne_zero`,
  `MeasureTheory.matrixLattice_countable`
* `MeasureTheory.isTranslationalTileWith_image_continuousLinearEquiv_iff`,
  `MeasureTheory.isTranslationalTile_image_continuousLinearEquiv_iff`,
  `MeasureTheory.isExponentialOrthogonal_image_continuousLinearEquiv_iff`,
  `MeasureTheory.isExponentialOrthogonalBasis_image_continuousLinearEquiv_iff`,
  `MeasureTheory.isSpectralSet_image_continuousLinearEquiv_iff`,
  `MeasureTheory.isTranslationalTileWith_image_matrix_iff`,
  `MeasureTheory.isExponentialOrthogonal_image_matrix_iff`,
  `MeasureTheory.isExponentialOrthogonalBasis_image_matrix_iff`
* `MeasureTheory.isTranslationalTileWith_zLattice_iff_isExponentialOrthogonalBasis`
* `MeasureTheory.isTranslationalTileWith_image_zLattice_iff`,
  `MeasureTheory.isTranslationalTileWith_matrixLattice_iff_isExponentialOrthogonalBasis_dual`
* `MeasureTheory.isTranslationalTileWith_two_smul_unitCubeIco_finTwo`,
  `MeasureTheory.isExponentialOrthogonalBasis_two_smul_unitCubeIco_finTwo`,
  `MeasureTheory.not_isTranslationalTileWith_unitCubeIco_two_smul_one_finTwo`,
  `MeasureTheory.not_isExponentialOrthogonalBasis_unitCubeIco_dual_two_smul_one_finTwo`

## References

* Mihail N. Kolountzakis, *Fuglede's conjecture on orthogonal bases of exponentials*,
  arXiv:2509.05782 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Function Metric Set
open scoped BoundedContinuousFunction ComplexConjugate ENNReal FourierTransform
  InnerProductSpace Matrix Pointwise RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Fixed-translate translational tilings and matrix lattices -/

section TileWithDefs

variable {d : ℕ}

/-- A measurable set $\Omega \subseteq \mathbb{R}^d$ with $0 < \mathrm{vol}(\Omega) < \infty$
**tiles $\mathbb{R}^d$ by translations along $T$** if $T$ is countable, the translates
$\{t + \Omega : t \in T\}$ are pairwise a.e. disjoint, and their union covers $\mathbb{R}^d$
almost everywhere. -/
def IsTranslationalTileWith (Ω T : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧ T.Countable ∧
    (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0) ∧
    volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0

lemma isTranslationalTileWith_def (Ω T : Set (EuclideanSpace ℝ (Fin d))) :
    IsTranslationalTileWith Ω T =
      (MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧ T.Countable ∧
        (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0) ∧
        volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0) := rfl

@[grind =] lemma isTranslationalTileWith_iff {Ω T : Set (EuclideanSpace ℝ (Fin d))} :
    IsTranslationalTileWith Ω T ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧ T.Countable ∧
        (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0) ∧
        volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0 := Iff.rfl

section TileWithAPI

variable {Ω T : Set (EuclideanSpace ℝ (Fin d))}

lemma IsTranslationalTileWith.measurableSet (h : IsTranslationalTileWith Ω T) :
    MeasurableSet Ω := h.1

lemma IsTranslationalTileWith.volume_pos (h : IsTranslationalTileWith Ω T) : 0 < volume Ω := h.2.1

lemma IsTranslationalTileWith.volume_lt_top (h : IsTranslationalTileWith Ω T) :
    volume Ω < ⊤ := h.2.2.1

lemma IsTranslationalTileWith.volume_ne_top (h : IsTranslationalTileWith Ω T) :
    volume Ω ≠ ⊤ := h.2.2.1.ne

lemma IsTranslationalTileWith.countable (h : IsTranslationalTileWith Ω T) : T.Countable := h.2.2.2.1

lemma IsTranslationalTileWith.measure_inter_eq_zero (h : IsTranslationalTileWith Ω T)
    {t₁ t₂ : EuclideanSpace ℝ (Fin d)} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hne : t₁ ≠ t₂) :
    volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0 :=
  h.2.2.2.2.1 t₁ ht₁ t₂ ht₂ hne

lemma IsTranslationalTileWith.measure_univ_sdiff_eq_zero (h : IsTranslationalTileWith Ω T) :
    volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0 := h.2.2.2.2.2

/-- If `Ω` tiles `ℝ^d` along `T`, then `Ω` is a translational tile. -/
theorem IsTranslationalTileWith.isTranslationalTile (h : IsTranslationalTileWith Ω T) :
    IsTranslationalTile Ω :=
  isTranslationalTile_iff.mpr ⟨h.1, h.2.1, h.2.2.1, T, h.2.2.2⟩

end TileWithAPI

/-- A set `Ω` is a translational tile if and only if there exists a translation set `T` such that
`IsTranslationalTileWith Ω T`. -/
theorem isTranslationalTile_iff_exists_isTranslationalTileWith
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsTranslationalTile Ω ↔ ∃ T, IsTranslationalTileWith Ω T := by
  rw [isTranslationalTile_iff]
  exact ⟨fun ⟨hm, hp, hf, T, hT⟩ ↦ ⟨T, hm, hp, hf, hT⟩,
    fun ⟨T, hm, hp, hf, hT⟩ ↦ ⟨hm, hp, hf, T, hT⟩⟩

/-- Level-`1` indicator characterization of `IsTranslationalTileWith Ω T`. -/
theorem isTranslationalTileWith_iff_tilesAtLevelAE_indicator
    {Ω T : Set (EuclideanSpace ℝ (Fin d))} :
    IsTranslationalTileWith Ω T ↔
      MeasurableSet Ω ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        TilesAtLevelAE (Ω.indicator (fun _ ↦ (1 : ℝ))) T 1 := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, (tilesAtLevelAE_indicator_iff_ae_unique Ω T).mpr ?_⟩
    rw [ae_iff]
    let Over := ⋃ t₁ ∈ T, ⋃ t₂ ∈ T, ⋃ (_ : t₁ ≠ t₂), (t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)
    have hOver : volume Over = 0 := (measure_biUnion_null_iff h.countable).mpr fun t₁ ht₁ ↦
      (measure_biUnion_null_iff h.countable).mpr fun t₂ ht₂ ↦
        measure_iUnion_null fun hne ↦ h.measure_inter_eq_zero ht₁ ht₂ hne
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null h.measure_univ_sdiff_eq_zero hOver)
    by_cases hmem : x ∈ ⋃ t ∈ T, t +ᵥ Ω
    · right
      obtain ⟨t₁, ht₁, hxt₁⟩ := Set.mem_iUnion₂.mp hmem
      by_contra hnot; apply hx
      refine ⟨t₁, ⟨ht₁, hxt₁⟩, fun t₂ ⟨ht₂, hxt₂⟩ ↦ ?_⟩
      by_contra hne
      exact hnot (Set.mem_iUnion₂.mpr ⟨t₂, ht₂, Set.mem_iUnion₂.mpr ⟨t₁, ht₁,
        Set.mem_iUnion.mpr ⟨hne, hxt₂, hxt₁⟩⟩⟩)
    · exact Or.inl ⟨Set.mem_univ x, hmem⟩
  · rintro ⟨hmeas, hpos, hfin, htile⟩
    have hbad : volume {x | ¬ ∃! t, t ∈ T ∧ x ∈ t +ᵥ Ω} = 0 :=
      mem_ae_iff.mp ((tilesAtLevelAE_indicator_iff_ae_unique Ω T).mp htile)
    have hdisj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → volume ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) = 0 :=
      fun t₁ ht₁ t₂ ht₂ hne ↦ measure_mono_null (t := {x | ¬ ∃! t, t ∈ T ∧ x ∈ t +ᵥ Ω})
        (fun x ⟨hx₁, hx₂⟩ hu ↦ hne (hu.unique ⟨ht₁, hx₁⟩ ⟨ht₂, hx₂⟩)) hbad
    have hcov : volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) = 0 :=
      measure_mono_null (t := {x | ¬ ∃! t, t ∈ T ∧ x ∈ t +ᵥ Ω})
        (fun x ⟨_, hnot⟩ ⟨t, ⟨ht, hxt⟩, _⟩ ↦ hnot (Set.mem_iUnion₂.mpr ⟨t, ht, hxt⟩)) hbad
    have hpa : Pairwise (AEDisjoint (volume : Measure (EuclideanSpace ℝ (Fin d))) on
        fun t : T ↦ t.val +ᵥ Ω) :=
      fun t₁ t₂ hne ↦ hdisj t₁.val t₁.property t₂.val t₂.property fun hv ↦ hne (Subtype.ext hv)
    have hcnt : Countable T := Set.countable_univ_iff.mp <| by
      rw [show (Set.univ : Set T) = {t : T | 0 < volume (t.val +ᵥ Ω)} by
        ext t; simp [measure_vadd, hpos]]
      exact Measure.countable_meas_pos_of_disjoint_iUnion₀
        (fun t : T ↦ (hmeas.const_vadd t.val).nullMeasurableSet) hpa
    exact ⟨hmeas, hpos, hfin, Set.to_countable T, hdisj, hcov⟩

/-- The empty set does not tile `ℝ^d` along any translation set `T`. -/
@[simp] theorem not_isTranslationalTileWith_empty_left (T : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsTranslationalTileWith (∅ : Set (EuclideanSpace ℝ (Fin d))) T := fun h ↦ by
  have hpos := h.volume_pos; simp at hpos

/-- No domain tiles `ℝ^d` along the empty translation set `∅`. -/
@[simp] theorem not_isTranslationalTileWith_empty_right (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsTranslationalTileWith Ω ∅ := fun h ↦ by
  have hcov := h.measure_univ_sdiff_eq_zero
  simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty, Set.sdiff_empty]
    at hcov
  have hle : volume Ω ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
    measure_mono (Set.subset_univ Ω)
  rw [hcov] at hle
  exact h.volume_pos.not_ge hle

/-- Fixed-translate tiling is invariant under null-set modification of the tile. -/
theorem IsTranslationalTileWith.congr_ae_left {Ω Ω' T : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTranslationalTileWith Ω T) (hmeas : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    IsTranslationalTileWith Ω' T := by
  have hvol : volume Ω' = volume Ω := (measure_congr hae).symm
  have hvadd : ∀ t : EuclideanSpace ℝ (Fin d),
      (t +ᵥ Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] (t +ᵥ Ω') := fun t ↦ by
    have hs : ∀ s₁ s₂ : Set (EuclideanSpace ℝ (Fin d)),
        (t +ᵥ s₁) \ (t +ᵥ s₂) = t +ᵥ (s₁ \ s₂) :=
      fun _ _ ↦ by ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
    rw [ae_eq_set, hs, hs, measure_vadd, measure_vadd]
    exact ae_eq_set.mp hae
  refine ⟨hmeas, hvol ▸ h.volume_pos, hvol ▸ h.volume_lt_top, h.countable,
    fun t₁ ht₁ t₂ ht₂ hne ↦ by
      rw [measure_congr ((hvadd t₁).symm.inter (hvadd t₂).symm),
        h.measure_inter_eq_zero ht₁ ht₂ hne], ?_⟩
  refine measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) (measure_union_null h.measure_univ_sdiff_eq_zero
    ((measure_biUnion_null_iff h.countable).mpr fun t _ ↦ (ae_eq_set.mp (hvadd t)).1))
  by_cases hmem : x ∈ ⋃ t ∈ T, t +ᵥ Ω
  · right; obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.mem_iUnion₂.mpr ⟨t, ht, hxt, fun hxt' ↦ hnot (Set.mem_iUnion₂.mpr ⟨t, ht, hxt'⟩)⟩
  · exact Or.inl ⟨hx, hmem⟩

/-- Two Borel sets coinciding almost everywhere tile along the same translation sets. -/
theorem isTranslationalTileWith_congr_ae_left {Ω Ω' T : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hmeas' : MeasurableSet Ω') (hae : Ω =ᵐ[volume] Ω') :
    IsTranslationalTileWith Ω T ↔ IsTranslationalTileWith Ω' T :=
  ⟨fun h ↦ h.congr_ae_left hmeas' hae, fun h ↦ h.congr_ae_left hmeas hae.symm⟩

private lemma vadd_set_inter_vadd_set_left (a t₁ t₂ : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    (t₁ +ᵥ (a +ᵥ Ω)) ∩ (t₂ +ᵥ (a +ᵥ Ω)) = a +ᵥ ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by convert h₁ using 1; abel, by convert h₂ using 1; abel⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨by convert h₁ using 1; abel, by convert h₂ using 1; abel⟩⟩

private lemma univ_sdiff_iUnion_vadd_left (a : EuclideanSpace ℝ (Fin d))
    (Ω T : Set (EuclideanSpace ℝ (Fin d))) :
    Set.univ \ ⋃ t ∈ T, t +ᵥ (a +ᵥ Ω) = a +ᵥ (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, exists_prop,
    Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  refine ⟨fun h ⟨t, ht, hx⟩ ↦ h ⟨t, ht, by convert hx using 1; abel⟩,
    fun h ⟨t, ht, hx⟩ ↦ h ⟨t, ht, by convert hx using 1; abel⟩⟩

/-- Translating the tile `Ω` by `a` preserves `IsTranslationalTileWith Ω T`. -/
theorem IsTranslationalTileWith.vadd_left {Ω T : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTranslationalTileWith Ω T) (a : EuclideanSpace ℝ (Fin d)) :
    IsTranslationalTileWith (a +ᵥ Ω) T := by
  refine ⟨h.measurableSet.const_vadd a, measure_vadd volume a Ω ▸ h.volume_pos,
    measure_vadd volume a Ω ▸ h.volume_lt_top, h.countable, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    rw [vadd_set_inter_vadd_set_left, measure_vadd, h.measure_inter_eq_zero ht₁ ht₂ hne]
  · rw [univ_sdiff_iUnion_vadd_left, measure_vadd, h.measure_univ_sdiff_eq_zero]

/-- Translating the tile `Ω` by `a` preserves `IsTranslationalTileWith Ω T` (`iff` form). -/
@[simp] theorem isTranslationalTileWith_vadd_left_iff (a : EuclideanSpace ℝ (Fin d))
    (Ω T : Set (EuclideanSpace ℝ (Fin d))) :
    IsTranslationalTileWith (a +ᵥ Ω) T ↔ IsTranslationalTileWith Ω T :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd_left (-a), fun h ↦ h.vadd_left a⟩

/-- Translating the translation set `T` by `a` preserves `IsTranslationalTileWith Ω T`. -/
theorem IsTranslationalTileWith.vadd_right {Ω T : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTranslationalTileWith Ω T) (a : EuclideanSpace ℝ (Fin d)) :
    IsTranslationalTileWith Ω (a +ᵥ T) := by
  refine ⟨h.measurableSet, h.volume_pos, h.volume_lt_top, h.countable.image (a + ·), ?_, ?_⟩
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
    have hne' : t₁ ≠ t₂ := fun heq ↦ hne (congrArg (a +ᵥ ·) heq)
    dsimp only
    rw [vadd_eq_add a t₁, vadd_eq_add a t₂, ← vadd_vadd, ← vadd_vadd,
      show (a +ᵥ (t₁ +ᵥ Ω)) ∩ (a +ᵥ (t₂ +ᵥ Ω)) = a +ᵥ ((t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)) by
        ext y; simp [Set.mem_vadd_set_iff_neg_vadd_mem],
      measure_vadd, h.measure_inter_eq_zero ht₁ ht₂ hne']
  · have huniv : Set.univ \ ⋃ u ∈ a +ᵥ T, u +ᵥ Ω = a +ᵥ (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, exists_prop]
      constructor
      · intro hnot
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
        simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, exists_prop]
        rintro ⟨t, ht, hmem⟩
        apply hnot
        refine ⟨a +ᵥ t, ⟨t, ht, rfl⟩, ?_⟩
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hmem ⊢
        rw [vadd_eq_add]; convert hmem using 1; abel
      · rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
        simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, exists_prop]
        rintro hnot ⟨u, hu, hmem⟩
        obtain ⟨t, ht, rfl⟩ := hu
        apply hnot
        refine ⟨t, ht, ?_⟩
        dsimp only at hmem ⊢
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hmem ⊢
        rw [vadd_eq_add] at hmem; convert hmem using 1; abel
    rw [huniv, measure_vadd, h.measure_univ_sdiff_eq_zero]

/-- Translating the translation set `T` by `a` preserves `IsTranslationalTileWith Ω T` (`iff`). -/
@[simp] theorem isTranslationalTileWith_vadd_right_iff (a : EuclideanSpace ℝ (Fin d))
    (Ω T : Set (EuclideanSpace ℝ (Fin d))) :
    IsTranslationalTileWith Ω (a +ᵥ T) ↔ IsTranslationalTileWith Ω T :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd_right (-a), fun h ↦ h.vadd_right a⟩

/-- Any Borel fundamental domain of positive finite Lebesgue measure for a countable additive
subgroup `G` tiles `ℝ^d` along `(G : Set _)`. -/
theorem isTranslationalTileWith_of_isAddFundamentalDomain
    {G : AddSubgroup (EuclideanSpace ℝ (Fin d))} [Countable G]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hfund : IsAddFundamentalDomain G Ω volume) :
    IsTranslationalTileWith Ω (G : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨hmeas, hpos, hfin, Set.to_countable _,
    fun t₁ ht₁ t₂ ht₂ hne ↦ hfund.aedisjoint (show (⟨t₁, ht₁⟩ : G) ≠ ⟨t₂, ht₂⟩ from
      fun heq ↦ hne (congrArg Subtype.val heq)), ?_⟩
  refine measure_mono_null ?_ (mem_ae_iff.mp hfund.ae_covers)
  rintro x ⟨_, hnot⟩ ⟨g, hgx⟩
  apply hnot; refine Set.mem_iUnion₂.mpr ⟨(-g : G), (-g).property, ?_⟩
  change (g : EuclideanSpace ℝ (Fin d)) + x ∈ Ω at hgx
  simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] using hgx

end TileWithDefs

section MatrixLatticeDefs

variable {d : ℕ}

/-- The lattice $A \mathbb{Z}^d \subseteq \mathbb{R}^d$ generated by a $d \times d$ real matrix
$A$. -/
def matrixLattice (A : Matrix (Fin d) (Fin d) ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (fun k : Fin d → ℤ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (zLatticeVec k))

lemma matrixLattice_def (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixLattice A =
      Set.range (fun k : Fin d → ℤ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (zLatticeVec k)) := rfl

@[simp, grind =] lemma mem_matrixLattice_iff {A : Matrix (Fin d) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ matrixLattice A ↔
      ∃ k : Fin d → ℤ, Matrix.toEuclideanCLM (𝕜 := ℝ) A (zLatticeVec k) = x := Iff.rfl

/-- `matrixLattice A` as the image of `Set.range zLatticeVec` under `Matrix.toEuclideanCLM A`. -/
theorem matrixLattice_eq_image_toEuclideanCLM (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixLattice A = Matrix.toEuclideanCLM (𝕜 := ℝ) A '' Set.range (zLatticeVec (d := d)) := by
  ext x; simp [matrixLattice_def]

/-- The matrix lattice of the identity matrix is $\mathbb{Z}^d$. -/
@[simp] theorem matrixLattice_one :
    matrixLattice (1 : Matrix (Fin d) (Fin d) ℝ) = Set.range (zLatticeVec (d := d)) := by
  ext x; simp

/-- The dual lattice $A^{-\mathsf{T}} \mathbb{Z}^d \subseteq \mathbb{R}^d$ associated with a
matrix $A$. Under Mathlib's totalized matrix inverse, $A^{-1} = 0$ when $\det A = 0$; genuine
duality (`dualMatrixLattice_dual_of_det_ne_zero`) therefore guards `A.det ≠ 0`. -/
def dualMatrixLattice (A : Matrix (Fin d) (Fin d) ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  matrixLattice A⁻¹ᵀ

lemma dualMatrixLattice_def (A : Matrix (Fin d) (Fin d) ℝ) :
    dualMatrixLattice A = matrixLattice A⁻¹ᵀ := rfl

/-- The dual matrix lattice of the identity matrix is $\mathbb{Z}^d$. -/
@[simp] theorem dualMatrixLattice_one :
    dualMatrixLattice (1 : Matrix (Fin d) (Fin d) ℝ) = Set.range (zLatticeVec (d := d)) := by
  simp [dualMatrixLattice_def]

/-- Dualizing twice recovers the original matrix lattice when `A.det ≠ 0`. -/
theorem dualMatrixLattice_dual_of_det_ne_zero {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    dualMatrixLattice A⁻¹ᵀ = matrixLattice A := by
  rw [dualMatrixLattice_def, ← Matrix.transpose_nonsing_inv,
    Matrix.transpose_transpose, Matrix.nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)]

/-- Every matrix lattice $A \mathbb{Z}^d$ is countable. -/
theorem matrixLattice_countable (A : Matrix (Fin d) (Fin d) ℝ) : (matrixLattice A).Countable :=
  Set.countable_range _

/-- Every dual matrix lattice $A^{-\mathsf{T}} \mathbb{Z}^d$ is countable. -/
theorem dualMatrixLattice_countable (A : Matrix (Fin d) (Fin d) ℝ) :
    (dualMatrixLattice A).Countable :=
  matrixLattice_countable _

/-- As a continuous linear map, `(A.toEuclideanCLE hA).symm` equals `Matrix.toEuclideanCLM A⁻¹`. -/
lemma coe_symm_toEuclideanCLE {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    ((A.toEuclideanCLE hA).symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ := by
  ext y
  rw [ContinuousLinearEquiv.coe_coe, Matrix.toEuclideanCLE_symm_apply, Matrix.toEuclideanCLM_apply]

/-- The adjoint of `(A.toEuclideanCLE hA).symm` equals `Matrix.toEuclideanCLM A⁻¹ᵀ`. -/
lemma adjoint_symm_toEuclideanCLE {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    ContinuousLinearMap.adjoint
        ((A.toEuclideanCLE hA).symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ᵀ := by
  rw [coe_symm_toEuclideanCLE hA, Matrix.toEuclideanCLM_adjoint]

/-- When `A.det ≠ 0`, `matrixLattice A` equals the image of `ℤ^d` under `A.toEuclideanCLE hA`. -/
lemma matrixLattice_eq_image_toEuclideanCLE {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    matrixLattice A = (A.toEuclideanCLE hA) '' Set.range (zLatticeVec (d := d)) := by
  ext x; simp [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply]

/-- When `A.det ≠ 0`, `dualMatrixLattice A` equals the image of `ℤ^d` under
`((A.toEuclideanCLE hA).symm).adjoint`. -/
lemma dualMatrixLattice_eq_image_adjoint_symm_toEuclideanCLE
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    dualMatrixLattice A =
      (ContinuousLinearMap.adjoint ((A.toEuclideanCLE hA).symm :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) ''
        Set.range (zLatticeVec (d := d)) := by
  rw [dualMatrixLattice_def, matrixLattice_eq_image_toEuclideanCLM,
    ← adjoint_symm_toEuclideanCLE hA]

end MatrixLatticeDefs

/-! ### 2. `GL_d(ℝ)` linear change-of-variables invariance -/

section LinearInvariance

variable {d : ℕ}

private lemma image_cle_vadd_image_cle (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    L t +ᵥ (L '' Ω) = L '' (t +ᵥ Ω) := by
  ext y
  obtain ⟨x, rfl⟩ := L.surjective y
  simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hxz⟩
    refine ⟨t + z, ⟨z, hz, rfl⟩, ?_⟩
    rw [map_add, hxz]
  · rintro ⟨_, ⟨z, hz, rfl⟩, hxz⟩
    refine ⟨L z, ⟨z, hz, rfl⟩, ?_⟩
    rw [← map_add, L.injective hxz]

private lemma det_cle_ne_zero (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
  L.toLinearEquiv.isUnit_det'.ne_zero

private lemma ofReal_abs_det_cle_pos (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    0 < ENNReal.ofReal
      |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| :=
  ENNReal.ofReal_pos.mpr (abs_pos.mpr (det_cle_ne_zero L))

private lemma measure_image_cle_eq_zero_iff
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    volume (L '' s) = 0 ↔ volume s = 0 := by
  rw [Measure.addHaar_image_continuousLinearEquiv, mul_eq_zero]
  simp [(ofReal_abs_det_cle_pos L).ne']

private lemma measure_image_cle_pos_iff
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    0 < volume (L '' s) ↔ 0 < volume s := by
  simp only [pos_iff_ne_zero, ne_eq, measure_image_cle_eq_zero_iff]

private lemma measure_image_cle_lt_top_iff
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    volume (L '' s) < ⊤ ↔ volume s < ⊤ := by
  rw [Measure.addHaar_image_continuousLinearEquiv]
  refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top h⟩
  by_contra hnot
  rw [not_lt_top_iff.mp hnot, ENNReal.mul_top (ofReal_abs_det_cle_pos L).ne'] at h
  exact lt_irrefl ⊤ h

/-- Applying a continuous linear automorphism `L` simultaneously to `Ω` and `T` preserves
`IsTranslationalTileWith Ω T`. -/
theorem IsTranslationalTileWith.image_continuousLinearEquiv
    {Ω T : Set (EuclideanSpace ℝ (Fin d))} (h : IsTranslationalTileWith Ω T)
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsTranslationalTileWith (L '' Ω) (L '' T) := by
  refine ⟨(L.toHomeomorph.measurableEmbedding.measurableSet_image).mpr h.measurableSet,
    (measure_image_cle_pos_iff L Ω).mpr h.volume_pos,
    (measure_image_cle_lt_top_iff L Ω).mpr h.volume_lt_top, h.countable.image L, ?_, ?_⟩
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
    rw [image_cle_vadd_image_cle, image_cle_vadd_image_cle,
      ← Set.image_inter L.injective, measure_image_cle_eq_zero_iff]
    exact h.measure_inter_eq_zero ht₁ ht₂ (fun heq ↦ hne (congrArg L heq))
  · have huniv : Set.univ \ ⋃ u ∈ L '' T, u +ᵥ (L '' Ω) =
        L '' (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) := by
      ext y; obtain ⟨x, rfl⟩ := L.surjective y
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, exists_prop, Set.mem_image]
      constructor
      · intro hnot
        refine ⟨x, fun ⟨t, ht, hxt⟩ ↦ hnot ⟨L t, ⟨t, ht, rfl⟩, ?_⟩, rfl⟩
        rw [image_cle_vadd_image_cle]; exact Set.mem_image_of_mem L hxt
      · rintro ⟨z, hz, hzx⟩ ⟨_, ⟨t, ht, rfl⟩, hmem⟩
        rw [← L.injective hzx, image_cle_vadd_image_cle] at hmem
        exact hz ⟨t, ht, (L.injective.mem_set_image).mp hmem⟩
    rw [huniv, measure_image_cle_eq_zero_iff]
    exact h.measure_univ_sdiff_eq_zero

/-- `IsTranslationalTileWith (L '' Ω) (L '' T) ↔ IsTranslationalTileWith Ω T` for any
continuous linear automorphism `L`. -/
theorem isTranslationalTileWith_image_continuousLinearEquiv_iff
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω T : Set (EuclideanSpace ℝ (Fin d))) :
    IsTranslationalTileWith (L '' Ω) (L '' T) ↔ IsTranslationalTileWith Ω T :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.image_continuousLinearEquiv L.symm,
    fun h ↦ h.image_continuousLinearEquiv L⟩

/-- Translational tiling is invariant under every continuous linear automorphism `L`. -/
@[simp] theorem isTranslationalTile_image_continuousLinearEquiv_iff
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsTranslationalTile (L '' Ω) ↔ IsTranslationalTile Ω := by
  simp_rw [isTranslationalTile_iff_exists_isTranslationalTileWith]
  constructor
  · rintro ⟨T', hT'⟩; refine ⟨L.symm '' T', ?_⟩
    rw [← isTranslationalTileWith_image_continuousLinearEquiv_iff L]
    simpa [Set.image_image] using hT'
  · rintro ⟨T, hT⟩
    exact ⟨L '' T, (isTranslationalTileWith_image_continuousLinearEquiv_iff L Ω T).mpr hT⟩

private lemma adjoint_comp_symm_adjoint
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ContinuousLinearMap.adjoint (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (ContinuousLinearMap.adjoint
        (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ξ) = ξ := by
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp]
  have hcomp : (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).comp
      (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by ext x; simp
  rw [hcomp, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

private lemma symm_adjoint_comp_adjoint
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (η : EuclideanSpace ℝ (Fin d)) :
    ContinuousLinearMap.adjoint
        (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (ContinuousLinearMap.adjoint
        (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) η) = η :=
  adjoint_comp_symm_adjoint L.symm η

private lemma adjoint_symm_injective
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Function.Injective (ContinuousLinearMap.adjoint
      (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) := fun _ _ h ↦ by
  have := congrArg (ContinuousLinearMap.adjoint
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) h
  simpa [adjoint_comp_symm_adjoint] using this

private lemma measure_restrict_image_cle
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    ENNReal.ofReal
        |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| •
        ((volume.restrict Ω).map L) =
      volume.restrict (L '' Ω) := by
  let c : ℝ := |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|
  have hc_pos : 0 < c := abs_pos.mpr (det_cle_ne_zero L)
  have hmp : MeasurePreserving L (ENNReal.ofReal c • volume) volume := by
    refine ⟨L.continuous.measurable, ?_⟩
    rw [Measure.map_smul _ L.continuous.aemeasurable,
      show (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) from rfl,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume (det_cle_ne_zero L),
      smul_smul, abs_inv, ← ENNReal.ofReal_mul hc_pos.le,
      mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_smul]
  have hres := (hmp.restrict_image_emb L.toHomeomorph.measurableEmbedding Ω).map_eq
  rwa [Measure.restrict_smul, Measure.map_smul _ L.continuous.aemeasurable] at hres

/-- Linear change-of-variables invariance of exponential orthogonality under a continuous linear
automorphism `L`: `L` acts on the domain `Ω`, while `(L.symm : ℝ^d →L[ℝ] ℝ^d).adjoint` acts on
the frequency set `Λ`. -/
theorem isExponentialOrthogonal_image_continuousLinearEquiv_iff
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialOrthogonal (L '' Ω)
        ((ContinuousLinearMap.adjoint
          (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) '' Λ) ↔
      IsExponentialOrthogonal Ω Λ := by
  let M := ContinuousLinearMap.adjoint
    (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  let c : ℝ := |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|
  have hc_pos : 0 < c := abs_pos.mpr (det_cle_ne_zero L)
  have hinner_eq : ∀ (hΩ : volume Ω ≠ ⊤) (hLΩ : volume (L '' Ω) ≠ ⊤)
      (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)),
      ⟪expBasisLp (L '' Ω) hLΩ (M ξ₁), expBasisLp (L '' Ω) hLΩ (M ξ₂)⟫_ℂ =
        (c : ℂ) * ⟪expBasisLp Ω hΩ ξ₁, expBasisLp Ω hΩ ξ₂⟫_ℂ := fun hΩ hLΩ ξ₁ ξ₂ ↦ by
    rw [inner_expBasisLp_eq_integral, inner_expBasisLp_eq_integral]
    have hfm : ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (η : EuclideanSpace ℝ (Fin d)),
        ∫ x in S, expBasisFun η x = fourierMeasure (volume.restrict S) (-η) := fun S η ↦ by
      rw [fourierMeasure_def]; exact integral_congr_ae (ae_of_all _ fun x ↦ by rw [expBasisFun_def])
    rw [hfm (L '' Ω) (M ξ₂ - M ξ₁), hfm Ω (ξ₂ - ξ₁), ← measure_restrict_image_cle L Ω,
      fourierMeasure_smul, ENNReal.toReal_ofReal hc_pos.le,
      show (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) from rfl,
      fourierMeasure_map_continuousLinearMap, ← map_sub, ← map_neg, adjoint_comp_symm_adjoint]
  rw [isExponentialOrthogonal_iff, isExponentialOrthogonal_iff]
  constructor
  · rintro ⟨hLΩ, hpair⟩
    have hΩ : volume Ω ≠ ⊤ := by
      rw [← lt_top_iff_ne_top, ← measure_image_cle_lt_top_iff L]
      exact lt_top_iff_ne_top.mpr hLΩ
    refine ⟨hΩ, fun a b hab ↦ ?_⟩
    have hne : (⟨M a.val, ⟨a.val, a.property, rfl⟩⟩ : M '' Λ) ≠
        ⟨M b.val, ⟨b.val, b.property, rfl⟩⟩ := fun heq ↦
      hab (Subtype.ext (adjoint_symm_injective L (congrArg Subtype.val heq)))
    have h0 : ⟪expBasisLp (L '' Ω) hLΩ (M a.val), expBasisLp (L '' Ω) hLΩ (M b.val)⟫_ℂ = 0 :=
      hpair hne
    rw [hinner_eq hΩ hLΩ a.val b.val, mul_eq_zero] at h0
    exact h0.resolve_left (Complex.ofReal_ne_zero.mpr hc_pos.ne')
  · rintro ⟨hΩ, hpair⟩
    have hLΩ : volume (L '' Ω) ≠ ⊤ := by
      rw [← lt_top_iff_ne_top, measure_image_cle_lt_top_iff L]; exact lt_top_iff_ne_top.mpr hΩ
    refine ⟨hLΩ, fun a b hab ↦ ?_⟩
    obtain ⟨ξ₁, hξ₁, ha⟩ := a.property; obtain ⟨ξ₂, hξ₂, hb⟩ := b.property
    have hne : (⟨ξ₁, hξ₁⟩ : Λ) ≠ ⟨ξ₂, hξ₂⟩ := fun heq ↦ hab (Subtype.ext (by
      have hξ : ξ₁ = ξ₂ := congrArg (fun z : Λ ↦ z.val) heq; rw [← ha, ← hb, hξ]))
    change ⟪expBasisLp (L '' Ω) hLΩ a.val, expBasisLp (L '' Ω) hLΩ b.val⟫_ℂ = 0
    rw [← ha, ← hb, hinner_eq hΩ hLΩ ξ₁ ξ₂, hpair hne, mul_zero]

/-- Fourier change of variables for the indicator of `L '' Ω`. -/
theorem fourier_indicator_image_continuousLinearEquiv
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (η : EuclideanSpace ℝ (Fin d)) :
    𝓕 ((L '' Ω).indicator (fun _ ↦ (1 : ℂ))) η =
      |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| •
        𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ)))
          (ContinuousLinearMap.adjoint
            (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) η) := by
  have hind : (L '' Ω).indicator (fun _ ↦ (1 : ℂ)) =
      (Ω.indicator (fun _ ↦ (1 : ℂ))) ∘ L.symm := by
    ext y; by_cases hy : y ∈ L '' Ω
    · obtain ⟨x, hx, rfl⟩ := hy; simp [hx]
    · have hny : L.symm y ∉ Ω := fun hm ↦ hy ⟨L.symm y, hm, L.apply_symm_apply y⟩; simp [hy, hny]
  have hdet_symm :
      |LinearMap.det
        ((L.symm : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearEquiv :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|⁻¹ =
      |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| := by
    have hdet_s : LinearMap.det
        ((L.symm : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearEquiv :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))⁻¹ :=
      LinearEquiv.det_coe_symm L.toLinearEquiv
    rw [hdet_s, abs_inv, inv_inv]
  rw [hind, L.symm.fourier_comp]
  change _ = _ • 𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ)))
    (ContinuousLinearMap.adjoint
      (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) η)
  have hsymm_symm : (L.symm.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := rfl
  rw [hsymm_symm, hdet_symm]

/-- Linear change-of-variables invariance of exponential orthogonal bases under a continuous
linear automorphism `L`: `L` transforms the domain `Ω`, while `(L.symm : ℝ^d →L[ℝ] ℝ^d).adjoint`
transforms the spectrum `Λ`. -/
theorem isExponentialOrthogonalBasis_image_continuousLinearEquiv_iff
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialOrthogonalBasis (L '' Ω)
        ((ContinuousLinearMap.adjoint
          (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) '' Λ) ↔
      IsExponentialOrthogonalBasis Ω Λ := by
  let M := ContinuousLinearMap.adjoint
    (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  let M' := ContinuousLinearMap.adjoint
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  let c : ℝ := |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|
  have hc_pos : 0 < c := abs_pos.mpr (det_cle_ne_zero L)
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  have hvol_real : (volume (L '' Ω)).toReal = c * (volume Ω).toReal := by
    rw [Measure.addHaar_image_continuousLinearEquiv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc_pos.le]
  have hmeas_iff : MeasurableSet (L '' Ω) ↔ MeasurableSet Ω :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image
  rw [isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier,
    isExponentialOrthogonalBasis_iff_tilesAtLevel_fourier,
    hmeas_iff, measure_image_cle_pos_iff, measure_image_cle_lt_top_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  let e : Λ ≃ M '' Λ := Equiv.Set.image M Λ (adjoint_symm_injective L)
  simp only [tilesAtLevel_iff]
  have hterm : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (l : Λ),
      ‖𝓕 ((L '' Ω).indicator (fun _ ↦ (1 : ℂ))) (M ξ - (e l).val)‖ ^ 2 =
        c ^ 2 * ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) (ξ - l.val)‖ ^ 2 := fun ξ l ↦ by
    change ‖𝓕 ((L '' Ω).indicator (fun _ ↦ (1 : ℂ))) (M ξ - M l.val)‖ ^ 2 = _
    rw [← map_sub, fourier_indicator_image_continuousLinearEquiv L Ω,
      show M' (M (ξ - l.val)) = ξ - l.val from adjoint_comp_symm_adjoint L _,
      Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow]
  rw [hvol_real, mul_pow]
  constructor
  · intro h ξ
    obtain ⟨hsumm, hsum⟩ := h (M ξ)
    have hsumm' := (e.summable_iff.mpr hsumm).congr fun l ↦ hterm ξ l
    have hsum' : ∑' l : Λ, c ^ 2 * ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) (ξ - l.val)‖ ^ 2 =
        c ^ 2 * (volume Ω).toReal ^ 2 := by
      rw [← hsum, ← e.tsum_eq]
      exact tsum_congr fun l ↦ (hterm ξ l).symm
    rw [tsum_mul_left] at hsum'
    exact ⟨(summable_mul_left_iff hc2_pos.ne').mp hsumm', mul_left_cancel₀ hc2_pos.ne' hsum'⟩
  · intro h η
    let ξ := M' η
    have hMξ : M ξ = η := symm_adjoint_comp_adjoint L η
    obtain ⟨hsumm, hsum⟩ := h ξ
    have hsumm' : Summable fun l : M '' Λ ↦
        ‖𝓕 ((L '' Ω).indicator (fun _ ↦ (1 : ℂ))) (η - l.val)‖ ^ 2 :=
      e.summable_iff.mp <| (hsumm.mul_left (c ^ 2)).congr fun l ↦ by
        simp only [Function.comp_apply, ← hMξ, hterm ξ l]
    have hsum' : ∑' l : M '' Λ, ‖𝓕 ((L '' Ω).indicator (fun _ ↦ (1 : ℂ))) (η - l.val)‖ ^ 2 =
        c ^ 2 * (volume Ω).toReal ^ 2 := by
      rw [← e.tsum_eq]
      have hcongr : ∑' l : Λ,
          ((fun l : M '' Λ ↦ ‖𝓕 ((L '' Ω).indicator (fun _ ↦ (1 : ℂ))) (η - l.val)‖ ^ 2) ∘ e) l =
          ∑' l : Λ, c ^ 2 * ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) (ξ - l.val)‖ ^ 2 :=
        tsum_congr fun l ↦ by simp only [Function.comp_apply, ← hMξ, hterm ξ l]
      change ∑' l : Λ,
          ((fun l : M '' Λ ↦ ‖𝓕 ((L '' Ω).indicator (fun _ ↦ (1 : ℂ))) (η - l.val)‖ ^ 2) ∘ e) l =
        c ^ 2 * (volume Ω).toReal ^ 2
      rw [hcongr, tsum_mul_left, hsum]
    exact ⟨hsumm', hsum'⟩

/-- Spectrality of a Borel set is invariant under every continuous linear automorphism `L`. -/
@[simp] theorem isSpectralSet_image_continuousLinearEquiv_iff
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectralSet (L '' Ω) ↔ IsSpectralSet Ω := by
  simp_rw [← exists_isExponentialOrthogonalBasis_iff_isSpectralSet]
  let M := ContinuousLinearMap.adjoint
    (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  let M' := ContinuousLinearMap.adjoint
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  constructor
  · rintro ⟨Λ', hΛ'⟩; refine ⟨M' '' Λ', ?_⟩
    rw [← isExponentialOrthogonalBasis_image_continuousLinearEquiv_iff L]
    have himg : M '' (M' '' Λ') = Λ' := by
      ext y; simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨w, hw, hzw⟩, hzy⟩ ↦ by
        rw [← hzy, ← hzw, symm_adjoint_comp_adjoint]; exact hw,
        fun hy ↦ ⟨M' y, ⟨y, hy, rfl⟩, symm_adjoint_comp_adjoint L y⟩⟩
    rwa [himg]
  · rintro ⟨Λ, hΛ⟩
    exact ⟨M '' Λ, (isExponentialOrthogonalBasis_image_continuousLinearEquiv_iff L Ω Λ).mpr hΛ⟩

private lemma image_toEuclideanCLM_eq_cle {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A '' S = (A.toEuclideanCLE hA) '' S := by
  ext x; simp [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply]

/-- Invertible-matrix (`A.det ≠ 0`) invariance of `IsTranslationalTileWith`. -/
theorem isTranslationalTileWith_image_matrix_iff {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (Ω T : Set (EuclideanSpace ℝ (Fin d))) :
    IsTranslationalTileWith (Matrix.toEuclideanCLM (𝕜 := ℝ) A '' Ω)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A '' T) ↔
      IsTranslationalTileWith Ω T := by
  rw [image_toEuclideanCLM_eq_cle hA Ω, image_toEuclideanCLM_eq_cle hA T]
  exact isTranslationalTileWith_image_continuousLinearEquiv_iff (A.toEuclideanCLE hA) Ω T

/-- Invertible-matrix (`A.det ≠ 0`) invariance of `IsTranslationalTile`. -/
theorem isTranslationalTile_image_matrix_iff {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsTranslationalTile (Matrix.toEuclideanCLM (𝕜 := ℝ) A '' Ω) ↔ IsTranslationalTile Ω := by
  rw [image_toEuclideanCLM_eq_cle hA Ω]
  exact isTranslationalTile_image_continuousLinearEquiv_iff (A.toEuclideanCLE hA) Ω

/-- Invertible-matrix (`A.det ≠ 0`) invariance of `IsExponentialOrthogonal`. -/
theorem isExponentialOrthogonal_image_matrix_iff {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialOrthogonal (Matrix.toEuclideanCLM (𝕜 := ℝ) A '' Ω)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ᵀ '' Λ) ↔
      IsExponentialOrthogonal Ω Λ := by
  rw [image_toEuclideanCLM_eq_cle hA Ω, ← adjoint_symm_toEuclideanCLE hA]
  exact isExponentialOrthogonal_image_continuousLinearEquiv_iff (A.toEuclideanCLE hA) Ω Λ

/-- Invertible-matrix (`A.det ≠ 0`) invariance of `IsExponentialOrthogonalBasis`. -/
theorem isExponentialOrthogonalBasis_image_matrix_iff {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) (Ω Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsExponentialOrthogonalBasis (Matrix.toEuclideanCLM (𝕜 := ℝ) A '' Ω)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ᵀ '' Λ) ↔
      IsExponentialOrthogonalBasis Ω Λ := by
  rw [image_toEuclideanCLM_eq_cle hA Ω, ← adjoint_symm_toEuclideanCLE hA]
  exact isExponentialOrthogonalBasis_image_continuousLinearEquiv_iff (A.toEuclideanCLE hA) Ω Λ

/-- Invertible-matrix (`A.det ≠ 0`) invariance of `IsSpectralSet`. -/
theorem isSpectralSet_image_matrix_iff {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectralSet (Matrix.toEuclideanCLM (𝕜 := ℝ) A '' Ω) ↔ IsSpectralSet Ω := by
  rw [image_toEuclideanCLM_eq_cle hA Ω]
  exact isSpectralSet_image_continuousLinearEquiv_iff (A.toEuclideanCLE hA) Ω

end LinearInvariance

/-! ### 3. The $\mathbb{Z}^d$ base case of Fuglede's Lattice Theorem -/

section ZLatticeBaseCase

variable {d : ℕ}

private lemma expBasisFun_zLatticeVec_add_zLatticeVec (m k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    expBasisFun (zLatticeVec m) (x + zLatticeVec k) = expBasisFun (zLatticeVec m) x := by
  rw [expBasisFun_add_right]
  have h1 : expBasisFun (zLatticeVec m) (zLatticeVec k) = 1 := by
    rw [expBasisFun_eq_exp, Complex.exp_eq_one_iff]
    refine ⟨∑ i : Fin d, m i * k i, ?_⟩
    have hin : ⟪zLatticeVec m, zLatticeVec k⟫_ℝ = ∑ i : Fin d, (m i : ℝ) * (k i : ℝ) := by
      simp [PiLp.inner_apply, zLatticeVec_apply, mul_comm]
    rw [hin]; push_cast; ring
  rw [h1, mul_one]

private lemma expChar_zLatticeVec_sub_zLatticeVec (m k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    expChar (zLatticeVec m) (x - zLatticeVec k) = expChar (zLatticeVec m) x := by
  rw [sub_eq_add_neg, ← zLatticeVec_neg]
  simpa [expBasisFun_def, ← zLatticeVec_neg] using
    expBasisFun_zLatticeVec_add_zLatticeVec (-m) (-k) x

private lemma zLatticeVec_neg_vadd_unitCubeIco_eq (k : Fin d → ℤ) :
    zLatticeVec (-k) +ᵥ unitCubeIco d = (· - zLatticeVec k) '' unitCubeIco d := by
  ext y
  simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, zLatticeVec_neg, sub_eq_add_neg, add_comm]

private lemma isAddFundamentalDomain_zLattice_of_isTranslationalTileWith
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTranslationalTileWith Ω (Set.range (zLatticeVec (d := d)))) :
    IsAddFundamentalDomain (zLattice d) Ω volume where
  nullMeasurableSet := h.measurableSet.nullMeasurableSet
  ae_covers := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) h.measure_univ_sdiff_eq_zero
    refine ⟨Set.mem_univ x, fun hmem ↦ hx ?_⟩
    obtain ⟨_, ⟨k, rfl⟩, hxk⟩ := Set.mem_iUnion₂.mp hmem
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hxk
    exact ⟨⟨zLatticeVec (-k), -k, rfl⟩, by simpa [zLatticeVec_neg] using hxk⟩
  aedisjoint g₁ g₂ hne :=
    h.measure_inter_eq_zero g₁.property g₂.property (fun heq ↦ hne (Subtype.ext heq))

private lemma integral_unitCubeIco_tsum_indicator_sub_zLatticeVec
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : IntegrableOn u Ω volume) :
    ∫ x in unitCubeIco d, ∑' k : Fin d → ℤ, Ω.indicator u (x - zLatticeVec k) =
      ∫ y in Ω, u y := by
  let f : EuclideanSpace ℝ (Fin d) → ℂ := Ω.indicator u
  have hf_int : Integrable f volume := (integrable_indicator_iff hmeas).mpr hu
  let e : (Fin d → ℤ) ≃ zLattice d := (Equiv.neg (Fin d → ℤ)).trans (zLatticeEquiv d)
  have hshift_lint : ∀ k : Fin d → ℤ,
      ∫⁻ x in unitCubeIco d, ‖f (x - zLatticeVec k)‖ₑ ∂volume =
        ∫⁻ y in zLatticeVec (-k) +ᵥ unitCubeIco d, ‖f y‖ₑ ∂volume := fun k ↦ by
    rw [zLatticeVec_neg_vadd_unitCubeIco_eq]
    exact (measurePreserving_sub_right volume (zLatticeVec k)).setLIntegral_comp_emb
      (measurableEmbedding_subRight (zLatticeVec k)) (fun y ↦ ‖f y‖ₑ) (unitCubeIco d)
  have hfund := (isAddFundamentalDomain_unitCubeIco d).lintegral_eq_tsum (fun y ↦ ‖f y‖ₑ)
  rw [← e.tsum_eq] at hfund
  have hsum_lint :
      ∑' k : Fin d → ℤ, ∫⁻ x in unitCubeIco d, ‖f (x - zLatticeVec k)‖ₑ ∂volume =
        ∫⁻ y, ‖f y‖ₑ ∂volume := by
    simp_rw [hshift_lint]
    exact hfund.symm
  change ∫ x in unitCubeIco d, ∑' k : Fin d → ℤ, f (x - zLatticeVec k) = ∫ y in Ω, u y
  rw [integral_tsum (f := fun k x ↦ f (x - zLatticeVec k))
      (fun k ↦ (hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume (zLatticeVec k)).quasiMeasurePreserving).restrict)
      (hsum_lint ▸ hf_int.2.ne)]
  have hshift_int : ∀ k : Fin d → ℤ,
      ∫ x in unitCubeIco d, f (x - zLatticeVec k) =
        ∫ y in zLatticeVec (-k) +ᵥ unitCubeIco d, f y := fun k ↦ by
    rw [zLatticeVec_neg_vadd_unitCubeIco_eq]
    exact ((measurePreserving_sub_right volume (zLatticeVec k)).setIntegral_image_emb
      (measurableEmbedding_subRight (zLatticeVec k)) f (unitCubeIco d)).symm
  simp_rw [hshift_int]
  have hfund2 := (isAddFundamentalDomain_unitCubeIco d).integral_eq_tsum f hf_int
  rw [← e.tsum_eq] at hfund2
  have hsum_int :
      ∑' k : Fin d → ℤ, ∫ y in zLatticeVec (-k) +ᵥ unitCubeIco d, f y = ∫ y, f y := hfund2.symm
  rw [hsum_int, ← integral_indicator hmeas]

private lemma isExponentialOrthogonalBasis_zLattice_of_isTranslationalTileWith
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTranslationalTileWith Ω (Set.range (zLatticeVec (d := d)))) :
    IsExponentialOrthogonalBasis Ω (Set.range (zLatticeVec (d := d))) := by
  have hfund := isAddFundamentalDomain_zLattice_of_isTranslationalTileWith h
  have hvol1 : volume Ω = 1 := by
    rw [hfund.measure_eq (isAddFundamentalDomain_unitCubeIco d), volume_unitCubeIco]
  have : IsProbabilityMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol1]⟩
  have : IsFiniteMeasure (volume.restrict (unitCubeIco d)) := ⟨by simp⟩
  rw [isExponentialOrthogonalBasis_iff_isSpectralPair]
  refine ⟨h.measurableSet, h.volume_pos, h.volume_lt_top, ?_⟩
  rw [hvol1, inv_one, one_smul, isSpectralPair_iff_spectralSum_eq_one]
  intro ξ
  let g : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ↦ ∑' k : Fin d → ℤ, Ω.indicator (expChar ξ) (x - zLatticeVec k)
  have hae_uniq : ∀ᵐ x ∂volume, ∃! k : Fin d → ℤ, x - zLatticeVec k ∈ Ω := by
    have hae := (tilesAtLevelAE_indicator_iff_ae_unique Ω (Set.range (zLatticeVec (d := d)))).mp
      ((isTranslationalTileWith_iff_tilesAtLevelAE_indicator.mp h).2.2.2)
    filter_upwards [hae] with x ⟨t, ⟨⟨k, hk⟩, hxt⟩, huniq⟩
    refine ⟨k, by rwa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, ← hk, neg_add_eq_sub] at hxt,
      fun k' hk' ↦ ?_⟩
    have hxt' : x ∈ zLatticeVec k' +ᵥ Ω := by
      rwa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    exact zLatticeVec_injective d ((huniq _ ⟨⟨k', rfl⟩, hxt'⟩).trans hk.symm)
  have hg_summ_ae : ∀ᵐ x ∂volume.restrict (unitCubeIco d),
      (Summable fun k : Fin d → ℤ ↦ Ω.indicator (expChar ξ) (x - zLatticeVec k)) ∧
        ‖g x‖ = 1 := by
    filter_upwards [ae_restrict_of_ae hae_uniq] with x ⟨k₀, hk₀, huniq⟩
    have hite : (fun k : Fin d → ℤ ↦ Ω.indicator (expChar ξ) (x - zLatticeVec k)) =
        fun k ↦ if k = k₀ then expChar ξ (x - zLatticeVec k₀) else 0 := funext fun k ↦ by
      by_cases hk : k = k₀
      · subst hk; simp [hk₀]
      · simp [hk, show x - zLatticeVec k ∉ Ω from fun hm ↦ hk (huniq k hm)]
    refine ⟨hite ▸ (hasSum_ite_eq k₀ _).summable, ?_⟩
    have hg_eq : g x = expChar ξ (x - zLatticeVec k₀) := by dsimp only [g]; rw [hite, tsum_ite_eq]
    rw [hg_eq, norm_expChar]
  have hg_meas : AEStronglyMeasurable g (volume.restrict (unitCubeIco d)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (s : Finset (Fin d → ℤ)) x ↦
        ∑ k ∈ s, Ω.indicator (expChar ξ) (x - zLatticeVec k))
      (fun s ↦ by
        rw [show (fun x ↦ ∑ k ∈ s, Ω.indicator (expChar ξ) (x - zLatticeVec k)) =
            ∑ k ∈ s, fun x ↦ Ω.indicator (expChar ξ) (x - zLatticeVec k) from
          funext fun x ↦ (Finset.sum_apply x s
            (fun k x ↦ Ω.indicator (expChar ξ) (x - zLatticeVec k))).symm]
        exact Finset.aestronglyMeasurable_sum s fun k _ ↦
          (((measurable_expChar ξ).indicator h.measurableSet).comp
            (measurable_id.sub_const _)).aemeasurable.aestronglyMeasurable.restrict)
      (hg_summ_ae.mono fun _ ⟨hsumm, _⟩ ↦ hsumm.hasSum)
  have hg_memLp : MemLp g 2 (volume.restrict (unitCubeIco d)) :=
    MemLp.of_bound hg_meas 1 (hg_summ_ae.mono fun _ ⟨_, hn⟩ ↦ hn.le)
  let gLp : Lp ℂ 2 (volume.restrict (unitCubeIco d)) := hg_memLp.toLp g
  have hg_norm : ‖gLp‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) gLp, L2.inner_def]
    have hae1 : (fun x ↦ ⟪(gLp : EuclideanSpace ℝ (Fin d) → ℂ) x,
        (gLp : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[volume.restrict (unitCubeIco d)]
        fun _ ↦ (1 : ℂ) := by
      filter_upwards [hg_memLp.coeFn_toLp, hg_summ_ae] with x hxg ⟨_, hn⟩
      rw [hxg, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow,
        Complex.ofReal_one]
    simp only [integral_congr_ae hae1, setIntegral_const, Measure.real_def, volume_unitCubeIco,
      ENNReal.toReal_one, one_smul]
    rfl
  have hinner_n : ∀ n : Fin d → ℤ,
      ⟪unitCubeIcoExpHilbertBasis d n, gLp⟫_ℂ =
        fourierMeasure (volume.restrict Ω) (ξ + zLatticeVec n) := fun n ↦ by
    rw [unitCubeIcoExpHilbertBasis_apply, L2.inner_def]
    have hae_in : (fun x ↦ ⟪(expBasisLp (unitCubeIco d) (by simp) (zLatticeVec n) :
          EuclideanSpace ℝ (Fin d) → ℂ) x,
          (gLp : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[volume.restrict (unitCubeIco d)]
        fun x ↦ ∑' k : Fin d → ℤ,
          Ω.indicator (expChar (ξ + zLatticeVec n)) (x - zLatticeVec k) := by
      filter_upwards [coeFn_expBasisLp (unitCubeIco d) (by simp) (zLatticeVec n),
        hg_memLp.coeFn_toLp, hg_summ_ae] with x hx1 hx2 ⟨hsumm, _⟩
      rw [hx1, hx2, RCLike.inner_apply, mul_comm, ← Complex.star_def, star_expBasisFun,
        expBasisFun_def, neg_neg]
      dsimp only [g]; rw [← hsumm.tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      by_cases hmem : x - zLatticeVec k ∈ Ω
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
          ← expChar_zLatticeVec_sub_zLatticeVec n k x, ← expChar_add_left, add_comm]
      · simp [hmem]
    have hint_exp : IntegrableOn (expChar (ξ + zLatticeVec n)) Ω volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := h.volume_ne_top)).mono'
        (measurable_expChar _).aestronglyMeasurable.restrict (ae_of_all _ fun _ ↦ by simp)
    rw [integral_congr_ae hae_in,
      integral_unitCubeIco_tsum_indicator_sub_zLatticeVec h.measurableSet hint_exp,
      ← fourierMeasure_def]
  have hpar := (unitCubeIcoExpHilbertBasis d).tsum_norm_inner_sq gLp
  rw [hg_norm] at hpar
  let e := Equiv.ofInjective (zLatticeVec (d := d)) (zLatticeVec_injective d)
  rw [spectralSum_def, ← e.tsum_eq, ← hpar]
  refine tsum_congr fun n ↦ ?_
  change ‖fourierMeasure (volume.restrict Ω) (ξ + zLatticeVec n)‖ ^ 2 =
    ‖⟪unitCubeIcoExpHilbertBasis d n, gLp⟫_ℂ‖ ^ 2
  rw [hinner_n n]

private lemma setLIntegral_unitCubeIco_tsum_indicator {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) :
    ∫⁻ x in unitCubeIco d, ∑' k : Fin d → ℤ,
        Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - zLatticeVec k) ∂volume =
      volume Ω := by
  rw [lintegral_tsum (f := fun k x ↦ Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - zLatticeVec k))
    fun k ↦ ((measurable_const.indicator hmeas).comp (measurable_id.sub_const _)).aemeasurable]
  have hshift : ∀ k : Fin d → ℤ,
      ∫⁻ x in unitCubeIco d, Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - zLatticeVec k) ∂volume =
        ∫⁻ y in zLatticeVec (-k) +ᵥ unitCubeIco d, Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume :=
    fun k ↦ by
      rw [zLatticeVec_neg_vadd_unitCubeIco_eq]
      exact (measurePreserving_sub_right volume (zLatticeVec k)).setLIntegral_comp_emb
        (measurableEmbedding_subRight (zLatticeVec k)) _ (unitCubeIco d)
  simp_rw [hshift]
  let e : (Fin d → ℤ) ≃ zLattice d := (Equiv.neg (Fin d → ℤ)).trans (zLatticeEquiv d)
  have hfund := (isAddFundamentalDomain_unitCubeIco d).lintegral_eq_tsum
    (Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)))
  rw [← e.tsum_eq] at hfund
  have hsum_eq : ∑' k : Fin d → ℤ,
        ∫⁻ y in zLatticeVec (-k) +ᵥ unitCubeIco d, Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume =
      ∫⁻ y, Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume := hfund.symm
  rw [hsum_eq, lintegral_indicator hmeas]; simp

private lemma mFourier_toTorus_eq_expBasisFun (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier m (fun i ↦ (x i : UnitAddCircle)) = expBasisFun (zLatticeVec m) x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum, expBasisFun_eq_exp, PiLp.inner_apply]
  congr 1; simp only [Complex.ofReal_one, div_one, RCLike.inner_apply, conj_trivial,
    zLatticeVec_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma unitCubeIco_withDensity_eq_of_fourier_eq
    {w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hw_meas : Measurable w)
    (hw_fin : ∫⁻ x in unitCubeIco d, w x ∂volume ≠ ⊤)
    (hfourier : ∀ m : Fin d → ℤ,
      ∫ x in unitCubeIco d, (w x).toReal • UnitAddTorus.mFourier m (fun i ↦ (x i : UnitAddCircle)) =
        ∫ x in unitCubeIco d, UnitAddTorus.mFourier m (fun i ↦ (x i : UnitAddCircle))) :
    (volume.restrict (unitCubeIco d)).withDensity w = volume.restrict (unitCubeIco d) := by
  let toTorus : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d) :=
    fun x i ↦ (x i : UnitAddCircle)
  have htoTorus_meas : Measurable toTorus :=
    (continuous_pi fun i ↦ (AddCircle.continuous_mk' _).comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable
  let μ₀ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (unitCubeIco d)
  let ν₁ : Measure (EuclideanSpace ℝ (Fin d)) := μ₀.withDensity w
  have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  have : IsFiniteMeasure ν₁ := ⟨by
    change μ₀.withDensity w Set.univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact lt_top_iff_ne_top.mpr hw_fin⟩
  let P₁ : Measure (UnitAddTorus (Fin d)) := ν₁.map toTorus
  let P₂ : Measure (UnitAddTorus (Fin d)) := μ₀.map toTorus
  have hP₁_fin : IsFiniteMeasure P₁ := Measure.isFiniteMeasure_map ν₁ toTorus
  have hP₂_fin : IsFiniteMeasure P₂ := Measure.isFiniteMeasure_map μ₀ toTorus
  have hP_eq_mFourier : ∀ m : Fin d → ℤ,
      ∫ t, UnitAddTorus.mFourier m t ∂P₁ = ∫ t, UnitAddTorus.mFourier m t ∂P₂ := fun m ↦ by
    rw [integral_map htoTorus_meas.aemeasurable
        (UnitAddTorus.mFourier m).continuous.aestronglyMeasurable,
      integral_map htoTorus_meas.aemeasurable
        (UnitAddTorus.mFourier m).continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw_meas (ae_lt_top hw_meas hw_fin)]
    exact hfourier m
  have hP_eq_span : ∀ f ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))),
      ∫ t, f t ∂P₁ = ∫ t, f t ∂P₂ := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem _ hmem => obtain ⟨m, rfl⟩ := hmem; exact hP_eq_mFourier m
    | zero => simp
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      have hi : ∀ (P : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure P]
          (g : C(UnitAddTorus (Fin d), ℂ)), Integrable g P := fun P _ g ↦
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
      change ∫ t, f₁ t + f₂ t ∂P₁ = ∫ t, f₁ t + f₂ t ∂P₂
      rw [integral_add (hi P₁ f₁) (hi P₁ f₂), integral_add (hi P₂ f₁) (hi P₂ f₂), ih₁, ih₂]
    | smul c f _ ih => simp only [FunLike.coe_smul, Pi.smul_apply, integral_smul, ih]
  let A : StarSubalgebra ℂ (UnitAddTorus (Fin d) →ᵇ ℂ) :=
    (UnitAddTorus.mFourierSubalgebra (Fin d)).comap
      (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)
  have hA_sep : (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints := by
    intro x y hxy
    obtain ⟨_, ⟨g, hg, rfl⟩, hne⟩ := UnitAddTorus.mFourierSubalgebra_separatesPoints hxy
    exact ⟨⇑g, ⟨g, ⟨BoundedContinuousFunction.mkOfCompact g, hg, ContinuousMap.ext fun _ ↦ rfl⟩,
      rfl⟩, hne⟩
  have hP_eq : P₁ = P₂ :=
    ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := A) hA_sep fun g hg ↦ by
      have hg' : BoundedContinuousFunction.toContinuousMapStarₐ ℂ g ∈
          (UnitAddTorus.mFourierSubalgebra (Fin d)).toSubalgebra.toSubmodule := hg
      rw [UnitAddTorus.mFourierSubalgebra_coe] at hg'
      exact hP_eq_span (BoundedContinuousFunction.toContinuousMapStarₐ ℂ g) hg'
  let ψ : unitCubeIco d ≃ᵐ UnitAddTorus (Fin d) :=
    { toFun := fun x ↦ toTorus x.val
      invFun := fun t ↦ ⟨WithLp.toLp 2 fun i ↦ (AddCircle.equivIco 1 0 (t i)).val, fun i ↦ by
        simpa using (AddCircle.equivIco 1 0 (t i)).property⟩
      left_inv := fun x ↦ Subtype.ext <| (WithLp.equiv 2 (Fin d → ℝ)).injective <| funext fun i ↦ by
        have hmem : x.val i ∈ Set.Ico (0 : ℝ) (0 + 1) := by
          simpa using (mem_unitCubeIco_iff.mp x.property) i
        have heq := AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) hmem
        exact congrArg Subtype.val heq
      right_inv := fun t ↦ funext fun i ↦ AddCircle.coe_equivIco
      measurable_toFun := htoTorus_meas.comp measurable_subtypeVal
      measurable_invFun :=
        ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦
          measurable_subtypeVal.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp
            (measurable_pi_apply i)))).subtype_mk }
  have hmap_ψ : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))),
      μ.restrict (unitCubeIco d) = μ → μ.map toTorus = (μ.comap Subtype.val).map ψ :=
    fun μ hres ↦ by
      have hcomp : toTorus ∘ (Subtype.val : unitCubeIco d → EuclideanSpace ℝ (Fin d)) = ψ := rfl
      conv_lhs => rw [← hres, ← map_comap_subtypeVal (measurableSet_unitCubeIco d) μ,
        Measure.map_map htoTorus_meas measurable_subtypeVal, hcomp]
  have hν₁_res : ν₁.restrict (unitCubeIco d) = ν₁ := by
    rw [restrict_withDensity (measurableSet_unitCubeIco d),
      Measure.restrict_restrict (measurableSet_unitCubeIco d), Set.inter_self]
  have hμ₀_res : μ₀.restrict (unitCubeIco d) = μ₀ :=
    (Measure.restrict_restrict (measurableSet_unitCubeIco d)).trans (by rw [Set.inter_self])
  have hmap_eq : (ν₁.comap Subtype.val).map ψ = (μ₀.comap Subtype.val).map ψ := by
    rw [← hmap_ψ ν₁ hν₁_res, ← hmap_ψ μ₀ hμ₀_res]; exact hP_eq
  have hcomap_eq :
      ν₁.comap (Subtype.val : unitCubeIco d → EuclideanSpace ℝ (Fin d)) =
        μ₀.comap (Subtype.val : unitCubeIco d → EuclideanSpace ℝ (Fin d)) := by
    have h1 := congrArg (Measure.map ψ.symm) hmap_eq
    rwa [Measure.map_map ψ.symm.measurable ψ.measurable,
      Measure.map_map ψ.symm.measurable ψ.measurable,
      ψ.symm_comp_self, Measure.map_id, Measure.map_id] at h1
  have hfinal := congrArg (Measure.map (Subtype.val : unitCubeIco d → EuclideanSpace ℝ (Fin d)))
    hcomap_eq
  rwa [map_comap_subtypeVal (measurableSet_unitCubeIco d) ν₁,
    map_comap_subtypeVal (measurableSet_unitCubeIco d) μ₀,
    hν₁_res, hμ₀_res] at hfinal

private lemma tsum_ennreal_eq_one_iff_existsUnique {ι : Type*} {f : ι → ℝ≥0∞}
    (hf : ∀ i, f i = 0 ∨ f i = 1) :
    (∑' i : ι, f i) = 1 ↔ ∃! i : ι, f i = 1 := by
  classical
  constructor
  · intro hsum
    have hex : ∃ i₀ : ι, f i₀ = 1 := by
      by_contra hno; push Not at hno
      have h0 : ∀ i, f i = 0 := fun i ↦ (hf i).resolve_right (hno i)
      simp [h0] at hsum
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨i₀, hi₀, fun i₁ hi₁ ↦ ?_⟩
    by_contra hne
    have hle : ∑ i ∈ ({i₀, i₁} : Finset ι), f i ≤ ∑' i : ι, f i := sum_le_tsum {i₀, i₁}
    rw [Finset.sum_pair (Ne.symm hne), hi₀, hi₁, hsum] at hle
    norm_num at hle
  · rintro ⟨i₀, hi₀, huniq⟩
    have hite : f = fun i ↦ if i = i₀ then (1 : ℝ≥0∞) else 0 := funext fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp [hi₀]
      · simp [hi, (hf i).resolve_right (fun h1 ↦ hi (huniq i h1))]
    rw [hite, tsum_ite_eq]

private lemma isTranslationalTileWith_zLattice_of_isExponentialOrthogonalBasis
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsExponentialOrthogonalBasis Ω (Set.range (zLatticeVec (d := d)))) :
    IsTranslationalTileWith Ω (Set.range (zLatticeVec (d := d))) := by
  have hmeas := h.measurableSet; have hpos := h.volume_pos; have hfin := h.volume_lt_top
  have hvol_real : (volume Ω).toReal = 1 :=
    (hasUniformDensity_of_isExponentialOrthogonalBasis h).unique
      (hasUniformDensity_range_zLatticeVec d)
  have hvol1 : volume Ω = 1 := by
    rw [← ENNReal.ofReal_toReal hfin.ne, hvol_real, ENNReal.ofReal_one]
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ∑' k : Fin d → ℤ, Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - zLatticeVec k)
  have hw_meas : Measurable w :=
    Measurable.tsum fun k ↦ (measurable_const.indicator hmeas).comp (measurable_id.sub_const _)
  have hw_fin : ∫⁻ x in unitCubeIco d, w x ∂volume ≠ ⊤ := by
    rw [setLIntegral_unitCubeIco_tsum_indicator hmeas, hvol1]; exact ENNReal.one_ne_top
  have hfourier : ∀ m : Fin d → ℤ,
      ∫ x in unitCubeIco d,
          (w x).toReal • UnitAddTorus.mFourier m (fun i ↦ (x i : UnitAddCircle)) =
        ∫ x in unitCubeIco d, UnitAddTorus.mFourier m (fun i ↦ (x i : UnitAddCircle)) := by
    intro m
    have hL : ∫ x in unitCubeIco d,
        (w x).toReal • UnitAddTorus.mFourier m (fun i ↦ (x i : UnitAddCircle)) =
        ∫ x in unitCubeIco d, ∑' k : Fin d → ℤ,
          Ω.indicator (fun y ↦ expBasisFun (zLatticeVec m) y) (x - zLatticeVec k) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_lt_top hw_meas hw_fin] with x hx
      have hne_top_k : ∀ k : Fin d → ℤ,
          Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - zLatticeVec k) ≠ ⊤ := fun k ↦ by
        by_cases hm : x - zLatticeVec k ∈ Ω <;> simp [hm]
      have hw_real : (w x).toReal =
          ∑' k : Fin d → ℤ, Ω.indicator (fun _ ↦ (1 : ℝ)) (x - zLatticeVec k) := by
        dsimp only [w]; rw [ENNReal.tsum_toReal_eq hne_top_k]
        exact tsum_congr fun k ↦ by by_cases hm : x - zLatticeVec k ∈ Ω <;> simp [hm]
      have hsumm_ind : Summable fun k : Fin d → ℤ ↦
          Ω.indicator (fun _ ↦ (1 : ℝ)) (x - zLatticeVec k) := by
        have hsn : Summable fun k : Fin d → ℤ ↦
            (Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - zLatticeVec k)).toNNReal :=
          ENNReal.tsum_coe_ne_top_iff_summable.mp <| ne_of_lt <|
            lt_of_le_of_lt (le_of_eq (tsum_congr fun k ↦ ENNReal.coe_toNNReal (hne_top_k k))) hx
        exact (NNReal.summable_coe.mpr hsn).congr fun k ↦ by
          by_cases hm : x - zLatticeVec k ∈ Ω <;> simp [hm]
      rw [hw_real, mFourier_toTorus_eq_expBasisFun,
        ← hsumm_ind.tsum_smul_const (expBasisFun (zLatticeVec m) x)]
      refine tsum_congr fun k ↦ ?_
      by_cases hm : x - zLatticeVec k ∈ Ω
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, one_smul,
          ← expBasisFun_zLatticeVec_add_zLatticeVec m (-k) x, zLatticeVec_neg, ← sub_eq_add_neg]
      · simp [hm]
    have hint_exp : IntegrableOn (expBasisFun (zLatticeVec m)) Ω volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hfin.ne)).mono'
        (measurable_expBasisFun _).aestronglyMeasurable.restrict (ae_of_all _ fun _ ↦ by simp)
    have hL2 : ∫ x in unitCubeIco d, ∑' k : Fin d → ℤ,
          Ω.indicator (fun y ↦ expBasisFun (zLatticeVec m) y) (x - zLatticeVec k) =
        ⟪expBasisLp Ω hfin.ne 0, expBasisLp Ω hfin.ne (zLatticeVec m)⟫_ℂ := by
      rw [integral_unitCubeIco_tsum_indicator_sub_zLatticeVec hmeas hint_exp,
        inner_expBasisLp_eq_integral Ω hfin.ne 0 (zLatticeVec m), sub_zero]
    have hR : ∫ x in unitCubeIco d,
          UnitAddTorus.mFourier m (fun i ↦ (x i : UnitAddCircle)) =
        ⟪expBasisLp (unitCubeIco d) (by simp) 0,
          expBasisLp (unitCubeIco d) (by simp) (zLatticeVec m)⟫_ℂ := by
      simp_rw [mFourier_toTorus_eq_expBasisFun]
      rw [inner_expBasisLp_eq_integral (unitCubeIco d) (by simp) 0 (zLatticeVec m), sub_zero]
    rw [hL, hL2, hR]
    by_cases hm0 : m = 0
    · subst hm0
      rw [zLatticeVec_zero, inner_expBasisLp_eq_integral, inner_expBasisLp_eq_integral,
        sub_self]
      simp_rw [expBasisFun_zero_left]
      simp only [setIntegral_const, Measure.real_def, hvol1, volume_unitCubeIco]
    · have hne : (⟨0, ⟨0, zLatticeVec_zero d⟩⟩ : Set.range (zLatticeVec (d := d))) ≠
          ⟨zLatticeVec m, ⟨m, rfl⟩⟩ := fun heq ↦
        hm0 (zLatticeVec_injective d ((zLatticeVec_zero d).trans (congrArg Subtype.val heq)).symm)
      have horth1 := h.pairwise hfin.ne hne
      have horth2 := (orthonormal_expBasisLp_unitCubeIco d).2 (fun heq ↦ hm0 heq.symm)
      dsimp only at horth2
      rw [zLatticeVec_zero] at horth2
      exact horth1.trans horth2.symm
  have hwd := unitCubeIco_withDensity_eq_of_fourier_eq hw_meas hw_fin hfourier
  have hunit : w =ᵐ[volume.restrict (unitCubeIco d)] 1 := by
    have hwd' : (volume.restrict (unitCubeIco d)).withDensity w =
        (volume.restrict (unitCubeIco d)).withDensity 1 := hwd.trans withDensity_one.symm
    exact (withDensity_eq_iff_of_sigmaFinite hw_meas.aemeasurable aemeasurable_const).mp hwd'
  have hw_per : ∀ g : zLattice d, ∀ x : EuclideanSpace ℝ (Fin d), w (g +ᵥ x) = w x := by
    rintro ⟨_, r, rfl⟩ x; dsimp only [w]
    rw [← (Equiv.addRight r).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    change Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((zLatticeVec r + x) - zLatticeVec (k + r)) = _
    rw [show (zLatticeVec r + x) - zLatticeVec (k + r) = x - zLatticeVec k by
      rw [zLatticeVec_add]; abel]
  have hw_ae_one : w =ᵐ[volume] 1 := mem_ae_iff.mpr <|
    (isAddFundamentalDomain_unitCubeIco d).measure_zero_of_invariant _
      (fun g ↦ by
        ext x
        simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_compl_iff, Set.mem_ofPred_eq,
          Pi.one_apply, hw_per (-g) x])
      (by rw [← Measure.restrict_apply' (measurableSet_unitCubeIco d)]; exact mem_ae_iff.mp hunit)
  refine isTranslationalTileWith_iff_tilesAtLevelAE_indicator.mpr ⟨hmeas, hpos, hfin, ?_⟩
  rw [tilesAtLevelAE_indicator_iff_ae_unique]
  filter_upwards [hw_ae_one] with x hx
  have hx1 : ∑' k : Fin d → ℤ, Ω.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - zLatticeVec k) = 1 := hx
  rw [tsum_ennreal_eq_one_iff_existsUnique
    (fun k ↦ by by_cases hm : x - zLatticeVec k ∈ Ω <;> simp [hm])] at hx1
  obtain ⟨k₀, hk₀, huniq⟩ := hx1
  have hk₀' : x - zLatticeVec k₀ ∈ Ω := by by_contra hn; simp [hn] at hk₀
  refine ⟨zLatticeVec k₀, ⟨⟨k₀, rfl⟩,
    by rwa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]⟩, ?_⟩
  rintro _ ⟨⟨k, rfl⟩, hxt⟩
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hxt
  rw [huniq k (by simp [hxt])]

/-- **$\mathbb{Z}^d$ case of Fuglede's Lattice Theorem**: a set $\Omega \subseteq \mathbb{R}^d$
tiles $\mathbb{R}^d$ by translations along $\mathbb{Z}^d$ if and only if $\{e_k^+ : k \in
\mathbb{Z}^d\}$ is an exponential orthogonal basis of $L^2(\Omega)$. -/
theorem isTranslationalTileWith_zLattice_iff_isExponentialOrthogonalBasis
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsTranslationalTileWith Ω (Set.range (zLatticeVec (d := d))) ↔
      IsExponentialOrthogonalBasis Ω (Set.range (zLatticeVec (d := d))) :=
  ⟨isExponentialOrthogonalBasis_zLattice_of_isTranslationalTileWith,
    isTranslationalTileWith_zLattice_of_isExponentialOrthogonalBasis⟩

end ZLatticeBaseCase

/-! ### 4. Fuglede's Lattice Theorem -/

section FugledeLatticeTheorem

variable {d : ℕ}

/-- **Fuglede's Lattice Theorem (automorphism form)**: for any continuous linear automorphism
`L : ℝ^d ≃L[ℝ] ℝ^d`, `Ω` tiles `ℝ^d` along `L '' ℤ^d` if and only if
`(L.symm : ℝ^d →L[ℝ] ℝ^d).adjoint '' ℤ^d` is an exponential orthogonal basis of `L^2(Ω)`. -/
theorem isTranslationalTileWith_image_zLattice_iff
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsTranslationalTileWith Ω (L '' Set.range (zLatticeVec (d := d))) ↔
      IsExponentialOrthogonalBasis Ω
        ((ContinuousLinearMap.adjoint
          (L.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) ''
          Set.range (zLatticeVec (d := d))) := by
  have himg_dom : Ω = L '' (L.symm '' Ω) := by ext x; simp
  conv_lhs => rw [show Ω = L '' (L.symm '' Ω) from himg_dom]
  rw [isTranslationalTileWith_image_continuousLinearEquiv_iff L (L.symm '' Ω)
      (Set.range (zLatticeVec (d := d))),
    isTranslationalTileWith_zLattice_iff_isExponentialOrthogonalBasis,
    ← isExponentialOrthogonalBasis_image_continuousLinearEquiv_iff L (L.symm '' Ω)
      (Set.range (zLatticeVec (d := d))),
    ← himg_dom]

/-- **Fuglede's Lattice Theorem** (`GL_d(ℝ)` form): for any nonsingular matrix
$A \in \mathrm{GL}_d(\mathbb{R})$ (`hA : A.det ≠ 0`) and any $\Omega \subseteq \mathbb{R}^d$,
$\Omega$ tiles $\mathbb{R}^d$ by translations along $A \mathbb{Z}^d$ if and only if the dual
lattice $A^{-\mathsf{T}} \mathbb{Z}^d$ is an exponential orthogonal basis of $L^2(\Omega)$. -/
theorem isTranslationalTileWith_matrixLattice_iff_isExponentialOrthogonalBasis_dual
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsTranslationalTileWith Ω (matrixLattice A) ↔
      IsExponentialOrthogonalBasis Ω (dualMatrixLattice A) := by
  rw [matrixLattice_eq_image_toEuclideanCLE hA,
    dualMatrixLattice_eq_image_adjoint_symm_toEuclideanCLE hA]
  exact isTranslationalTileWith_image_zLattice_iff (A.toEuclideanCLE hA) Ω

end FugledeLatticeTheorem

/-! ### 5. Positive and negative witnesses -/

section Witnesses

/-- The half-open unit cube `[0, 1)^d` tiles `ℝ^d` along `Set.range zLatticeVec`. -/
theorem isTranslationalTileWith_unitCubeIco (d : ℕ) :
    IsTranslationalTileWith (unitCubeIco d) (Set.range (zLatticeVec (d := d))) := by
  rw [← zLattice_def]
  exact isTranslationalTileWith_of_isAddFundamentalDomain (measurableSet_unitCubeIco d)
    (by simp) (by simp) (isAddFundamentalDomain_unitCubeIco d)

/-- The centered half-open unit cube `[-1/2, 1/2)^d` tiles `ℝ^d` along `Set.range zLatticeVec`. -/
theorem isTranslationalTileWith_centeredCube (d : ℕ) :
    IsTranslationalTileWith (centeredCube d) (Set.range (zLatticeVec (d := d))) := by
  rw [← zLattice_def]
  exact isTranslationalTileWith_of_isAddFundamentalDomain (measurableSet_centeredCube d)
    (by simp) (by simp) (isAddFundamentalDomain_centeredCube d)

private lemma two_smul_one_det_ne_zero :
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num

private lemma two_smul_one_image_unitCubeIco :
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) '' unitCubeIco 2 =
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Ico (0 : ℝ) 2} := by
  ext x
  simp only [Set.mem_image, mem_unitCubeIco_iff, Set.mem_Ico, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  · intro hx
    refine ⟨(1 / 2 : ℝ) • x, fun i ↦ ?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    · ext i; rw [Matrix.toEuclideanCLM_apply_apply]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, PiLp.smul_apply]
      ring

/-- Explicit characterization of the scaled lattice `(2 • 1) ℤ^2 = 2 ℤ^2`. -/
theorem matrixLattice_two_smul_one_finTwo :
    matrixLattice ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Set.range (fun k : Fin 2 → ℤ ↦ (2 : ℝ) • zLatticeVec k) := by
  ext x; simp only [mem_matrixLattice_iff, Set.mem_range]
  refine exists_congr fun k ↦ ?_
  rw [map_smul, map_one, smul_apply, one_apply_eq_self]

/-- Explicit characterization of the dual lattice `(2 • 1)^{-⊤} ℤ^2 = (1/2) ℤ^2`. -/
theorem dualMatrixLattice_two_smul_one_finTwo :
    dualMatrixLattice ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Set.range (fun k : Fin 2 → ℤ ↦ (1 / 2 : ℝ) • zLatticeVec k) := by
  have hinv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.inv_eq_right_inv <| by ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [dualMatrixLattice_def, hinv, Matrix.transpose_smul, Matrix.transpose_one]
  ext x; simp only [mem_matrixLattice_iff, Set.mem_range]
  refine exists_congr fun k ↦ ?_
  rw [map_smul, map_one, smul_apply, one_apply_eq_self]

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the dilated cube `[0, 2)^2` tiles `ℝ^2`
along the scaled lattice `2 ℤ^2` (`matrixLattice (2 • 1)`). -/
theorem isTranslationalTileWith_two_smul_unitCubeIco_finTwo :
    IsTranslationalTileWith {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Ico (0 : ℝ) 2}
      (matrixLattice ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rw [← two_smul_one_image_unitCubeIco, matrixLattice_eq_image_toEuclideanCLM]
  exact (isTranslationalTileWith_image_matrix_iff two_smul_one_det_ne_zero _ _).mpr
    (isTranslationalTileWith_unitCubeIco 2)

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the dual lattice `(1/2) ℤ^2`
(`dualMatrixLattice (2 • 1)`) is an exponential orthogonal basis of `L^2([0, 2)^2)`. -/
theorem isExponentialOrthogonalBasis_two_smul_unitCubeIco_finTwo :
    IsExponentialOrthogonalBasis {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Ico (0 : ℝ) 2}
      (dualMatrixLattice ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) :=
  (isTranslationalTileWith_matrixLattice_iff_isExponentialOrthogonalBasis_dual
    two_smul_one_det_ne_zero _).mp isTranslationalTileWith_two_smul_unitCubeIco_finTwo

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: `[0, 1)^2` fails to tile `ℝ^2` along
`2 ℤ^2` (`matrixLattice (2 • 1)`). -/
theorem not_isTranslationalTileWith_unitCubeIco_two_smul_one_finTwo :
    ¬ IsTranslationalTileWith (unitCubeIco 2)
      (matrixLattice ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro h
  let L := ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanCLE two_smul_one_det_ne_zero
  have hpull : IsTranslationalTileWith (L.symm '' unitCubeIco 2)
      (Set.range (zLatticeVec (d := 2))) := by
    rw [matrixLattice_eq_image_toEuclideanCLE two_smul_one_det_ne_zero] at h
    have h_eq : unitCubeIco 2 = L '' (L.symm '' unitCubeIco 2) := by ext x; simp
    rw [h_eq] at h
    exact (isTranslationalTileWith_image_continuousLinearEquiv_iff L _ _).mp h
  have hvol : volume (L.symm '' unitCubeIco 2) = 1 := by
    rw [(isAddFundamentalDomain_zLattice_of_isTranslationalTileWith hpull).measure_eq
      (isAddFundamentalDomain_unitCubeIco 2), volume_unitCubeIco]
  rw [Measure.addHaar_image_continuousLinearEquiv, volume_unitCubeIco, mul_one] at hvol
  have hdet_symm :
      |LinearMap.det (L.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| =
        1 / 4 := by
    have he : (L.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        L.toLinearEquiv.symm := rfl
    have hdetL : LinearMap.det (L.toLinearEquiv :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det :=
      Matrix.det_toEuclideanCLE _ two_smul_one_det_ne_zero
    rw [he, LinearEquiv.det_coe_symm, hdetL, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  rw [hdet_symm] at hvol
  have hvol' := congrArg ENNReal.toReal hvol
  norm_num at hvol'

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: `(1/2) ℤ^2` (`dualMatrixLattice (2 • 1)`)
is not an exponential orthogonal basis of `L^2([0, 1)^2)`. -/
theorem not_isExponentialOrthogonalBasis_unitCubeIco_dual_two_smul_one_finTwo :
    ¬ IsExponentialOrthogonalBasis (unitCubeIco 2)
      (dualMatrixLattice ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rw [← isTranslationalTileWith_matrixLattice_iff_isExponentialOrthogonalBasis_dual
    two_smul_one_det_ne_zero]
  exact not_isTranslationalTileWith_unitCubeIco_two_smul_one_finTwo

end Witnesses

end MeasureTheory
