module

public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Geometry.Convex.MinimalEllipsoid.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Löwner Ellipsoids and the Associated Real Hilbert Space

This module develops Euclidean ellipsoids (`Convex.IsEuclideanEllipsoid`) and minimal-volume
enclosing Euclidean ellipsoids (`Convex.IsNormedLoewnerEllipsoid`) in arbitrary
finite-dimensional real normed spaces by transporting the canonical ellipsoid and minimal
ellipsoid predicates `Convex.IsEllipsoid` (`PaperLib.Geometry.Convex.JohnUniqueness`) and
`PaperLib.Convex.IsMinimalEllipsoid` (`PaperLib.Geometry.Convex.MinimalEllipsoid.Basic`) along
affine equivalences with `EuclideanSpace ℝ (Fin d)`. Using existence, uniqueness, and
origin-symmetry from `PaperLib.Geometry.Convex.MinimalEllipsoid.Basic`, it constructs the
associated real Hilbert space $X_{\mathcal{E}} = (W, \|\cdot\|_{\mathcal{E}})$, shows
$X_{\mathcal{E}} \simeq_{li} W$ when $W$ is already Euclidean, and constructs the canonical
injective group homomorphisms $O(W, \|\cdot\|) \hookrightarrow O(X_{\mathcal{E}})$ and
$\mathrm{Isom}(W, \|\cdot\|) \hookrightarrow \mathrm{Isom}(X_{\mathcal{E}})$.

## Main declarations

- **Euclidean and Löwner ellipsoids**: `Convex.IsEuclideanEllipsoid`,
  `Convex.isEuclideanEllipsoid_def`, `Convex.isEuclideanEllipsoid_iff`,
  `Convex.IsEuclideanEllipsoid.image_affineEquiv`,
  `Convex.isEuclideanEllipsoid_image_affineEquiv_iff`,
  `Convex.isEuclideanEllipsoid_iff_isEllipsoid`, `Convex.IsNormedLoewnerEllipsoid`,
  `Convex.isNormedLoewnerEllipsoid_def`, `Convex.isNormedLoewnerEllipsoid_iff`,
  `Convex.isNormedLoewnerEllipsoid_iff_isMinimalEllipsoid`,
  `Convex.isNormedLoewnerEllipsoid_iff_minimal_volume`,
  `Convex.isNormedLoewnerEllipsoid_image_affineEquiv_iff`.
- **Existence, uniqueness, and invariance**: `Convex.existsUnique_isNormedLoewnerEllipsoid`,
  `Convex.existsUnique_loewner_closedBall`, `Convex.loewnerEllipsoid`,
  `Convex.loewnerEllipsoid_def`, `Convex.isNormedLoewnerEllipsoid_loewnerEllipsoid`,
  `Convex.eq_loewnerEllipsoid_of_isNormedLoewnerEllipsoid`,
  `Convex.closedBall_subset_loewnerEllipsoid`,
  `Convex.loewnerEllipsoid_eq_closedBall_of_innerProductSpace`,
  `Convex.image_linearIsometryEquiv_loewnerEllipsoid`.
- **The Löwner Hilbert space and isometry embeddings**: `Convex.LoewnerHilbert`,
  `Convex.LoewnerHilbert.toLoewner`, `Convex.LoewnerHilbert.toLoewner_def`,
  `Convex.LoewnerHilbert.loewnerLinearEquiv`, `Convex.LoewnerHilbert.loewnerInner`,
  `Convex.LoewnerHilbert.loewnerInner_eq_inner`,
  `Convex.LoewnerHilbert.closedBall_loewnerHilbert_eq`,
  `Convex.LoewnerHilbert.loewnerEquiv`, `Convex.LoewnerHilbert.loewnerEquiv_def`,
  `Convex.LoewnerHilbert.loewnerEuclideanIso`, `Convex.LoewnerHilbert.loewnerLinearIsometry`,
  `Convex.LoewnerHilbert.loewnerLinearIsometryHom`,
  `Convex.LoewnerHilbert.loewnerLinearIsometryHom_injective`,
  `Convex.LoewnerHilbert.loewnerAffineIsometry`, `Convex.LoewnerHilbert.loewnerAffineIsometryHom`,
  `Convex.LoewnerHilbert.loewnerAffineIsometryHom_injective`.

## References

* Eleftherios Kastis, Derek Kitson, *The Rigid Unit Mode spectrum for symmetric frameworks*,
  arXiv:2503.22457 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

/-! ### Euclidean and Löwner ellipsoids -/

section LoewnerEllipsoid

section Definitions

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private def refEuclEquiv (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : W ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
  (Module.finBasis ℝ W).equivFun.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ W)) ℝ).symm.toLinearEquiv

private def castEuclIso {m n : ℕ} (h : m = n) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    (EuclideanSpace.equiv (Fin m) ℝ).toLinearEquiv.trans
      ((LinearEquiv.funCongrLeft ℝ ℝ (finCongr h.symm)).trans
        (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv)
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    refine Finset.sum_equiv (finCongr h.symm) (by simp) fun i _ ↦ ?_
    simp [LinearEquiv.funCongrLeft_apply]

/-- A subset $S \subseteq W$ of a finite-dimensional real normed space is a Euclidean ellipsoid if
it corresponds under an affine equivalence $\mathbb{R}^d \simeq_a W$ ($d = \dim_{\mathbb{R}} W$)
to an ellipsoid in `EuclideanSpace ℝ (Fin d)` (`Convex.IsEllipsoid`). -/
def IsEuclideanEllipsoid (S : Set W) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ᵃ[ℝ] W, Convex.IsEllipsoid (e.symm '' S)

theorem isEuclideanEllipsoid_iff {S : Set W} : IsEuclideanEllipsoid S ↔
    ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ᵃ[ℝ] W,
      S = e '' Metric.closedBall 0 1 := by
  constructor
  · rintro ⟨e, f, hf⟩
    refine ⟨f.trans e, ?_⟩
    have himg : e '' (e.symm '' S) = e '' (f '' Metric.closedBall 0 1) := congrArg (e '' ·) hf
    rw [← image_comp, ← image_comp] at himg
    simpa using himg
  · rintro ⟨e, rfl⟩
    refine ⟨e, AffineEquiv.refl ℝ _, ?_⟩
    rw [← image_comp]; simp

theorem isEuclideanEllipsoid_def (S : Set W) : IsEuclideanEllipsoid S =
    ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ᵃ[ℝ] W,
      S = e '' Metric.closedBall 0 1 :=
  propext isEuclideanEllipsoid_iff

private theorem isEuclideanEllipsoid_iff_of_affineEquiv
    (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ᵃ[ℝ] W) (S : Set W) :
    IsEuclideanEllipsoid S ↔ Convex.IsEllipsoid (e.symm '' S) := by
  refine ⟨fun ⟨e', he'⟩ ↦ ?_, fun h ↦ ⟨e, h⟩⟩
  have h1 := (Convex.isEllipsoid_image_affineEquiv_iff (e'.trans e.symm) (e'.symm '' S)).2 he'
  have himg : (e'.trans e.symm) '' (e'.symm '' S) = e.symm '' S := by
    rw [← image_comp]; ext y; simp
  rwa [himg] at h1

/-- An affine equivalence between finite-dimensional real normed spaces preserves Euclidean
ellipsoids. -/
theorem IsEuclideanEllipsoid.image_affineEquiv {W' : Type*}
    [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {S : Set W} (hS : IsEuclideanEllipsoid S) (f : W ≃ᵃ[ℝ] W') :
    IsEuclideanEllipsoid (f '' S) := by
  obtain ⟨e, he⟩ := hS
  let castIso := castEuclIso (f.linear.symm.finrank_eq)
  refine ⟨(castIso.toLinearEquiv.toAffineEquiv.trans e).trans f, ?_⟩
  have himg : ((castIso.toLinearEquiv.toAffineEquiv.trans e).trans f).symm '' (f '' S) =
      castIso.symm '' (e.symm '' S) := by
    ext y
    simp only [AffineEquiv.image_symm, mem_preimage, mem_image, AffineEquiv.trans_apply,
      LinearEquiv.coe_toAffineEquiv, LinearIsometryEquiv.coe_toLinearEquiv, f.injective.eq_iff,
      exists_eq_right]
    exact ⟨fun hy ↦ ⟨castIso y, hy, by simp⟩,
      fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, castIso.apply_symm_apply]; exact hx⟩
  rw [himg]
  obtain ⟨g, hg⟩ := he
  refine ⟨castIso.toLinearEquiv.toAffineEquiv.trans
    (g.trans castIso.symm.toLinearEquiv.toAffineEquiv), ?_⟩
  rw [hg, ← image_comp]
  ext y; simp only [mem_image, Function.comp_apply, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨castIso.symm x, by simpa [castIso.symm.norm_map] using hx, ?_⟩
    simp
  · rintro ⟨x, hx, rfl⟩
    refine ⟨castIso x, by simpa [castIso.norm_map] using hx, ?_⟩
    simp

@[simp, grind =] theorem isEuclideanEllipsoid_image_affineEquiv_iff {W' : Type*}
    [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (f : W ≃ᵃ[ℝ] W') (S : Set W) : IsEuclideanEllipsoid (f '' S) ↔ IsEuclideanEllipsoid S :=
  ⟨fun h ↦ by
    have hback := h.image_affineEquiv f.symm
    rwa [← image_comp, show (⇑f.symm ∘ ⇑f) = id by ext x; simp, image_id] at hback,
    fun h ↦ h.image_affineEquiv f⟩

/-- In a finite-dimensional real inner product space, Euclidean ellipsoids coincide with
`Convex.IsEllipsoid`. -/
theorem isEuclideanEllipsoid_iff_isEllipsoid {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} :
    IsEuclideanEllipsoid S ↔ Convex.IsEllipsoid S := by
  rw [isEuclideanEllipsoid_iff]
  let U := (stdOrthonormalBasis ℝ E).repr.symm
  have hU_ball : U '' Metric.closedBall 0 1 = Metric.closedBall (0 : E) 1 := by
    ext y; simp only [mem_image, mem_closedBall_zero_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, U.norm_map]; exact hx,
      fun hy ↦ ⟨U.symm y, by simpa [U.symm.norm_map] using hy, U.apply_symm_apply y⟩⟩
  have hU_ball' : U.symm '' Metric.closedBall (0 : E) 1 = Metric.closedBall 0 1 := by
    rw [← hU_ball, ← image_comp]; simp
  exact ⟨fun ⟨e, hS⟩ ↦ ⟨U.symm.toLinearEquiv.toAffineEquiv.trans e, by
      rw [hS, ← hU_ball', ← image_comp]; rfl⟩,
    fun ⟨e, hS⟩ ↦ ⟨U.toLinearEquiv.toAffineEquiv.trans e, by
      rw [hS, ← hU_ball, ← image_comp]; rfl⟩⟩

/-- A subset $S \subseteq W$ is a Löwner ellipsoid of $K \subseteq W$ if under an affine
equivalence $\mathbb{R}^d \simeq_a W$ ($d = \dim_{\mathbb{R}} W$) it corresponds to a minimal
circumscribed ellipsoid (`PaperLib.Convex.IsMinimalEllipsoid`) in `EuclideanSpace ℝ (Fin d)`. -/
def IsNormedLoewnerEllipsoid (K S : Set W) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ᵃ[ℝ] W,
    PaperLib.Convex.IsMinimalEllipsoid (e.symm '' K) (e.symm '' S)

private theorem isNormedLoewnerEllipsoid_iff_of_affineEquiv
    (e : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ᵃ[ℝ] W) (K S : Set W) :
    IsNormedLoewnerEllipsoid K S ↔
      PaperLib.Convex.IsMinimalEllipsoid (e.symm '' K) (e.symm '' S) := by
  refine ⟨fun ⟨e', he'⟩ ↦ ?_, fun h ↦ ⟨e, h⟩⟩
  have h1 := he'.image_affineEquiv (e'.trans e.symm)
  have himgK : (e'.trans e.symm) '' (e'.symm '' K) = e.symm '' K := by
    rw [← image_comp]; ext y; simp
  have himgS : (e'.trans e.symm) '' (e'.symm '' S) = e.symm '' S := by
    rw [← image_comp]; ext y; simp
  rwa [himgK, himgS] at h1

/-- In a finite-dimensional real inner product space, `IsNormedLoewnerEllipsoid` coincides with
the canonical `PaperLib.Convex.IsMinimalEllipsoid`. -/
theorem isNormedLoewnerEllipsoid_iff_isMinimalEllipsoid {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K S : Set E} :
    IsNormedLoewnerEllipsoid K S ↔ PaperLib.Convex.IsMinimalEllipsoid K S := by
  let U := (stdOrthonormalBasis ℝ E).repr.symm
  rw [isNormedLoewnerEllipsoid_iff_of_affineEquiv U.toLinearEquiv.toAffineEquiv]
  exact PaperLib.Convex.isMinimalEllipsoid_map_linearIsometryEquiv_iff U.symm K S

private theorem isEuclideanEllipsoid_isCompact {S : Set W}
    (hS : IsEuclideanEllipsoid S) : IsCompact S := by
  obtain ⟨e, rfl⟩ := isEuclideanEllipsoid_iff.1 hS
  exact (isCompact_closedBall _ _).image e.toContinuousAffineEquiv.continuous

/-- For any fixed Borel additive Haar measure on $W$, `IsNormedLoewnerEllipsoid K S` is equivalent
to minimality of `μ.real`-volume among Euclidean ellipsoids containing $K$. -/
theorem isNormedLoewnerEllipsoid_iff_minimal_volume [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure] (K S : Set W) :
    IsNormedLoewnerEllipsoid K S ↔ IsEuclideanEllipsoid S ∧ K ⊆ S ∧
      ∀ S' : Set W, IsEuclideanEllipsoid S' → K ⊆ S' → μ.real S ≤ μ.real S' := by
  let f₀ := refEuclEquiv W
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ᵃ[ℝ] W := f₀.symm.toAffineEquiv
  let ν : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) := μ.map f₀
  have hν : ν.IsAddHaarMeasure := Measure.MapLinearEquiv.isAddHaarMeasure μ f₀
  have hmeas (T : Set W) (hT : MeasurableSet T) : ν.real (e.symm '' T) = μ.real T := by
    have hf₀_meas : Measurable (⇑f₀) := f₀.toContinuousLinearEquiv.continuous.measurable
    have himg : MeasurableSet (f₀ '' T) :=
      (f₀.toContinuousLinearEquiv.toHomeomorph.isClosedEmbedding.measurableEmbedding
        |>.measurableSet_image).2 hT
    change (Measure.map (⇑f₀) μ (f₀ '' T)).toReal = μ.real T
    rw [Measure.map_apply hf₀_meas himg, Set.preimage_image_eq T f₀.injective, ← measureReal_def]
  rw [isNormedLoewnerEllipsoid_iff_of_affineEquiv e,
    PaperLib.Convex.isMinimalEllipsoid_iff_minimal_volume ν,
    ← isEuclideanEllipsoid_iff_of_affineEquiv e, Set.image_subset_image_iff e.symm.injective]
  refine and_congr_right fun hS ↦ and_congr_right fun _ ↦ ⟨fun hmin S' hS' hKS' ↦ ?_,
    fun hmin T' hT' hKT' ↦ ?_⟩
  · have hle := hmin (e.symm '' S') ((isEuclideanEllipsoid_iff_of_affineEquiv e S').1 hS')
      (image_mono hKS')
    rwa [hmeas S (isEuclideanEllipsoid_isCompact hS).isClosed.measurableSet,
      hmeas S' (isEuclideanEllipsoid_isCompact hS').isClosed.measurableSet] at hle
  · let S' : Set W := e '' T'
    have hS'T' : e.symm '' S' = T' := by dsimp only [S']; rw [← image_comp]; simp
    have hS' : IsEuclideanEllipsoid S' :=
      (isEuclideanEllipsoid_iff_of_affineEquiv e S').2 (hS'T' ▸ hT')
    have hKS' : K ⊆ S' := (Set.image_subset_image_iff e.symm.injective).1 (hS'T'.symm ▸ hKT')
    have hle := hmin S' hS' hKS'
    rwa [← hmeas S (isEuclideanEllipsoid_isCompact hS).isClosed.measurableSet,
      ← hmeas S' (isEuclideanEllipsoid_isCompact hS').isClosed.measurableSet, hS'T'] at hle

theorem isNormedLoewnerEllipsoid_iff {K S : Set W} : IsNormedLoewnerEllipsoid K S ↔
    IsEuclideanEllipsoid S ∧ K ⊆ S ∧
      ∀ [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure],
        ∀ S' : Set W, IsEuclideanEllipsoid S' → K ⊆ S' → μ.real S ≤ μ.real S' := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := h
    have : FiniteDimensional ℝ W := Module.Finite.equiv e.linear
    refine ⟨⟨e, he.isEllipsoid⟩, (Set.image_subset_image_iff e.symm.injective).1 he.subset,
      fun {_} {_} μ _ S' hS' hKS' ↦ ?_⟩
    exact ((isNormedLoewnerEllipsoid_iff_minimal_volume μ K S).1 ⟨e, he⟩).2.2 S' hS' hKS'
  · rintro ⟨hS, hKS, hmin⟩
    obtain ⟨e, he⟩ := hS
    have : FiniteDimensional ℝ W := Module.Finite.equiv e.linear
    let mW : MeasurableSpace W := borel W; let bW : BorelSpace W := ⟨rfl⟩
    let μ : Measure W := (Module.finBasis ℝ W).addHaar
    have hμ : μ.IsAddHaarMeasure := isAddHaarMeasure_basis_addHaar (Module.finBasis ℝ W)
    exact (isNormedLoewnerEllipsoid_iff_minimal_volume μ K S).2 ⟨⟨e, he⟩, hKS, hmin μ⟩

theorem isNormedLoewnerEllipsoid_def (K S : Set W) : IsNormedLoewnerEllipsoid K S =
    (IsEuclideanEllipsoid S ∧ K ⊆ S ∧
      ∀ [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure],
        ∀ S' : Set W, IsEuclideanEllipsoid S' → K ⊆ S' → μ.real S ≤ μ.real S') :=
  propext isNormedLoewnerEllipsoid_iff

/-- Affine equivalences preserve Löwner ellipsoids. -/
@[simp, grind =] theorem isNormedLoewnerEllipsoid_image_affineEquiv_iff {W' : Type*}
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W]
    (f : W ≃ᵃ[ℝ] W') (K S : Set W) :
    IsNormedLoewnerEllipsoid (f '' K) (f '' S) ↔ IsNormedLoewnerEllipsoid K S := by
  let e := (refEuclEquiv W).symm.toAffineEquiv
  let castIso := castEuclIso (f.linear.symm.finrank_eq)
  let e' : EuclideanSpace ℝ (Fin (Module.finrank ℝ W')) ≃ᵃ[ℝ] W' :=
    (castIso.toLinearEquiv.toAffineEquiv.trans e).trans f
  have himg (T : Set W) : e'.symm '' (f '' T) = castIso.symm '' (e.symm '' T) := by
    ext y
    simp only [e', AffineEquiv.image_symm, mem_preimage, mem_image, AffineEquiv.trans_apply,
      LinearEquiv.coe_toAffineEquiv, LinearIsometryEquiv.coe_toLinearEquiv, f.injective.eq_iff,
      exists_eq_right]
    exact ⟨fun hy ↦ ⟨castIso y, hy, by simp⟩,
      fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, castIso.apply_symm_apply]; exact hx⟩
  rw [isNormedLoewnerEllipsoid_iff_of_affineEquiv e',
    isNormedLoewnerEllipsoid_iff_of_affineEquiv e, himg K, himg S]
  exact PaperLib.Convex.isMinimalEllipsoid_map_linearIsometryEquiv_iff castIso.symm _ _

end Definitions

section LoewnerSpace

/-- **Existence and uniqueness of the Löwner ellipsoid.** Every centrally symmetric compact convex
body $K \subseteq W$ with nonempty interior in a finite-dimensional real normed space $W$ admits a
unique minimal-volume Euclidean ellipsoid containing $K$. -/
theorem existsUnique_isNormedLoewnerEllipsoid {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {K : Set W}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_int : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    ∃! S : Set W, IsNormedLoewnerEllipsoid K S := by
  let _ := hK_conv; let _ := hK_symm
  let e₀ := refEuclEquiv W; let h := e₀.toContinuousLinearEquiv.toHomeomorph
  have hint : (interior (e₀ '' K)).Nonempty := by
    change (interior (h '' K)).Nonempty; rw [← h.image_interior]
    obtain ⟨x₀, hx₀⟩ := hK_int; exact ⟨h x₀, mem_image_of_mem h hx₀⟩
  obtain ⟨S₀, hS₀, hS₀_uniq⟩ :=
    PaperLib.Convex.existsUnique_isMinimalEllipsoid_of_isCompact (hK_comp.image h.continuous) hint
  refine ⟨e₀.symm '' S₀, ?_, fun S' hS' ↦ ?_⟩
  · dsimp only
    rw [isNormedLoewnerEllipsoid_iff_of_affineEquiv e₀.symm.toAffineEquiv]
    have hS₀_img : e₀.symm.toAffineEquiv.symm '' (e₀.symm '' S₀) = S₀ := by
      change e₀ '' (e₀.symm '' S₀) = S₀; rw [← image_comp]; simp
    rw [hS₀_img]; exact hS₀
  · have hS'₀ : PaperLib.Convex.IsMinimalEllipsoid (e₀ '' K) (e₀ '' S') :=
      (isNormedLoewnerEllipsoid_iff_of_affineEquiv e₀.symm.toAffineEquiv K S').1 hS'
    have heq := hS₀_uniq (e₀ '' S') hS'₀
    calc S' = e₀.symm '' (e₀ '' S') := by rw [← image_comp]; simp
      _ = e₀.symm '' S₀ := by rw [heq]

/-- The closed unit ball of a finite-dimensional real normed space admits a unique Löwner
ellipsoid. -/
theorem existsUnique_loewner_closedBall (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ∃! S : Set W, IsNormedLoewnerEllipsoid (Metric.closedBall (0 : W) 1) S :=
  existsUnique_isNormedLoewnerEllipsoid (convex_closedBall (0 : W) 1)
    (isCompact_closedBall (0 : W) 1)
    ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self one_pos⟩⟩
    fun x hx ↦ by simpa [mem_closedBall_zero_iff] using hx

/-- The unique Löwner ellipsoid $\mathcal{E}$ containing the closed unit ball
$\overline{B}(0, 1) \subseteq W$ of a finite-dimensional real normed space $W$. -/
def loewnerEllipsoid (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Set W := Classical.choose (existsUnique_loewner_closedBall W)

theorem loewnerEllipsoid_def (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] :
    loewnerEllipsoid W = Classical.choose (existsUnique_loewner_closedBall W) := by rfl

theorem isNormedLoewnerEllipsoid_loewnerEllipsoid (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] :
    IsNormedLoewnerEllipsoid (Metric.closedBall (0 : W) 1) (loewnerEllipsoid W) :=
  (Classical.choose_spec (existsUnique_loewner_closedBall W)).1

theorem eq_loewnerEllipsoid_of_isNormedLoewnerEllipsoid {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {S : Set W}
    (hS : IsNormedLoewnerEllipsoid (Metric.closedBall (0 : W) 1) S) : S = loewnerEllipsoid W :=
  (Classical.choose_spec (existsUnique_loewner_closedBall W)).2 S hS

theorem closedBall_subset_loewnerEllipsoid (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Metric.closedBall (0 : W) 1 ⊆ loewnerEllipsoid W :=
  (isNormedLoewnerEllipsoid_iff.1 (isNormedLoewnerEllipsoid_loewnerEllipsoid W)).2.1

/-- When $W$ is already a finite-dimensional real inner product space, its Löwner ellipsoid is
the closed unit ball $\overline{B}(0, 1)$ itself. -/
theorem loewnerEllipsoid_eq_closedBall_of_innerProductSpace (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    loewnerEllipsoid E = Metric.closedBall (0 : E) 1 :=
  (eq_loewnerEllipsoid_of_isNormedLoewnerEllipsoid
    (isNormedLoewnerEllipsoid_iff_isMinimalEllipsoid.2
      PaperLib.Convex.isMinimalEllipsoid_closedBall_one)).symm

/-- Every linear isometric equivalence of $W$ preserves the Löwner ellipsoid of its unit ball. -/
theorem image_linearIsometryEquiv_loewnerEllipsoid {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (L : W ≃ₗᵢ[ℝ] W) :
    L '' loewnerEllipsoid W = loewnerEllipsoid W := by
  apply eq_loewnerEllipsoid_of_isNormedLoewnerEllipsoid
  have hL_ball : L '' Metric.closedBall (0 : W) 1 = Metric.closedBall (0 : W) 1 := by
    ext y; simp only [mem_image, mem_closedBall_zero_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, L.norm_map]; exact hx,
      fun hy ↦ ⟨L.symm y, by simpa [L.symm.norm_map] using hy, L.apply_symm_apply y⟩⟩
  rw [← hL_ball]
  exact (isNormedLoewnerEllipsoid_image_affineEquiv_iff L.toLinearEquiv.toAffineEquiv _ _).2
    (isNormedLoewnerEllipsoid_loewnerEllipsoid W)

private theorem loewnerEllipsoid_posOp_spec (W : Type*)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ∃ P : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ W)),
      P.IsSymmetric ∧ (∀ x ≠ 0, 0 < ⟪x, P x⟫_ℝ) ∧
        refEuclEquiv W '' loewnerEllipsoid W = {x | ⟪x, P x⟫_ℝ ≤ 1} := by
  let e₀ := refEuclEquiv W
  have hmin : PaperLib.Convex.IsMinimalEllipsoid
      (e₀ '' Metric.closedBall (0 : W) 1) (e₀ '' loewnerEllipsoid W) :=
    (isNormedLoewnerEllipsoid_iff_of_affineEquiv e₀.symm.toAffineEquiv _ _).1
      (isNormedLoewnerEllipsoid_loewnerEllipsoid W)
  have hsym : -(e₀ '' Metric.closedBall (0 : W) 1) = e₀ '' Metric.closedBall (0 : W) 1 := by
    ext y; simp only [Set.mem_neg, mem_image, mem_closedBall_zero_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨-x, by simpa using hx, by rw [map_neg, hxy, neg_neg]⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨-x, by simpa using hx, by rw [map_neg, hxy]⟩⟩
  obtain ⟨A, hA⟩ := hmin.exists_linearEquiv_of_neg_eq hsym
  obtain ⟨P, hP, -⟩ := Convex.IsEllipsoid.eq_setOf_inner_le_one A hA; exact ⟨P, hP⟩

private def loewnerPosOp (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
  Classical.choose (loewnerEllipsoid_posOp_spec W)

private theorem loewnerPosOp_isSymmetric (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : (loewnerPosOp W).IsSymmetric :=
  (Classical.choose_spec (loewnerEllipsoid_posOp_spec W)).1

private theorem loewnerPosOp_pos (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {x : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))} (hx : x ≠ 0) :
    0 < ⟪x, loewnerPosOp W x⟫_ℝ := (Classical.choose_spec (loewnerEllipsoid_posOp_spec W)).2.1 x hx

private theorem image_loewnerEllipsoid_eq_setOf_inner (W : Type*)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    refEuclEquiv W '' loewnerEllipsoid W = {x | ⟪x, loewnerPosOp W x⟫_ℝ ≤ 1} :=
  (Classical.choose_spec (loewnerEllipsoid_posOp_spec W)).2.2

/-- Type wrapper equipping a finite-dimensional real normed space $W$ with the Hilbert-space
structure $X_{\mathcal{E}} = (W, \|\cdot\|_{\mathcal{E}})$ whose closed unit ball is the
unique Löwner ellipsoid $\mathcal{E}$ of the closed unit ball of $W$. -/
@[ext]
structure LoewnerHilbert (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] where
  /-- Unwrap an element of `LoewnerHilbert W` back to the ambient normed space `W`. -/
  ofLoewner : W

namespace LoewnerHilbert

/-- Wrap a vector of $W$ as an element of $X_{\mathcal{E}} = \mathrm{LoewnerHilbert}\ W$. -/
def toLoewner (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (x : W) : LoewnerHilbert W := ⟨x⟩

theorem toLoewner_def (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (x : W) : toLoewner W x = ⟨x⟩ := by rfl

section AlgebraicInstances

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

@[simp, grind =] theorem ofLoewner_toLoewner (x : W) : (toLoewner W x).ofLoewner = x := by rfl

@[simp, grind =] theorem toLoewner_ofLoewner (x : LoewnerHilbert W) :
    toLoewner W x.ofLoewner = x := by rfl

instance instAddCommGroup : AddCommGroup (LoewnerHilbert W) where
  zero := ⟨0⟩; add x y := ⟨x.ofLoewner + y.ofLoewner⟩; neg x := ⟨-x.ofLoewner⟩
  sub x y := ⟨x.ofLoewner - y.ofLoewner⟩; nsmul n x := ⟨n • x.ofLoewner⟩
  zsmul n x := ⟨n • x.ofLoewner⟩
  add_assoc _ _ _ := LoewnerHilbert.ext (add_assoc _ _ _)
  zero_add _ := LoewnerHilbert.ext (zero_add _); add_zero _ := LoewnerHilbert.ext (add_zero _)
  nsmul_zero _ := LoewnerHilbert.ext (zero_nsmul _)
  nsmul_succ n _ := LoewnerHilbert.ext (succ_nsmul _ n)
  zsmul_zero' _ := LoewnerHilbert.ext (zero_zsmul _)
  zsmul_succ' n _ := LoewnerHilbert.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := LoewnerHilbert.ext (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := LoewnerHilbert.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := LoewnerHilbert.ext (neg_add_cancel _)
  add_comm _ _ := LoewnerHilbert.ext (add_comm _ _)

instance instModule : Module ℝ (LoewnerHilbert W) where
  smul r x := ⟨r • x.ofLoewner⟩; one_smul _ := LoewnerHilbert.ext (one_smul ℝ _)
  mul_smul a b _ := LoewnerHilbert.ext (mul_smul a b _)
  smul_zero a := LoewnerHilbert.ext (smul_zero a)
  smul_add a _ _ := LoewnerHilbert.ext (smul_add a _ _)
  add_smul a b _ := LoewnerHilbert.ext (add_smul a b _)
  zero_smul _ := LoewnerHilbert.ext (zero_smul ℝ _)

@[simp, grind =] theorem ofLoewner_zero : (0 : LoewnerHilbert W).ofLoewner = 0 := rfl

@[simp, grind =] theorem ofLoewner_add (x y : LoewnerHilbert W) :
    (x + y).ofLoewner = x.ofLoewner + y.ofLoewner := rfl

@[simp, grind =] theorem ofLoewner_neg (x : LoewnerHilbert W) : (-x).ofLoewner = -x.ofLoewner := rfl

@[simp, grind =] theorem ofLoewner_sub (x y : LoewnerHilbert W) :
    (x - y).ofLoewner = x.ofLoewner - y.ofLoewner := rfl

@[simp, grind =] theorem ofLoewner_smul (r : ℝ) (x : LoewnerHilbert W) :
    (r • x).ofLoewner = r • x.ofLoewner := rfl

@[simp, grind =] theorem toLoewner_zero : toLoewner W 0 = 0 := by rfl

@[simp, grind =] theorem toLoewner_add (x y : W) :
    toLoewner W (x + y) = toLoewner W x + toLoewner W y := by rfl

@[simp, grind =] theorem toLoewner_neg (x : W) : toLoewner W (-x) = -toLoewner W x := by rfl

@[simp, grind =] theorem toLoewner_sub (x y : W) :
    toLoewner W (x - y) = toLoewner W x - toLoewner W y := by rfl

@[simp, grind =] theorem toLoewner_smul (r : ℝ) (x : W) :
    toLoewner W (r • x) = r • toLoewner W x := by rfl

end AlgebraicInstances

/-- Canonical $\mathbb{R}$-linear equivalence $\mathrm{LoewnerHilbert}\ W \simeq_l W$. -/
def loewnerLinearEquiv (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : LoewnerHilbert W ≃ₗ[ℝ] W where
  toFun := ofLoewner; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := toLoewner W; left_inv _ := rfl; right_inv _ := rfl

section NormedInstances

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Real inner product pairing on `LoewnerHilbert W` induced by the Löwner ellipsoid. -/
def loewnerInner (x y : LoewnerHilbert W) : ℝ :=
  ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W y.ofLoewner)⟫_ℝ

instance instInner : Inner ℝ (LoewnerHilbert W) where
  inner := loewnerInner

/-- `loewnerInner` is the inner product of `LoewnerHilbert W`. -/
theorem loewnerInner_eq_inner (x y : LoewnerHilbert W) :
    loewnerInner x y = ⟪x, y⟫_ℝ := rfl

@[instance_reducible]
private def loewnerCore : InnerProductSpace.Core ℝ (LoewnerHilbert W) where
  toInner := instInner
  conj_inner_symm x y := by
    change ⟪refEuclEquiv W y.ofLoewner, loewnerPosOp W (refEuclEquiv W x.ofLoewner)⟫_ℝ =
      ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W y.ofLoewner)⟫_ℝ
    rw [← loewnerPosOp_isSymmetric W, real_inner_comm]
  re_inner_nonneg x := by
    change 0 ≤ ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W x.ofLoewner)⟫_ℝ
    by_cases hx : x = 0
    · simp [hx]
    · exact (loewnerPosOp_pos W fun h0 ↦
        hx (LoewnerHilbert.ext ((refEuclEquiv W).injective (by simpa using h0)))).le
  definite x hx := by
    change ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W x.ofLoewner)⟫_ℝ = 0 at hx
    by_contra hne
    exact (loewnerPosOp_pos W fun h0 ↦
      hne (LoewnerHilbert.ext ((refEuclEquiv W).injective (by simpa using h0)))).ne' hx
  add_left x y z := by
    change ⟪refEuclEquiv W (x.ofLoewner + y.ofLoewner),
        loewnerPosOp W (refEuclEquiv W z.ofLoewner)⟫_ℝ =
      ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W z.ofLoewner)⟫_ℝ +
        ⟪refEuclEquiv W y.ofLoewner, loewnerPosOp W (refEuclEquiv W z.ofLoewner)⟫_ℝ
    rw [map_add, inner_add_left]
  smul_left x y r := by
    change ⟪refEuclEquiv W (r • x.ofLoewner), loewnerPosOp W (refEuclEquiv W y.ofLoewner)⟫_ℝ =
      r * ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W y.ofLoewner)⟫_ℝ
    rw [map_smul, real_inner_smul_left]

instance instNormedAddCommGroup : NormedAddCommGroup (LoewnerHilbert W) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (LoewnerHilbert W) _ _ _
    { toInner := instInner
      conj_inner_symm := fun x y ↦ by exact (loewnerCore (W := W)).conj_inner_symm x y
      re_inner_nonneg := fun x ↦ by exact (loewnerCore (W := W)).re_inner_nonneg x
      definite := fun x hx ↦ by exact (loewnerCore (W := W)).definite x hx
      add_left := fun x y z ↦ by exact (loewnerCore (W := W)).add_left x y z
      smul_left := fun x y r ↦ by exact (loewnerCore (W := W)).smul_left x y r }

instance instInnerProductSpace : InnerProductSpace ℝ (LoewnerHilbert W) :=
  InnerProductSpace.ofCore
    ({ toInner := instInner
       conj_inner_symm := fun x y ↦ by exact (loewnerCore (W := W)).conj_inner_symm x y
       re_inner_nonneg := fun x ↦ by exact (loewnerCore (W := W)).re_inner_nonneg x
       definite := fun x hx ↦ by exact (loewnerCore (W := W)).definite x hx
       add_left := fun x y z ↦ by exact (loewnerCore (W := W)).add_left x y z
       smul_left := fun x y r ↦ by exact (loewnerCore (W := W)).smul_left x y r } :
      InnerProductSpace.Core ℝ (LoewnerHilbert W)).toCore

@[simp, grind =] theorem loewnerLinearEquiv_apply (x : LoewnerHilbert W) :
    loewnerLinearEquiv W x = x.ofLoewner := by rfl

@[simp, grind =] theorem loewnerLinearEquiv_symm_apply (x : W) :
    (loewnerLinearEquiv W).symm x = toLoewner W x := by rfl

instance instModuleFinite : Module.Finite ℝ (LoewnerHilbert W) :=
  Module.Finite.equiv (loewnerLinearEquiv W).symm

instance instNontrivial [Nontrivial W] : Nontrivial (LoewnerHilbert W) :=
  (loewnerLinearEquiv W).symm.injective.nontrivial

@[simp] theorem finrank_eq : Module.finrank ℝ (LoewnerHilbert W) = Module.finrank ℝ W :=
  (loewnerLinearEquiv W).finrank_eq

/-- The closed unit ball of `LoewnerHilbert W` corresponds via `ofLoewner` to the Löwner ellipsoid
`loewnerEllipsoid W`. -/
@[grind =] theorem mem_closedBall_loewnerHilbert_iff {x : LoewnerHilbert W} :
    x ∈ Metric.closedBall (0 : LoewnerHilbert W) 1 ↔ x.ofLoewner ∈ loewnerEllipsoid W := by
  rw [mem_closedBall_zero_iff, show ‖x‖ ≤ 1 ↔ ⟪x, x⟫_ℝ ≤ 1 by
    rw [real_inner_self_eq_norm_sq, sq_le_one_iff_abs_le_one, abs_of_nonneg (norm_nonneg x)]]
  change ⟪refEuclEquiv W x.ofLoewner, loewnerPosOp W (refEuclEquiv W x.ofLoewner)⟫_ℝ ≤ 1 ↔ _
  have himg := image_loewnerEllipsoid_eq_setOf_inner W
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmem : refEuclEquiv W x.ofLoewner ∈ refEuclEquiv W '' loewnerEllipsoid W := by
      rw [himg]; exact hx
    obtain ⟨y, hy, hyx⟩ := hmem; rwa [← (refEuclEquiv W).injective hyx]
  · change refEuclEquiv W x.ofLoewner ∈ {z | ⟪z, loewnerPosOp W z⟫_ℝ ≤ 1}
    rw [← himg]; exact ⟨x.ofLoewner, hx, rfl⟩

theorem closedBall_loewnerHilbert_eq :
    Metric.closedBall (0 : LoewnerHilbert W) 1 = ofLoewner ⁻¹' loewnerEllipsoid W :=
  Set.ext fun _ ↦ mem_closedBall_loewnerHilbert_iff

end NormedInstances

/-- Canonical continuous linear equivalence $\mathrm{LoewnerHilbert}\ W \simeq_L W$. -/
def loewnerEquiv (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : LoewnerHilbert W ≃L[ℝ] W where
  toLinearEquiv := loewnerLinearEquiv W
  continuous_toFun := (loewnerLinearEquiv W).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := (loewnerLinearEquiv W).symm.toLinearMap.continuous_of_finiteDimensional

theorem loewnerEquiv_def (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (x : LoewnerHilbert W) : loewnerEquiv W x = x.ofLoewner := by rfl

section Isometries

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

@[simp, grind =] theorem loewnerEquiv_apply (x : LoewnerHilbert W) :
    loewnerEquiv W x = x.ofLoewner := by rfl

@[simp, grind =] theorem loewnerEquiv_symm_apply (x : W) :
    (loewnerEquiv W).symm x = toLoewner W x := by rfl

private theorem norm_eq_of_ball_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → (a ≤ t ↔ b ≤ t)) : a = b :=
  le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ (h (b + ε) (by linarith)).2 (by linarith))
    (le_of_forall_pos_le_add fun ε hε ↦ (h (a + ε) (by linarith)).1 (by linarith))

private theorem norm_le_iff_inv_smul_mem_closedBall {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℝ M] (x : M) {t : ℝ} (ht : 0 < t) :
    ‖x‖ ≤ t ↔ t⁻¹ • x ∈ Metric.closedBall (0 : M) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    inv_mul_le_one₀ ht]

/-- When $W$ is already a finite-dimensional real inner product space, `LoewnerHilbert W` is
linearly isometric to $W$. -/
def loewnerEuclideanIso (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : LoewnerHilbert E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := loewnerLinearEquiv E
  norm_map' x := norm_eq_of_ball_iff (norm_nonneg _) (norm_nonneg _) fun t ht ↦ by
    change ‖x.ofLoewner‖ ≤ t ↔ ‖x‖ ≤ t
    rw [norm_le_iff_inv_smul_mem_closedBall x.ofLoewner ht,
      norm_le_iff_inv_smul_mem_closedBall x ht, mem_closedBall_loewnerHilbert_iff,
      ofLoewner_smul, loewnerEllipsoid_eq_closedBall_of_innerProductSpace]

@[simp, grind =] theorem loewnerEuclideanIso_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : LoewnerHilbert E) :
    loewnerEuclideanIso E x = x.ofLoewner := by rfl

@[simp, grind =] theorem loewnerEuclideanIso_symm_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : E) :
    (loewnerEuclideanIso E).symm x = toLoewner E x := by rfl

/-- Every linear isometry equivalence of $W$ induces a linear isometry equivalence of the
associated Löwner Hilbert space $X_{\mathcal{E}}$. -/
def loewnerLinearIsometry (L : W ≃ₗᵢ[ℝ] W) : LoewnerHilbert W ≃ₗᵢ[ℝ] LoewnerHilbert W where
  toLinearEquiv := (loewnerLinearEquiv W).trans (L.toLinearEquiv.trans (loewnerLinearEquiv W).symm)
  norm_map' x := norm_eq_of_ball_iff (norm_nonneg _) (norm_nonneg _) fun t ht ↦ by
    change ‖toLoewner W (L x.ofLoewner)‖ ≤ t ↔ ‖x‖ ≤ t
    rw [norm_le_iff_inv_smul_mem_closedBall _ ht, norm_le_iff_inv_smul_mem_closedBall x ht,
      mem_closedBall_loewnerHilbert_iff, mem_closedBall_loewnerHilbert_iff, ofLoewner_smul,
      ofLoewner_toLoewner, ofLoewner_smul, ← map_smul]
    nth_rw 1 [← image_linearIsometryEquiv_loewnerEllipsoid L]; exact L.injective.mem_set_image

@[simp, grind =] theorem loewnerLinearIsometry_apply (L : W ≃ₗᵢ[ℝ] W) (x : LoewnerHilbert W) :
    loewnerLinearIsometry L x = toLoewner W (L x.ofLoewner) := by rfl

/-- Group homomorphism $O(W, \|\cdot\|) \to O(X_{\mathcal{E}})$ sending each linear isometry
of $(W, \|\cdot\|)$ to the induced orthogonal transformation of $X_{\mathcal{E}}$. -/
def loewnerLinearIsometryHom : (W ≃ₗᵢ[ℝ] W) →* (LoewnerHilbert W ≃ₗᵢ[ℝ] LoewnerHilbert W) where
  toFun := loewnerLinearIsometry
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp

@[simp, grind =] theorem loewnerLinearIsometryHom_apply (L : W ≃ₗᵢ[ℝ] W) :
    loewnerLinearIsometryHom L = loewnerLinearIsometry L := by rfl

theorem loewnerLinearIsometryHom_injective :
    Function.Injective (loewnerLinearIsometryHom (W := W)) := fun _ _ h ↦ by
  ext x; simpa [loewnerLinearIsometryHom] using congrArg (fun f ↦ (f (toLoewner W x)).ofLoewner) h

/-- Every affine isometry equivalence of $W$ induces an affine isometry equivalence of the
associated Löwner Hilbert space $X_{\mathcal{E}}$. -/
def loewnerAffineIsometry (T : W ≃ᵃⁱ[ℝ] W) : LoewnerHilbert W ≃ᵃⁱ[ℝ] LoewnerHilbert W where
  toAffineEquiv := (loewnerLinearEquiv W).toAffineEquiv.trans
    (T.toAffineEquiv.trans (loewnerLinearEquiv W).symm.toAffineEquiv)
  norm_map x := (loewnerLinearIsometry T.linearIsometryEquiv).norm_map x

@[simp, grind =] theorem loewnerAffineIsometry_apply (T : W ≃ᵃⁱ[ℝ] W) (x : LoewnerHilbert W) :
    loewnerAffineIsometry T x = toLoewner W (T x.ofLoewner) := by rfl

@[simp, grind =] theorem loewnerAffineIsometry_symm_apply (T : W ≃ᵃⁱ[ℝ] W)
    (x : LoewnerHilbert W) : (loewnerAffineIsometry T).symm x = toLoewner W (T.symm x.ofLoewner) :=
  by rfl

@[simp, grind =] theorem loewnerAffineIsometry_linearIsometryEquiv (T : W ≃ᵃⁱ[ℝ] W) :
    (loewnerAffineIsometry T).linearIsometryEquiv =
      loewnerLinearIsometry T.linearIsometryEquiv := by ext x; rfl

/-- Group homomorphism $\mathrm{Isom}(W, \|\cdot\|) \to \mathrm{Isom}(X_{\mathcal{E}})$
embedding the affine isometry group of any finite-dimensional real normed space into the
affine isometry group of its Löwner Hilbert space. -/
def loewnerAffineIsometryHom : (W ≃ᵃⁱ[ℝ] W) →* (LoewnerHilbert W ≃ᵃⁱ[ℝ] LoewnerHilbert W) where
  toFun := loewnerAffineIsometry
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp

@[simp, grind =] theorem loewnerAffineIsometryHom_apply (T : W ≃ᵃⁱ[ℝ] W) :
    loewnerAffineIsometryHom T = loewnerAffineIsometry T := by rfl

theorem loewnerAffineIsometryHom_injective :
    Function.Injective (loewnerAffineIsometryHom (W := W)) := fun _ _ h ↦ by
  ext x; simpa using congrArg (fun f ↦ (f (toLoewner W x)).ofLoewner) h

end Isometries

end LoewnerHilbert

end LoewnerSpace

end LoewnerEllipsoid

end Convex
