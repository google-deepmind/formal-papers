module

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import PaperLib.MeasureTheory.Geometric.RieszEnergy
public import PaperLib.MeasureTheory.Integral.SphereSlice
public import PaperLib.MeasureTheory.RadialProjection.CompactVisibility
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Orthogonal-Group Hyperplane Projections and Haar Averaging Formulas

This module constructs orthogonal-group hyperplane projections `orthHyperplaneProj m Q` on
`EuclideanSpace ℝ (Fin (m + 1))` together with their dual isometric embeddings
`orthHyperplaneEmbed m Q` and unit normals `orthNormalVec m Q`, proves that pushing
`orthogonalHaarProbMeasure (m + 1)` along any unit-vector orbit yields normalized spherical surface
measure, and deduces the four Haar averaging formulas needed for radial visibility:

- **Almost-everywhere hyperplane shadow disjointness**: radial invisibility of a compact set `K₁`
  from every center in a disjoint set `F₁` forces `(ν₁.map (orthHyperplaneProj m Q))` to assign
  measure zero to `orthHyperplaneProj m Q '' K₁` for Haar-almost every `Q`.
- **Frequency hyperplane-slice radial identity**: averaging `∫⁻ η, H (orthHyperplaneEmbed m Q η)`
  over `orthogonalHaarProbMeasure (m + 1)` equals a sphere-volume ratio times
  `∫⁻ ξ, H ξ * ‖ξ‖ₑ ^ (-1 : ℝ)`.
- **Integrated Riesz `β`-energy contraction**: for `1 ≤ m` and `0 < β < m`, averaging
  `rieszEnergy β (ν.map (orthHyperplaneProj m Q))` over `Q` is bounded by `C * rieszEnergy β ν`.
- **Uniform `ε ^ m` tube lower bound**: for `0 < ε ≤ ‖z‖ ≤ R₀`, the Haar measure of
  `{Q | ‖orthHyperplaneProj m Q z‖ ≤ ε}` is bounded below by `c * ε ^ m`.

## Main declarations

- `MeasureTheory.euclideanEmbedFirst`, `MeasureTheory.orthHyperplaneProj`,
  `MeasureTheory.orthHyperplaneProj_apply`, `MeasureTheory.orthHyperplaneEmbed`,
  `MeasureTheory.orthHyperplaneEmbed_apply`, `MeasureTheory.orthSphereOrbit`,
  `MeasureTheory.orthSphereOrbit_def`, `MeasureTheory.orthNormalVec`,
  `MeasureTheory.orthNormalVec_def`: orthogonal hyperplane projections, dual embeddings, sphere
  orbits, and unit normals.
- `MeasureTheory.inner_orthHyperplaneProj_eq`, `MeasureTheory.charFun_map_orthHyperplaneProj`,
  `MeasureTheory.norm_orthHyperplaneProj_sq_add_inner_sq`,
  `MeasureTheory.map_orthSphereOrbit_orthogonalHaar`: adjoint, characteristic-function, Pythagorean,
  and Haar sphere pushforward identities.
- `MeasureTheory.ae_map_orthHyperplaneProj_image_eq_zero`,
  `MeasureTheory.lintegral_orthHyperplaneEmbed_eq`,
  `MeasureTheory.lintegral_rieszEnergy_map_orthHyperplaneProj_le`,
  `MeasureTheory.le_measure_orthHyperplaneProj_norm_le`: orthogonal-group averaging consequences.

## References

* Paige Bright, Ben Lund, Thang Pham, *On a radial projection conjecture and pinned directions
  in finite spaces*, arXiv:2311.05127 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-! ### 1. Orthogonal-group hyperplane projections and Haar sphere transitivity -/

/-- Canonical linear isometric embedding of `EuclideanSpace ℝ (Fin m)` into the first `m`
coordinates of `EuclideanSpace ℝ (Fin (m + 1))` (with `0` in the last coordinate). -/
def euclideanEmbedFirst (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toLinearMap :=
    { toFun := fun η ↦ (euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (η, 0))
      map_add' := fun η₁ η₂ ↦ by
        rw [← map_add]
        congr 1
        apply WithLp.ofLp_injective 2
        ext <;> simp
      map_smul' := fun c η ↦ by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        apply WithLp.ofLp_injective 2
        ext <;> simp }
  norm_map' := fun η ↦ by
    change ‖(euclideanSpaceSuccEquiv m).symm (WithLp.toLp 2 (η, (0 : ℝ)))‖ = ‖η‖
    rw [LinearIsometryEquiv.norm_map]
    have hsq : ‖(WithLp.toLp 2 (η, (0 : ℝ)))‖ ^ 2 = ‖η‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma euclideanEmbedFirst_castSucc (m : ℕ) (η : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    euclideanEmbedFirst m η i.castSucc = η i := by
  unfold euclideanEmbedFirst
  exact euclideanSpaceSuccEquiv_symm_apply_castSucc m (WithLp.toLp 2 (η, 0)) i

private lemma euclideanEmbedFirst_last (m : ℕ) (η : EuclideanSpace ℝ (Fin m)) :
    euclideanEmbedFirst m η (Fin.last m) = 0 := by
  unfold euclideanEmbedFirst
  exact euclideanSpaceSuccEquiv_symm_apply_last m (WithLp.toLp 2 (η, 0))

/-- Continuous linear hyperplane projection `ℝ^{m + 1} →L[ℝ] ℝ^m` associated with
`Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ`, dropping the last coordinate of
`orthToLinearIsometryEquiv Q x`. -/
def orthHyperplaneProj (m : ℕ) (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ euclideanDropLast m (orthToLinearIsometryEquiv Q x)
      map_add' := fun x y ↦ by
        ext i
        rw [map_add, euclideanDropLast_apply, PiLp.add_apply, PiLp.add_apply,
          euclideanDropLast_apply, euclideanDropLast_apply]
      map_smul' := fun c x ↦ by
        ext i
        rw [map_smul, RingHom.id_apply, euclideanDropLast_apply, PiLp.smul_apply,
          PiLp.smul_apply, euclideanDropLast_apply] }

@[simp, grind =]
lemma orthHyperplaneProj_apply (m : ℕ) (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    orthHyperplaneProj m Q x = euclideanDropLast m (orthToLinearIsometryEquiv Q x) := by
  unfold orthHyperplaneProj
  rfl

/-- Dual linear isometric embedding `ℝ^m →ₗᵢ[ℝ] ℝ^{m + 1}` associated with
`Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ`, mapping `η` to
`(orthToLinearIsometryEquiv Q).symm (euclideanEmbedFirst m η)`. -/
def orthHyperplaneEmbed (m : ℕ) (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (orthToLinearIsometryEquiv Q).symm.toLinearIsometry.comp (euclideanEmbedFirst m)

@[simp, grind =]
lemma orthHyperplaneEmbed_apply (m : ℕ) (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (η : EuclideanSpace ℝ (Fin m)) :
    orthHyperplaneEmbed m Q η =
      (orthToLinearIsometryEquiv Q).symm (euclideanEmbedFirst m η) := by
  unfold orthHyperplaneEmbed
  rfl

/-- Orbit map of a unit vector `u` on `Metric.sphere 0 1` under
`Matrix.orthogonalGroup (Fin (m + 1)) ℝ`. -/
def orthSphereOrbit {m : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨orthToLinearIsometryEquiv Q u.val, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact norm_eq_of_mem_sphere u⟩

/-- Definitional unfolding of `MeasureTheory.orthSphereOrbit`. -/
lemma orthSphereOrbit_def {m : ℕ} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    (orthSphereOrbit u Q : EuclideanSpace ℝ (Fin (m + 1))) =
      orthToLinearIsometryEquiv Q u.val := by
  unfold orthSphereOrbit
  rfl

/-- Unit normal vector `(orthToLinearIsometryEquiv Q).symm (single (Fin.last m) 1)` orthogonal to
the hyperplane parametrized by `orthHyperplaneEmbed m Q`. -/
def orthNormalVec (m : ℕ) (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  orthSphereOrbit ⟨EuclideanSpace.single (Fin.last m) 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩ Q⁻¹

/-- Definitional unfolding of `MeasureTheory.orthNormalVec`. -/
lemma orthNormalVec_def (m : ℕ) (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    (orthNormalVec m Q : EuclideanSpace ℝ (Fin (m + 1))) =
      (orthToLinearIsometryEquiv Q).symm (EuclideanSpace.single (Fin.last m) 1) := by
  unfold orthNormalVec
  rw [orthSphereOrbit_def, map_inv, LinearIsometryEquiv.coe_inv]

private lemma continuous_orthApply_uncurry (n : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      orthToLinearIsometryEquiv p.1 p.2 := by
  have heq : (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      orthToLinearIsometryEquiv p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun i : Fin n ↦
        ∑ j : Fin n, (p.1 : Matrix (Fin n) (Fin n) ℝ) i j * p.2.ofLp j) := by
    ext p i
    rw [orthToLinearIsometryEquiv_apply]
    rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hterm : ∀ j : Fin n,
      Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        (p.1 : Matrix (Fin n) (Fin n) ℝ) i j * p.2.ofLp j := fun j ↦ by
    have hM : Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        (p.1.val : Fin n → Fin n → ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have h1 : Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        (p.1 : Matrix (Fin n) (Fin n) ℝ) i j :=
      (continuous_apply j).comp ((continuous_apply i).comp hM)
    have h2 : Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        p.2.ofLp j :=
      (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    exact h1.mul h2
  fun_prop

/-- Joint continuity of `(Q, x) ↦ orthHyperplaneProj m Q x`. -/
@[continuity, fun_prop]
theorem continuous_orthHyperplaneProj_uncurry (m : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ×
      EuclideanSpace ℝ (Fin (m + 1)) ↦ orthHyperplaneProj m p.1 p.2 := by
  refine ((continuous_euclideanDropLast m).comp (continuous_orthApply_uncurry (m + 1))).congr ?_
  intro p
  exact (orthHyperplaneProj_apply m p.1 p.2).symm

/-- Joint continuity of `(Q, η) ↦ orthHyperplaneEmbed m Q η`. -/
@[continuity, fun_prop]
theorem continuous_orthHyperplaneEmbed_uncurry (m : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ×
      EuclideanSpace ℝ (Fin m) ↦ orthHyperplaneEmbed m p.1 p.2 := by
  have hc : Continuous fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ×
      EuclideanSpace ℝ (Fin m) ↦
      orthToLinearIsometryEquiv p.1⁻¹ (euclideanEmbedFirst m p.2) :=
    (continuous_orthApply_uncurry (m + 1)).comp
      ((continuous_inv.comp continuous_fst).prodMk
        ((euclideanEmbedFirst m).continuous.comp continuous_snd))
  refine hc.congr fun p ↦ ?_
  rw [orthHyperplaneEmbed_apply, map_inv, LinearIsometryEquiv.coe_inv]

@[continuity, fun_prop]
private lemma continuous_orthSphereOrbit_uncurry (m : ℕ) :
    Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ×
      Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦ orthSphereOrbit p.1 p.2 := by
  refine continuous_induced_rng.mpr ?_
  refine ((continuous_orthApply_uncurry (m + 1)).comp
    (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst))).congr fun p ↦ ?_
  exact (orthSphereOrbit_def p.1 p.2).symm

/-- Adjoint duality between `orthHyperplaneProj m Q` and `orthHyperplaneEmbed m Q`. -/
theorem inner_orthHyperplaneProj_eq (m : ℕ) (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) (η : EuclideanSpace ℝ (Fin m)) :
    ⟪orthHyperplaneProj m Q x, η⟫_ℝ = ⟪x, orthHyperplaneEmbed m Q η⟫_ℝ := by
  rw [orthHyperplaneProj_apply, orthHyperplaneEmbed_apply,
    ← LinearIsometryEquiv.inner_map_eq_flip, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_castSucc, euclideanEmbedFirst_last]
  simp only [RCLike.inner_apply, conj_trivial, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [euclideanDropLast_apply, euclideanEmbedFirst_castSucc]

/-- Characteristic function of the pushforward measure `μ.map (orthHyperplaneProj m Q)`. -/
theorem charFun_map_orthHyperplaneProj (m : ℕ) (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (η : EuclideanSpace ℝ (Fin m)) :
    charFun (μ.map (orthHyperplaneProj m Q)) η = charFun μ (orthHyperplaneEmbed m Q η) := by
  rw [charFun_apply, charFun_apply,
    integral_map (orthHyperplaneProj m Q).continuous.aemeasurable (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [inner_orthHyperplaneProj_eq]

/-- Pythagorean decomposition of `‖x‖ ^ 2` into `‖orthHyperplaneProj m Q x‖ ^ 2` and the squared
component along `orthNormalVec m Q`. -/
theorem norm_orthHyperplaneProj_sq_add_inner_sq (m : ℕ)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖orthHyperplaneProj m Q x‖ ^ 2 +
        ⟪x, (orthNormalVec m Q : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ ^ 2 =
      ‖x‖ ^ 2 := by
  have hinner : ⟪x, (orthNormalVec m Q : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ =
      (orthToLinearIsometryEquiv Q x) (Fin.last m) := by
    rw [orthNormalVec_def, ← LinearIsometryEquiv.inner_map_eq_flip, PiLp.inner_apply]
    simp
  rw [hinner, orthHyperplaneProj_apply, ← (orthToLinearIsometryEquiv Q).norm_map x,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs, euclideanDropLast_apply]

private lemma orthHyperplaneProj_sub_eq_zero_iff {m : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hxy : x ≠ y) :
    orthHyperplaneProj m Q x = orthHyperplaneProj m Q y ↔
      orthNormalVec m Q ∈ EuclideanSpace.radialProjSet y {x} ∨
        sphereAntipode (orthNormalVec m Q) ∈ EuclideanSpace.radialProjSet y {x} := by
  set z : EuclideanSpace ℝ (Fin (m + 1)) := x - y
  set u : EuclideanSpace ℝ (Fin (m + 1)) := (orthNormalVec m Q : EuclideanSpace ℝ (Fin (m + 1)))
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hu_norm : ‖u‖ = 1 := norm_eq_of_mem_sphere (orthNormalVec m Q)
  have hsub : orthHyperplaneProj m Q x = orthHyperplaneProj m Q y ↔
      orthHyperplaneProj m Q z = 0 := by
    rw [← sub_eq_zero, ← map_sub]
  rw [hsub]
  have hpyth := norm_orthHyperplaneProj_sq_add_inner_sq m Q z
  have hrem : ‖z - ⟪z, u⟫_ℝ • u‖ ^ 2 = ‖z‖ ^ 2 - ⟪z, u⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hu_norm, one_pow, mul_one]
    ring
  constructor
  · intro hzero
    have hsq0 : ‖z - ⟪z, u⟫_ℝ • u‖ ^ 2 = 0 := by
      rw [hzero, norm_zero, zero_pow two_ne_zero, zero_add] at hpyth
      linarith
    have hzu : z = ⟪z, u⟫_ℝ • u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    have habs : |⟪z, u⟫_ℝ| = ‖z‖ := by
      have hn := congrArg (‖·‖) hzu
      rwa [norm_smul, Real.norm_eq_abs, hu_norm, mul_one, eq_comm] at hn
    rcases abs_cases ⟪z, u⟫_ℝ with ⟨hpos_in, _⟩ | ⟨hneg_in, _⟩
    · left
      rw [EuclideanSpace.mem_radialProjSet_iff]
      refine ⟨x, ⟨mem_singleton x, by simpa using hxy⟩, ?_⟩
      have hc : ⟪z, u⟫_ℝ = ‖z‖ := hpos_in.symm.trans habs
      have hz_eq : z = ‖z‖ • u := hc ▸ hzu
      calc u = ‖z‖⁻¹ • (‖z‖ • u) := (inv_smul_smul₀ hz_pos.ne' u).symm
        _ = ‖z‖⁻¹ • z := congrArg (‖z‖⁻¹ • ·) hz_eq.symm
    · right
      rw [EuclideanSpace.mem_radialProjSet_iff]
      refine ⟨x, ⟨mem_singleton x, by simpa using hxy⟩, ?_⟩
      have hc : ⟪z, u⟫_ℝ = -‖z‖ := by linarith
      have hz_eq : z = ‖z‖ • (-u) := by
        rw [smul_neg, ← neg_smul, ← hc]
        exact hzu
      rw [sphereAntipode_def]
      calc -u = ‖z‖⁻¹ • (‖z‖ • (-u)) := (inv_smul_smul₀ hz_pos.ne' (-u)).symm
        _ = ‖z‖⁻¹ • z := congrArg (‖z‖⁻¹ • ·) hz_eq.symm
  · intro hor
    have hcol : u = ‖z‖⁻¹ • z ∨ -u = ‖z‖⁻¹ • z := by
      rcases hor with h1 | h2
      · rcases EuclideanSpace.mem_radialProjSet_iff.mp h1 with ⟨x', ⟨hx', _⟩, hux⟩
        rw [mem_singleton_iff.mp hx'] at hux
        exact Or.inl hux
      · rcases EuclideanSpace.mem_radialProjSet_iff.mp h2 with ⟨x', ⟨hx', _⟩, hux⟩
        rw [mem_singleton_iff.mp hx', sphereAntipode_def] at hux
        exact Or.inr hux
    have hinner_sq : ⟪z, u⟫_ℝ ^ 2 = ‖z‖ ^ 2 := by
      rcases hcol with hu_eq | hu_eq
      · rw [hu_eq, inner_smul_right, real_inner_self_eq_norm_sq]
        have hz_ne := hz_pos.ne'
        field_simp
      · have hu_eq' : u = -(‖z‖⁻¹ • z) := neg_eq_iff_eq_neg.mp hu_eq
        rw [hu_eq', inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hz_ne := hz_pos.ne'
        field_simp
    have hnorm0 : ‖orthHyperplaneProj m Q z‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

private def householderReflectMap {n : ℕ} (w z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  z - (2 * ⟪w, z⟫_ℝ / ‖w‖ ^ 2) • w

private lemma householderReflectMap_involutive {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ≠ 0) (z : EuclideanSpace ℝ (Fin n)) :
    householderReflectMap w (householderReflectMap w z) = z := by
  have hw_sq : ‖w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
  dsimp only [householderReflectMap]
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hcoeff : 2 * (⟪w, z⟫_ℝ - 2 * ⟪w, z⟫_ℝ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
      -(2 * ⟪w, z⟫_ℝ / ‖w‖ ^ 2) := by
    field_simp
    ring
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma norm_householderReflectMap {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ≠ 0) (z : EuclideanSpace ℝ (Fin n)) :
    ‖householderReflectMap w z‖ = ‖z‖ := by
  have hw_sq : ‖w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
  have hsq : ‖householderReflectMap w z‖ ^ 2 = ‖z‖ ^ 2 := by
    dsimp only [householderReflectMap]
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm z w]
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def householderLinearIsometryEquiv {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ≠ 0) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := householderReflectMap w
  map_add' := fun z₁ z₂ ↦ by
    dsimp only [householderReflectMap]
    rw [inner_add_right]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  map_smul' := fun c z ↦ by
    dsimp only [householderReflectMap]
    rw [inner_smul_right, RingHom.id_apply]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  invFun := householderReflectMap w
  left_inv := householderReflectMap_involutive hw
  right_inv := householderReflectMap_involutive hw
  norm_map' := norm_householderReflectMap hw

private lemma exists_orthGroup_map_unit {m : ℕ}
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ∃ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ, orthSphereOrbit u Q = v := by
  by_cases huv : u = v
  · subst huv
    refine ⟨1, Subtype.ext ?_⟩
    simp [orthSphereOrbit_def]
  · have ha : ‖u.val‖ = 1 := norm_eq_of_mem_sphere u
    have hb : ‖v.val‖ = 1 := norm_eq_of_mem_sphere v
    have hw_ne : u.val - v.val ≠ 0 := sub_ne_zero.mpr (fun h ↦ huv (Subtype.ext h))
    have hw_sq_ne : ‖u.val - v.val‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw_ne)).ne'
    obtain ⟨Q, hQ⟩ := orthToLinearIsometryEquiv_surjective (m + 1)
      (householderLinearIsometryEquiv hw_ne)
    refine ⟨Q, Subtype.ext ?_⟩
    rw [orthSphereOrbit_def, hQ]
    change householderReflectMap (u.val - v.val) u.val = v.val
    dsimp only [householderReflectMap]
    have hwa : 2 * ⟪u.val - v.val, u.val⟫_ℝ = ‖u.val - v.val‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, ha, hb,
        real_inner_comm v.val u.val]
      ring
    rw [hwa, div_self hw_sq_ne, one_smul, sub_sub_cancel]

/-- **Haar sphere pushforward theorem**: for every unit vector `u` in
`EuclideanSpace ℝ (Fin (m + 1))`, pushing forward `orthogonalHaarProbMeasure (m + 1)` along
`orthSphereOrbit u` yields normalized spherical surface measure on `Metric.sphere 0 1`. -/
theorem map_orthSphereOrbit_orthogonalHaar (m : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (orthogonalHaarProbMeasure (m + 1)).map (orthSphereOrbit u) =
      ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  let μH := orthogonalHaarProbMeasure (m + 1)
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  have hmeas_orb : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      Measurable (orthSphereOrbit v) := fun v ↦
    ((continuous_orthSphereOrbit_uncurry m).comp
      (continuous_const.prodMk continuous_id)).measurable
  have horb_indep : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      μH.map (orthSphereOrbit v) = μH.map (orthSphereOrbit u) := fun v ↦ by
    obtain ⟨R, rfl⟩ := exists_orthGroup_map_unit u v
    have hcomp : orthSphereOrbit (orthSphereOrbit u R) = (orthSphereOrbit u) ∘ (· * R) := by
      ext Q i
      simp [orthSphereOrbit_def, map_mul]
    have hmp : MeasurePreserving (· * R) μH μH :=
      ⟨measurable_mul_const R, MeasureTheory.map_mul_right_eq_self μH R⟩
    rw [hcomp, ← Measure.map_map (hmeas_orb u) (measurable_mul_const R), hmp.map_eq]
  have hσ_pos : σ univ ≠ 0 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin (m + 1))) := inferInstance
    intro h0
    exact Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))))
      (Measure.measure_univ_eq_zero.mp h0)
  have hσ_top : σ univ ≠ ⊤ := measure_ne_top σ univ
  ext S hS
  rw [smul_apply, smul_eq_mul]
  let oneS : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ≥0∞ := fun _ ↦ 1
  have hQ_pres : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      σ.map (fun v ↦ orthSphereOrbit v Q) = σ := fun Q ↦ by
    have heq : (fun v ↦ orthSphereOrbit v Q) =
        Subtype.map (orthToLinearIsometryEquiv Q) (fun x hx ↦ by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
          exact mem_sphere_zero_iff_norm.mp hx) := by
      ext v i
      rw [orthSphereOrbit_def]
      rfl
    rw [heq, LinearIsometryEquiv.map_toSphere,
      (orthToLinearIsometryEquiv Q).measurePreserving.map_eq]
  have hcalc : σ S = σ univ * (μH.map (orthSphereOrbit u)) S := by
    have h1 : σ S = ∫⁻ _, σ S ∂μH := by simp [μH]
    have h2 : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        σ S = ∫⁻ v, S.indicator oneS (orthSphereOrbit v Q) ∂σ := fun Q ↦ by
      have hmQ : Measurable fun v ↦ orthSphereOrbit v Q :=
        ((continuous_orthSphereOrbit_uncurry m).comp
          (continuous_id.prodMk continuous_const)).measurable
      calc σ S = (σ.map (fun v ↦ orthSphereOrbit v Q)) S := (congrArg (· S) (hQ_pres Q)).symm
        _ = ∫⁻ w, S.indicator oneS w ∂(σ.map (fun v ↦ orthSphereOrbit v Q)) :=
            (lintegral_indicator_one hS).symm
        _ = ∫⁻ v, S.indicator oneS (orthSphereOrbit v Q) ∂σ :=
            lintegral_map (measurable_const.indicator hS) hmQ
    have hmeas_joint : Measurable fun p :
        Matrix.orthogonalGroup (Fin (m + 1)) ℝ ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        S.indicator oneS (orthSphereOrbit p.2 p.1) :=
      (measurable_const.indicator hS).comp
        ((continuous_orthSphereOrbit_uncurry m).comp
          (continuous_snd.prodMk continuous_fst)).measurable
    calc σ S = ∫⁻ Q, ∫⁻ v, S.indicator oneS (orthSphereOrbit v Q) ∂σ ∂μH := by
          rw [h1]
          exact lintegral_congr h2
      _ = ∫⁻ v, ∫⁻ Q, S.indicator oneS (orthSphereOrbit v Q) ∂μH ∂σ :=
          lintegral_lintegral_swap hmeas_joint.aemeasurable
      _ = ∫⁻ v, (μH.map (orthSphereOrbit v)) S ∂σ := by
          refine lintegral_congr fun v ↦ ?_
          rw [← lintegral_map (measurable_const.indicator hS) (hmeas_orb v)]
          exact lintegral_indicator_one hS
      _ = ∫⁻ _, (μH.map (orthSphereOrbit u)) S ∂σ :=
          lintegral_congr fun v ↦ by rw [horb_indep v]
      _ = σ univ * (μH.map (orthSphereOrbit u)) S := by
          rw [lintegral_const, mul_comm]
  rw [hcalc, ← mul_assoc, ENNReal.inv_mul_cancel hσ_pos hσ_top, one_mul]

private lemma map_orthSphereOrbit_inv_orthogonalHaar (m : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    (orthogonalHaarProbMeasure (m + 1)).map (fun Q ↦ orthSphereOrbit u Q⁻¹) =
      ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  let μH := orthogonalHaarProbMeasure (m + 1)
  have hmeas_orb : Measurable (orthSphereOrbit u) :=
    ((continuous_orthSphereOrbit_uncurry m).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hcomp : (fun Q ↦ orthSphereOrbit u Q⁻¹) = (orthSphereOrbit u) ∘ Inv.inv := rfl
  rw [hcomp, ← Measure.map_map hmeas_orb measurable_inv, ← Measure.inv_def, Measure.inv_eq_self,
    map_orthSphereOrbit_orthogonalHaar m u]

/-! ### 2. Four orthogonal-group averaging consequences -/

/-- **Almost-everywhere hyperplane shadow disjointness from radial invisibility**: if `K₁` is
compact, `Disjoint K₁ F₁`, `ν₁ F₁ᶜ = 0`, and
`(volume : Measure _).toSphere (radialProjSet y K₁) = 0` for every `y ∈ F₁`, then for
`(orthogonalHaarProbMeasure (m + 1))`-almost every `Q`,
`(ν₁.map (orthHyperplaneProj m Q)) (orthHyperplaneProj m Q '' K₁) = 0`. -/
theorem ae_map_orthHyperplaneProj_image_eq_zero {m : ℕ}
    {K₁ F₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK₁ : IsCompact K₁)
    (hdisj : Disjoint K₁ F₁) {ν₁ : Measure (EuclideanSpace ℝ (Fin (m + 1)))}
    [IsFiniteMeasure ν₁] (hν₁_supp : ν₁ F₁ᶜ = 0)
    (hvis : ∀ y ∈ F₁,
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
        (EuclideanSpace.radialProjSet y K₁) = 0) :
    ∀ᵐ Q ∂orthogonalHaarProbMeasure (m + 1),
      (ν₁.map (orthHyperplaneProj m Q)) (orthHyperplaneProj m Q '' K₁) = 0 := by
  let μH := orthogonalHaarProbMeasure (m + 1)
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  let Φ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin m) := fun p ↦ orthHyperplaneProj m p.1 p.2
  have hΦ_cont : Continuous Φ := continuous_orthHyperplaneProj_uncurry m
  let Inc : Set (Matrix.orthogonalGroup (Fin (m + 1)) ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
    {p | Φ p ∈ orthHyperplaneProj m p.1 '' K₁}
  let oneInc : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ :=
    fun _ ↦ 1
  have hInc_closed : IsClosed Inc := by
    refine IsSeqClosed.isClosed fun pseq p₀ hp_mem hp_lim ↦ ?_
    choose xseq hxK₁ hxeq using hp_mem
    obtain ⟨x₀, hx₀K₁, φ, hφ, hx_lim⟩ := hK₁.tendsto_subseq hxK₁
    have h1 : Tendsto (fun j ↦ Φ ((pseq (φ j)).1, xseq (φ j))) atTop (𝓝 (Φ (p₀.1, x₀))) :=
      (hΦ_cont.tendsto (p₀.1, x₀)).comp
        (((continuous_fst.tendsto p₀).comp (hp_lim.comp hφ.tendsto_atTop)).prodMk_nhds hx_lim)
    have h2 : Tendsto (fun j ↦ Φ (pseq (φ j))) atTop (𝓝 (Φ p₀)) :=
      (hΦ_cont.tendsto p₀).comp (hp_lim.comp hφ.tendsto_atTop)
    have h12 : (fun j ↦ Φ ((pseq (φ j)).1, xseq (φ j))) = fun j ↦ Φ (pseq (φ j)) :=
      funext fun j ↦ hxeq (φ j)
    exact ⟨x₀, hx₀K₁, tendsto_nhds_unique h1 (h12 ▸ h2)⟩
  have hmeas_ind : Measurable (Inc.indicator oneInc) :=
    measurable_const.indicator hInc_closed.measurableSet
  have heq_Q : ∀ Q, (ν₁.map (orthHyperplaneProj m Q)) (orthHyperplaneProj m Q '' K₁) =
      ∫⁻ y, Inc.indicator oneInc (Q, y) ∂ν₁ := fun Q ↦ by
    have hK₁Q : MeasurableSet (orthHyperplaneProj m Q '' K₁) :=
      (hK₁.image (orthHyperplaneProj m Q).continuous).isClosed.measurableSet
    rw [Measure.map_apply (orthHyperplaneProj m Q).continuous.measurable hK₁Q,
      ← lintegral_indicator_one (hK₁Q.preimage (orthHyperplaneProj m Q).continuous.measurable)]
    rfl
  have hmeas_fn : Measurable fun Q ↦
      (ν₁.map (orthHyperplaneProj m Q)) (orthHyperplaneProj m Q '' K₁) := by
    rw [funext heq_Q]
    exact Measurable.lintegral_prod_right' hmeas_ind
  have hmeas_ind_u : Measurable (Function.uncurry fun Q y ↦ Inc.indicator oneInc (Q, y)) :=
    hmeas_ind
  refine (lintegral_eq_zero_iff hmeas_fn).mp ?_
  rw [lintegral_congr heq_Q, lintegral_lintegral_swap hmeas_ind_u.aemeasurable]
  have hy_zero : ∀ y ∈ F₁, (∫⁻ Q, Inc.indicator oneInc (Q, y) ∂μH) = 0 := fun y hyF₁ ↦ by
    have hslice_meas : MeasurableSet {Q | (Q, y) ∈ Inc} :=
      hInc_closed.measurableSet.preimage (measurable_id.prodMk measurable_const)
    have hind : (∫⁻ Q, Inc.indicator oneInc (Q, y) ∂μH) = μH {Q | (Q, y) ∈ Inc} := by
      have hcongr : (fun Q ↦ Inc.indicator oneInc (Q, y)) =
          {Q | (Q, y) ∈ Inc}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext Q; simp [Set.indicator, oneInc]
      rw [hcongr]
      exact lintegral_indicator_one hslice_meas
    rw [hind]
    have hsub : {Q | (Q, y) ∈ Inc} ⊆
        (orthNormalVec m) ⁻¹'
          (EuclideanSpace.radialProjSet y K₁ ∪
            sphereAntipode ⁻¹' EuclideanSpace.radialProjSet y K₁) := by
      rintro Q ⟨x, hxK₁, hxQ⟩
      have hxy : x ≠ y := fun h ↦ hdisj.le_bot ⟨hxK₁, h ▸ hyF₁⟩
      rcases (orthHyperplaneProj_sub_eq_zero_iff Q hxy).mp hxQ with h1 | h2
      · exact Or.inl (EuclideanSpace.radialProjSet_mono (singleton_subset_iff.mpr hxK₁) h1)
      · exact Or.inr (EuclideanSpace.radialProjSet_mono (singleton_subset_iff.mpr hxK₁) h2)
    have hnorm_meas : Measurable (orthNormalVec m) := by
      have heq_n : orthNormalVec m = fun Q ↦ orthSphereOrbit ⟨EuclideanSpace.single (Fin.last m) 1,
          by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩ Q⁻¹ := by
        unfold orthNormalVec; rfl
      rw [heq_n]
      exact ((continuous_orthSphereOrbit_uncurry m).comp
        (continuous_const.prodMk continuous_inv)).measurable
    have hnull_union : σ (EuclideanSpace.radialProjSet y K₁ ∪
        sphereAntipode ⁻¹' EuclideanSpace.radialProjSet y K₁) = 0 := by
      refine measure_union_null (hvis y hyF₁) ?_
      rw [toSphere_preimage_sphereAntipode, hvis y hyF₁]
    obtain ⟨B, hB_sub, hB_meas, hB_null⟩ := exists_measurable_superset_of_null hnull_union
    refine measure_mono_null (hsub.trans (preimage_mono hB_sub)) ?_
    have hmap_eq : (μH.map (orthNormalVec m)) B = 0 := by
      have heq_n : orthNormalVec m = fun Q ↦ orthSphereOrbit ⟨EuclideanSpace.single (Fin.last m) 1,
          by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩ Q⁻¹ := by
        unfold orthNormalVec; rfl
      rw [heq_n, map_orthSphereOrbit_inv_orthogonalHaar m, smul_apply, hB_null, smul_zero]
    rwa [Measure.map_apply hnorm_meas hB_meas] at hmap_eq
  have hmeas_y : Measurable fun y ↦ ∫⁻ Q, Inc.indicator oneInc (Q, y) ∂μH :=
    Measurable.lintegral_prod_left' hmeas_ind
  rw [lintegral_eq_zero_iff hmeas_y]
  refine measure_mono_null (fun y (hy_ne : (∫⁻ Q, Inc.indicator oneInc (Q, y) ∂μH) ≠ 0) ↦ ?_)
    hν₁_supp
  exact fun hyF₁ ↦ hy_ne (hy_zero y hyF₁)

/-- **Orthogonal-group hyperplane frequency-slice averaging identity**: for `1 ≤ m` and any
measurable `H : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞`, averaging
`∫⁻ η, H (orthHyperplaneEmbed m Q η)` over `orthogonalHaarProbMeasure (m + 1)` equals a ratio of
unit-sphere surface measures times `∫⁻ ξ, H ξ * ‖ξ‖ₑ ^ (-1 : ℝ)`. -/
theorem lintegral_orthHyperplaneEmbed_eq {m : ℕ} (hm : 1 ≤ m)
    {H : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ Q, ∫⁻ η : EuclideanSpace ℝ (Fin m), H (orthHyperplaneEmbed m Q η)
        ∂volume ∂orthogonalHaarProbMeasure (m + 1) =
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere univ /
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ) *
        ∫⁻ ξ : EuclideanSpace ℝ (Fin (m + 1)), H ξ * ‖ξ‖ₑ ^ (-1 : ℝ) := by
  let μH := orthogonalHaarProbMeasure (m + 1)
  let σm := (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hjoint : Measurable fun p :
      Matrix.orthogonalGroup (Fin (m + 1)) ℝ × EuclideanSpace ℝ (Fin m) ↦
      H (orthHyperplaneEmbed m p.1 p.2) :=
    hH.comp (continuous_orthHyperplaneEmbed_uncurry m).measurable
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  have hmeas_eta : Measurable fun η : EuclideanSpace ℝ (Fin m) ↦
      ∫⁻ Q, H (orthHyperplaneEmbed m Q η) ∂μH :=
    Measurable.lintegral_prod_left' hjoint
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_eta,
    finrank_euclideanSpace_fin]
  have hcont_smul1 : ∀ r : ℝ,
      Continuous fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ r • ω.val :=
    fun _ ↦ by fun_prop
  have hmeas_smul_H : ∀ r : ℝ, Measurable fun ω :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ H (r • ω.val) :=
    fun r ↦ hH.comp (hcont_smul1 r).measurable
  have hcont_prod1 : Continuous fun p :
      ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦ p.1 • p.2.val := by fun_prop
  have hcont_prod2 : Continuous fun p :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ ↦ p.2 • p.1.val := by fun_prop
  have hray : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) *
          ∫⁻ Q, H (orthHyperplaneEmbed m Q (r • u.val)) ∂μH) =
        (σ univ)⁻¹ * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) *
          ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            H (r • ω.val) ∂σ := fun u ↦ by
    let u' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
      ⟨euclideanEmbedFirst m u.val, by
        rw [mem_sphere_zero_iff_norm, LinearIsometry.norm_map]
        exact norm_eq_of_mem_sphere u⟩
    have horb_meas : Measurable fun Q ↦ orthSphereOrbit u' Q⁻¹ :=
      ((continuous_orthSphereOrbit_uncurry m).comp
        (continuous_const.prodMk continuous_inv)).measurable
    have hinner_r : ∀ r : ℝ,
        (∫⁻ Q, H (orthHyperplaneEmbed m Q (r • u.val)) ∂μH) =
          (σ univ)⁻¹ * ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            H (r • ω.val) ∂σ := fun r ↦ by
      have heq_Q : ∀ Q, orthHyperplaneEmbed m Q (r • u.val) =
          r • (orthSphereOrbit u' Q⁻¹ : EuclideanSpace ℝ (Fin (m + 1))) := fun Q ↦ by
        rw [map_smul, orthHyperplaneEmbed_apply, orthSphereOrbit_def, map_inv,
          LinearIsometryEquiv.coe_inv]
      simp_rw [heq_Q]
      rw [← lintegral_map (hmeas_smul_H r) horb_meas, map_orthSphereOrbit_inv_orthogonalHaar m u',
        lintegral_smul_measure, smul_eq_mul]
    have hσ_ne0 : σ univ ≠ 0 := by
      have : Nontrivial (EuclideanSpace ℝ (Fin (m + 1))) := inferInstance
      intro h0
      exact Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))))
        (Measure.measure_univ_eq_zero.mp h0)
    calc (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) *
            ∫⁻ Q, H (orthHyperplaneEmbed m Q (r • u.val)) ∂μH)
        = ∫⁻ r in Ioi (0 : ℝ), (σ univ)⁻¹ *
            (ENNReal.ofReal (r ^ (m - 1)) *
              ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, H (r • ω.val) ∂σ) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
          rw [hinner_r r, mul_left_comm]
      _ = (σ univ)⁻¹ * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) *
            ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, H (r • ω.val) ∂σ :=
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hσ_ne0)
  simp_rw [hray]
  rw [lintegral_const, mul_comm _ (σm univ), ← mul_assoc, ← div_eq_mul_inv]
  congr 1
  have hmeas_rhs : Measurable fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦
      H ξ * ‖ξ‖ₑ ^ (-1 : ℝ) :=
    hH.mul (continuous_eNorm.measurable.pow_const (-1 : ℝ))
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_rhs,
    finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  have hswap_rhs :
      (∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m) *
          (H (r • ω.val) * ‖r • ω.val‖ₑ ^ (-1 : ℝ))) ∂σ) =
      ∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          ENNReal.ofReal (r ^ m) * (H (r • ω.val) * ‖r • ω.val‖ₑ ^ (-1 : ℝ)) ∂σ := by
    refine lintegral_lintegral_swap ?_
    have hm1 : Measurable fun p :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ ↦
        ENNReal.ofReal (p.2 ^ m) := by fun_prop
    exact (hm1.mul (hmeas_rhs.comp hcont_prod2.measurable)).aemeasurable
  rw [hswap_rhs]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hpow : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ENNReal.ofReal (r ^ m) * (H (r • ω.val) * ‖r • ω.val‖ₑ ^ (-1 : ℝ)) =
        ENNReal.ofReal (r ^ (m - 1)) * H (r • ω.val) := fun ω ↦ by
    have hnorm : ‖r • ω.val‖ₑ = ENNReal.ofReal r := by
      rw [← ofReal_norm, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
        Real.norm_of_nonneg hr.le]
    have hr_inv : (ENNReal.ofReal r) ^ (-1 : ℝ) = ENNReal.ofReal r⁻¹ := by
      rw [ENNReal.ofReal_rpow_of_pos hr, Real.rpow_neg_one]
    have hmul_r : r ^ m * r⁻¹ = r ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ k =>
        rw [Nat.add_sub_cancel, pow_succ, mul_inv_cancel_right₀ hr.ne']
    rw [hnorm, hr_inv, mul_left_comm (ENNReal.ofReal (r ^ m)),
      ← ENNReal.ofReal_mul (pow_nonneg hr.le m), hmul_r, mul_comm]
  simp_rw [hpow]
  rw [lintegral_const_mul _ (hmeas_smul_H r)]

private lemma setLIntegral_rpow_Ioo_lt_top {L p : ℝ} (hL : 0 < L) (hp_gt : -1 < p)
    (hp_neg : p < 0) :
    (∫⁻ u in Ioo (0 : ℝ) L, ENNReal.ofReal (u ^ p)) < ⊤ := by
  let cell : ℕ → Set ℝ := fun k ↦ Ioc (L / (2 : ℝ) ^ (k + 1)) (L / (2 : ℝ) ^ k)
  have hcov : Ioo (0 : ℝ) L ⊆ ⋃ k : ℕ, cell k := fun u hu ↦ by
    have hdiv_gt : 1 < L / u := (one_lt_div hu.1).mpr hu.2
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hratio_nn : 0 ≤ Real.log (L / u) / Real.log 2 :=
      div_nonneg (Real.log_pos hdiv_gt).le hlog2.le
    let k : ℕ := ⌊Real.log (L / u) / Real.log 2⌋₊
    refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · have hlt : Real.log (L / u) < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        push_cast
        exact (div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one _)
      have hexp := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log (div_pos hL hu.1), mul_comm, Real.exp_mul, Real.exp_log zero_lt_two,
        Real.rpow_natCast] at hexp
      exact (div_lt_iff₀ (by positivity)).mpr
        (((div_lt_iff₀ hu.1).mp hexp).trans_eq (mul_comm _ _))
    · have hle : (k : ℝ) * Real.log 2 ≤ Real.log (L / u) :=
        (le_div_iff₀ hlog2).mp (Nat.floor_le hratio_nn)
      have hexp := Real.exp_le_exp.mpr hle
      rw [Real.exp_log (div_pos hL hu.1), mul_comm, Real.exp_mul, Real.exp_log zero_lt_two,
        Real.rpow_natCast] at hexp
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (le_div_iff₀ hu.1).mp hexp
  let q : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(p + 1)))
  have hq_lt_one : q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hcell_le : ∀ k : ℕ,
      (∫⁻ u in cell k, ENNReal.ofReal (u ^ p)) ≤
        ENNReal.ofReal (L ^ (p + 1)) * q ^ (k + 1) := fun k ↦ by
    set a := L / (2 : ℝ) ^ (k + 1)
    set b := L / (2 : ℝ) ^ k
    have ha_pos : 0 < a := by positivity
    have hlen : b - a = a := by
      dsimp [a, b]
      rw [pow_succ]
      have h2_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
      ring
    have hvol : volume (cell k) = ENNReal.ofReal a := by
      simp [cell, Real.volume_Ioc, a, b, hlen]
    have hmono : ∀ u ∈ cell k, ENNReal.ofReal (u ^ p) ≤ ENNReal.ofReal (a ^ p) := fun u hu ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ha_pos hu.1.le hp_neg.le)
    calc (∫⁻ u in cell k, ENNReal.ofReal (u ^ p))
        ≤ ∫⁻ _ in cell k, ENNReal.ofReal (a ^ p) := setLIntegral_mono' measurableSet_Ioc hmono
      _ = ENNReal.ofReal a * ENNReal.ofReal (a ^ p) := by
          rw [setLIntegral_const, hvol, mul_comm]
      _ = ENNReal.ofReal (a ^ (p + 1)) := by
          rw [← ENNReal.ofReal_mul ha_pos.le, ← Real.rpow_one_add' ha_pos.le (by linarith),
            add_comm 1 p]
      _ = ENNReal.ofReal (L ^ (p + 1)) * q ^ (k + 1) := by
          have ha_eq : a ^ (p + 1) = L ^ (p + 1) * ((2 : ℝ) ^ (-(p + 1))) ^ (k + 1) := by
            dsimp [a]
            rw [Real.div_rpow hL.le (by positivity), div_eq_mul_inv,
              ← Real.rpow_natCast 2 (k + 1), ← Real.rpow_mul zero_le_two,
              ← Real.rpow_neg (by positivity), ← Real.rpow_natCast _ (k + 1),
              ← Real.rpow_mul zero_le_two]
            congr 2
            ring
          rw [ha_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _),
            ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_two _)]
  calc (∫⁻ u in Ioo (0 : ℝ) L, ENNReal.ofReal (u ^ p))
      ≤ ∫⁻ u in ⋃ k : ℕ, cell k, ENNReal.ofReal (u ^ p) := lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ u in cell k, ENNReal.ofReal (u ^ p) := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (L ^ (p + 1)) * q ^ (k + 1) := by
        gcongr with k
        exact hcell_le k
    _ = ENNReal.ofReal (L ^ (p + 1)) * q * ∑' k : ℕ, q ^ k := by
        have hrew : (fun k : ℕ ↦ ENNReal.ofReal (L ^ (p + 1)) * q ^ (k + 1)) =
            fun k : ℕ ↦ (ENNReal.ofReal (L ^ (p + 1)) * q) * q ^ k := by
          ext k; rw [pow_succ', mul_assoc]
        rw [hrew, ENNReal.tsum_mul_left]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (hq_lt_one.trans ENNReal.one_lt_top)) ?_
        rw [ENNReal.tsum_geometric]
        exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq_lt_one)

private lemma setLIntegral_cos_rpow_Ioo_lt_top (n : ℕ) {β : ℝ} (hβm : β < ((n + 1 : ℕ) : ℝ)) :
    (∫⁻ s in Ioo (-Real.pi / 2) (Real.pi / 2),
      ENNReal.ofReal (Real.cos s ^ ((n : ℝ) - β))) < ⊤ := by
  set p : ℝ := (n : ℝ) - β
  have hp_gt : -1 < p := by
    push_cast at hβm
    linarith
  by_cases hp_nn : 0 ≤ p
  · refine (setLIntegral_mono' measurableSet_Ioo
      (g := fun _ : ℝ ↦ (1 : ℝ≥0∞)) fun s hs ↦ ?_).trans_lt ?_
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_one (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2.le⟩)
          (Real.cos_le_one s) hp_nn)
    · simp [Real.volume_Ioo]
  · push Not at hp_nn
    have hsub : Ioo (-Real.pi / 2) (Real.pi / 2) ⊆
        Ioo (-Real.pi / 2) 0 ∪ ({0} ∪ Ioo 0 (Real.pi / 2)) := fun s hs ↦ by
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · exact Or.inl ⟨hs.1, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hgt, hs.2⟩)
    have hpos_half : (∫⁻ s in Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (Real.cos s ^ p)) < ⊤ := by
      have hbound : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (Real.cos s ^ p) ≤
            ENNReal.ofReal ((2 / Real.pi) ^ p) * ENNReal.ofReal ((Real.pi / 2 - s) ^ p) :=
        fun s hs ↦ by
          have hs1 : 0 < s := hs.1
          have hs2 : s < Real.pi / 2 := hs.2
          set u : ℝ := Real.pi / 2 - s
          have hu0 : 0 < u := sub_pos.mpr hs2
          have hupi : u ≤ Real.pi / 2 := sub_le_self _ hs1.le
          have hsin_le : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin hu0.le hupi
          have hcos_eq : Real.cos s = Real.sin u := by
            change Real.cos s = Real.sin (Real.pi / 2 - s)
            rw [Real.sin_pi_div_two_sub]
          have hmul_pos : 0 < 2 / Real.pi * u := mul_pos (div_pos zero_lt_two Real.pi_pos) hu0
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), hcos_eq,
            ← Real.mul_rpow (div_nonneg zero_le_two Real.pi_pos.le) hu0.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hmul_pos hsin_le hp_nn.le)
      have hshift : (∫⁻ s in Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal ((Real.pi / 2 - s) ^ p)) =
          ∫⁻ u in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (u ^ p) := by
        let e : ℝ ≃ₜ ℝ := Homeomorph.subLeft (Real.pi / 2)
        have hmp : MeasurePreserving e volume volume := by
          change MeasurePreserving (fun s : ℝ ↦ Real.pi / 2 - s) volume volume
          have heq : (fun s : ℝ ↦ Real.pi / 2 - s) = (fun x ↦ Real.pi / 2 + x) ∘ Neg.neg := by
            ext s; simp [sub_eq_add_neg]
          rw [heq]
          exact (measurePreserving_add_left volume (Real.pi / 2)).comp
            (Measure.measurePreserving_neg volume)
        have hpre : e ⁻¹' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) (Real.pi / 2) := by
          ext s
          simp only [e, Homeomorph.subLeft_apply, mem_preimage, mem_Ioo]
          constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
          (fun u ↦ ENNReal.ofReal (u ^ p)) (Ioo 0 (Real.pi / 2)), hpre]
        rfl
      calc (∫⁻ s in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (Real.cos s ^ p))
          ≤ ∫⁻ s in Ioo (0 : ℝ) (Real.pi / 2),
              ENNReal.ofReal ((2 / Real.pi) ^ p) * ENNReal.ofReal ((Real.pi / 2 - s) ^ p) :=
            setLIntegral_mono' measurableSet_Ioo hbound
        _ = ENNReal.ofReal ((2 / Real.pi) ^ p) *
              ∫⁻ u in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (u ^ p) := by
            rw [lintegral_const_mul _ (by fun_prop), hshift]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (setLIntegral_rpow_Ioo_lt_top (div_pos Real.pi_pos zero_lt_two) hp_gt hp_nn)
    have hneg_half : (∫⁻ s in Ioo (-Real.pi / 2) 0,
        ENNReal.ofReal (Real.cos s ^ p)) =
        ∫⁻ s in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (Real.cos s ^ p) := by
      let e : ℝ ≃ₜ ℝ := Homeomorph.neg ℝ
      have he_apply : ∀ s : ℝ, e s = -s := fun _ ↦ rfl
      have hmp : MeasurePreserving e (volume : Measure ℝ) volume :=
        Measure.measurePreserving_neg volume
      have hpre : e ⁻¹' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (-Real.pi / 2) 0 := by
        ext s
        simp only [mem_preimage, he_apply, mem_Ioo]
        constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
      calc (∫⁻ s in Ioo (-Real.pi / 2) 0, ENNReal.ofReal (Real.cos s ^ p))
          = ∫⁻ s in e ⁻¹' Ioo (0 : ℝ) (Real.pi / 2),
              ENNReal.ofReal (Real.cos (e s) ^ p) := by
            rw [hpre]
            refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
            rw [he_apply, Real.cos_neg]
        _ = ∫⁻ s in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (Real.cos s ^ p) :=
            hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
              (fun u ↦ ENNReal.ofReal (Real.cos u ^ p)) (Ioo 0 (Real.pi / 2))
    have hzero_pt : (∫⁻ s in ({0} : Set ℝ), ENNReal.ofReal (Real.cos s ^ p)) = 0 := by
      simp
    have hu1 := lintegral_union_le (μ := volume) (fun s ↦ ENNReal.ofReal (Real.cos s ^ p))
      (Ioo (-Real.pi / 2) 0) ({0} ∪ Ioo 0 (Real.pi / 2))
    have hu2 := lintegral_union_le (μ := volume) (fun s ↦ ENNReal.ofReal (Real.cos s ^ p))
      ({0} : Set ℝ) (Ioo 0 (Real.pi / 2))
    calc (∫⁻ s in Ioo (-Real.pi / 2) (Real.pi / 2), ENNReal.ofReal (Real.cos s ^ p))
        ≤ ∫⁻ s in Ioo (-Real.pi / 2) 0 ∪ ({0} ∪ Ioo 0 (Real.pi / 2)),
            ENNReal.ofReal (Real.cos s ^ p) := lintegral_mono_set hsub
      _ ≤ (∫⁻ s in Ioo (-Real.pi / 2) 0, ENNReal.ofReal (Real.cos s ^ p)) +
            ((∫⁻ s in ({0} : Set ℝ), ENNReal.ofReal (Real.cos s ^ p)) +
              ∫⁻ s in Ioo 0 (Real.pi / 2), ENNReal.ofReal (Real.cos s ^ p)) := by
          exact hu1.trans (by gcongr)
      _ < ⊤ := by
          rw [hneg_half, hzero_pt, zero_add]
          exact ENNReal.add_lt_top.mpr ⟨hpos_half, hpos_half⟩

private lemma lintegral_rieszEnergy_map_orthHyperplaneProj_le_succ (n : ℕ)
    {β : ℝ} (hβ0 : 0 < β) (hβm : β < ((n + 1 : ℕ) : ℝ))
    (ν : Measure (EuclideanSpace ℝ (Fin (n + 2)))) [IsFiniteMeasure ν] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∫⁻ Q, rieszEnergy β (ν.map (orthHyperplaneProj (n + 1) Q))
          ∂orthogonalHaarProbMeasure (n + 2) ≤
        C * rieszEnergy β ν := by
  let μH := orthogonalHaarProbMeasure (n + 2)
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere
  let σn := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → ℝ≥0∞ :=
    fun ω ↦ ‖euclideanDropLast (n + 1) ω.val‖ₑ ^ (-β)
  have hg_meas : Measurable g :=
    (continuous_eNorm.comp ((continuous_euclideanDropLast (n + 1)).comp
      continuous_subtypeVal)).measurable.pow_const (-β)
  let C₀ : ℝ≥0∞ := (σ univ)⁻¹ * ∫⁻ ω, g ω ∂σ
  have hC₀_lt_top : C₀ < ⊤ := by
    have hσ_pos : σ univ ≠ 0 := by
      intro h0
      exact Measure.toSphere_ne_zero
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))))
        (Measure.measure_univ_eq_zero.mp h0)
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hσ_pos)) ?_
    rw [lintegral_toSphere_fin_succ n hg_meas]
    have hslice : ∀ s ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
        ENNReal.ofReal (Real.cos s ^ n) *
            (∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
              g (sphereSlice η s) ∂σn) =
          σn univ * ENNReal.ofReal (Real.cos s ^ ((n : ℝ) - β)) := fun s hs ↦ by
      have hcos_pos : 0 < Real.cos s :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
      have hinner : ∀ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          g (sphereSlice η s) = ENNReal.ofReal (Real.cos s ^ (-β)) := fun η ↦ by
        dsimp only [g]
        rw [euclideanDropLast_sphereSlice, ← ofReal_norm, norm_smul, norm_eq_of_mem_sphere η,
          mul_one, Real.norm_of_nonneg hcos_pos.le, ENNReal.ofReal_rpow_of_pos hcos_pos]
      simp_rw [hinner]
      rw [lintegral_const]
      calc ENNReal.ofReal (Real.cos s ^ n) * (ENNReal.ofReal (Real.cos s ^ (-β)) * σn univ)
          = σn univ * (ENNReal.ofReal (Real.cos s ^ n) * ENNReal.ofReal (Real.cos s ^ (-β))) := by
            ring
        _ = σn univ * ENNReal.ofReal (Real.cos s ^ ((n : ℝ) - β)) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hcos_pos.le n),
              ← Real.rpow_natCast (Real.cos s) n, ← Real.rpow_add hcos_pos, sub_eq_add_neg]
    rw [setLIntegral_congr_fun measurableSet_Ioo hslice,
      lintegral_const_mul _ (by fun_prop)]
    exact ENNReal.mul_lt_top (measure_lt_top σn univ) (setLIntegral_cos_rpow_Ioo_lt_top n hβm)
  let C : ℝ≥0∞ := max 1 C₀
  have hC_ne_top : C ≠ ⊤ := (max_lt ENNReal.one_lt_top hC₀_lt_top).ne
  refine ⟨C, hC_ne_top, ?_⟩
  let Φ : Matrix.orthogonalGroup (Fin (n + 2)) ℝ × EuclideanSpace ℝ (Fin (n + 2)) →
      EuclideanSpace ℝ (Fin (n + 1)) := fun q ↦ orthHyperplaneProj (n + 1) q.1 q.2
  have hΦ_meas : Measurable Φ := (continuous_orthHyperplaneProj_uncurry (n + 1)).measurable
  have hjoint_xy : ∀ Q : Matrix.orthogonalGroup (Fin (n + 2)) ℝ,
      Measurable fun p : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)) ↦
        edist (orthHyperplaneProj (n + 1) Q p.1)
          (orthHyperplaneProj (n + 1) Q p.2) ^ (-β) := fun Q ↦ by
    have hPQ : Measurable (orthHyperplaneProj (n + 1) Q) :=
      (orthHyperplaneProj (n + 1) Q).continuous.measurable
    exact (measurable_edist.comp ((hPQ.comp measurable_fst).prodMk
      (hPQ.comp measurable_snd))).pow_const (-β)
  have hrew : ∀ Q : Matrix.orthogonalGroup (Fin (n + 2)) ℝ,
      rieszEnergy β (ν.map (orthHyperplaneProj (n + 1) Q)) =
        ∫⁻ p : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)),
          edist (orthHyperplaneProj (n + 1) Q p.1)
            (orthHyperplaneProj (n + 1) Q p.2) ^ (-β) ∂(ν.prod ν) := fun Q ↦ by
    have hPQ : Measurable (orthHyperplaneProj (n + 1) Q) :=
      (orthHyperplaneProj (n + 1) Q).continuous.measurable
    rw [rieszEnergy_eq_lintegral_lintegral]
    have h1 : ∀ u : EuclideanSpace ℝ (Fin (n + 1)),
        (∫⁻ v, edist u v ^ (-β) ∂(ν.map (orthHyperplaneProj (n + 1) Q))) =
          ∫⁻ y, edist u (orthHyperplaneProj (n + 1) Q y) ^ (-β) ∂ν := fun u ↦
      lintegral_map ((measurable_const.edist measurable_id).pow_const (-β)) hPQ
    simp_rw [h1]
    have hm_outer : Measurable fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ∫⁻ y, edist u (orthHyperplaneProj (n + 1) Q y) ^ (-β) ∂ν :=
      Measurable.lintegral_prod_right'
        ((measurable_fst.edist (hPQ.comp measurable_snd)).pow_const (-β))
    rw [lintegral_map hm_outer hPQ, ← lintegral_prod _ (hjoint_xy Q).aemeasurable]
  simp_rw [hrew]
  have hjoint : Measurable (Function.uncurry fun (Q : Matrix.orthogonalGroup (Fin (n + 2)) ℝ)
      (p : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2))) ↦
      edist (orthHyperplaneProj (n + 1) Q p.1)
        (orthHyperplaneProj (n + 1) Q p.2) ^ (-β)) := by
    have hm1 : Measurable fun q : Matrix.orthogonalGroup (Fin (n + 2)) ℝ ×
        (EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2))) ↦ Φ (q.1, q.2.1) :=
      hΦ_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hm2 : Measurable fun q : Matrix.orthogonalGroup (Fin (n + 2)) ℝ ×
        (EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2))) ↦ Φ (q.1, q.2.2) :=
      hΦ_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact (hm1.edist hm2).pow_const (-β)
  rw [lintegral_lintegral_swap hjoint.aemeasurable, rieszEnergy_eq_lintegral_prod,
    ← lintegral_const_mul C (measurable_edist.pow_const (-β))]
  refine lintegral_mono fun p ↦ ?_
  by_cases hp : p.1 = p.2
  · have hC_pos : C ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_left 1 C₀))
    simp [hp, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hβ0), ENNReal.mul_top hC_pos]
  · set z := p.1 - p.2
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
      ⟨‖z‖⁻¹ • z, EuclideanSpace.radialProj_mem_sphere_of_ne hp⟩
    have hfactor : ∀ Q : Matrix.orthogonalGroup (Fin (n + 2)) ℝ,
        edist (orthHyperplaneProj (n + 1) Q p.1)
            (orthHyperplaneProj (n + 1) Q p.2) ^ (-β) =
          edist p.1 p.2 ^ (-β) * g (orthSphereOrbit u Q) := fun Q ↦ by
      have hlin : orthHyperplaneProj (n + 1) Q p.1 - orthHyperplaneProj (n + 1) Q p.2 =
          ‖z‖ • euclideanDropLast (n + 1) (orthSphereOrbit u Q).val := by
        rw [← map_sub, show p.1 - p.2 = z from rfl, orthHyperplaneProj_apply,
          orthSphereOrbit_def, ← euclideanDropLast_smul, ← map_smul, smul_inv_smul₀ hz_pos.ne']
      set v := euclideanDropLast (n + 1) (orthSphereOrbit u Q).val
      have hed_p : edist p.1 p.2 = ENNReal.ofReal ‖z‖ := by
        rw [edist_dist, dist_eq_norm]
      rw [eDist_eq_eNorm_sub, hlin]
      change ‖‖z‖ • v‖ₑ ^ (-β) = edist p.1 p.2 ^ (-β) * ‖v‖ₑ ^ (-β)
      by_cases hv : v = 0
      · have ha_pos : 0 < edist p.1 p.2 ^ (-β) := by
          rw [hed_p]
          exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hz_pos) ENNReal.ofReal_ne_top
        rw [hv, smul_zero, eNorm_zero, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hβ0),
          ENNReal.mul_top ha_pos.ne']
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg hz_pos.le, hed_p,
          ← ofReal_norm, ← ENNReal.ofReal_mul hz_pos.le,
          ENNReal.ofReal_rpow_of_pos (mul_pos hz_pos hv_pos),
          ENNReal.ofReal_rpow_of_pos hz_pos, ENNReal.ofReal_rpow_of_pos hv_pos,
          Real.mul_rpow hz_pos.le hv_pos.le,
          ENNReal.ofReal_mul (Real.rpow_nonneg hz_pos.le _)]
    simp_rw [hfactor]
    have horb_meas : Measurable (orthSphereOrbit u) :=
      ((continuous_orthSphereOrbit_uncurry (n + 1)).comp
        (continuous_const.prodMk continuous_id)).measurable
    have hg_orb : Measurable fun Q ↦ g (orthSphereOrbit u Q) := hg_meas.comp horb_meas
    rw [lintegral_const_mul _ hg_orb, ← lintegral_map hg_meas horb_meas,
      map_orthSphereOrbit_orthogonalHaar (n + 1) u, lintegral_smul_measure, smul_eq_mul,
      mul_comm (edist p.1 p.2 ^ (-β))]
    have hleC : C₀ ≤ C := le_max_right 1 C₀
    gcongr

/-- **Orthogonal-group Riesz `β`-energy projection bound**: for `1 ≤ m`, `0 < β < m`, and any
finite Borel measure `ν` on `EuclideanSpace ℝ (Fin (m + 1))`, the average of
`rieszEnergy β (ν.map (orthHyperplaneProj m Q))` over `orthogonalHaarProbMeasure (m + 1)` is bounded
by a finite constant times `rieszEnergy β ν`. -/
theorem lintegral_rieszEnergy_map_orthHyperplaneProj_le {m : ℕ} (hm : 1 ≤ m)
    {β : ℝ} (hβ0 : 0 < β) (hβm : β < (m : ℝ))
    (ν : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsFiniteMeasure ν] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∫⁻ Q, rieszEnergy β (ν.map (orthHyperplaneProj m Q))
          ∂orthogonalHaarProbMeasure (m + 1) ≤
        C * rieszEnergy β ν := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  exact lintegral_rieszEnergy_map_orthHyperplaneProj_le_succ n hβ0 hβm ν

private lemma le_measure_orthHyperplaneProj_norm_le_succ (n : ℕ)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (z : EuclideanSpace ℝ (Fin (n + 2))) (ε : ℝ),
      0 < ε → ε ≤ ‖z‖ → ‖z‖ ≤ R₀ →
        ENNReal.ofReal (c * ε ^ (n + 1)) ≤
          orthogonalHaarProbMeasure (n + 2)
            {Q | ‖orthHyperplaneProj (n + 1) Q z‖ ≤ ε} := by
  let μH := orthogonalHaarProbMeasure (n + 2)
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere
  let σn := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  have hσ_ne0 : σ univ ≠ 0 := by
    intro h0
    exact Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))))
      (Measure.measure_univ_eq_zero.mp h0)
  have hσ_top : σ univ ≠ ⊤ := measure_ne_top σ univ
  have hσn_ne0 : σn univ ≠ 0 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) := inferInstance
    intro h0
    exact Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
      (Measure.measure_univ_eq_zero.mp h0)
  have hσn_top : σn univ ≠ ⊤ := measure_ne_top σn univ
  have hσ_real_pos : 0 < σ.real univ := ENNReal.toReal_pos hσ_ne0 hσ_top
  have hσn_real_pos : 0 < σn.real univ := ENNReal.toReal_pos hσn_ne0 hσn_top
  let c : ℝ := (σn.real univ / σ.real univ) * (1 / (2 * R₀)) * (1 / (Real.pi * R₀)) ^ n
  refine ⟨c, by positivity, fun z ε hε hεz hzR ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := hε.trans_le hεz
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
    ⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hz_pos), inv_mul_cancel₀ hz_pos.ne']⟩
  let T : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    {ω | ‖z‖ * ‖euclideanDropLast (n + 1) ω.val‖ ≤ ε}
  let oneT : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → ℝ≥0∞ := fun _ ↦ 1
  have hT_closed : IsClosed T :=
    isClosed_le (continuous_const.mul (continuous_norm.comp
      ((continuous_euclideanDropLast (n + 1)).comp continuous_subtypeVal))) continuous_const
  have hpre : {Q : Matrix.orthogonalGroup (Fin (n + 2)) ℝ |
      ‖orthHyperplaneProj (n + 1) Q z‖ ≤ ε} = (orthSphereOrbit u) ⁻¹' T := by
    ext Q
    simp only [mem_ofPred_eq, mem_preimage, T]
    have hlin : orthHyperplaneProj (n + 1) Q z =
        ‖z‖ • euclideanDropLast (n + 1) (orthSphereOrbit u Q).val := by
      rw [orthHyperplaneProj_apply, orthSphereOrbit_def, ← euclideanDropLast_smul,
        ← map_smul, smul_inv_smul₀ hz_pos.ne']
    rw [hlin, norm_smul, Real.norm_of_nonneg hz_pos.le]
  have horb_meas : Measurable (orthSphereOrbit u) :=
    (continuous_orthSphereOrbit_uncurry (n + 1)).comp
      (continuous_const.prodMk continuous_id) |>.measurable
  have hT_eq : σ T = ∫⁻ ω, T.indicator oneT ω ∂σ :=
    (lintegral_indicator_one hT_closed.measurableSet).symm
  rw [hpre, ← Measure.map_apply horb_meas hT_closed.measurableSet,
    map_orthSphereOrbit_orthogonalHaar (n + 1) u, smul_apply, smul_eq_mul]
  change ENNReal.ofReal (c * ε ^ (n + 1)) ≤ (σ univ)⁻¹ * σ T
  rw [hT_eq, lintegral_toSphere_fin_succ n (measurable_const.indicator hT_closed.measurableSet)]
  let J : Set ℝ := Ioo (Real.pi / 2 - ε / R₀) (Real.pi / 2 - ε / (2 * R₀))
  have hεR_le_one : ε / R₀ ≤ 1 := (div_le_one hR₀).mpr (hεz.trans hzR)
  have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
  have hJ_sub : J ⊆ Ioo (-Real.pi / 2) (Real.pi / 2) := fun s hs ↦ by
    have hpos_half : 0 < ε / (2 * R₀) := by positivity
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hJ_bound : ∀ s ∈ J,
      ENNReal.ofReal ((ε / (Real.pi * R₀)) ^ n) * σn univ ≤
        ENNReal.ofReal (Real.cos s ^ n) *
          ∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            T.indicator oneT (sphereSlice η s) ∂σn := fun s hs ↦ by
    set φ : ℝ := Real.pi / 2 - s
    have hφ_lo : ε / (2 * R₀) < φ := by dsimp [φ]; linarith [hs.2]
    have hφ_hi : φ < ε / R₀ := by dsimp [φ]; linarith [hs.1]
    have hφ_pos : 0 ≤ φ := by linarith [show 0 < ε / (2 * R₀) by positivity]
    have hφ_pi : φ ≤ Real.pi / 2 := by linarith
    have hcos_eq : Real.cos s = Real.sin φ := by
      change Real.cos s = Real.sin (Real.pi / 2 - s)
      rw [Real.sin_pi_div_two_sub]
    have hcos_le : Real.cos s ≤ ε / ‖z‖ := by
      calc Real.cos s = Real.sin φ := hcos_eq
        _ ≤ φ := Real.sin_le hφ_pos
        _ ≤ ε / R₀ := hφ_hi.le
        _ ≤ ε / ‖z‖ := div_le_div_of_nonneg_left hε.le hz_pos hzR
    have hmem_T : ∀ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        sphereSlice η s ∈ T := fun η ↦ by
      have hcos_nn : 0 ≤ Real.cos s := by
        rw [hcos_eq]; exact Real.sin_nonneg_of_nonneg_of_le_pi hφ_pos (by linarith)
      change ‖z‖ * ‖euclideanDropLast (n + 1) (sphereSlice η s).val‖ ≤ ε
      rw [euclideanDropLast_sphereSlice, norm_smul, norm_eq_of_mem_sphere η, mul_one,
        Real.norm_of_nonneg hcos_nn]
      exact (le_div_iff₀' hz_pos).mp hcos_le
    have hind_eq : (∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        T.indicator oneT (sphereSlice η s) ∂σn) = σn univ := by
      have h1 : (fun η ↦ T.indicator oneT (sphereSlice η s)) = fun _ ↦ 1 := by
        ext η; exact indicator_of_mem (hmem_T η) oneT
      rw [h1, lintegral_const, one_mul]
    rw [hind_eq]
    have hcos_ge : ε / (Real.pi * R₀) ≤ Real.cos s := by
      have halg : 2 / Real.pi * (ε / (2 * R₀)) = ε / (Real.pi * R₀) := by
        have hpi_ne := Real.pi_ne_zero
        have hR_ne := hR₀.ne'
        field_simp
      calc ε / (Real.pi * R₀) = 2 / Real.pi * (ε / (2 * R₀)) := halg.symm
        _ ≤ 2 / Real.pi * φ :=
            mul_le_mul_of_nonneg_left hφ_lo.le (div_nonneg zero_le_two Real.pi_pos.le)
        _ ≤ Real.sin φ := Real.mul_le_sin hφ_pos hφ_pi
        _ = Real.cos s := hcos_eq.symm
    have hpow_le : ENNReal.ofReal ((ε / (Real.pi * R₀)) ^ n) ≤
        ENNReal.ofReal (Real.cos s ^ n) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hcos_ge n)
    gcongr
  have hvol_J : volume J = ENNReal.ofReal (ε / (2 * R₀)) := by
    dsimp [J]
    rw [Real.volume_Ioo]
    congr 1
    ring
  calc ENNReal.ofReal (c * ε ^ (n + 1))
      = (σ univ)⁻¹ * (volume J * (ENNReal.ofReal ((ε / (Real.pi * R₀)) ^ n) * σn univ)) := by
        have hσ_eq : (σ univ)⁻¹ = ENNReal.ofReal ((σ.real univ)⁻¹) := by
          rw [Measure.real_def, ← ENNReal.toReal_inv,
            ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hσ_ne0)]
        have hσn_eq : σn univ = ENNReal.ofReal (σn.real univ) := by
          rw [Measure.real_def, ENNReal.ofReal_toReal hσn_top]
        rw [hvol_J, hσ_eq, hσn_eq, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [c]
        rw [div_pow, div_pow, one_pow, pow_succ]
        have hσ_ne := hσ_real_pos.ne'
        have hR_ne := hR₀.ne'
        have hpi_ne := Real.pi_ne_zero
        field_simp
    _ ≤ (σ univ)⁻¹ * ∫⁻ s in J,
          ENNReal.ofReal (Real.cos s ^ n) *
            ∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
              T.indicator oneT (sphereSlice η s) ∂σn := by
        have hstep : volume J * (ENNReal.ofReal ((ε / (Real.pi * R₀)) ^ n) * σn univ) ≤
            ∫⁻ s in J, ENNReal.ofReal (Real.cos s ^ n) *
              ∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
                T.indicator oneT (sphereSlice η s) ∂σn := by
          calc volume J * (ENNReal.ofReal ((ε / (Real.pi * R₀)) ^ n) * σn univ)
              = ∫⁻ _ in J, ENNReal.ofReal ((ε / (Real.pi * R₀)) ^ n) * σn univ := by
                  rw [setLIntegral_const, mul_comm]
            _ ≤ ∫⁻ s in J, ENNReal.ofReal (Real.cos s ^ n) *
                  ∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
                    T.indicator oneT (sphereSlice η s) ∂σn :=
                setLIntegral_mono' measurableSet_Ioo hJ_bound
        gcongr
    _ ≤ (σ univ)⁻¹ * ∫⁻ s in Ioo (-Real.pi / 2) (Real.pi / 2),
          ENNReal.ofReal (Real.cos s ^ n) *
            ∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
              T.indicator oneT (sphereSlice η s) ∂σn := by
        have hstep := lintegral_mono_set
          (μ := volume)
          (f := fun s ↦ ENNReal.ofReal (Real.cos s ^ n) *
            ∫⁻ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
              T.indicator oneT (sphereSlice η s) ∂σn)
          hJ_sub
        gcongr

/-- **Uniform `ε ^ m` orthogonal-group tube lower bound**: for `1 ≤ m` and `0 < R₀`, there exists
`c > 0` such that whenever `0 < ε ≤ ‖z‖ ≤ R₀` in `EuclideanSpace ℝ (Fin (m + 1))`, the Haar measure
of `{Q | ‖orthHyperplaneProj m Q z‖ ≤ ε}` is at least `ENNReal.ofReal (c * ε ^ m)`. -/
theorem le_measure_orthHyperplaneProj_norm_le {m : ℕ} (hm : 1 ≤ m)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (z : EuclideanSpace ℝ (Fin (m + 1))) (ε : ℝ),
      0 < ε → ε ≤ ‖z‖ → ‖z‖ ≤ R₀ →
        ENNReal.ofReal (c * ε ^ m) ≤
          orthogonalHaarProbMeasure (m + 1)
            {Q | ‖orthHyperplaneProj m Q z‖ ≤ ε} := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  exact le_measure_orthHyperplaneProj_norm_le_succ n hR₀

end MeasureTheory
