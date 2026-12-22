module

public import PaperLib.Geometry.Convex.ConicIntrinsicVolume.PolyhedralPartition
public import TauCeti.Geometry.Convex.Cone.Face.Finite
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Projection

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Polyhedral Conic Intrinsic Volumes and the Master Steiner Formula

This module develops the intrinsic volume theory of finitely generated (polyhedral) pointed cones
`P : PointedCone ℝ E` in a finite-dimensional real inner product space `E`, building on the face
partition and Moreau decomposition of `PolyhedralPartition`:

1. **Gaussian splitting and radial-conic pushforward**: orthogonal projection of `stdGaussian E`
   splits independently over `K` and `Kᗮ`
   (`Submodule.map_orthogonalProjectionOnto_pair_stdGaussian`),
   and restricting `stdGaussian W` to any measurable positive-cone splits radially into
   `stdGaussian W C • chiSquaredMeasure (Module.finrank ℝ W)`
   (`ProbabilityTheory.map_norm_sq_restrict_stdGaussian`,
   `ProbabilityTheory.setIntegral_comp_norm_sq_stdGaussian`).
2. **Face-level and degree-level polyhedral conic intrinsic volumes**: for each face `F : P.Face`,
   we define its relative-interior Gaussian probability `F.relintGaussianProb`, its orthogonal
   normal-cone Gaussian probability `F.normalGaussianProb hP`, and their product
   `F.polyhedralFaceIntrinsicVolume hP`, proving its identification with the standard Gaussian
   measure of `{z : E | (ProperCone.ofFG P hP).proj z ∈ F.relint}`. Summing over faces of
   linear-span dimension `k` defines `PointedCone.FG.polyhedralIntrinsicVolume hP k`.
3. **Core properties**: nonnegativity, vanishing above `Module.finrank ℝ E`, total mass `1`
   (`PointedCone.FG.sum_polyhedralIntrinsicVolume`), and invariance under linear isometric
   equivalences (`PointedCone.FG.polyhedralIntrinsicVolume_map`,
   `PointedCone.FG.polyhedralIntrinsicVolume_comap`).
4. **Polyhedral Master Steiner formula**: pushing `ProbabilityTheory.stdGaussian E` forward along
   `z ↦ (‖(ProperCone.ofFG P hP).proj z‖ ^ 2, ‖(ProperCone.ofFG P hP).polar.proj z‖ ^ 2)` yields
   the mixture `∑ k, v_k(P) • (χ²_k ⊗ χ²_{n - k})`
   (`PointedCone.FG.map_norm_sq_proj_prod_polar_proj_stdGaussian`), integrating to
   `PointedCone.FG.polyhedral_master_steiner` for every bounded Borel observable on `[0, ∞)²`.
5. **Non-vacuity witnesses**: exact intrinsic volume computations for `⊥`, `⊤`, and the planar
   nonnegative orthant `ProperCone.nonnegOrthant (Fin 2)` (`v₀ = 1/4`, `v₁ = 1/2`, `v₂ = 1/4`).

## Main declarations

- `Submodule.map_orthogonalProjectionOnto_pair_stdGaussian`,
  `ProbabilityTheory.map_norm_sq_restrict_stdGaussian`,
  `ProbabilityTheory.setIntegral_comp_norm_sq_stdGaussian`.
- `PointedCone.Face.relintGaussianProb`, `PointedCone.Face.normalGaussianProb`,
  `PointedCone.Face.polyhedralFaceIntrinsicVolume`,
  `PointedCone.Face.polyhedralFaceIntrinsicVolume_eq_measureReal_proj`.
- `PointedCone.FG.faceFinset`, `PointedCone.FG.polyhedralIntrinsicVolume`,
  `PointedCone.FG.polyhedralIntrinsicVolume_eq_sum`,
  `PointedCone.FG.polyhedralIntrinsicVolume_eq_sum_measureReal_proj`,
  `PointedCone.FG.sum_polyhedralIntrinsicVolume`, `PointedCone.FG.polyhedralIntrinsicVolume_map`,
  `PointedCone.FG.polyhedralIntrinsicVolume_comap`.
- `PointedCone.FG.map_norm_sq_proj_prod_polar_proj_stdGaussian`,
  `PointedCone.FG.polyhedral_master_steiner`.
- `PointedCone.FG.ofFG_fg_bot`, `PointedCone.FG.ofFG_fg_top`,
  `PointedCone.FG.polyhedralIntrinsicVolume_bot`, `PointedCone.FG.polyhedralIntrinsicVolume_top`,
  `ProperCone.polyhedralIntrinsicVolume_nonnegOrthant_fin2_zero`,
  `ProperCone.polyhedralIntrinsicVolume_nonnegOrthant_fin2_one`,
  `ProperCone.polyhedralIntrinsicVolume_nonnegOrthant_fin2_two`.

## References

* Houshan Fu, Suijie Wang, *Log-Concavity of Conic Intrinsic Volumes*, arXiv:2607.17278 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

/-! ### 1. Orthogonal Gaussian projection pair and radial-conic pushforward -/

section GaussianConicHelpers

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The joint law of the orthogonal projections of a standard Gaussian vector onto a subspace `K`
and its orthogonal complement `Kᗮ` is the product of the standard Gaussians on `K` and `Kᗮ`. -/
theorem map_orthogonalProjectionOnto_pair_stdGaussian (K : Submodule ℝ E) :
    (ProbabilityTheory.stdGaussian E).map
        (fun z : E ↦ (K.orthogonalProjectionOnto z, Kᗮ.orthogonalProjectionOnto z)) =
      (ProbabilityTheory.stdGaussian K).prod (ProbabilityTheory.stdGaussian Kᗮ) := by
  let Ks : Fin 2 → Submodule ℝ E := fun i ↦ if i = 0 then K else Kᗮ
  have hKs : Pairwise fun i j : Fin 2 ↦ Ks i ⟂ Ks j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Submodule.isOrtho_orthogonal_right K
    · exact Submodule.isOrtho_orthogonal_left K
    · exact absurd rfl hij
  have hpi := TauCeti.Probability.map_orthogonalProjectionOnto_stdGaussian_pi Ks hKs
  let e : (∀ i : Fin 2, ↥(Ks i)) ≃ᵐ ↥K × ↥Kᗮ :=
    MeasurableEquiv.piFinTwo (fun i ↦ ↥(Ks i))
  have hmp : MeasurePreserving e
      (Measure.pi fun i : Fin 2 ↦ ProbabilityTheory.stdGaussian (Ks i))
      ((ProbabilityTheory.stdGaussian K).prod (ProbabilityTheory.stdGaussian Kᗮ)) := by
    simpa [e, Ks] using
      MeasureTheory.measurePreserving_piFinTwo
        (fun i : Fin 2 ↦ ProbabilityTheory.stdGaussian (Ks i))
  have hcomp :
      (fun z : E ↦ (K.orthogonalProjectionOnto z, Kᗮ.orthogonalProjectionOnto z)) =
        ⇑e ∘ (fun z : E ↦ fun i : Fin 2 ↦ (Ks i).orthogonalProjectionOnto z) := by
    ext z <;> rfl
  rw [hcomp, ← Measure.map_map e.measurable (by fun_prop), hpi, hmp.map_eq]

end Submodule

namespace ProbabilityTheory

/-- Pushing the restriction of `stdGaussian W` to any measurable positive-cone `C ⊆ W` forward by
`‖·‖ ^ 2` gives `(stdGaussian W C) • chiSquaredMeasure (Module.finrank ℝ W)`. -/
theorem map_norm_sq_restrict_stdGaussian (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {C : Set W} (hC_meas : MeasurableSet C)
    (hC_pos : ∀ {c : ℝ}, 0 < c → ∀ x : W, c • x ∈ C ↔ x ∈ C) :
    ((ProbabilityTheory.stdGaussian W).restrict C).map (fun x : W ↦ ‖x‖ ^ 2) =
      (ProbabilityTheory.stdGaussian W C) •
        TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ W) := by
  rcases subsingleton_or_nontrivial W with hW | hW
  · have hzero : (fun x : W ↦ ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      funext x
      rw [Subsingleton.elim x 0, norm_zero, zero_pow two_ne_zero]
    have hdim : Module.finrank ℝ W = 0 := Module.finrank_zero_of_subsingleton
    rw [hzero, Measure.map_const, Measure.restrict_apply_univ, hdim, Nat.cast_zero,
      TauCeti.Probability.chiSquaredMeasure_zero]
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : W)
    let γ := ProbabilityTheory.stdGaussian W
    let e : Metric.sphere (0 : W) 1 :=
      ⟨NormedSpace.normalize x₀, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hx₀)⟩
    have hae_ne : ∀ᵐ x ∂γ, x ≠ 0 := by
      have hpre : (fun x : W ↦ ‖x‖) ⁻¹' {0} = ({0} : Set W) := by ext; simp
      have h0 : γ {0} = 0 := by
        rw [← hpre, ← Measure.map_apply measurable_norm (measurableSet_singleton 0),
          TauCeti.Probability.stdGaussian_map_norm W]
        exact measure_mono_null (fun r (hr : r = 0) ↦ by simp [hr])
          (ae_iff.1 (TauCeti.Probability.ae_pos_chiMeasure (Nat.cast_pos.2 Module.finrank_pos)))
      rw [ae_iff]; simpa using h0
    let S : Set (Metric.sphere (0 : W) 1) := ((↑) : Metric.sphere (0 : W) 1 → W) ⁻¹' C
    let Φ : W → Metric.sphere (0 : W) 1 × ℝ := fun x ↦ (TauCeti.sphereDirection e x, ‖x‖)
    have hS : MeasurableSet S := hC_meas.preimage continuous_subtypeVal.measurable
    have hΦ : Measurable Φ := (TauCeti.measurable_sphereDirection e).prodMk measurable_norm
    have hC_ae : C =ᵐ[γ] Φ ⁻¹' (S ×ˢ Set.univ) := by
      change ∀ᵐ x ∂γ, x ∈ C ↔ x ∈ Φ ⁻¹' (S ×ˢ Set.univ)
      filter_upwards [hae_ne] with x hx
      simp only [Φ, S, mem_preimage, mem_prod, mem_univ, and_true]
      conv_lhs => rw [← TauCeti.norm_smul_sphereDirection e x]
      exact hC_pos (norm_pos_iff.mpr hx) (TauCeti.sphereDirection e x : W)
    let _ : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (Module.finrank ℝ W) 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
    have hprod_map : ∀ (T : Set (Metric.sphere (0 : W) 1)) (B : Set ℝ),
        MeasurableSet T → MeasurableSet B →
        γ (Φ ⁻¹' (T ×ˢ B)) = TauCeti.Probability.uniformSphereMeasure W T *
          TauCeti.Probability.chiMeasure (Module.finrank ℝ W) 1 B := fun T B hT hB ↦ by
      rw [← Measure.map_apply hΦ (hT.prod hB),
        TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e, Measure.prod_prod]
    have hγC : γ C = TauCeti.Probability.uniformSphereMeasure W S := by
      rw [measure_congr hC_ae, hprod_map S Set.univ hS MeasurableSet.univ, measure_univ, mul_one]
    ext A hA
    have hA_sq : MeasurableSet ((fun r : ℝ ↦ r ^ 2) ⁻¹' A) :=
      hA.preimage (measurable_id.pow_const 2)
    have hpre : (fun x : W ↦ ‖x‖ ^ 2) ⁻¹' A = Φ ⁻¹' (Set.univ ×ˢ ((fun r : ℝ ↦ r ^ 2) ⁻¹' A)) := by
      ext x; simp [Φ]
    have hchi_sq : TauCeti.Probability.chiMeasure (Module.finrank ℝ W) 1
          ((fun r : ℝ ↦ r ^ 2) ⁻¹' A) =
        TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ W) A := by
      rw [← Measure.map_apply (by fun_prop : Measurable fun r : ℝ ↦ r ^ 2) hA,
        TauCeti.Probability.chiMeasure_map_sq zero_lt_one, Measure.map_apply (by fun_prop) hA]
      simp [one_pow]
    rw [Measure.map_apply (by fun_prop) hA,
      Measure.restrict_apply ((by fun_prop : Measurable _) hA),
      inter_comm, _root_.smul_apply, smul_eq_mul,
      measure_congr (hC_ae.inter Filter.EventuallyEqSet.rfl),
      hpre, ← preimage_inter, Set.prod_inter_prod, inter_univ, univ_inter,
      hprod_map S _ hS hA_sq, hγC, hchi_sq]

/-- Polar radial splitting of Gaussian expectations over positive-scaling-invariant Borel sets:
for measurable `C ⊆ W` with `c • x ∈ C ↔ x ∈ C` (`c > 0`) and measurable `φ : ℝ → ℝ`,
`∫ x in C, φ (‖x‖ ^ 2) ∂stdGaussian W = (stdGaussian W).real C * ∫ r, φ r ∂χ²_d`. -/
theorem setIntegral_comp_norm_sq_stdGaussian (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {C : Set W} (hC_meas : MeasurableSet C)
    (hC_pos : ∀ {c : ℝ}, 0 < c → ∀ x : W, c • x ∈ C ↔ x ∈ C)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) :
    ∫ x in C, φ (‖x‖ ^ 2) ∂(ProbabilityTheory.stdGaussian W) =
      (ProbabilityTheory.stdGaussian W).real C *
        ∫ r : ℝ, φ r ∂TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ W) := by
  have hcomp : ∫ x in C, φ (‖x‖ ^ 2) ∂(ProbabilityTheory.stdGaussian W) =
      ∫ y : ℝ, φ y ∂(((ProbabilityTheory.stdGaussian W).restrict C).map (fun x : W ↦ ‖x‖ ^ 2)) :=
    (integral_map (by fun_prop) hφ_meas.aestronglyMeasurable).symm
  rw [hcomp, map_norm_sq_restrict_stdGaussian W hC_meas hC_pos, integral_smul_measure, smul_eq_mul,
    measureReal_def]

end ProbabilityTheory

end GaussianConicHelpers

/-! ### 2. Face-level and degree-level polyhedral conic intrinsic volumes -/

namespace PointedCone

section FaceFinset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Canonical `Finset` enumerating the finite face lattice of a finitely generated pointed cone
`P : PointedCone ℝ E`. -/
noncomputable def FG.faceFinset {P : PointedCone ℝ E} (hP : P.FG) : Finset P.Face :=
  (Set.finite_univ_iff.mpr (PointedCone.FG.finite_face hP)).toFinset

/-- Definitional unfolding of `PointedCone.FG.faceFinset`. -/
lemma FG.faceFinset_def {P : PointedCone ℝ E} (hP : P.FG) :
    FG.faceFinset hP = (Set.finite_univ_iff.mpr (PointedCone.FG.finite_face hP)).toFinset := rfl

/-- Every face of `P` belongs to `FG.faceFinset hP`. -/
@[simp] lemma FG.mem_faceFinset {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) :
    F ∈ FG.faceFinset hP := by
  rw [FG.faceFinset_def, Set.Finite.mem_toFinset]
  trivial

end FaceFinset

section FaceGaussianDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Standard Gaussian probability `γ_{L_F}(relint_{L_F}(F))` of a face's relative interior
inside its linear span `F.spanSubmodule`. -/
noncomputable def Face.relintGaussianProb {P : PointedCone ℝ E} (F : P.Face) : ℝ :=
  (ProbabilityTheory.stdGaussian F.spanSubmodule).real F.relintInSpan

/-- Definitional unfolding of `PointedCone.Face.relintGaussianProb`. -/
lemma Face.relintGaussianProb_def {P : PointedCone ℝ E} (F : P.Face) :
    F.relintGaussianProb = (ProbabilityTheory.stdGaussian F.spanSubmodule).real F.relintInSpan :=
  rfl

/-- Nonnegativity of `PointedCone.Face.relintGaussianProb`. -/
theorem Face.relintGaussianProb_nonneg {P : PointedCone ℝ E} (F : P.Face) :
    0 ≤ F.relintGaussianProb :=
  measureReal_nonneg

/-- Upper bound `F.relintGaussianProb ≤ 1`. -/
theorem Face.relintGaussianProb_le_one {P : PointedCone ℝ E} (F : P.Face) :
    F.relintGaussianProb ≤ 1 := by
  rw [Face.relintGaussianProb_def]
  exact measureReal_le_one

/-- Standard Gaussian probability `γ_{L_F^⊥}(N_F^⊥(P))` of the orthogonal normal cone to `P`
along a face `F : P.Face`. -/
noncomputable def Face.normalGaussianProb {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) : ℝ :=
  (ProbabilityTheory.stdGaussian F.spanSubmoduleᗮ).real (F.normalConeInOrth hP)

/-- Definitional unfolding of `PointedCone.Face.normalGaussianProb`. -/
lemma Face.normalGaussianProb_def {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) :
    F.normalGaussianProb hP =
      (ProbabilityTheory.stdGaussian F.spanSubmoduleᗮ).real (F.normalConeInOrth hP) :=
  rfl

/-- Nonnegativity of `PointedCone.Face.normalGaussianProb`. -/
theorem Face.normalGaussianProb_nonneg {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) :
    0 ≤ F.normalGaussianProb hP :=
  measureReal_nonneg

/-- Upper bound `F.normalGaussianProb hP ≤ 1`. -/
theorem Face.normalGaussianProb_le_one {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) :
    F.normalGaussianProb hP ≤ 1 := by
  rw [Face.normalGaussianProb_def]
  exact measureReal_le_one

/-- The polyhedral intrinsic volume contribution `v_F(P) = γ_{L_F}(relint_{L_F} F) *
γ_{L_F^⊥}(N_F^⊥(P))` attached to a single face `F : P.Face`. -/
noncomputable def Face.polyhedralFaceIntrinsicVolume {P : PointedCone ℝ E} (hP : P.FG)
    (F : P.Face) : ℝ :=
  F.relintGaussianProb * F.normalGaussianProb hP

/-- Definitional unfolding of `PointedCone.Face.polyhedralFaceIntrinsicVolume`. -/
lemma Face.polyhedralFaceIntrinsicVolume_def {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) :
    F.polyhedralFaceIntrinsicVolume hP = F.relintGaussianProb * F.normalGaussianProb hP := rfl

/-- Nonnegativity of `PointedCone.Face.polyhedralFaceIntrinsicVolume`. -/
theorem Face.polyhedralFaceIntrinsicVolume_nonneg {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) :
    0 ≤ F.polyhedralFaceIntrinsicVolume hP :=
  mul_nonneg F.relintGaussianProb_nonneg (F.normalGaussianProb_nonneg hP)

/-- Upper bound `F.polyhedralFaceIntrinsicVolume hP ≤ 1`. -/
theorem Face.polyhedralFaceIntrinsicVolume_le_one {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) :
    F.polyhedralFaceIntrinsicVolume hP ≤ 1 :=
  (mul_le_mul F.relintGaussianProb_le_one (F.normalGaussianProb_le_one hP)
    (F.normalGaussianProb_nonneg hP) zero_le_one).trans_eq (one_mul 1)

/-- The `k`-th polyhedral conic intrinsic volume `v_k(P)` of a finitely generated pointed cone
`P : PointedCone ℝ E`, summing `F.polyhedralFaceIntrinsicVolume hP` over all faces `F : P.Face`
with `Module.finrank ℝ F.spanSubmodule = k`. -/
noncomputable def FG.polyhedralIntrinsicVolume {P : PointedCone ℝ E} (hP : P.FG) (k : ℕ) : ℝ :=
  ∑ F ∈ (FG.faceFinset hP).filter (fun F : P.Face ↦ Module.finrank ℝ F.spanSubmodule = k),
    F.polyhedralFaceIntrinsicVolume hP

/-- Definitional unfolding of `PointedCone.FG.polyhedralIntrinsicVolume`. -/
lemma FG.polyhedralIntrinsicVolume_def {P : PointedCone ℝ E} (hP : P.FG) (k : ℕ) :
    FG.polyhedralIntrinsicVolume hP k =
      ∑ F ∈ (FG.faceFinset hP).filter (fun F : P.Face ↦ Module.finrank ℝ F.spanSubmodule = k),
        F.polyhedralFaceIntrinsicVolume hP :=
  rfl

/-- Sum formula over any `[Fintype P.Face]` instance for `PointedCone.FG.polyhedralIntrinsicVolume`.
-/
theorem FG.polyhedralIntrinsicVolume_eq_sum {P : PointedCone ℝ E} (hP : P.FG) [Fintype P.Face]
    (k : ℕ) :
    FG.polyhedralIntrinsicVolume hP k =
      ∑ F : P.Face with Module.finrank ℝ F.spanSubmodule = k,
        F.polyhedralFaceIntrinsicVolume hP := by
  rw [FG.polyhedralIntrinsicVolume_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext F
  simp

/-- Nonnegativity of `PointedCone.FG.polyhedralIntrinsicVolume`. -/
theorem FG.polyhedralIntrinsicVolume_nonneg {P : PointedCone ℝ E} (hP : P.FG) (k : ℕ) :
    0 ≤ FG.polyhedralIntrinsicVolume hP k :=
  Finset.sum_nonneg fun F _ ↦ F.polyhedralFaceIntrinsicVolume_nonneg hP

/-- Polyhedral conic intrinsic volumes vanish above the ambient space dimension. -/
theorem FG.polyhedralIntrinsicVolume_eq_zero_of_lt {P : PointedCone ℝ E} (hP : P.FG) {k : ℕ}
    (hk : Module.finrank ℝ E < k) :
    FG.polyhedralIntrinsicVolume hP k = 0 := by
  rw [FG.polyhedralIntrinsicVolume_def]
  refine Finset.sum_eq_zero fun F hF ↦ ?_
  have hdim : Module.finrank ℝ F.spanSubmodule = k := (Finset.mem_filter.mp hF).2
  have hle : Module.finrank ℝ F.spanSubmodule ≤ Module.finrank ℝ E :=
    Submodule.finrank_le F.spanSubmodule
  omega

end FaceGaussianDefs

section FaceVolumes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gaussian projection formula for a single face: `F.polyhedralFaceIntrinsicVolume hP` equals
`(stdGaussian E).real {z | (ProperCone.ofFG P hP).proj z ∈ F.relint}`. -/
theorem Face.polyhedralFaceIntrinsicVolume_eq_measureReal_proj {P : PointedCone ℝ E} (hP : P.FG)
    (F : P.Face) :
    F.polyhedralFaceIntrinsicVolume hP =
      (ProbabilityTheory.stdGaussian E).real
        {z : E | (ProperCone.ofFG P hP).proj z ∈ F.relint} := by
  let π : E → F.spanSubmodule × F.spanSubmoduleᗮ :=
    fun z ↦ (F.spanSubmodule.orthogonalProjectionOnto z,
      F.spanSubmoduleᗮ.orthogonalProjectionOnto z)
  have hπ_meas : Measurable π := by fun_prop
  have hpre : {z : E | (ProperCone.ofFG P hP).proj z ∈ F.relint} =
      π ⁻¹' (F.relintInSpan ×ˢ F.normalConeInOrth hP) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, π]
    exact (FG.mem_relintInSpan_and_mem_normalConeInOrth_iff hP F z).symm
  have hmap : (ProbabilityTheory.stdGaussian E).map π =
      (ProbabilityTheory.stdGaussian F.spanSubmodule).prod
        (ProbabilityTheory.stdGaussian F.spanSubmoduleᗮ) :=
    Submodule.map_orthogonalProjectionOnto_pair_stdGaussian F.spanSubmodule
  have hm := congrArg (fun μ : Measure (F.spanSubmodule × F.spanSubmoduleᗮ) ↦
      μ.real (F.relintInSpan ×ˢ F.normalConeInOrth hP)) hmap
  rw [map_measureReal_apply hπ_meas
      (F.measurableSet_relintInSpan.prod (F.measurableSet_normalConeInOrth hP)),
    ← hpre, measureReal_prod_prod] at hm
  rw [Face.polyhedralFaceIntrinsicVolume_def, Face.relintGaussianProb_def,
    Face.normalGaussianProb_def, hm]

/-- Gaussian projection representation of the `k`-th polyhedral conic intrinsic volume:
`v_k(P) = ∑_{F : dim L_F = k} (stdGaussian E).real {z | (ProperCone.ofFG P hP).proj z ∈ F.relint}`.
-/
theorem FG.polyhedralIntrinsicVolume_eq_sum_measureReal_proj {P : PointedCone ℝ E} (hP : P.FG)
    (k : ℕ) :
    FG.polyhedralIntrinsicVolume hP k =
      ∑ F ∈ (FG.faceFinset hP).filter (fun F : P.Face ↦ Module.finrank ℝ F.spanSubmodule = k),
        (ProbabilityTheory.stdGaussian E).real
          {z : E | (ProperCone.ofFG P hP).proj z ∈ F.relint} := by
  rw [FG.polyhedralIntrinsicVolume_def]
  refine Finset.sum_congr rfl fun F _ ↦ F.polyhedralFaceIntrinsicVolume_eq_measureReal_proj hP

/-- The polyhedral conic intrinsic volumes of `P` sum to `1` over `0 ≤ k ≤ finrank ℝ E`. -/
theorem FG.sum_polyhedralIntrinsicVolume {P : PointedCone ℝ E} (hP : P.FG) :
    ∑ k ∈ Finset.range (Module.finrank ℝ E + 1), FG.polyhedralIntrinsicVolume hP k = 1 := by
  have hfib :
      ∑ F ∈ FG.faceFinset hP, F.polyhedralFaceIntrinsicVolume hP =
        ∑ k ∈ Finset.range (Module.finrank ℝ E + 1), FG.polyhedralIntrinsicVolume hP k := by
    simp_rw [FG.polyhedralIntrinsicVolume_def]
    rw [Finset.sum_fiberwise_of_maps_to (t := Finset.range (Module.finrank ℝ E + 1))
      (g := fun F : P.Face ↦ Module.finrank ℝ F.spanSubmodule)
      (fun F _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le F.spanSubmodule)))]
  rw [← hfib]
  have hmeas : ∀ F ∈ FG.faceFinset hP,
      MeasurableSet {z : E | (ProperCone.ofFG P hP).proj z ∈ F.relint} := fun F _ ↦
    F.measurableSet_relint.preimage (ProperCone.ofFG P hP).continuous_proj.measurable
  have hdisj : Set.PairwiseDisjoint (FG.faceFinset hP : Set P.Face)
      (fun F : P.Face ↦ {z : E | (ProperCone.ofFG P hP).proj z ∈ F.relint}) := by
    intro F₁ _ F₂ _ hne
    exact Set.disjoint_left.mpr fun z h1 h2 ↦
      (Face.relint_disjoint hne).notMem_of_mem_left h1 h2
  have hunion : ⋃ F ∈ FG.faceFinset hP, {z : E | (ProperCone.ofFG P hP).proj z ∈ F.relint} =
      Set.univ := by
    ext z
    simp only [mem_iUnion, mem_ofPred_eq, FG.mem_faceFinset, exists_true_left, mem_univ, iff_true]
    obtain ⟨F, hF, -⟩ := FG.existsUnique_face_mem_relint hP ((ProperCone.ofFG P hP).proj_mem z)
    exact ⟨F, hF⟩
  calc
    ∑ F ∈ FG.faceFinset hP, F.polyhedralFaceIntrinsicVolume hP
      = ∑ F ∈ FG.faceFinset hP,
          (ProbabilityTheory.stdGaussian E).real
            {z : E | (ProperCone.ofFG P hP).proj z ∈ F.relint} :=
        Finset.sum_congr rfl fun F _ ↦ F.polyhedralFaceIntrinsicVolume_eq_measureReal_proj hP
    _ = (ProbabilityTheory.stdGaussian E).real
          (⋃ F ∈ FG.faceFinset hP, {z : E | (ProperCone.ofFG P hP).proj z ∈ F.relint}) :=
        (MeasureTheory.measureReal_biUnion_finset hdisj hmeas).symm
    _ = (ProbabilityTheory.stdGaussian E).real Set.univ := by rw [hunion]
    _ = 1 := probReal_univ

/-- Every polyhedral conic intrinsic volume lies at most `1`. -/
theorem FG.polyhedralIntrinsicVolume_le_one {P : PointedCone ℝ E} (hP : P.FG) (k : ℕ) :
    FG.polyhedralIntrinsicVolume hP k ≤ 1 := by
  by_cases hk : k ≤ Module.finrank ℝ E
  · have hmem : k ∈ Finset.range (Module.finrank ℝ E + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    calc
      FG.polyhedralIntrinsicVolume hP k
        ≤ ∑ j ∈ Finset.range (Module.finrank ℝ E + 1), FG.polyhedralIntrinsicVolume hP j :=
          Finset.single_le_sum (fun j _ ↦ FG.polyhedralIntrinsicVolume_nonneg hP j) hmem
      _ = 1 := FG.sum_polyhedralIntrinsicVolume hP
  · rw [FG.polyhedralIntrinsicVolume_eq_zero_of_lt hP (Nat.lt_of_not_ge hk)]
    exact zero_le_one

end FaceVolumes

section LinearMapFG

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Finite generation of pointed cones is preserved by linear images. -/
theorem FG.map {P : PointedCone ℝ E} (hP : P.FG) (f : E →ₗ[ℝ] F) :
    (P.map f).FG :=
  Submodule.FG.map (f : E →ₗ[Nonneg ℝ] F) hP

private def faceMapEquiv {P : PointedCone ℝ E} (e : E ≃ₗ[ℝ] F) :
    P.Face ≃ (P.map (e : E →ₗ[ℝ] F)).Face where
  toFun A :=
    { toSubmodule := A.toPointedCone.map (e : E →ₗ[ℝ] F)
      isFaceOf := A.isFaceOf.map_equiv e }
  invFun B :=
    { toSubmodule := B.toPointedCone.comap (e : E →ₗ[ℝ] F)
      isFaceOf := by
        have hEq : (P.map (e : E →ₗ[ℝ] F)).comap (e : E →ₗ[ℝ] F) = P := by
          ext x
          simp
        have hface : (B.toPointedCone.comap (e : E →ₗ[ℝ] F)).IsFaceOf
            ((P.map (e : E →ₗ[ℝ] F)).comap (e : E →ₗ[ℝ] F)) :=
          B.isFaceOf.comap (e : E →ₗ[ℝ] F)
        rwa [hEq] at hface }
  left_inv A := by
    apply PointedCone.Face.ext
    intro x
    change x ∈ (A.toPointedCone.map (e : E →ₗ[ℝ] F)).comap (e : E →ₗ[ℝ] F) ↔ x ∈ A.toPointedCone
    rw [PointedCone.mem_comap, PointedCone.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv B := by
    apply PointedCone.Face.ext
    intro y
    change y ∈ (B.toPointedCone.comap (e : E →ₗ[ℝ] F)).map (e : E →ₗ[ℝ] F) ↔ y ∈ B.toPointedCone
    rw [PointedCone.mem_map]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
      fun hy ↦ ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩⟩

end LinearMapFG

section NormedFaceMap

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Finite generation of pointed cones is preserved by pulling back along a linear isometry
equivalence. -/
theorem FG.comap {Q : PointedCone ℝ F} (hQ : Q.FG) (e : E ≃ₗᵢ[ℝ] F) :
    (Q.comap (e : E →ₗ[ℝ] F)).FG := by
  have hEq : Q.comap (e : E →ₗ[ℝ] F) = Q.map (e.symm : F →ₗ[ℝ] E) := by
    ext x
    simp only [PointedCone.mem_comap, PointedCone.mem_map]
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [hEq]
  exact FG.map hQ (e.symm : F →ₗ[ℝ] E)

private lemma faceMapEquiv_spanSubmodule {P : PointedCone ℝ E} (e : E ≃ₗ[ℝ] F) (A : P.Face) :
    (faceMapEquiv e A).spanSubmodule = Submodule.map (e : E →ₗ[ℝ] F) A.spanSubmodule := by
  rw [PointedCone.Face.spanSubmodule_def, PointedCone.Face.spanSubmodule_def]
  change Submodule.span ℝ (e '' (A : Set E)) =
    Submodule.map (e : E →ₗ[ℝ] F) (Submodule.span ℝ (A : Set E))
  exact (Submodule.map_span (e : E →ₗ[ℝ] F) (A : Set E)).symm

private lemma finrank_faceMapEquiv_spanSubmodule {P : PointedCone ℝ E} (e : E ≃ₗ[ℝ] F)
    (A : P.Face) :
    Module.finrank ℝ (faceMapEquiv e A).spanSubmodule = Module.finrank ℝ A.spanSubmodule := by
  rw [faceMapEquiv_spanSubmodule]
  exact LinearEquiv.finrank_map_eq e A.spanSubmodule

end NormedFaceMap

section CompleteFaceProj

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private lemma relint_faceMapEquiv {P : PointedCone ℝ E} (e : E ≃ₗᵢ[ℝ] F) (A : P.Face) :
    (faceMapEquiv e.toLinearEquiv A).relint = e '' A.relint := by
  let B := faceMapEquiv e.toLinearEquiv A
  let eL : A.spanSubmodule ≃ₗ[ℝ] B.spanSubmodule :=
    (e.toLinearEquiv.submoduleMap A.spanSubmodule).trans
      (LinearEquiv.ofEq _ _ (faceMapEquiv_spanSubmodule e.toLinearEquiv A).symm)
  let eH : A.spanSubmodule ≃ₜ B.spanSubmodule := eL.toContinuousLinearEquiv.toHomeomorph
  have heH_coe : ∀ x : A.spanSubmodule, (eH x : F) = e (x : E) := fun _ ↦ rfl
  have himg_set : eH '' (A.spanSubmodule.subtype ⁻¹' (A : Set E)) =
      B.spanSubmodule.subtype ⁻¹' (B : Set F) := by
    ext y
    simp only [mem_image, mem_preimage, Submodule.coe_subtype, SetLike.mem_coe]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ heH_coe x ▸ ⟨x, hx, rfl⟩, fun hy ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ :=
      PointedCone.mem_map.mp (hy : (y : F) ∈ A.toPointedCone.map (e : E →ₗ[ℝ] F))
    exact ⟨⟨x, A.mem_spanSubmodule_of_mem hx⟩, hx, Subtype.ext (by rw [heH_coe]; exact hxy)⟩
  have himg_inSpan : eH '' A.relintInSpan = B.relintInSpan := by
    rw [PointedCone.Face.relintInSpan_def, PointedCone.Face.relintInSpan_def,
      Homeomorph.image_interior, himg_set]
  ext z
  simp only [PointedCone.Face.mem_relint_iff, mem_image]
  refine ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun ⟨w, ⟨x, hx, hxw⟩, hwz⟩ ↦
    ⟨eH x, himg_inSpan ▸ ⟨x, hx, rfl⟩, by rw [heH_coe, hxw, hwz]⟩⟩
  obtain ⟨x, hx, rfl⟩ := himg_inSpan ▸ hy
  exact ⟨(x : E), ⟨x, hx, rfl⟩, by rw [← hyz, heH_coe]⟩

private lemma ofFG_map_proj {P : PointedCone ℝ E} (hP : P.FG) (e : E ≃ₗᵢ[ℝ] F) (z : E) :
    (ProperCone.ofFG (P.map (e : E →ₗ[ℝ] F)) (FG.map hP (e : E →ₗ[ℝ] F))).proj (e z) =
      e ((ProperCone.ofFG P hP).proj z) := by
  symm
  rw [ProperCone.eq_proj_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [ProperCone.mem_ofFG_iff, PointedCone.mem_map]
    exact ⟨(ProperCone.ofFG P hP).proj z, (ProperCone.ofFG P hP).proj_mem z, rfl⟩
  · rw [← map_sub, e.inner_map_map]; exact (ProperCone.ofFG P hP).inner_sub_proj_self z
  · rw [ProperCone.mem_polar_iff]; rintro y hy
    rw [ProperCone.mem_ofFG_iff, PointedCone.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← map_sub]; change ⟪e x, e (z - (ProperCone.ofFG P hP).proj z)⟫_ℝ ≤ 0; rw [e.inner_map_map]
    exact (ProperCone.mem_polar_iff.mp ((ProperCone.ofFG P hP).sub_proj_mem_polar z)) x hx

end CompleteFaceProj

section IsometryInvariance

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Invariance of polyhedral conic intrinsic volumes under linear isometric equivalences
(pushforward form). -/
theorem FG.polyhedralIntrinsicVolume_map {P : PointedCone ℝ E} (hP : P.FG) (e : E ≃ₗᵢ[ℝ] F)
    (k : ℕ) :
    FG.polyhedralIntrinsicVolume (FG.map hP (e : E →ₗ[ℝ] F)) k =
      FG.polyhedralIntrinsicVolume hP k := by
  symm
  rw [FG.polyhedralIntrinsicVolume_eq_sum_measureReal_proj,
    FG.polyhedralIntrinsicVolume_eq_sum_measureReal_proj]
  let φ : P.Face ≃ (P.map (e : E →ₗ[ℝ] F)).Face := faceMapEquiv (P := P) e.toLinearEquiv
  have hfin : ∀ A : P.Face,
      Module.finrank ℝ (φ A).spanSubmodule = Module.finrank ℝ A.spanSubmodule :=
    fun A ↦ finrank_faceMapEquiv_spanSubmodule e.toLinearEquiv A
  have hrel : ∀ A : P.Face, (φ A).relint = e '' A.relint := fun A ↦ relint_faceMapEquiv e A
  let Pe : ProperCone ℝ F := ProperCone.ofFG (P.map (e : E →ₗ[ℝ] F)) (FG.map hP (e : E →ₗ[ℝ] F))
  refine Finset.sum_bij (fun A _ ↦ φ A)
    (fun A hA ↦ by
      simp only [Finset.mem_filter, FG.mem_faceFinset, true_and, hfin] at hA ⊢; exact hA)
    (fun _ _ _ _ h ↦ φ.injective h)
    (fun B hB ↦ ⟨φ.symm B, by
      simp only [Finset.mem_filter, FG.mem_faceFinset, true_and] at hB ⊢
      rwa [← hfin (φ.symm B), φ.apply_symm_apply B], φ.apply_symm_apply B⟩)
    (fun A _ ↦ ?_)
  have hpre :
      e ⁻¹' {w : F | Pe.proj w ∈ (φ A).relint} =
        {z : E | (ProperCone.ofFG P hP).proj z ∈ A.relint} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, Pe]
    rw [ofFG_map_proj hP e z, hrel A]
    simp only [mem_image]
    exact ⟨fun ⟨u, hu, hu_eq⟩ ↦ e.injective hu_eq ▸ hu, fun hz ↦ ⟨_, hz, rfl⟩⟩
  have hmeasA : MeasurableSet {w : F | Pe.proj w ∈ (φ A).relint} :=
    (φ A).measurableSet_relint.preimage Pe.continuous_proj.measurable
  rw [← ProbabilityTheory.stdGaussian_map e,
    map_measureReal_apply e.continuous.measurable hmeasA, hpre]

/-- Invariance of polyhedral conic intrinsic volumes under linear isometric equivalences
(pullback form). -/
theorem FG.polyhedralIntrinsicVolume_comap {Q : PointedCone ℝ F} (hQ : Q.FG) (e : E ≃ₗᵢ[ℝ] F)
    (k : ℕ) :
    FG.polyhedralIntrinsicVolume (FG.comap hQ e) k = FG.polyhedralIntrinsicVolume hQ k := by
  have hEq : Q.comap (e : E →ₗ[ℝ] F) = Q.map (e.symm : F →ₗ[ℝ] E) := by
    ext x
    simp only [PointedCone.mem_comap, PointedCone.mem_map]
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  have heq_fg : ∀ {P₁ P₂ : PointedCone ℝ E} (h : P₁ = P₂) (h₁ : P₁.FG) (h₂ : P₂.FG),
      FG.polyhedralIntrinsicVolume h₁ k = FG.polyhedralIntrinsicVolume h₂ k := by
    rintro P₁ _ rfl h₁ h₂; rfl
  rw [heq_fg hEq (FG.comap hQ e) (FG.map hQ (e.symm : F →ₗ[ℝ] E))]
  exact FG.polyhedralIntrinsicVolume_map hQ e.symm k

end IsometryInvariance

/-! ### 3. Polyhedral Master Steiner Formula -/

section PolyhedralMasterSteiner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma stdGaussian_restrict_norm_sq_apply {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {C : Set W} (hC_meas : MeasurableSet C)
    (hC_pos : ∀ {c : ℝ}, 0 < c → ∀ x : W, c • x ∈ C ↔ x ∈ C)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (ProbabilityTheory.stdGaussian W) (C ∩ {x : W | ‖x‖ ^ 2 ∈ A}) =
      (ProbabilityTheory.stdGaussian W C) *
        TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ W : ℝ) A := by
  have hm := congrArg (fun μ : Measure ℝ ↦ μ A)
    (ProbabilityTheory.map_norm_sq_restrict_stdGaussian W hC_meas hC_pos)
  rwa [Measure.map_apply (by fun_prop) hA,
    Measure.restrict_apply ((by fun_prop : Measurable fun x : W ↦ ‖x‖ ^ 2) hA),
    _root_.smul_apply, smul_eq_mul, inter_comm] at hm

private lemma stdGaussian_moreau_face_term {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (ProbabilityTheory.stdGaussian E)
        ({z : E | F.spanSubmodule.orthogonalProjectionOnto z ∈ F.relintInSpan ∧
            F.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈ F.normalConeInOrth hP} ∩
          (fun z : E ↦
            (‖(ProperCone.ofFG P hP).proj z‖ ^ 2,
              ‖(ProperCone.ofFG P hP).polar.proj z‖ ^ 2)) ⁻¹' (A ×ˢ B)) =
      ENNReal.ofReal (F.polyhedralFaceIntrinsicVolume hP) *
        (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ F.spanSubmodule : ℝ) A *
          TauCeti.Probability.chiSquaredMeasure
            ((Module.finrank ℝ E - Module.finrank ℝ F.spanSubmodule : ℕ) : ℝ) B) := by
  let π : E → F.spanSubmodule × F.spanSubmoduleᗮ :=
    fun z ↦ (F.spanSubmodule.orthogonalProjectionOnto z,
      F.spanSubmoduleᗮ.orthogonalProjectionOnto z)
  let SA : Set F.spanSubmodule := F.relintInSpan ∩ {x : F.spanSubmodule | ‖x‖ ^ 2 ∈ A}
  let SB : Set F.spanSubmoduleᗮ := F.normalConeInOrth hP ∩ {y : F.spanSubmoduleᗮ | ‖y‖ ^ 2 ∈ B}
  have hSA : MeasurableSet SA := F.measurableSet_relintInSpan.inter (hA.preimage (by fun_prop))
  have hSB : MeasurableSet SB :=
    (F.measurableSet_normalConeInOrth hP).inter (hB.preimage (by fun_prop))
  have hpreF :
      ({z : E | F.spanSubmodule.orthogonalProjectionOnto z ∈ F.relintInSpan ∧
          F.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈ F.normalConeInOrth hP} ∩
        (fun z : E ↦
          (‖(ProperCone.ofFG P hP).proj z‖ ^ 2,
            ‖(ProperCone.ofFG P hP).polar.proj z‖ ^ 2)) ⁻¹' (A ×ˢ B)) = π ⁻¹' (SA ×ˢ SB) := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod, SA, SB, π]
    refine ⟨fun ⟨⟨hp, hq⟩, hAm, hBm⟩ ↦ ?_, fun ⟨⟨hp, hpA⟩, ⟨hq, hqB⟩⟩ ↦ ?_⟩
    · have hproj := FG.moreau_face_partition_proj hP hp hq
      exact ⟨⟨hp, by simpa [hproj.1] using hAm⟩, ⟨hq, by simpa [hproj.2] using hBm⟩⟩
    · have hproj := FG.moreau_face_partition_proj hP hp hq
      exact ⟨⟨hp, hq⟩, by simpa [hproj.1] using hpA, by simpa [hproj.2] using hqB⟩
  have hnormA := stdGaussian_restrict_norm_sq_apply F.measurableSet_relintInSpan
    (fun hc _ ↦ F.smul_mem_relintInSpan_iff hc) hA
  have hnormB := stdGaussian_restrict_norm_sq_apply (F.measurableSet_normalConeInOrth hP)
    (fun hc _ ↦ F.smul_mem_normalConeInOrth_iff hP hc) hB
  have hdim_orth : Module.finrank ℝ F.spanSubmoduleᗮ =
      Module.finrank ℝ E - Module.finrank ℝ F.spanSubmodule := by
    have hsum := F.spanSubmodule.finrank_add_finrank_orthogonal; omega
  have hvol : ProbabilityTheory.stdGaussian F.spanSubmodule F.relintInSpan *
      ProbabilityTheory.stdGaussian F.spanSubmoduleᗮ (F.normalConeInOrth hP) =
      ENNReal.ofReal (F.polyhedralFaceIntrinsicVolume hP) := by
    rw [Face.polyhedralFaceIntrinsicVolume_def, Face.relintGaussianProb_def,
      Face.normalGaussianProb_def, measureReal_def, measureReal_def,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hpreF, ← Measure.map_apply (by fun_prop) (hSA.prod hSB),
    Submodule.map_orthogonalProjectionOnto_pair_stdGaussian, Measure.prod_prod]
  change (ProbabilityTheory.stdGaussian F.spanSubmodule) SA *
      (ProbabilityTheory.stdGaussian F.spanSubmoduleᗮ) SB = _
  rw [hnormA, hnormB, show ∀ a b c d : ℝ≥0∞, (a * b) * (c * d) = (a * c) * (b * d) from
    fun _ _ _ _ ↦ by ring, hvol, hdim_orth]

/-- **Polyhedral Master Steiner formula (measure form)**: pushing `stdGaussian E` forward along
`z ↦ (‖(ProperCone.ofFG P hP).proj z‖ ^ 2, ‖(ProperCone.ofFG P hP).polar.proj z‖ ^ 2)` gives the
mixture `∑ k ≤ finrank ℝ E, v_k(P) • (χ²_k ⊗ χ²_{n - k})`. -/
theorem FG.map_norm_sq_proj_prod_polar_proj_stdGaussian {P : PointedCone ℝ E} (hP : P.FG) :
    (ProbabilityTheory.stdGaussian E).map
        (fun z : E ↦
          (‖(ProperCone.ofFG P hP).proj z‖ ^ 2, ‖(ProperCone.ofFG P hP).polar.proj z‖ ^ 2)) =
      ∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
        ENNReal.ofReal (FG.polyhedralIntrinsicVolume hP k) •
          ((TauCeti.Probability.chiSquaredMeasure (k : ℝ)).prod
            (TauCeti.Probability.chiSquaredMeasure
              ((Module.finrank ℝ E - k : ℕ) : ℝ))) := by
  let Φ : E → ℝ × ℝ := fun z ↦
    (‖(ProperCone.ofFG P hP).proj z‖ ^ 2, ‖(ProperCone.ofFG P hP).polar.proj z‖ ^ 2)
  have hΦ_meas : Measurable Φ :=
    ((ProperCone.ofFG P hP).continuous_proj.norm.pow 2).measurable.prodMk
      ((ProperCone.ofFG P hP).polar.continuous_proj.norm.pow 2).measurable
  let n : ℕ := Module.finrank ℝ E
  let ν : ℕ → Measure (ℝ × ℝ) := fun k ↦
    (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).prod
      (TauCeti.Probability.chiSquaredMeasure ((n - k : ℕ) : ℝ))
  let μR : Measure (ℝ × ℝ) :=
    ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (FG.polyhedralIntrinsicVolume hP k) • ν k
  have hfinR : IsFiniteMeasure μR := by
    refine ⟨?_⟩
    simp only [μR, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
    have hprod_univ : ∀ k : ℕ, ν k Set.univ = 1 := fun k ↦ by
      let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) :=
        TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
      let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((n - k : ℕ) : ℝ)) :=
        TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (n - k))
      rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, mul_one]
    simp_rw [hprod_univ, mul_one]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply hΦ_meas (hA.prod hB)]
  let reg : P.Face → Set E := fun F ↦
    {z : E | F.spanSubmodule.orthogonalProjectionOnto z ∈ F.relintInSpan ∧
      F.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈ F.normalConeInOrth hP}
  have hreg_meas : ∀ F : P.Face, MeasurableSet (reg F) := fun F ↦
    (F.measurableSet_relintInSpan.preimage (by fun_prop)).inter
      ((F.measurableSet_normalConeInOrth hP).preimage (by fun_prop))
  have hreg_disj : Set.PairwiseDisjoint (FG.faceFinset hP : Set P.Face) reg := fun F₁ _ F₂ _ hne ↦
    Set.disjoint_left.mpr fun z h1 h2 ↦ hne ((FG.moreau_face_partition hP z).unique h1 h2)
  have hreg_univ : (⋃ F ∈ FG.faceFinset hP, reg F) = Set.univ := by
    ext z; simp only [mem_iUnion, FG.mem_faceFinset, exists_true_left, mem_univ, iff_true]
    obtain ⟨F, hF, -⟩ := FG.moreau_face_partition hP z; exact ⟨F, hF⟩
  have hpart : Φ ⁻¹' (A ×ˢ B) = ⋃ F ∈ FG.faceFinset hP, (reg F ∩ Φ ⁻¹' (A ×ˢ B)) := by
    rw [← Set.iUnion₂_inter, hreg_univ, Set.univ_inter]
  have hpart_disj : Set.PairwiseDisjoint (FG.faceFinset hP : Set P.Face)
      (fun F ↦ reg F ∩ Φ ⁻¹' (A ×ˢ B)) := hreg_disj.mono fun _ ↦ Set.inter_subset_left
  have hpart_meas : ∀ F ∈ FG.faceFinset hP, MeasurableSet (reg F ∩ Φ ⁻¹' (A ×ˢ B)) := fun F _ ↦
    (hreg_meas F).inter (hΦ_meas (hA.prod hB))
  rw [hpart, measure_biUnion_finset hpart_disj hpart_meas]
  simp_rw [show ∀ F : P.Face, (ProbabilityTheory.stdGaussian E) (reg F ∩ Φ ⁻¹' (A ×ˢ B)) =
      ENNReal.ofReal (F.polyhedralFaceIntrinsicVolume hP) *
        (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ F.spanSubmodule : ℝ) A *
          TauCeti.Probability.chiSquaredMeasure
            ((n - Module.finrank ℝ F.spanSubmodule : ℕ) : ℝ) B) from
    fun F ↦ stdGaussian_moreau_face_term hP F hA hB]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
    (g := fun F : P.Face ↦ Module.finrank ℝ F.spanSubmodule)
    (fun F _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le F.spanSubmodule)))]
  change _ = μR (A ×ˢ B)
  simp only [μR, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((n - k : ℕ) : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (n - k))
  have hsum_eq :
      ∑ F ∈ (FG.faceFinset hP).filter (fun F : P.Face ↦ Module.finrank ℝ F.spanSubmodule = k),
          ENNReal.ofReal (F.polyhedralFaceIntrinsicVolume hP) *
            (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ F.spanSubmodule : ℝ) A *
              TauCeti.Probability.chiSquaredMeasure
                ((n - Module.finrank ℝ F.spanSubmodule : ℕ) : ℝ) B) =
        ∑ F ∈ (FG.faceFinset hP).filter (fun F : P.Face ↦ Module.finrank ℝ F.spanSubmodule = k),
          ENNReal.ofReal (F.polyhedralFaceIntrinsicVolume hP) *
            (TauCeti.Probability.chiSquaredMeasure (k : ℝ) A *
              TauCeti.Probability.chiSquaredMeasure ((n - k : ℕ) : ℝ) B) :=
    Finset.sum_congr rfl fun F hF ↦ by rw [(Finset.mem_filter.mp hF).2]
  dsimp only [ν]
  rw [hsum_eq, ← Finset.sum_mul, Measure.prod_prod, FG.polyhedralIntrinsicVolume_def,
    ENNReal.ofReal_sum_of_nonneg fun F _ ↦ F.polyhedralFaceIntrinsicVolume_nonneg hP]

/-- **Polyhedral Master Steiner formula (expectation form)**: for every bounded measurable
function `f : ℝ × ℝ → ℝ` on `[0, ∞) × [0, ∞)`,
`𝔼[f(‖Π_P(g)‖², ‖Π_{P°}(g)‖²)] = ∑_{k=0}^n v_k(P) 𝔼[f(X_k, X'_{n - k})]`. -/
theorem FG.polyhedral_master_steiner {P : PointedCone ℝ E} (hP : P.FG)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ‖f (a, b)‖ ≤ M) :
    ∫ z : E,
        f (‖(ProperCone.ofFG P hP).proj z‖ ^ 2, ‖(ProperCone.ofFG P hP).polar.proj z‖ ^ 2)
        ∂(ProbabilityTheory.stdGaussian E) =
      ∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
        FG.polyhedralIntrinsicVolume hP k *
          ∫ p : ℝ × ℝ, f p ∂((TauCeti.Probability.chiSquaredMeasure (k : ℝ)).prod
            (TauCeti.Probability.chiSquaredMeasure
              ((Module.finrank ℝ E - k : ℕ) : ℝ))) := by
  let Φ : E → ℝ × ℝ := fun z ↦
    (‖(ProperCone.ofFG P hP).proj z‖ ^ 2, ‖(ProperCone.ofFG P hP).polar.proj z‖ ^ 2)
  have hΦ_meas : Measurable Φ :=
    ((ProperCone.ofFG P hP).continuous_proj.norm.pow 2).measurable.prodMk
      ((ProperCone.ofFG P hP).polar.continuous_proj.norm.pow 2).measurable
  let ν : ℕ → Measure (ℝ × ℝ) := fun k ↦
    (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).prod
      (TauCeti.Probability.chiSquaredMeasure ((Module.finrank ℝ E - k : ℕ) : ℝ))
  have hint_prod : ∀ k : ℕ, Integrable f (ν k) := fun k ↦ by
    obtain ⟨M, hM⟩ := hf_bdd
    let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
    let _ : IsProbabilityMeasure
        (TauCeti.Probability.chiSquaredMeasure ((Module.finrank ℝ E - k : ℕ) : ℝ)) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure
        (Nat.cast_nonneg (Module.finrank ℝ E - k))
    have hae1 : ∀ᵐ p ∂(ν k), 0 ≤ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (TauCeti.Probability.ae_nonneg_chiSquaredMeasure (k : ℝ))
    have hae2 : ∀ᵐ p ∂(ν k), 0 ≤ p.2 :=
      Measure.quasiMeasurePreserving_snd.ae
        (TauCeti.Probability.ae_nonneg_chiSquaredMeasure ((Module.finrank ℝ E - k : ℕ) : ℝ))
    refine Integrable.of_mem_Icc (a := -M) (b := M) hf_meas.aemeasurable ?_
    filter_upwards [hae1, hae2] with p hp1 hp2
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hM p.1 p.2 hp1 hp2)
  have hsum_int : ∀ k ∈ Finset.range (Module.finrank ℝ E + 1),
      Integrable f (ENNReal.ofReal (FG.polyhedralIntrinsicVolume hP k) • ν k) := fun k _ ↦
    (hint_prod k).smul_measure ENNReal.ofReal_ne_top
  calc
    ∫ z : E, f (Φ z) ∂(ProbabilityTheory.stdGaussian E)
      = ∫ p : ℝ × ℝ, f p ∂((ProbabilityTheory.stdGaussian E).map Φ) :=
          (integral_map hΦ_meas.aemeasurable hf_meas.aestronglyMeasurable).symm
    _ = ∫ p : ℝ × ℝ, f p ∂(∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
          ENNReal.ofReal (FG.polyhedralIntrinsicVolume hP k) • ν k) := by
          rw [FG.map_norm_sq_proj_prod_polar_proj_stdGaussian hP]
    _ = ∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
          ∫ p : ℝ × ℝ, f p ∂(ENNReal.ofReal (FG.polyhedralIntrinsicVolume hP k) • ν k) :=
          MeasureTheory.integral_finsetSum_measure hsum_int
    _ = ∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
          FG.polyhedralIntrinsicVolume hP k * ∫ p : ℝ × ℝ, f p ∂(ν k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_smul_measure, smul_eq_mul,
            ENNReal.toReal_ofReal (FG.polyhedralIntrinsicVolume_nonneg hP k)]

end PolyhedralMasterSteiner

end PointedCone

/-! ### 4. Concrete witnesses: `⊥`, `⊤`, and `ProperCone.nonnegOrthant (Fin 2)` -/

section ConcreteWitnesses

namespace PointedCone

section BotFG

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The bottom pointed cone `(⊥ : PointedCone ℝ E)` is finitely generated (spanned by `∅`). -/
theorem FG.fg_bot : (⊥ : PointedCone ℝ E).FG :=
  ⟨∅, by simp⟩

end BotFG

section BotTopNormedFG

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Promoting `(⊥ : PointedCone ℝ E)` via `ProperCone.ofFG` gives `⊥`. -/
@[simp]
theorem FG.ofFG_fg_bot :
    ProperCone.ofFG (⊥ : PointedCone ℝ E) (FG.fg_bot (E := E)) = (⊥ : ProperCone ℝ E) := rfl

/-- The total pointed cone `(⊤ : PointedCone ℝ E)` in a finite-dimensional real normed space
is finitely generated. -/
theorem FG.fg_top : (⊤ : PointedCone ℝ E).FG := by
  classical
  let b := Module.finBasis ℝ E
  let s : Finset E := Finset.univ.image b ∪ Finset.univ.image (fun i ↦ -b i)
  refine ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
  rw [← b.sum_repr x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  let r : ℝ := b.repr x i
  have hr_eq : r = max r 0 - max (-r) 0 := by
    rcases le_total 0 r with hr | hr
    · rw [max_eq_left hr, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hr, max_eq_left (by linarith), zero_sub, neg_neg]
  have hsmul : r • b i =
      (⟨max r 0, le_max_right r 0⟩ : Nonneg ℝ) • b i +
        (⟨max (-r) 0, le_max_right (-r) 0⟩ : Nonneg ℝ) • (-b i) := by
    change r • b i = max r 0 • b i + max (-r) 0 • (-b i)
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, ← hr_eq]
  rw [hsmul]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ _ (PointedCone.subset_hull (by simp [s])))
    (Submodule.smul_mem _ _ (PointedCone.subset_hull (by simp [s])))

/-- Promoting `(⊤ : PointedCone ℝ E)` via `ProperCone.ofFG` gives `⊤`. -/
@[simp]
theorem FG.ofFG_fg_top :
    ProperCone.ofFG (⊤ : PointedCone ℝ E) (FG.fg_top (E := E)) = (⊤ : ProperCone ℝ E) := rfl

end BotTopNormedFG

section BotTopWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The zero cone `⊥ ⊆ E` has polyhedral conic intrinsic volumes `v_0(⊥) = 1` and `v_k(⊥) = 0` for
`k ≠ 0`. -/
theorem FG.polyhedralIntrinsicVolume_bot (k : ℕ) :
    FG.polyhedralIntrinsicVolume (FG.fg_bot (E := E)) k = if k = 0 then 1 else 0 := by
  let _ : Subsingleton (⊥ : PointedCone ℝ E).Face := ⟨fun F₁ F₂ ↦ PointedCone.Face.ext fun x ↦
    ⟨fun hx ↦ (F₁.isFaceOf.le hx : x ∈ (⊥ : PointedCone ℝ E)) ▸ F₂.toPointedCone.zero_mem,
     fun hx ↦ (F₂.isFaceOf.le hx : x ∈ (⊥ : PointedCone ℝ E)) ▸ F₁.toPointedCone.zero_mem⟩⟩
  have hspan_bot : (⊥ : (⊥ : PointedCone ℝ E).Face).spanSubmodule = ⊥ := by
    rw [Face.spanSubmodule_def, Submodule.span_eq_bot]
    exact fun x hx ↦ (⊥ : (⊥ : PointedCone ℝ E).Face).isFaceOf.le hx
  have hdim_bot : Module.finrank ℝ (⊥ : (⊥ : PointedCone ℝ E).Face).spanSubmodule = 0 := by
    rw [hspan_bot, finrank_bot]
  rw [FG.polyhedralIntrinsicVolume_eq_sum_measureReal_proj]
  have hfilter :
      (FG.faceFinset (FG.fg_bot (E := E))).filter
          (fun F : (⊥ : PointedCone ℝ E).Face ↦ Module.finrank ℝ F.spanSubmodule = k) =
        if k = 0 then {⊥} else ∅ := by
    ext F
    rw [Subsingleton.elim F ⊥]
    simp only [Finset.mem_filter, FG.mem_faceFinset, true_and, hdim_bot]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, eq_comm]
  rw [hfilter]
  split_ifs with hk
  · rw [Finset.sum_singleton, FG.ofFG_fg_bot]
    have hrel0 : (0 : E) ∈ (⊥ : (⊥ : PointedCone ℝ E).Face).relint := by
      rw [Face.zero_mem_relint_iff_spanSubmodule_eq_bot
        (ProperCone.isSalient_iff_salient_toConvexCone.mp ProperCone.isSalient_bot)]
      exact hspan_bot
    have huniv :
        {z : E | (⊥ : ProperCone ℝ E).proj z ∈ (⊥ : (⊥ : PointedCone ℝ E).Face).relint} =
          Set.univ := by
      ext z
      have hproj : (⊥ : ProperCone ℝ E).proj z = 0 :=
        ProperCone.proj_eq_zero_iff.mpr (by simp : z ∈ (⊥ : ProperCone ℝ E).polar)
      simp only [mem_ofPred_eq, mem_univ, hproj, hrel0]
    rw [huniv, probReal_univ]
  · simp

/-- The total cone `⊤ ⊆ E` has polyhedral conic intrinsic volumes `v_n(⊤) = 1` (for
`n = finrank ℝ E`) and `v_k(⊤) = 0` for `k ≠ n`. -/
theorem FG.polyhedralIntrinsicVolume_top (k : ℕ) :
    FG.polyhedralIntrinsicVolume (FG.fg_top (E := E)) k =
      if k = Module.finrank ℝ E then 1 else 0 := by
  let _ : Subsingleton (⊤ : PointedCone ℝ E).Face := ⟨fun F₁ F₂ ↦ by
    have htop : ∀ F : (⊤ : PointedCone ℝ E).Face, F.toPointedCone = ⊤ := fun F ↦ eq_top_iff.mpr
      fun x _ ↦ F.isFaceOf.mem_of_add_mem_left trivial trivial
        ((add_neg_cancel x) ▸ F.toPointedCone.zero_mem)
    exact PointedCone.Face.ext fun x ↦ by
      rw [← F₁.mem_toPointedCone, ← F₂.mem_toPointedCone, htop F₁, htop F₂]⟩
  have hspan_top : (⊤ : (⊤ : PointedCone ℝ E).Face).spanSubmodule = ⊤ := by
    rw [Face.spanSubmodule_def, eq_top_iff]
    exact fun _ _ ↦ Submodule.subset_span trivial
  have hdim_top :
      Module.finrank ℝ (⊤ : (⊤ : PointedCone ℝ E).Face).spanSubmodule = Module.finrank ℝ E := by
    rw [hspan_top, finrank_top]
  rw [FG.polyhedralIntrinsicVolume_eq_sum_measureReal_proj]
  have hfilter :
      (FG.faceFinset (FG.fg_top (E := E))).filter
          (fun F : (⊤ : PointedCone ℝ E).Face ↦ Module.finrank ℝ F.spanSubmodule = k) =
        if k = Module.finrank ℝ E then {⊤} else ∅ := by
    ext F
    rw [Subsingleton.elim F ⊤]
    simp only [Finset.mem_filter, FG.mem_faceFinset, true_and, hdim_top]
    by_cases hk : k = Module.finrank ℝ E
    · simp [hk]
    · simp [hk, eq_comm]
  rw [hfilter]
  split_ifs with hk
  · rw [Finset.sum_singleton, FG.ofFG_fg_top]
    have hrel_univ : (⊤ : (⊤ : PointedCone ℝ E).Face).relint = Set.univ := by
      rw [Face.relint_def, Face.relintInSpan_def]
      have hpre : (⊤ : (⊤ : PointedCone ℝ E).Face).spanSubmodule.subtype ⁻¹'
          ((⊤ : (⊤ : PointedCone ℝ E).Face) : Set E) = Set.univ := by ext; trivial
      rw [hpre, interior_univ]
      exact eq_univ_of_forall fun z ↦ ⟨⟨z, hspan_top ▸ trivial⟩, trivial, rfl⟩
    have huniv :
        {z : E | (⊤ : ProperCone ℝ E).proj z ∈ (⊤ : (⊤ : PointedCone ℝ E).Face).relint} =
          Set.univ := by ext z; simp [hrel_univ]
    rw [huniv, probReal_univ]
  · simp

end BotTopWitnesses

end PointedCone

namespace ProperCone

section NonnegOrthantFin2Witnesses

private def nonnegOrthantFin2FaceY :
    (nonnegOrthant (Fin 2)).toPointedCone.Face where
  toSubmodule :=
    (nonnegOrthant (Fin 2)).toPointedCone ⊓
      PointedCone.ofSubmodule
        (LinearMap.ker (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap)
  isFaceOf :=
    PointedCone.isFaceOf_inf_ker fun _ hx ↦ (mem_nonnegOrthant_iff.mp hx) 0

private lemma mem_nonnegOrthantFin2FaceY_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nonnegOrthantFin2FaceY ↔ x.ofLp 0 = 0 ∧ 0 ≤ x.ofLp 1 := by
  change ((∀ i : Fin 2, 0 ≤ x.ofLp i) ∧ x.ofLp 0 = 0) ↔ x.ofLp 0 = 0 ∧ 0 ≤ x.ofLp 1
  refine ⟨fun ⟨h, h0⟩ ↦ ⟨h0, h 1⟩, fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ ?_, h0⟩⟩
  fin_cases i <;> [exact h0.ge; exact h1]

private lemma span_nonnegOrthantFin2_ray {F : (nonnegOrthant (Fin 2)).toPointedCone.Face}
    (j : Fin 2) (hmem : ∀ x, x ∈ F ↔ 0 ≤ x.ofLp (1 - j) ∧ x.ofLp j = 0) :
    F.spanSubmodule =
      LinearMap.ker (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) j).toLinearMap := by
  ext x
  rw [PointedCone.Face.mem_spanSubmodule_iff]
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, PiLp.proj_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem y hy => exact ((hmem y).mp hy).2
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul _ _ _ ha => simp [ha]
  · have hne : (1 - j) ≠ j := by fin_cases j <;> decide
    have hunit : EuclideanSpace.single (1 - j) (1 : ℝ) ∈ F :=
      (hmem _).mpr ⟨by simp, by simp [hne]⟩
    have heq : x = x.ofLp (1 - j) • EuclideanSpace.single (1 - j) (1 : ℝ) := by
      ext i
      by_cases hi : i = j
      · subst hi
        simp only [WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply, smul_eq_mul, hx]
        split_ifs with he
        · exact absurd he (by fin_cases i <;> decide)
        · simp
      · have hne' : i = 1 - j := by fin_cases j <;> fin_cases i <;> simp_all
        subst hne'; simp
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span hunit)

private lemma span_nonnegOrthantFin2FaceY :
    nonnegOrthantFin2FaceY.spanSubmodule =
      LinearMap.ker (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap :=
  span_nonnegOrthantFin2_ray 0 fun _ ↦ mem_nonnegOrthantFin2FaceY_iff.trans and_comm

private lemma span_nonnegOrthantFin2FaceX :
    PointedCone.nonnegOrthantFin2FaceX.spanSubmodule =
      LinearMap.ker (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap :=
  span_nonnegOrthantFin2_ray 1 fun _ ↦ PointedCone.mem_nonnegOrthantFin2FaceX_iff

private lemma span_nonnegOrthantFin2_bot :
    (⊥ : (nonnegOrthant (Fin 2)).toPointedCone.Face).spanSubmodule = ⊥ := by
  have hsal : ((nonnegOrthant (Fin 2)).toPointedCone :
      ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient :=
    isSalient_iff_salient_toConvexCone.mp (isRegular_nonnegOrthant (Fin 2)).isSalient
  rw [PointedCone.Face.spanSubmodule_def, Submodule.span_eq_bot]
  intro x hx
  change x ∈ ((⊥ : (nonnegOrthant (Fin 2)).toPointedCone.Face).toPointedCone :
    PointedCone ℝ (EuclideanSpace ℝ (Fin 2))) at hx
  rw [PointedCone.Face.lineal_eq_bot] at hx
  exact by_contra fun hx0 ↦ hsal x hx.1 hx0 hx.2

private lemma span_nonnegOrthantFin2_top :
    (⊤ : (nonnegOrthant (Fin 2)).toPointedCone.Face).spanSubmodule = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [show x = x.ofLp 0 • !₂[(1 : ℝ), 0] + x.ofLp 1 • !₂[0, 1] from
    by ext i; fin_cases i <;> simp]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (PointedCone.Face.mem_spanSubmodule_of_mem
      (fun i ↦ by fin_cases i <;> norm_num)))
    (Submodule.smul_mem _ _ (PointedCone.Face.mem_spanSubmodule_of_mem
      (fun i ↦ by fin_cases i <;> norm_num)))

private lemma finrank_ker_piLp_proj (j : Fin 2) :
    Module.finrank ℝ
      (LinearMap.ker (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) j).toLinearMap) = 1 := by
  have hrange : LinearMap.range
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) j).toLinearMap = ⊤ :=
    eq_top_iff.mpr fun r _ ↦ ⟨EuclideanSpace.single j r, by simp⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) j).toLinearMap
  have hdim1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, hdim1] at hrk; omega

private lemma finrank_nonnegOrthantFin2_faceX :
    Module.finrank ℝ PointedCone.nonnegOrthantFin2FaceX.spanSubmodule = 1 := by
  rw [span_nonnegOrthantFin2FaceX]; exact finrank_ker_piLp_proj 1

private lemma finrank_nonnegOrthantFin2_faceY :
    Module.finrank ℝ nonnegOrthantFin2FaceY.spanSubmodule = 1 := by
  rw [span_nonnegOrthantFin2FaceY]; exact finrank_ker_piLp_proj 0

private lemma finrank_nonnegOrthantFin2_bot :
    Module.finrank ℝ (⊥ : (nonnegOrthant (Fin 2)).toPointedCone.Face).spanSubmodule = 0 := by
  rw [span_nonnegOrthantFin2_bot, finrank_bot]

private lemma finrank_nonnegOrthantFin2_top :
    Module.finrank ℝ (⊤ : (nonnegOrthant (Fin 2)).toPointedCone.Face).spanSubmodule = 2 := by
  rw [span_nonnegOrthantFin2_top, finrank_top, finrank_euclideanSpace_fin]

private lemma stdGaussian_fin2_quadrant {A₀ A₁ : Set ℝ}
    (hA₀ : MeasurableSet A₀) (hA₁ : MeasurableSet A₁) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))).real
        {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 0 ∈ A₀ ∧ z.ofLp 1 ∈ A₁} =
      (ProbabilityTheory.gaussianReal 0 1).real A₀ *
        (ProbabilityTheory.gaussianReal 0 1).real A₁ := by
  let S : Fin 2 → Set ℝ := ![A₀, A₁]
  have hpre :
      (WithLp.toLp 2) ⁻¹' {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 0 ∈ A₀ ∧ z.ofLp 1 ∈ A₁} =
        Set.pi Set.univ S := by
    ext x; simp only [mem_preimage, mem_ofPred_eq, mem_univ_pi, S]
    exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩
  have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 0 ∈ A₀ ∧ z.ofLp 1 ∈ A₁} :=
    (hA₀.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (hA₁.preimage (PiLp.continuous_apply 2 _ 1).measurable)
  have hm : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian, map_measureReal_apply hm hset, hpre,
    measureReal_def, Measure.pi_pi, Fin.prod_univ_two]
  simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.toReal_mul, measureReal_def]

private lemma nonnegOrthantFin2_face_cases
    (F : (nonnegOrthant (Fin 2)).toPointedCone.Face) :
    F = ⊥ ∨ F = PointedCone.nonnegOrthantFin2FaceX ∨ F = nonnegOrthantFin2FaceY ∨ F = ⊤ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hgen : (nonnegOrthant (Fin 2)).toPointedCone = PointedCone.hull ℝ {e₀, e₁} := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
    · rw [show x = x.ofLp 0 • e₀ + x.ofLp 1 • e₁ from by ext i; fin_cases i <;> simp [e₀, e₁]]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ (⟨x.ofLp 0, hx 0⟩ : Nonneg ℝ) (PointedCone.subset_hull (by simp)))
        (Submodule.smul_mem _ (⟨x.ofLp 1, hx 1⟩ : Nonneg ℝ) (PointedCone.subset_hull (by simp)))
    · rintro x (rfl | rfl) i <;> fin_cases i <;> norm_num [e₀, e₁]
  have hF_eq :
      F.toPointedCone = PointedCone.hull ℝ ({e₀, e₁} ∩ (F : Set (EuclideanSpace ℝ (Fin 2)))) :=
    F.isFaceOf.eq_hull_inter_of_eq_hull hgen
  by_cases h0 : e₀ ∈ F <;> by_cases h1 : e₁ ∈ F
  · right; right; right; ext x; rw [← F.mem_toPointedCone, hF_eq]
    have hinter : ({e₀, e₁} ∩ (F : Set (EuclideanSpace ℝ (Fin 2)))) = {e₀, e₁} := by
      ext y; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, SetLike.mem_coe,
        and_iff_left_iff_imp]; rintro (rfl | rfl) <;> assumption
    rw [hinter, ← hgen]; rfl
  · right; left; ext x
    rw [← F.mem_toPointedCone, hF_eq, PointedCone.mem_nonnegOrthantFin2FaceX_iff]
    have hinter : ({e₀, e₁} ∩ (F : Set (EuclideanSpace ℝ (Fin 2)))) = {e₀} := by
      ext y; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, SetLike.mem_coe]
      exact ⟨fun ⟨hy, hyF⟩ ↦ hy.resolve_right fun h ↦ h1 (h ▸ hyF), fun hy ↦ ⟨Or.inl hy, hy ▸ h0⟩⟩
    rw [hinter, PointedCone.mem_hull_singleton]
    exact ⟨fun ⟨r, hr, hrx⟩ ↦ ⟨by simpa [e₀, ← hrx] using hr, by simp [e₀, ← hrx]⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨x.ofLp 0, hx0, by ext i; fin_cases i <;> simp [e₀, hx1]⟩⟩
  · right; right; left; ext x
    rw [← F.mem_toPointedCone, hF_eq, mem_nonnegOrthantFin2FaceY_iff]
    have hinter : ({e₀, e₁} ∩ (F : Set (EuclideanSpace ℝ (Fin 2)))) = {e₁} := by
      ext y; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, SetLike.mem_coe]
      exact ⟨fun ⟨hy, hyF⟩ ↦ hy.resolve_left fun h ↦ h0 (h ▸ hyF), fun hy ↦ ⟨Or.inr hy, hy ▸ h1⟩⟩
    rw [hinter, PointedCone.mem_hull_singleton]
    exact ⟨fun ⟨r, hr, hrx⟩ ↦ ⟨by simp [e₁, ← hrx], by simpa [e₁, ← hrx] using hr⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨x.ofLp 1, hx1, by ext i; fin_cases i <;> simp [e₁, hx0]⟩⟩
  · left; ext x; rw [← F.mem_toPointedCone, hF_eq]
    have hinter : ({e₀, e₁} ∩ (F : Set (EuclideanSpace ℝ (Fin 2)))) = ∅ := by
      ext y; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, SetLike.mem_coe,
        mem_empty_iff_false, iff_false, not_and]; rintro (rfl | rfl) <;> assumption
    rw [hinter]; dsimp only [PointedCone.hull]; rw [Submodule.span_empty, Submodule.mem_bot]
    change x = 0 ↔ x ∈ (⊥ : (nonnegOrthant (Fin 2)).toPointedCone.Face)
    rw [← PointedCone.Face.mem_toPointedCone, PointedCone.Face.lineal_eq_bot]
    refine ⟨fun hx ↦ hx ▸ ⟨by simp, by simp⟩, fun hx ↦ by
      ext i; have hi2 : 0 ≤ (-x).ofLp i := hx.2 i
      simp only [WithLp.ofLp_neg, Pi.neg_apply, neg_nonneg] at hi2; exact le_antisymm hi2 (hx.1 i)⟩

private lemma pos_coord_of_mem_relintInSpan {F : (nonnegOrthant (Fin 2)).toPointedCone.Face}
    {p : EuclideanSpace ℝ (Fin 2)} (hp_span : p ∈ F.spanSubmodule)
    (hp_int : (⟨p, hp_span⟩ : F.spanSubmodule) ∈ F.relintInSpan)
    {j : Fin 2} (hpert : ∀ δ : ℝ, p - δ • EuclideanSpace.single j (1 : ℝ) ∈ F.spanSubmodule) :
    0 < p.ofLp j := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
  let δ : ℝ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hdist : dist (⟨p - δ • EuclideanSpace.single j (1 : ℝ), hpert δ⟩ : F.spanSubmodule)
      ⟨p, hp_span⟩ < r := by
    change ‖(p - δ • EuclideanSpace.single j (1 : ℝ)) - p‖ < r
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le,
      PiLp.norm_single, norm_one, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hj := (mem_nonnegOrthant_iff.mp (F.isFaceOf.le (mem_preimage.mp (hsub hdist)))) j
  change 0 ≤ (p - δ • EuclideanSpace.single j (1 : ℝ)).ofLp j at hj
  simp at hj; linarith

private lemma mem_relint_nonnegOrthantFin2_ray_iff
    {F : (nonnegOrthant (Fin 2)).toPointedCone.Face} (j : Fin 2)
    (hmem : ∀ x, x ∈ F ↔ 0 ≤ x.ofLp (1 - j) ∧ x.ofLp j = 0)
    (hspan : F.spanSubmodule =
      LinearMap.ker (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) j).toLinearMap)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ F.relint ↔ 0 < p.ofLp (1 - j) ∧ p.ofLp j = 0 := by
  rw [PointedCone.Face.mem_relint_iff_subtype]; simp only [PointedCone.Face.mem_relintInSpan_iff]
  constructor
  · rintro ⟨hp_span, hp_int⟩
    have hpj : p.ofLp j = 0 := by
      change p ∈ LinearMap.ker (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) j).toLinearMap
      rw [← hspan]; exact hp_span
    refine ⟨pos_coord_of_mem_relintInSpan hp_span hp_int (j := 1 - j) fun δ ↦ ?_, hpj⟩
    have hne : (1 - j) ≠ j := by fin_cases j <;> decide
    rw [hspan]; simp [LinearMap.mem_ker, PiLp.proj_apply, hpj, hne]
  · rintro ⟨hp0, hpj⟩
    have hp_span : p ∈ F.spanSubmodule := by
      rw [hspan]; simp [LinearMap.mem_ker, PiLp.proj_apply, hpj]
    refine ⟨hp_span, mem_interior.mpr ⟨F.spanSubmodule.subtype ⁻¹' {x | 0 < x.ofLp (1 - j)},
      fun w hw ↦ (hmem w).mpr ⟨(mem_preimage.mp hw :
        0 < (w : EuclideanSpace ℝ (Fin 2)).ofLp (1 - j)).le,
        by have hw2 : (w : EuclideanSpace ℝ (Fin 2)) ∈ LinearMap.ker
             (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) j).toLinearMap := by
             rw [← hspan]; exact w.property
           simpa [LinearMap.mem_ker, PiLp.proj_apply] using hw2⟩,
      isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ (1 - j)).comp
        F.spanSubmodule.subtypeL.continuous), hp0⟩⟩

private lemma mem_relint_nonnegOrthantFin2_faceX_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ PointedCone.nonnegOrthantFin2FaceX.relint ↔ 0 < p.ofLp 0 ∧ p.ofLp 1 = 0 :=
  mem_relint_nonnegOrthantFin2_ray_iff 1 (fun _ ↦ PointedCone.mem_nonnegOrthantFin2FaceX_iff)
    span_nonnegOrthantFin2FaceX p

private lemma mem_relint_nonnegOrthantFin2_faceY_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ nonnegOrthantFin2FaceY.relint ↔ p.ofLp 0 = 0 ∧ 0 < p.ofLp 1 :=
  (mem_relint_nonnegOrthantFin2_ray_iff 0
    (fun _ ↦ mem_nonnegOrthantFin2FaceY_iff.trans and_comm)
    span_nonnegOrthantFin2FaceY p).trans and_comm

private lemma mem_relint_nonnegOrthantFin2_top_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ (⊤ : (nonnegOrthant (Fin 2)).toPointedCone.Face).relint ↔
      0 < p.ofLp 0 ∧ 0 < p.ofLp 1 := by
  rw [PointedCone.Face.mem_relint_iff_subtype]; simp only [PointedCone.Face.mem_relintInSpan_iff]
  let F : (nonnegOrthant (Fin 2)).toPointedCone.Face := ⊤
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x.ofLp 0} ∩ {x | 0 < x.ofLp 1}
  have hopen : IsOpen (F.spanSubmodule.subtype ⁻¹' S) :=
    ((isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 1))).preimage
      F.spanSubmodule.subtypeL.continuous
  refine ⟨fun ⟨hp_span, hp_int⟩ ↦ ⟨pos_coord_of_mem_relintInSpan hp_span hp_int (j := 0)
      (fun _ ↦ span_nonnegOrthantFin2_top ▸ trivial),
    pos_coord_of_mem_relintInSpan hp_span hp_int (j := 1)
      (fun _ ↦ span_nonnegOrthantFin2_top ▸ trivial)⟩, fun ⟨hp0, hp1⟩ ↦
    ⟨span_nonnegOrthantFin2_top ▸ trivial, mem_interior.mpr ⟨_, fun _ hw i ↦ by
      fin_cases i <;> [exact hw.1.le; exact hw.2.le], hopen, ⟨hp0, hp1⟩⟩⟩⟩

private lemma mem_relint_nonnegOrthantFin2_bot_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ (⊥ : (nonnegOrthant (Fin 2)).toPointedCone.Face).relint ↔ p = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      (⊥ : (nonnegOrthant (Fin 2)).toPointedCone.Face).relint :=
    (PointedCone.Face.zero_mem_relint_iff_spanSubmodule_eq_bot
      (isSalient_iff_salient_toConvexCone.mp (isRegular_nonnegOrthant (Fin 2)).isSalient)
      ⊥).mpr span_nonnegOrthantFin2_bot
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ h0⟩
  have hm : p ∈ (⊥ : (nonnegOrthant (Fin 2)).toPointedCone.Face).spanSubmodule :=
    PointedCone.Face.relint_subset_spanSubmodule _ hp
  rwa [span_nonnegOrthantFin2_bot, Submodule.mem_bot] at hm

private lemma nonnegOrthantFin2_face_prob (F : (nonnegOrthant (Fin 2)).toPointedCone.Face) :
    F.polyhedralFaceIntrinsicVolume (fg_nonnegOrthant (Fin 2)) = 1 / 4 := by
  have hc0 : (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
    rw [← ProbabilityTheory.cdf_eq_real]
    exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hi0 : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi 0) = 1 / 2 := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; norm_num
  rw [PointedCone.Face.polyhedralFaceIntrinsicVolume_eq_measureReal_proj,
    ofFG_fg_nonnegOrthant]
  rcases nonnegOrthantFin2_face_cases F with rfl | rfl | rfl | rfl
  · have hset : {z : EuclideanSpace ℝ (Fin 2) | (nonnegOrthant (Fin 2)).proj z ∈
          (⊥ : (nonnegOrthant (Fin 2)).toPointedCone.Face).relint} =
        {z | z.ofLp 0 ∈ Set.Iic 0 ∧ z.ofLp 1 ∈ Set.Iic 0} := by
      ext z; simp only [mem_ofPred_eq, mem_Iic, mem_relint_nonnegOrthantFin2_bot_iff]
      refine ⟨fun hp ↦ ?_, fun ⟨hz0, hz1⟩ ↦ by
        ext i; fin_cases i
        · simp [nonnegOrthant_proj_apply, max_eq_right hz0]
        · simp [nonnegOrthant_proj_apply, max_eq_right hz1]⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hp
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hp
      rw [nonnegOrthant_proj_apply] at h0 h1
      exact ⟨max_eq_right_iff.mp h0, max_eq_right_iff.mp h1⟩
    rw [hset, stdGaussian_fin2_quadrant measurableSet_Iic measurableSet_Iic, hc0]; norm_num
  · have hset : {z : EuclideanSpace ℝ (Fin 2) | (nonnegOrthant (Fin 2)).proj z ∈
          PointedCone.nonnegOrthantFin2FaceX.relint} =
        {z | z.ofLp 0 ∈ Set.Ioi 0 ∧ z.ofLp 1 ∈ Set.Iic 0} := by
      ext z; simp only [mem_ofPred_eq, mem_Ioi, mem_Iic, mem_relint_nonnegOrthantFin2_faceX_iff,
        nonnegOrthant_proj_apply, lt_max_iff, lt_self_iff_false, or_false, max_eq_right_iff]
    rw [hset, stdGaussian_fin2_quadrant measurableSet_Ioi measurableSet_Iic, hi0, hc0]; norm_num
  · have hset : {z : EuclideanSpace ℝ (Fin 2) | (nonnegOrthant (Fin 2)).proj z ∈
          nonnegOrthantFin2FaceY.relint} =
        {z | z.ofLp 0 ∈ Set.Iic 0 ∧ z.ofLp 1 ∈ Set.Ioi 0} := by
      ext z; simp only [mem_ofPred_eq, mem_Iic, mem_Ioi, mem_relint_nonnegOrthantFin2_faceY_iff,
        nonnegOrthant_proj_apply, lt_max_iff, lt_self_iff_false, or_false, max_eq_right_iff]
    rw [hset, stdGaussian_fin2_quadrant measurableSet_Iic measurableSet_Ioi, hc0, hi0]; norm_num
  · have hset : {z : EuclideanSpace ℝ (Fin 2) | (nonnegOrthant (Fin 2)).proj z ∈
          (⊤ : (nonnegOrthant (Fin 2)).toPointedCone.Face).relint} =
        {z | z.ofLp 0 ∈ Set.Ioi 0 ∧ z.ofLp 1 ∈ Set.Ioi 0} := by
      ext z; simp only [mem_ofPred_eq, mem_Ioi, mem_relint_nonnegOrthantFin2_top_iff,
        nonnegOrthant_proj_apply, lt_max_iff, lt_self_iff_false, or_false]
    rw [hset, stdGaussian_fin2_quadrant measurableSet_Ioi measurableSet_Ioi, hi0]; norm_num

private lemma nonnegOrthantFin2_faceX_ne_faceY :
    PointedCone.nonnegOrthantFin2FaceX ≠ nonnegOrthantFin2FaceY := fun h ↦ by
  have h10X : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ PointedCone.nonnegOrthantFin2FaceX :=
    PointedCone.mem_nonnegOrthantFin2FaceX_iff.mpr ⟨zero_le_one, by simp⟩
  have hc := (mem_nonnegOrthantFin2FaceY_iff.mp (h ▸ h10X)).1
  norm_num at hc

private lemma filter_faceFinset_nonnegOrthantFin2_eq_singleton
    (F₀ : (nonnegOrthant (Fin 2)).toPointedCone.Face) (k : ℕ)
    (hF₀ : Module.finrank ℝ F₀.spanSubmodule = k)
    (huniq : ∀ F : (nonnegOrthant (Fin 2)).toPointedCone.Face,
      Module.finrank ℝ F.spanSubmodule = k → F = F₀) :
    (PointedCone.FG.faceFinset (fg_nonnegOrthant (Fin 2))).filter
        (fun F : (nonnegOrthant (Fin 2)).toPointedCone.Face ↦
          Module.finrank ℝ F.spanSubmodule = k) = {F₀} := by
  ext F
  simp only [Finset.mem_filter, PointedCone.FG.mem_faceFinset, true_and, Finset.mem_singleton]
  exact ⟨huniq F, fun h ↦ h ▸ hF₀⟩

/-- Exact computation: the `0`-th polyhedral conic intrinsic volume of `nonnegOrthant (Fin 2)`
equals `1 / 4`. -/
theorem polyhedralIntrinsicVolume_nonnegOrthant_fin2_zero :
    PointedCone.FG.polyhedralIntrinsicVolume (fg_nonnegOrthant (Fin 2)) 0 = 1 / 4 := by
  rw [PointedCone.FG.polyhedralIntrinsicVolume_def, filter_faceFinset_nonnegOrthantFin2_eq_singleton
    ⊥ 0 finrank_nonnegOrthantFin2_bot fun F hF ↦ by
      rcases nonnegOrthantFin2_face_cases F with rfl | rfl | rfl | rfl
      · rfl
      · rw [finrank_nonnegOrthantFin2_faceX] at hF; omega
      · rw [finrank_nonnegOrthantFin2_faceY] at hF; omega
      · rw [finrank_nonnegOrthantFin2_top] at hF; omega,
    Finset.sum_singleton]
  exact nonnegOrthantFin2_face_prob ⊥

/-- Exact computation: the `1`-st polyhedral conic intrinsic volume of `nonnegOrthant (Fin 2)`
equals `1 / 2`. -/
theorem polyhedralIntrinsicVolume_nonnegOrthant_fin2_one :
    PointedCone.FG.polyhedralIntrinsicVolume (fg_nonnegOrthant (Fin 2)) 1 = 1 / 2 := by
  classical
  rw [PointedCone.FG.polyhedralIntrinsicVolume_def]
  have hfilter :
      (PointedCone.FG.faceFinset (fg_nonnegOrthant (Fin 2))).filter
          (fun F : (nonnegOrthant (Fin 2)).toPointedCone.Face ↦
            Module.finrank ℝ F.spanSubmodule = 1) =
        {PointedCone.nonnegOrthantFin2FaceX, nonnegOrthantFin2FaceY} := by
    ext F
    simp only [Finset.mem_filter, PointedCone.FG.mem_faceFinset, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hF ↦ ?_, fun h ↦ ?_⟩
    · rcases nonnegOrthantFin2_face_cases F with rfl | rfl | rfl | rfl
      · rw [finrank_nonnegOrthantFin2_bot] at hF; omega
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [finrank_nonnegOrthantFin2_top] at hF; omega
    · rcases h with rfl | rfl
      · exact finrank_nonnegOrthantFin2_faceX
      · exact finrank_nonnegOrthantFin2_faceY
  rw [hfilter, Finset.sum_pair nonnegOrthantFin2_faceX_ne_faceY,
    nonnegOrthantFin2_face_prob, nonnegOrthantFin2_face_prob]; norm_num

/-- Exact computation: the `2`-nd polyhedral conic intrinsic volume of `nonnegOrthant (Fin 2)`
equals `1 / 4`. -/
theorem polyhedralIntrinsicVolume_nonnegOrthant_fin2_two :
    PointedCone.FG.polyhedralIntrinsicVolume (fg_nonnegOrthant (Fin 2)) 2 = 1 / 4 := by
  rw [PointedCone.FG.polyhedralIntrinsicVolume_def, filter_faceFinset_nonnegOrthantFin2_eq_singleton
    ⊤ 2 finrank_nonnegOrthantFin2_top fun F hF ↦ by
      rcases nonnegOrthantFin2_face_cases F with rfl | rfl | rfl | rfl
      · rw [finrank_nonnegOrthantFin2_bot] at hF; omega
      · rw [finrank_nonnegOrthantFin2_faceX] at hF; omega
      · rw [finrank_nonnegOrthantFin2_faceY] at hF; omega
      · rfl,
    Finset.sum_singleton]
  exact nonnegOrthantFin2_face_prob ⊤

end NonnegOrthantFin2Witnesses

end ProperCone

end ConcreteWitnesses
