module

public import PaperLib.Geometry.BlaschkePetkantschin.AffineGrassmannian

import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Reflection
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Affine Shells, Ball-Hitting Measures, and Tangent-Sphere Disintegration

This module develops the radial and spherical integral geometry of the Euclidean affine
Grassmannian `EuclideanSpace.AffineGrassmannian n q` ($A(n, q)$):

1. **Radial shell transitivity and profiles**: transitivity of $\mathrm{SO}(n)$ on constant-distance
   shells $\{E \in A(n, q) : \mathrm{dist}(0, E) = r\}$ for $2 \le n$ and $q < n$, radial profile
   factorization of $\mathrm{SO}(n)$-invariant functions, and Borel measurability characterization.
2. **Ball-hitting measures and polar radial integration**: closedness and exact $\mu_q$-measure
   $\kappa_{n - q} h^{n - q}$ of $[h B^n]_q = \{E \in A(n, q) : E \cap \overline{B}(0, h) \neq
   \emptyset\}$, the normalized $\mathrm{O}(n)$-invariant probability measure `unitBallProbMeasure`
   on flats hitting the unit ball, the polar radial disintegration of $\mu_q$ along
   $E \mapsto \mathrm{dist}(0, E)$, and $\mu_q$-almost-everywhere positivity of origin distance.
3. **Tangent-sphere probability measure and Crofton flat-ball slice identity**: the
   $\mathrm{O}(n)$-invariant probability measure `tangentSphereProbMeasure` ($\sigma_k$) supported
   on unit-distance tangent $k$-flats with spherical slice integration formula, together with the
   explicit Hausdorff slice volume of $E \cap \overline{B}(0, R)$ and the Crofton flat-ball slice
   identity $\int_{A(n, k)} \mathcal{H}^k(E \cap \overline{B}(0, 1))\,d\mu_k(E) = \kappa_n$.

## Main declarations

- `EuclideanSpace.AffineGrassmannian.exists_rotAct_eq_of_infDist_eq`,
  `EuclideanSpace.AffineGrassmannian.radialProfile`,
  `EuclideanSpace.AffineGrassmannian.eq_radialProfile_infDist_zero`,
  `EuclideanSpace.AffineGrassmannian.measurable_iff_measurable_radialProfile_abs`
- `EuclideanSpace.AffineGrassmannian.ballHittingSet`,
  `EuclideanSpace.AffineGrassmannian.measure_ballHittingSet`,
  `EuclideanSpace.AffineGrassmannian.unitBallProbMeasure`,
  `EuclideanSpace.AffineGrassmannian.lintegral_infDist_zero_measure`,
  `EuclideanSpace.AffineGrassmannian.ae_infDist_pos`
- `EuclideanSpace.AffineGrassmannian.tangentSphereProbMeasure`,
  `EuclideanSpace.AffineGrassmannian.lintegral_tangentSphereProbMeasure`,
  `EuclideanSpace.AffineGrassmannian.euclideanHausdorffMeasure_inter_closedBall`,
  `EuclideanSpace.AffineGrassmannian.lintegral_hausdorff_inter_closedBall_measure`

## References

* Emil Dare, Markus Kiderlen, Christoph Thäle, *A Blaschke–Petkantschin formula for linear and
  affine subspaces with application to intersection probabilities*, arXiv:2404.14253 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module Topology MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal Matrix Pointwise ProbabilityTheory

namespace EuclideanSpace

namespace AffineGrassmannian

section Helpers

private lemma starProjection_eq_zero_iff_mem_orth {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Submodule ℝ V} {x : V} :
    W.starProjection x = 0 ↔ x ∈ Wᗮ := by
  refine ⟨fun h ↦ by simpa [h] using Submodule.sub_starProjection_mem_orthogonal (K := W) x,
    fun hx ↦ ?_⟩
  have h := Submodule.starProjection_eq_self_iff.mpr hx
  rwa [← ContinuousLinearMap.starProjection_orthCompl, ContinuousLinearMap.orthCompl_apply,
    sub_eq_self] at h

private lemma finrank_orth_eq {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Module.finrank ℝ Wᗮ = n - Module.finrank ℝ W := by
  have h := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_euclideanSpace_fin] at h
  omega

private lemma map_orthogonal_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (W : Submodule ℝ E) : (W.map U.toLinearMap)ᗮ = Wᗮ.map U.toLinearMap := by
  ext y; simp only [Submodule.mem_orthogonal, Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨U.symm y, fun w hw ↦ ?_, U.apply_symm_apply y⟩, ?_⟩
  · rw [← U.inner_map_map w (U.symm y), U.apply_symm_apply]; exact hy (U w) ⟨w, hw, rfl⟩
  · rintro ⟨x, hx, rfl⟩ _ ⟨w, hw, rfl⟩
    change ⟪U w, U x⟫_ℝ = 0
    rw [U.inner_map_map]
    exact hx w hw

private def submoduleMapLinearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (M : Submodule ℝ E) : M ≃ₗᵢ[ℝ] M.map U.toLinearMap :=
  ⟨LinearEquiv.submoduleMap U.toLinearEquiv M, fun x ↦ U.norm_map x.val⟩

private def orthActOrthEquiv {n q : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) :
    L.toSubmoduleᗮ ≃ₗᵢ[ℝ] (Grassmannian.orthAct Q L).toSubmoduleᗮ :=
  (submoduleMapLinearIsometryEquiv (MeasureTheory.orthToLinearIsometryEquiv Q)
    L.toSubmoduleᗮ).trans (LinearIsometryEquiv.ofEq _ _
      ((map_orthogonal_linearIsometryEquiv (MeasureTheory.orthToLinearIsometryEquiv Q)
        L.toSubmodule).symm.trans (congrArg Submodule.orthogonal
        (Grassmannian.toSubmodule_orthAct Q L).symm)))

private lemma coe_orthActOrthEquiv {n q : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (L : Grassmannian n q) (y : L.toSubmoduleᗮ) :
    (orthActOrthEquiv Q L y : EuclideanSpace ℝ (Fin n)) =
      MeasureTheory.orthToLinearIsometryEquiv Q y.val := rfl

private lemma volume_closedBall_submodule {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {k : ℕ} (hk : Module.finrank ℝ V = k) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure V) (Metric.closedBall 0 R) = ENNReal.ofReal (unitBallVolume k * R ^ k) := by
  let e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hk)).repr.symm
  have hpre : e ⁻¹' Metric.closedBall 0 R = Metric.closedBall 0 R := by
    ext x; simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, e.norm_map]
  rw [← e.measurePreserving.map_eq, Measure.map_apply e.continuous.measurable
    Metric.isClosed_closedBall.measurableSet, hpre, volume_closedBall_eq_ofReal k hR]

private lemma measurable_lintegral_subspace_family {α : Type*} [MeasurableSpace α] {n d : ℕ}
    {W : α → Grassmannian n d} (hW : Measurable W) {F : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable fun a : α ↦ ∫⁻ x : (W a).toSubmodule, F (a, x.val) ∂volume := by
  let P : α × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (W p.1).starProjection p.2
  have hP : Measurable P :=
    ContinuousLinearMap.measurable_apply₂.comp
      (((Grassmannian.measurable_starProjection n d).comp (hW.comp measurable_fst)).prodMk
        measurable_snd)
  let A : Set (α × EuclideanSpace ℝ (Fin n)) := {p | ‖p.2 - P p‖ ≤ 1}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_norm.measurable.comp (measurable_snd.sub hP)) measurable_const
  let G : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := A.indicator fun p ↦ F (p.1, P p)
  have hG : Measurable G := (hF.comp (measurable_fst.prodMk hP)).indicator hA
  have heq : (fun a : α ↦ ∫⁻ x : (W a).toSubmodule, F (a, x.val) ∂volume) =
      fun a ↦ ENNReal.ofReal (unitBallVolume (n - d))⁻¹ *
        ∫⁻ z : EuclideanSpace ℝ (Fin n), G (a, z) ∂volume := by
    funext a
    let L := W a
    let φ : EuclideanSpace ℝ (Fin n) → L.toSubmodule × L.toSubmoduleᗮ :=
      WithLp.ofLp ∘ L.toSubmodule.orthogonalDecomposition
    have hmp : MeasurePreserving φ (volume : Measure (EuclideanSpace ℝ (Fin n)))
        ((volume : Measure L.toSubmodule).prod (volume : Measure L.toSubmoduleᗮ)) := by
      rw [← Measure.volume_eq_prod]
      exact (WithLp.volume_preserving_ofLp L.toSubmodule L.toSubmoduleᗮ).comp
        L.toSubmodule.orthogonalDecomposition.measurePreserving
    let f1 : L.toSubmodule → ℝ≥0∞ := fun x ↦ F (a, x.val)
    let f2 : L.toSubmoduleᗮ → ℝ≥0∞ := (Metric.closedBall (0 : L.toSubmoduleᗮ) 1).indicator 1
    have hf1 : Measurable f1 := hF.comp (measurable_const.prodMk measurable_subtypeVal)
    have hf2 : Measurable f2 := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
    have hdec : ∀ z : EuclideanSpace ℝ (Fin n), G (a, z) = f1 (φ z).1 * f2 (φ z).2 := fun z ↦ by
      have hz : z = (φ z).1.val + (φ z).2.val := by simp [φ]
      have hpr : L.starProjection z = (φ z).1.val := by
        conv_lhs => rw [hz]
        rw [Grassmannian.starProjection_def, map_add,
          Submodule.starProjection_eq_self_iff.mpr (φ z).1.property,
          starProjection_eq_zero_iff_mem_orth.mpr (φ z).2.property, add_zero]
      have horth : z - L.starProjection z = (φ z).2.val := by
        rw [hpr]
        exact sub_eq_of_eq_add' hz
      by_cases hmem : (φ z).2 ∈ Metric.closedBall (0 : L.toSubmoduleᗮ) 1
      · have hA_mem : (a, z) ∈ A := by
          change ‖z - L.starProjection z‖ ≤ 1
          rw [horth]; simpa [Metric.mem_closedBall, dist_zero_right] using hmem
        dsimp only [G, f1, f2]
        rw [Set.indicator_of_mem hA_mem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        change F (a, L.starProjection z) = F (a, (φ z).1.val); rw [hpr]
      · have hA_nmem : (a, z) ∉ A := by
          change ¬ ‖z - L.starProjection z‖ ≤ 1
          rw [horth]; simpa [Metric.mem_closedBall, dist_zero_right] using hmem
        dsimp only [G, f2]
        rw [Set.indicator_of_notMem hA_nmem, Set.indicator_of_notMem hmem, mul_zero]
    have hprod : ∫⁻ z : EuclideanSpace ℝ (Fin n), G (a, z) ∂volume =
        (∫⁻ x : L.toSubmodule, f1 x ∂volume) * ENNReal.ofReal (unitBallVolume (n - d)) := by
      let fp : L.toSubmodule × L.toSubmoduleᗮ → ℝ≥0∞ := fun p ↦ f1 p.1 * f2 p.2
      have hfp : Measurable fp := (hf1.comp measurable_fst).mul (hf2.comp measurable_snd)
      calc ∫⁻ z, G (a, z) ∂volume
          = ∫⁻ z, fp (φ z) ∂volume := lintegral_congr hdec
        _ = ∫⁻ p, fp p
              ∂((volume : Measure L.toSubmodule).prod (volume : Measure L.toSubmoduleᗮ)) := by
            rw [← hmp.map_eq, lintegral_map hfp hmp.measurable]
        _ = (∫⁻ x : L.toSubmodule, f1 x ∂volume) * (∫⁻ y : L.toSubmoduleᗮ, f2 y ∂volume) :=
            lintegral_prod_mul hf1.aemeasurable hf2.aemeasurable
        _ = (∫⁻ x : L.toSubmodule, f1 x ∂volume) * ENNReal.ofReal (unitBallVolume (n - d)) := by
            rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
              volume_closedBall_submodule (by rw [finrank_orth_eq, L.finrank_eq]) zero_le_one,
              one_pow, mul_one]
    have hpos := unitBallVolume_pos (n - d)
    rw [hprod, mul_comm (∫⁻ x : L.toSubmodule, f1 x ∂volume), ← mul_assoc,
      ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [heq]; exact measurable_const.mul hG.lintegral_prod_right'

end Helpers

/-! ### Radial Shells, Ball-Hitting Measures, Polar Integration, and Tangent Spheres -/

section RadialAndSpheres

private lemma lintegral_polar_submodule {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℕ}
    (hV : Module.finrank ℝ V = m) (hm : 0 < m) {f : V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : V, f x ∂volume =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) *
        (∫⁻ u in Metric.sphere (0 : V) 1, f (r • u) ∂μHE[m - 1]) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (hV.symm ▸ hm)
  have hcomap := (volume : Measure V).measurePreserving_homeomorphUnitSphereProd
  let h := homeomorphUnitSphereProd V
  let F : Metric.sphere (0 : V) 1 × Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun p ↦ f (p.2.val • p.1.val)
  have hF : Measurable F :=
    hf.comp ((continuous_subtypeVal.comp continuous_snd).smul
      (continuous_subtypeVal.comp continuous_fst)).measurable
  have hmeas_in : Measurable fun r : Set.Ioi (0 : ℝ) ↦
      ∫⁻ u : Metric.sphere (0 : V) 1, F (u, r) ∂(volume : Measure V).toSphere :=
    hF.lintegral_prod_left'
  have hmeas_r : Measurable fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ (m - 1)) :=
    (measurable_subtypeVal.pow_const _).ennreal_ofReal
  have hsphere : ∀ r : ℝ,
      ∫⁻ u : Metric.sphere (0 : V) 1, f (r • u.val) ∂(volume : Measure V).toSphere =
        ∫⁻ u in Metric.sphere (0 : V) 1, f (r • u) ∂μHE[m - 1] := fun r ↦ by
    have hres := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := V)
    rw [hV] at hres
    rw [hres, lintegral_map (f := fun u : V ↦ f (r • u))
      (hf.comp (measurable_const_smul r)) measurable_subtypeVal]
  calc ∫⁻ x : V, f x ∂volume
      = ∫⁻ x in ({0}ᶜ : Set V), f x ∂volume := by rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set V), f x.val ∂((volume : Measure V).comap Subtype.val) :=
        (lintegral_subtype_comap (measurableSet_singleton _).compl f).symm
    _ = ∫⁻ p : Metric.sphere (0 : V) 1 × Set.Ioi (0 : ℝ), F p
          ∂((volume : Measure V).toSphere.prod (Measure.volumeIoiPow (m - 1))) := by
        rw [← hV, ← hcomap.map_eq, lintegral_map hF hcomap.measurable]
        refine lintegral_congr fun x ↦ ?_
        have hx : (h x).2.val • (h x).1.val = x.val := by
          simpa using (homeomorphUnitSphereProd_symm_apply_coe V (h x)).symm.trans
            (congrArg Subtype.val (h.symm_apply_apply x))
        exact congrArg f hx.symm
    _ = ∫⁻ r : Set.Ioi (0 : ℝ), (∫⁻ u : Metric.sphere (0 : V) 1, F (u, r)
          ∂(volume : Measure V).toSphere) ∂Measure.volumeIoiPow (m - 1) :=
        lintegral_prod_symm F hF.aemeasurable
    _ = ∫⁻ r : Set.Ioi (0 : ℝ), ENNReal.ofReal (r.val ^ (m - 1)) *
          (∫⁻ u : Metric.sphere (0 : V) 1, F (u, r) ∂(volume : Measure V).toSphere)
          ∂(volume.comap Subtype.val) := by
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hmeas_r hmeas_in]; rfl
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) *
          (∫⁻ u in Metric.sphere (0 : V) 1, f (r • u) ∂μHE[m - 1]) := by
        rw [← lintegral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioi
          (fun r : ℝ ↦ ENNReal.ofReal (r ^ (m - 1)) *
            (∫⁻ u in Metric.sphere (0 : V) 1, f (r • u) ∂μHE[m - 1]))]
        exact lintegral_congr fun r ↦ congrArg _ (hsphere r.val)

private lemma exists_reflection_fixing_subspace_and_point {n q : ℕ} (E : AffineGrassmannian n q)
    {w : EuclideanSpace ℝ (Fin n)} (hw_norm : ‖w‖ = 1) (hw_orth : ⟪w, E.orthBasepoint⟫_ℝ = 0)
    (hw_mem : w ∈ E.toAffineSubspace.direction ∨ w ∈ E.toAffineSubspace.directionᗮ) :
    ∃ R : Matrix.orthogonalGroup (Fin n) ℝ,
      (R : Matrix (Fin n) (Fin n) ℝ).det = -1 ∧ orthAct R E = E := by
  have hw_dot : w.ofLp ⬝ᵥ w.ofLp = 1 := by
    have h := real_inner_self_eq_norm_sq w
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hw_norm, one_pow] at h
  have hc : (2 : ℝ) * (w.ofLp ⬝ᵥ w.ofLp) = 2 := by rw [hw_dot]; norm_num
  let R : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨TauCeti.reflectionMatrix w.ofLp 2, TauCeti.reflectionMatrix_mem_orthogonalGroup hc⟩
  have hRx : ∀ x : EuclideanSpace ℝ (Fin n),
      MeasureTheory.orthToLinearIsometryEquiv R x = x - (2 * ⟪w, x⟫_ℝ) • w := fun x ↦ by
    rw [MeasureTheory.orthToLinearIsometryEquiv_apply]; apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]
    rw [TauCeti.reflectionMatrix_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]
  refine ⟨R, TauCeti.det_reflectionMatrix hc, ?_⟩
  apply directionGrassmannian_prod_orthBasepoint_injective n q
  ext : 1
  · apply Grassmannian.ext
    dsimp only
    rw [directionGrassmannian_orthAct, Grassmannian.toSubmodule_orthAct,
      toSubmodule_directionGrassmannian]
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (LinearEquiv.finrank_map_eq (MeasureTheory.orthToLinearIsometryEquiv R).toLinearEquiv _)
    rintro _ ⟨x, hx, rfl⟩
    change MeasureTheory.orthToLinearIsometryEquiv R x ∈ E.toAffineSubspace.direction
    rw [hRx]
    rcases hw_mem with hwL | hwO
    · exact E.toAffineSubspace.direction.sub_mem hx (E.toAffineSubspace.direction.smul_mem _ hwL)
    · have h0 : ⟪w, x⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ w).mp hwO x hx
      simpa [h0] using hx
  · change (orthAct R E).orthBasepoint = E.orthBasepoint
    rw [orthBasepoint_orthAct, hRx, hw_orth, mul_zero, zero_smul, sub_zero]

private lemma exists_orthAct_eq_of_infDist_eq {n q : ℕ} {E₁ E₂ : AffineGrassmannian n q}
    (hr : Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E₁ : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E₂ : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ Q : Matrix.orthogonalGroup (Fin n) ℝ, orthAct Q E₁ = E₂ := by
  rw [infDist_zero_eq_norm_orthBasepoint, infDist_zero_eq_norm_orthBasepoint] at hr
  obtain ⟨Q₀, hQ₀⟩ := Grassmannian.exists_orthAct_eq E₁.directionGrassmannian
    E₂.directionGrassmannian
  let E₁' := orthAct Q₀ E₁
  have hdir : E₁'.directionGrassmannian = E₂.directionGrassmannian := by simpa [E₁'] using hQ₀
  have hnorm : ‖E₁'.orthBasepoint‖ = ‖E₂.orthBasepoint‖ := by
    rw [show E₁'.orthBasepoint = MeasureTheory.orthToLinearIsometryEquiv Q₀ E₁.orthBasepoint
      from orthBasepoint_orthAct Q₀ E₁, LinearIsometryEquiv.norm_map, hr]
  by_cases h0 : ‖E₁'.orthBasepoint‖ = 0
  · have hx1 : E₁'.orthBasepoint = 0 := norm_eq_zero.mp h0
    have hx2 : E₂.orthBasepoint = 0 := norm_eq_zero.mp (hnorm.symm.trans h0)
    have hprod : (E₁'.directionGrassmannian, E₁'.orthBasepoint) =
        (E₂.directionGrassmannian, E₂.orthBasepoint) :=
      Prod.ext hdir (hx1.trans hx2.symm)
    exact ⟨Q₀, directionGrassmannian_prod_orthBasepoint_injective n q hprod⟩
  · let L := E₂.directionGrassmannian.toSubmodule
    have hx1_mem : E₁'.orthBasepoint ∈ Lᗮ := by
      have h := E₁'.orthBasepoint_mem_orthogonal
      rwa [← toSubmodule_directionGrassmannian, hdir] at h
    have hx2_mem : E₂.orthBasepoint ∈ Lᗮ := by
      dsimp only [L]
      rw [toSubmodule_directionGrassmannian]
      exact E₂.orthBasepoint_mem_orthogonal
    let u₁ : Lᗮ := ⟨‖E₁'.orthBasepoint‖⁻¹ • E₁'.orthBasepoint, Lᗮ.smul_mem _ hx1_mem⟩
    let u₂ : Lᗮ := ⟨‖E₂.orthBasepoint‖⁻¹ • E₂.orthBasepoint, Lᗮ.smul_mem _ hx2_mem⟩
    have hu₁ : ‖u₁‖ = 1 := by
      change ‖‖E₁'.orthBasepoint‖⁻¹ • E₁'.orthBasepoint‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    have hu₂ : ‖u₂‖ = 1 := by
      change ‖‖E₂.orthBasepoint‖⁻¹ • E₂.orthBasepoint‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hnorm ▸ h0)]
    have hm_pos : 0 < Module.finrank ℝ Lᗮ := by
      have : Nontrivial Lᗮ := ⟨⟨u₁, 0, fun h ↦ by simp [h] at hu₁⟩⟩
      exact Module.finrank_pos
    let m := Module.finrank ℝ Lᗮ
    let i₀ : Fin m := ⟨0, hm_pos⟩
    have horth₁ : Orthonormal ℝ (({i₀} : Set (Fin m)).domRestrict fun _ ↦ u₁) := by
      rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
      have hab : a = b := (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
      subst hab; simp [hu₁]
    have horth₂ : Orthonormal ℝ (({i₀} : Set (Fin m)).domRestrict fun _ ↦ u₂) := by
      rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
      have hab : a = b := (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
      subst hab; simp [hu₂]
    obtain ⟨b₁, hb₁⟩ := horth₁.exists_orthonormalBasis_extension_of_card_eq
      (Fintype.card_fin m).symm
    obtain ⟨b₂, hb₂⟩ := horth₂.exists_orthonormalBasis_extension_of_card_eq
      (Fintype.card_fin m).symm
    let Uorth : Lᗮ ≃ₗᵢ[ℝ] Lᗮ := b₁.repr.trans b₂.repr.symm
    have hUorth_u : Uorth u₁ = u₂ := by
      change b₂.repr.symm (b₁.repr u₁) = u₂
      rw [← hb₁ i₀ (Set.mem_singleton i₀), b₁.repr_self, ← hb₂ i₀ (Set.mem_singleton i₀),
        b₂.repr_symm_single]
    let Uprod : WithLp 2 (L × Lᗮ) ≃ₗᵢ[ℝ] WithLp 2 (L × Lᗮ) :=
      { toLinearEquiv :=
          (WithLp.linearEquiv 2 ℝ (L × Lᗮ)).trans
            ((LinearEquiv.prodCongr (LinearEquiv.refl ℝ L) Uorth.toLinearEquiv).trans
              (WithLp.linearEquiv 2 ℝ (L × Lᗮ)).symm)
        norm_map' := fun p ↦ by
          change ‖WithLp.toLp 2 (p.ofLp.1, Uorth p.ofLp.2)‖ = ‖p‖
          rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]; simp }
    let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      L.orthogonalDecomposition.trans (Uprod.trans L.orthogonalDecomposition.symm)
    have hUL : ∀ v : L, U v.val = v.val := fun v ↦ by
      have hv : L.orthogonalDecomposition v.val = WithLp.toLp 2 (v, (0 : Lᗮ)) := by
        apply L.orthogonalDecomposition.symm.injective
        rw [L.orthogonalDecomposition.symm_apply_apply,
          Submodule.orthogonalDecomposition_symm_apply]; simp
      change L.orthogonalDecomposition.symm (Uprod (L.orthogonalDecomposition v.val)) = v.val
      rw [hv]; simp [Uprod]
    have hUorth_coe : ∀ w : Lᗮ, U w.val = (Uorth w).val := fun w ↦ by
      have hw : L.orthogonalDecomposition w.val = WithLp.toLp 2 ((0 : L), w) := by
        apply L.orthogonalDecomposition.symm.injective
        rw [L.orthogonalDecomposition.symm_apply_apply,
          Submodule.orthogonalDecomposition_symm_apply]; simp
      change L.orthogonalDecomposition.symm (Uprod (L.orthogonalDecomposition w.val)) =
          (Uorth w).val
      rw [hw]; simp [Uprod]
    obtain ⟨Q₁, hQ₁⟩ := MeasureTheory.orthToLinearIsometryEquiv_surjective n U
    refine ⟨Q₁ * Q₀, ?_⟩
    rw [orthAct_mul]
    apply directionGrassmannian_prod_orthBasepoint_injective n q
    ext : 1
    · apply Grassmannian.ext
      change (orthAct Q₁ E₁').directionGrassmannian.toSubmodule = L
      rw [directionGrassmannian_orthAct, Grassmannian.toSubmodule_orthAct, hdir, hQ₁]
      refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq U.toLinearEquiv L)
      rintro _ ⟨v, hv, rfl⟩
      change U v ∈ L; rw [hUL ⟨v, hv⟩]; exact hv
    · change (orthAct Q₁ E₁').orthBasepoint = E₂.orthBasepoint
      rw [orthBasepoint_orthAct, hQ₁]
      have hx1_eq : E₁'.orthBasepoint = ‖E₁'.orthBasepoint‖ • u₁.val := by
        change E₁'.orthBasepoint = ‖E₁'.orthBasepoint‖ • (‖E₁'.orthBasepoint‖⁻¹ • E₁'.orthBasepoint)
        rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      have hx2_eq : E₂.orthBasepoint = ‖E₂.orthBasepoint‖ • u₂.val := by
        change E₂.orthBasepoint = ‖E₂.orthBasepoint‖ • (‖E₂.orthBasepoint‖⁻¹ • E₂.orthBasepoint)
        rw [smul_smul, mul_inv_cancel₀ (hnorm ▸ h0), one_smul]
      rw [hx1_eq, map_smul, hUorth_coe u₁, hUorth_u, hnorm, ← hx2_eq]

/-- Transitivity of $\mathrm{SO}(n)$ on radial shells `{E | Metric.infDist 0 (E : Set _) = r}`
for $2 \le n$ and $q < n$. -/
theorem exists_rotAct_eq_of_infDist_eq {n q : ℕ} (hn : 2 ≤ n) (hq : q < n)
    {E₁ E₂ : AffineGrassmannian n q}
    (hr : Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E₁ : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E₂ : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, rotAct g E₁ = E₂ := by
  obtain ⟨Q, hQ⟩ := exists_orthAct_eq_of_infDist_eq hr
  have hdet_sq : (Q : Matrix (Fin n) (Fin n) ℝ).det * (Q : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.property)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rcases mul_self_eq_one_iff.1 hdet_sq with hdet | hdet
  · let g : Matrix.specialOrthogonalGroup (Fin n) ℝ := ⟨Q.val, Q.property, hdet⟩
    refine ⟨g, ?_⟩
    rw [rotAct_def]
    have hgQ : MeasureTheory.specialOrthogonalToOrthogonal n g = Q := Subtype.ext rfl
    rw [hgQ, hQ]
  · have hw_exists : ∃ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 ∧ ⟪w, E₁.orthBasepoint⟫_ℝ = 0 ∧
        (w ∈ E₁.toAffineSubspace.direction ∨ w ∈ E₁.toAffineSubspace.directionᗮ) := by
      rcases (by omega : 1 ≤ q ∨ 2 ≤ n - q) with hq1 | hnq2
      · let b := stdOrthonormalBasis ℝ E₁.toAffineSubspace.direction
        have hdim := E₁.finrank_direction
        let w : EuclideanSpace ℝ (Fin n) := (b ⟨0, by omega⟩).val
        refine ⟨w, b.orthonormal.1 _, ?_, Or.inl (b _).property⟩
        exact (Submodule.mem_orthogonal _ _).mp E₁.orthBasepoint_mem_orthogonal w (b _).property
      · let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ℝ ∙ E₁.orthBasepoint
        let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := E₁.toAffineSubspace.directionᗮ ⊓ Sᗮ
        have hK_pos : 0 < Module.finrank ℝ K := by
          have h1 : Module.finrank ℝ (E₁.toAffineSubspace.directionᗮ ⊔ Sᗮ :
              Submodule ℝ (EuclideanSpace ℝ (Fin n))) + Module.finrank ℝ K =
              Module.finrank ℝ E₁.toAffineSubspace.directionᗮ + Module.finrank ℝ Sᗮ :=
            Submodule.finrank_sup_add_finrank_inf_eq E₁.toAffineSubspace.directionᗮ Sᗮ
          have h2 : Module.finrank ℝ E₁.toAffineSubspace.directionᗮ = n - q := by
            rw [finrank_orth_eq, E₁.finrank_direction]
          have hb : Module.finrank ℝ S ≤ 1 := by
            by_cases hx0 : E₁.orthBasepoint = 0
            · have hS0 : S = ⊥ := by dsimp only [S]; rw [hx0, Submodule.span_zero_singleton]
              rw [hS0, finrank_bot]; omega
            · exact (finrank_span_singleton hx0).le
          have ha := Submodule.finrank_add_finrank_orthogonal S
          rw [finrank_euclideanSpace_fin] at ha
          have h4 : Module.finrank ℝ
              (E₁.toAffineSubspace.directionᗮ ⊔ Sᗮ :
                Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤ n := by
            simpa [finrank_euclideanSpace_fin] using
              Submodule.finrank_le (E₁.toAffineSubspace.directionᗮ ⊔ Sᗮ)
          omega
        let b := stdOrthonormalBasis ℝ K
        let w : EuclideanSpace ℝ (Fin n) := (b ⟨0, hK_pos⟩).val
        refine ⟨w, b.orthonormal.1 _, ?_, Or.inr (b _).property.1⟩
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp (b _).property.2 _
            (Submodule.mem_span_singleton_self _)
    obtain ⟨w, hw_norm, hw_orth, hw_mem⟩ := hw_exists
    obtain ⟨R, hR_det, hR_fix⟩ := exists_reflection_fixing_subspace_and_point E₁ hw_norm hw_orth
      hw_mem
    have hQR_det : ((Q * R : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det =
        1 := by change (Q.val * R.val).det = 1; rw [Matrix.det_mul, hdet, hR_det]; norm_num
    let g : Matrix.specialOrthogonalGroup (Fin n) ℝ := ⟨(Q * R).val, (Q * R).property, hQR_det⟩
    refine ⟨g, ?_⟩
    rw [rotAct_def]
    have hgQR : MeasureTheory.specialOrthogonalToOrthogonal n g = Q * R := Subtype.ext rfl
    rw [hgQR, orthAct_mul, hR_fix, hQ]

/-- Radial profile $r \mapsto f(E_q + r u_0)$ of a function $f$ on `AffineGrassmannian n q`
with respect to a unit vector $u_0 \in E_q^\perp$. -/
def radialProfile {α : Type*} {n q : ℕ} (hq : q < n)
    (u₀ : (Grassmannian.stdCoord n q hq.le).toSubmoduleᗮ) (f : AffineGrassmannian n q → α)
    (r : ℝ) : α :=
  f (mkOfPoint (Grassmannian.stdCoord n q hq.le) (r • u₀.val))

/-- Definitional unfolding of `AffineGrassmannian.radialProfile`. -/
theorem radialProfile_def {α : Type*} {n q : ℕ} (hq : q < n)
    (u₀ : (Grassmannian.stdCoord n q hq.le).toSubmoduleᗮ) (f : AffineGrassmannian n q → α)
    (r : ℝ) :
    radialProfile hq u₀ f r = f (mkOfPoint (Grassmannian.stdCoord n q hq.le) (r • u₀.val)) := by
  rfl

/-- Radial factorization of $\mathrm{SO}(n)$-invariant functions on `AffineGrassmannian n q`. -/
theorem eq_radialProfile_infDist_zero {α : Type*} {n q : ℕ} (hn : 2 ≤ n) (hq : q < n)
    {u₀ : (Grassmannian.stdCoord n q hq.le).toSubmoduleᗮ} (hu₀ : ‖u₀‖ = 1)
    {f : AffineGrassmannian n q → α}
    (hinv : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ E, f (rotAct g E) = f E)
    (E : AffineGrassmannian n q) :
    f E = radialProfile hq u₀ f
      (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n)))) := by
  let r := Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n)))
  have hr_nonneg : 0 ≤ r := Metric.infDist_nonneg
  let E₀ := mkOfPoint (Grassmannian.stdCoord n q hq.le) (r • u₀.val)
  have hdist : Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E₀ : Set (EuclideanSpace ℝ (Fin n))) =
      r := by
    rw [infDist_zero_eq_norm_orthBasepoint, orthBasepoint_mkOfPoint,
      Submodule.starProjection_eq_self_iff.mpr
        ((Grassmannian.stdCoord n q hq.le).toSubmoduleᗮ.smul_mem r u₀.property),
      norm_smul, Real.norm_of_nonneg hr_nonneg, show ‖u₀.val‖ = 1 from hu₀, mul_one]
  obtain ⟨g, hg⟩ := exists_rotAct_eq_of_infDist_eq hn hq hdist
  change f E = radialProfile hq u₀ f r
  rw [← hg, hinv g E₀, radialProfile_def]

/-- Measurability equivalence between an $\mathrm{SO}(n)$-invariant function and its radial profile
composed with `|·|`. -/
theorem measurable_iff_measurable_radialProfile_abs {α : Type*} [MeasurableSpace α] {n q : ℕ}
    (hn : 2 ≤ n) (hq : q < n) {u₀ : (Grassmannian.stdCoord n q hq.le).toSubmoduleᗮ}
    (hu₀ : ‖u₀‖ = 1) {f : AffineGrassmannian n q → α}
    (hinv : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ E, f (rotAct g E) = f E) :
    Measurable f ↔ Measurable fun r : ℝ ↦ radialProfile hq u₀ f |r| := by
  refine ⟨fun hf ↦ ?_, fun hprof ↦ ?_⟩
  · have hray : Continuous fun r : ℝ ↦
        mkOfPoint (Grassmannian.stdCoord n q hq.le) (|r| • u₀.val) :=
      (continuous_mkOfPoint n q).comp
        (continuous_const.prodMk (continuous_abs.smul continuous_const))
    have heq : (fun r : ℝ ↦ radialProfile hq u₀ f |r|) =
        fun r : ℝ ↦ f (mkOfPoint (Grassmannian.stdCoord n q hq.le) (|r| • u₀.val)) :=
      funext fun r ↦ radialProfile_def hq u₀ f |r|
    rw [heq]; exact hf.comp hray.measurable
  · have heq : f = fun E : AffineGrassmannian n q ↦
        radialProfile hq u₀ f
          |Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n)))| :=
      funext fun E ↦ by
        rw [abs_of_nonneg Metric.infDist_nonneg, ← eq_radialProfile_infDist_zero hn hq hu₀ hinv E]
    rw [heq]; exact hprof.comp (measurable_infDist_zero n q)

/-- Closed-ball hitting locus $[h B^n]_q = \{E \in A(n, q) : E \cap \overline{B}(0, h) \neq
\emptyset\}$. -/
def ballHittingSet (n q : ℕ) (h : ℝ) : Set (AffineGrassmannian n q) :=
  {E : AffineGrassmannian n q |
    ((E : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 h).Nonempty}

/-- Definitional unfolding of `AffineGrassmannian.ballHittingSet`. -/
theorem ballHittingSet_def (n q : ℕ) (h : ℝ) :
    ballHittingSet n q h =
      {E : AffineGrassmannian n q |
        ((E : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 h).Nonempty} := by
  rfl

@[simp, grind =] theorem mem_ballHittingSet_iff {n q : ℕ} {h : ℝ} {E : AffineGrassmannian n q} :
    E ∈ ballHittingSet n q h ↔
      ((E : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 h).Nonempty := by
  rfl

/-- Distance characterization of `ballHittingSet n q h` for $0 \le h$. -/
theorem ballHittingSet_eq_setOf_infDist_le (n q : ℕ) {h : ℝ} (_hh : 0 ≤ h) :
    ballHittingSet n q h =
      {E : AffineGrassmannian n q |
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
          (E : Set (EuclideanSpace ℝ (Fin n))) ≤ h} := by
  ext E
  rw [ballHittingSet_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq, infDist_zero_eq_norm_orthBasepoint]
  refine ⟨?_, fun hE ↦ ⟨E.orthBasepoint, E.orthBasepoint_mem, by
      rwa [Metric.mem_closedBall, dist_zero_right]⟩⟩
  rintro ⟨y, hyE, hyB⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hyB
  have hle : ‖E.orthBasepoint‖ ≤ ‖y‖ := by
    have := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin n))) hyE
    rwa [infDist_zero_eq_norm_orthBasepoint, dist_zero_left] at this
  exact hle.trans hyB

/-- `ballHittingSet n q h` is closed in `AffineGrassmannian n q` for $0 \le h$. -/
theorem isClosed_ballHittingSet (n q : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    IsClosed (ballHittingSet n q h) := by
  rw [ballHittingSet_eq_setOf_infDist_le n q hh]
  exact isClosed_le (continuous_infDist_zero n q) continuous_const

/-- Exact motion-invariant measure of the closed-ball hitting locus:
$\mu_q([h B^n]_q) = \kappa_{n - q} h^{n - q}$ for $q < n$ and $h \ge 0$. -/
theorem measure_ballHittingSet {n q : ℕ} (hq : q < n) {h : ℝ} (hh : 0 ≤ h) :
    measure n q hq.le (ballHittingSet n q h) =
      ENNReal.ofReal (unitBallVolume (n - q) * h ^ (n - q)) := by
  have hm : MeasurableSet (ballHittingSet n q h) := (isClosed_ballHittingSet n q hh).measurableSet
  rw [← lintegral_indicator_one hm,
    lintegral_measure hq.le (f := (ballHittingSet n q h).indicator 1)
      (measurable_const.indicator hm)]
  have hinner : ∀ L : Grassmannian n q,
      ∫⁻ x : L.toSubmoduleᗮ, (ballHittingSet n q h).indicator 1 (mkOfPoint L x.val) ∂volume =
        ENNReal.ofReal (unitBallVolume (n - q) * h ^ (n - q)) := fun L ↦ by
    have hpre : (fun x : L.toSubmoduleᗮ ↦ mkOfPoint L x.val) ⁻¹' ballHittingSet n q h =
        Metric.closedBall (0 : L.toSubmoduleᗮ) h := by
      ext x
      rw [Set.mem_preimage, ballHittingSet_eq_setOf_infDist_le n q hh, Set.mem_ofPred_eq,
        infDist_zero_eq_norm_orthBasepoint, orthBasepoint_mkOfPoint,
        Submodule.starProjection_eq_self_iff.mpr x.property, Metric.mem_closedBall, dist_zero_right]
      rfl
    have hind' : ∀ x : L.toSubmoduleᗮ,
        (ballHittingSet n q h).indicator (1 : AffineGrassmannian n q → ℝ≥0∞) (mkOfPoint L x.val) =
          (Metric.closedBall (0 : L.toSubmoduleᗮ) h).indicator 1 x := fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall (0 : L.toSubmoduleᗮ) h
      · have hx' : mkOfPoint L x.val ∈ ballHittingSet n q h := by
          change x ∈ (fun x : L.toSubmoduleᗮ ↦ mkOfPoint L x.val) ⁻¹' ballHittingSet n q h
          rwa [hpre]
        rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, Pi.one_apply, Pi.one_apply]
      · have hx' : mkOfPoint L x.val ∉ ballHittingSet n q h := by
          change x ∉ (fun x : L.toSubmoduleᗮ ↦ mkOfPoint L x.val) ⁻¹' ballHittingSet n q h
          rwa [hpre]
        rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    rw [lintegral_congr hind', lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
    exact volume_closedBall_submodule (by rw [finrank_orth_eq, L.finrank_eq]) hh
  simp_rw [hinner]; simp

/-- Normalized probability measure on $k$-flats hitting the closed unit ball $B^n$. -/
def unitBallProbMeasure (n k : ℕ) (hk : k < n) : Measure (AffineGrassmannian n k) :=
  ENNReal.ofReal (unitBallVolume (n - k))⁻¹ •
    (measure n k hk.le).restrict (ballHittingSet n k 1)

/-- Definitional unfolding of `AffineGrassmannian.unitBallProbMeasure`. -/
theorem unitBallProbMeasure_def (n k : ℕ) (hk : k < n) :
    unitBallProbMeasure n k hk =
      ENNReal.ofReal (unitBallVolume (n - k))⁻¹ •
        (measure n k hk.le).restrict (ballHittingSet n k 1) := by
  rfl

/-- `unitBallProbMeasure n k hk` is a probability measure. -/
instance instIsProbabilityMeasureUnitBallProbMeasure (n k : ℕ) (hk : k < n) :
    IsProbabilityMeasure (unitBallProbMeasure n k hk) where
  measure_univ := by
    have hpos := unitBallVolume_pos (n - k)
    rw [unitBallProbMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      measure_ballHittingSet hk zero_le_one, one_pow, mul_one, ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

/-- `orthAct Q` preserves `unitBallProbMeasure n k hk`. -/
theorem measurePreserving_orthAct_unitBallProbMeasure {n k : ℕ} (hk : k < n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (orthAct Q) (unitBallProbMeasure n k hk) (unitBallProbMeasure n k hk) where
  measurable := ((continuous_orthAct n k).comp (continuous_const.prodMk continuous_id)).measurable
  map_eq := by
    have hmQ : Measurable (orthAct Q : AffineGrassmannian n k → AffineGrassmannian n k) :=
      ((continuous_orthAct n k).comp (continuous_const.prodMk continuous_id)).measurable
    have hpre : orthAct Q ⁻¹' ballHittingSet n k 1 = ballHittingSet n k 1 := by
      ext E
      rw [Set.mem_preimage, ballHittingSet_eq_setOf_infDist_le n k zero_le_one, Set.mem_ofPred_eq,
        Set.mem_ofPred_eq, infDist_zero_orthAct]
    ext s hs
    rw [Measure.map_apply hmQ hs, unitBallProbMeasure_def, smul_apply, smul_apply,
      Measure.restrict_apply (hmQ hs), Measure.restrict_apply hs,
      ← hpre, ← Set.preimage_inter, hpre,
      ← Measure.map_apply hmQ (hs.inter (isClosed_ballHittingSet n k zero_le_one).measurableSet),
      (measurePreserving_orthAct hk.le Q).map_eq]

/-- `rotAct g` preserves `unitBallProbMeasure n k hk`. -/
theorem measurePreserving_rotAct_unitBallProbMeasure {n k : ℕ} (hk : k < n)
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (rotAct g) (unitBallProbMeasure n k hk) (unitBallProbMeasure n k hk) where
  measurable := ((continuous_rotAct n k).comp (continuous_const.prodMk continuous_id)).measurable
  map_eq := (funext (rotAct_def g)) ▸
    (measurePreserving_orthAct_unitBallProbMeasure hk
      (MeasureTheory.specialOrthogonalToOrthogonal n g)).map_eq

/-- Polar radial integration formula on `AffineGrassmannian n q` for $q < n$:
$\int_{A(n, q)} g(d(0, E))\,d\mu_q(E) = \omega_{n - q} \int_0^\infty g(r) r^{n - q - 1}\,dr$. -/
theorem lintegral_infDist_zero_measure {n q : ℕ} (hq : q < n) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ E, g (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n))))
        ∂measure n q hq.le =
      ENNReal.ofReal (sphereArea (n - q)) *
        ∫⁻ r in Set.Ioi (0 : ℝ), g r * ENNReal.ofReal (r ^ (n - q - 1)) := by
  have hm : 0 < n - q := Nat.sub_pos_of_lt hq
  let f : AffineGrassmannian n q → ℝ≥0∞ :=
    fun E ↦ g (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n))))
  have hf : Measurable f := hg.comp (measurable_infDist_zero n q)
  let I : ℝ≥0∞ :=
    ENNReal.ofReal (sphereArea (n - q)) *
      ∫⁻ r in Set.Ioi (0 : ℝ), g r * ENNReal.ofReal (r ^ (n - q - 1))
  have hinner : ∀ L : Grassmannian n q,
      ∫⁻ x : L.toSubmoduleᗮ, f (mkOfPoint L x.val) ∂volume = I := fun L ↦ by
    have hLdim : Module.finrank ℝ L.toSubmoduleᗮ = n - q := by
      rw [finrank_orth_eq, L.finrank_eq]
    have hcongr : ∀ x : L.toSubmoduleᗮ, f (mkOfPoint L x.val) = g ‖x‖ := fun x ↦ by
      dsimp only [f]
      rw [infDist_zero_eq_norm_orthBasepoint, orthBasepoint_mkOfPoint,
        Submodule.starProjection_eq_self_iff.mpr x.property]; rfl
    rw [lintegral_congr hcongr,
      lintegral_polar_submodule hLdim hm (f := fun x : L.toSubmoduleᗮ ↦ g ‖x‖)
        (hg.comp continuous_norm.measurable)]
    have hconst : ∀ r ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - q - 1)) *
            (∫⁻ u in Metric.sphere (0 : L.toSubmoduleᗮ) 1, g ‖r • u‖ ∂μHE[n - q - 1]) =
          ENNReal.ofReal (sphereArea (n - q)) * (g r * ENNReal.ofReal (r ^ (n - q - 1))) := by
      intro r hr
      have hr' : 0 < r := hr
      have hsp_eq : ∫⁻ u in Metric.sphere (0 : L.toSubmoduleᗮ) 1, g ‖r • u‖ ∂μHE[n - q - 1] =
          ∫⁻ _ in Metric.sphere (0 : L.toSubmoduleᗮ) 1, g r ∂μHE[n - q - 1] := by
        refine setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun u hu ↦ ?_
        rw [Metric.mem_sphere, dist_zero_right] at hu
        rw [norm_smul, Real.norm_of_nonneg hr'.le, hu, mul_one]
      have hsp : ∫⁻ u in Metric.sphere (0 : L.toSubmoduleᗮ) 1, g ‖r • u‖ ∂μHE[n - q - 1] =
          g r * ENNReal.ofReal (sphereArea (n - q)) := by
        rw [hsp_eq, setLIntegral_const,
          euclideanHausdorffMeasure_sphere_eq_ofReal_sphereArea hLdim hm]
      rw [hsp, mul_comm (g r), mul_comm (ENNReal.ofReal (r ^ (n - q - 1))), mul_assoc]
    have hm_r : Measurable fun r : ℝ ↦ g r * ENNReal.ofReal (r ^ (n - q - 1)) :=
      hg.mul (measurable_id.pow_const _).ennreal_ofReal
    rw [setLIntegral_congr_fun measurableSet_Ioi hconst,
      lintegral_const_mul (f := fun r : ℝ ↦ g r * ENNReal.ofReal (r ^ (n - q - 1))) _ hm_r]
  change ∫⁻ E, f E ∂measure n q hq.le = I
  rw [lintegral_measure hq.le hf, lintegral_congr hinner, lintegral_const, measure_univ, mul_one]

/-- For $q < n$, `measure n q hq.le`-almost every affine subspace avoids the origin. -/
theorem ae_infDist_pos {n q : ℕ} (hq : q < n) :
    ∀ᵐ E : AffineGrassmannian n q ∂measure n q hq.le,
      0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n))) := by
  let d₀ : AffineGrassmannian n q → ℝ :=
    fun E ↦ Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n)))
  let S₀ : Set (AffineGrassmannian n q) := {E : AffineGrassmannian n q | d₀ E = 0}
  let μ : Measure (AffineGrassmannian n q) := measure n q hq.le
  have hmeas : MeasurableSet S₀ :=
    (isClosed_eq (continuous_infDist_zero n q) continuous_const).measurableSet
  have hzero : μ S₀ = 0 := by
    let g : ℝ → ℝ≥0∞ := ({0} : Set ℝ).indicator 1
    have hg : Measurable g := measurable_const.indicator (measurableSet_singleton 0)
    have h1 := lintegral_infDist_zero_measure hq hg
    have hlhs : ∫⁻ E, g (d₀ E) ∂μ = μ S₀ := by
      rw [← lintegral_indicator_one hmeas]
      refine lintegral_congr fun E ↦ ?_
      by_cases hE : E ∈ S₀
      · have hd : d₀ E = 0 := hE
        rw [Set.indicator_of_mem hE, Pi.one_apply]
        dsimp only [g]; rw [hd, Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply]
      · have hd : d₀ E ∉ ({0} : Set ℝ) := hE
        rw [Set.indicator_of_notMem hE]
        dsimp only [g]; rw [Set.indicator_of_notMem hd]
    have hrhs : ∫⁻ r in Set.Ioi (0 : ℝ), g r * ENNReal.ofReal (r ^ (n - q - 1)) = 0 := by
      have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
          g r * ENNReal.ofReal (r ^ (n - q - 1)) = (0 : ℝ → ℝ≥0∞) r := fun r hr ↦ by
        have hne : r ∉ ({0} : Set ℝ) := Set.mem_singleton_iff.not.mpr (ne_of_gt hr)
        dsimp only [g]; rw [Set.indicator_of_notMem hne, zero_mul]; rfl
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]; simp
    rw [hlhs, hrhs, mul_zero] at h1; exact h1
  have hnot_zero : μ {E : AffineGrassmannian n q | ¬ 0 < d₀ E} = 0 := by
    have heq_set : {E : AffineGrassmannian n q | ¬ 0 < d₀ E} = S₀ := by
      ext E
      simp only [Set.mem_ofPred_eq, S₀, not_lt]
      exact ⟨fun h ↦ le_antisymm h Metric.infDist_nonneg, fun h ↦ h.le⟩
    rw [heq_set]; exact hzero
  have hae : ∀ᵐ E ∂μ, 0 < d₀ E := ae_iff.mpr hnot_zero
  exact hae

private def tangentParamMap (n k : ℕ) (hk : k < n)
    (p : Matrix.orthogonalGroup (Fin n) ℝ ×
      Metric.sphere (0 : (Grassmannian.stdCoord n k hk.le).toSubmoduleᗮ) 1) :
    AffineGrassmannian n k :=
  orthAct p.1 (mkOfPoint (Grassmannian.stdCoord n k hk.le) p.2.val.val)

private lemma continuous_tangentParamMap (n k : ℕ) (hk : k < n) :
    Continuous (tangentParamMap n k hk) :=
  (continuous_orthAct n k).comp (continuous_fst.prodMk
    ((continuous_mkOfPoint n k).comp (continuous_const.prodMk
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)))))

/-- Tangent-sphere probability measure $\sigma_k$ on `AffineGrassmannian n k` ($k < n$),
supported on $\{E \in A(n, k) : d(0, E) = 1\}$. -/
def tangentSphereProbMeasure (n k : ℕ) (hk : k < n) : Measure (AffineGrassmannian n k) :=
  ENNReal.ofReal (sphereArea (n - k))⁻¹ •
    ((MeasureTheory.orthogonalHaarProbMeasure n).prod
      (volume : Measure (Grassmannian.stdCoord n k hk.le).toSubmoduleᗮ).toSphere).map
      (tangentParamMap n k hk)

/-- Definitional unfolding of `AffineGrassmannian.tangentSphereProbMeasure`. -/
theorem tangentSphereProbMeasure_def (n k : ℕ) (hk : k < n) :
    tangentSphereProbMeasure n k hk =
      ENNReal.ofReal (sphereArea (n - k))⁻¹ •
        ((MeasureTheory.orthogonalHaarProbMeasure n).prod
          (volume : Measure (Grassmannian.stdCoord n k hk.le).toSubmoduleᗮ).toSphere).map
          (fun p ↦ orthAct p.1 (mkOfPoint (Grassmannian.stdCoord n k hk.le) p.2.val.val)) := by
  rfl

/-- `tangentSphereProbMeasure n k hk` is a probability measure. -/
instance instIsProbabilityMeasureTangentSphereProbMeasure (n k : ℕ) (hk : k < n) :
    IsProbabilityMeasure (tangentSphereProbMeasure n k hk) where
  measure_univ := by
    have hm : 0 < n - k := Nat.sub_pos_of_lt hk
    have hpos := sphereArea_pos hm
    have hdim : Module.finrank ℝ (Grassmannian.stdCoord n k hk.le).toSubmoduleᗮ = n - k := by
      rw [finrank_orth_eq, (Grassmannian.stdCoord n k hk.le).finrank_eq]
    rw [tangentSphereProbMeasure, smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_tangentParamMap n k hk).measurable MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      toSphere_volume_univ_eq_ofReal_sphereArea hdim hm, ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

/-- `tangentSphereProbMeasure n k hk` is supported on the unit-distance shell
`{E | Metric.infDist 0 (E : Set _) = 1}`. -/
theorem tangentSphereProbMeasure_setOf_infDist_eq_one (n k : ℕ) (hk : k < n) :
    tangentSphereProbMeasure n k hk
      {E : AffineGrassmannian n k |
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n))) = 1} =
      1 := by
  let S₁ : Set (AffineGrassmannian n k) :=
    {E : AffineGrassmannian n k |
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set (EuclideanSpace ℝ (Fin n))) = 1}
  have hmeas : MeasurableSet S₁ :=
    (isClosed_eq (continuous_infDist_zero n k) continuous_const).measurableSet
  have hpre : tangentParamMap n k hk ⁻¹' S₁ = Set.univ := by
    ext ⟨Q, ⟨u, hu⟩⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₁, Set.mem_univ, iff_true, tangentParamMap]
    rw [infDist_zero_orthAct, infDist_zero_eq_norm_orthBasepoint, orthBasepoint_mkOfPoint,
      Submodule.starProjection_eq_self_iff.mpr u.property]
    rw [Metric.mem_sphere, dist_zero_right] at hu
    exact hu
  have huniv : tangentSphereProbMeasure n k hk Set.univ = 1 := measure_univ
  rw [← huniv, tangentSphereProbMeasure, smul_apply, smul_apply,
    Measure.map_apply (continuous_tangentParamMap n k hk).measurable hmeas,
    Measure.map_apply (continuous_tangentParamMap n k hk).measurable MeasurableSet.univ,
    Set.preimage_univ, hpre]

/-- `orthAct Q` preserves `tangentSphereProbMeasure n k hk`. -/
theorem measurePreserving_orthAct_tangentSphereProbMeasure {n k : ℕ} (hk : k < n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (orthAct Q)
      (tangentSphereProbMeasure n k hk) (tangentSphereProbMeasure n k hk) where
  measurable := ((continuous_orthAct n k).comp (continuous_const.prodMk continuous_id)).measurable
  map_eq := by
    have hmQ : Measurable (orthAct Q : AffineGrassmannian n k → AffineGrassmannian n k) :=
      ((continuous_orthAct n k).comp (continuous_const.prodMk continuous_id)).measurable
    have hcomp : orthAct Q ∘ tangentParamMap n k hk =
        tangentParamMap n k hk ∘ Prod.map (Q * ·) id := by
      funext ⟨R, u⟩
      dsimp only [Function.comp_apply, tangentParamMap, Prod.map, id]
      rw [orthAct_mul]
    have hmp : MeasurePreserving (Prod.map (Q * ·) id)
        ((MeasureTheory.orthogonalHaarProbMeasure n).prod
          (volume : Measure (Grassmannian.stdCoord n k hk.le).toSubmoduleᗮ).toSphere)
        ((MeasureTheory.orthogonalHaarProbMeasure n).prod
          (volume : Measure (Grassmannian.stdCoord n k hk.le).toSubmoduleᗮ).toSphere) :=
      (MeasureTheory.measurePreserving_mul_left _ Q).prod (MeasurePreserving.id _)
    ext s hs
    rw [Measure.map_apply hmQ hs, tangentSphereProbMeasure, smul_apply, smul_apply,
      Measure.map_apply (continuous_tangentParamMap n k hk).measurable (hmQ hs),
      ← Set.preimage_comp, hcomp, Set.preimage_comp,
      ← Measure.map_apply hmp.measurable ((continuous_tangentParamMap n k hk).measurable hs),
      hmp.map_eq, Measure.map_apply (continuous_tangentParamMap n k hk).measurable hs]

/-- `rotAct g` preserves `tangentSphereProbMeasure n k hk`. -/
theorem measurePreserving_rotAct_tangentSphereProbMeasure {n k : ℕ} (hk : k < n)
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (rotAct g)
      (tangentSphereProbMeasure n k hk) (tangentSphereProbMeasure n k hk) where
  measurable := ((continuous_rotAct n k).comp (continuous_const.prodMk continuous_id)).measurable
  map_eq := (funext (rotAct_def g)) ▸
    (measurePreserving_orthAct_tangentSphereProbMeasure hk
      (MeasureTheory.specialOrthogonalToOrthogonal n g)).map_eq

private lemma measurable_lintegral_sphere_family {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (hd : 0 < d) {W : α → Grassmannian n d} (hW : Measurable W)
    {F : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun a : α ↦
      ∫⁻ u in Metric.sphere (0 : (W a).toSubmodule) 1, F (a, u.val) ∂μHE[d - 1] := by
  let S : Set (α × EuclideanSpace ℝ (Fin n)) := {p | 1 < ‖p.2‖ ∧ ‖p.2‖ < 2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_snd)).inter
      (measurableSet_lt (continuous_norm.measurable.comp measurable_snd) measurable_const)
  let H : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    S.indicator fun p ↦ F (p.1, ‖p.2‖⁻¹ • p.2) * ENNReal.ofReal (‖p.2‖ ^ (d - 1))⁻¹
  have hH : Measurable H := by
    have hnorm : Measurable fun p : α × EuclideanSpace ℝ (Fin n) ↦ ‖p.2‖ :=
      continuous_norm.measurable.comp measurable_snd
    exact ((hF.comp (measurable_fst.prodMk (hnorm.inv.smul measurable_snd))).mul
      (((hnorm.pow_const _).inv).ennreal_ofReal)).indicator hS
  have heq : (fun a : α ↦
      ∫⁻ u in Metric.sphere (0 : (W a).toSubmodule) 1, F (a, u.val) ∂μHE[d - 1]) =
      fun a ↦ ∫⁻ x : (W a).toSubmodule, H (a, x.val) ∂volume := by
    funext a; symm
    have hh_sub : Measurable fun x : (W a).toSubmodule ↦ H (a, x.val) :=
      hH.comp (measurable_const.prodMk measurable_subtypeVal)
    rw [lintegral_polar_submodule (W a).finrank_eq hd hh_sub]
    have hstep : ∀ r ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
        (∫⁻ u in Metric.sphere (0 : (W a).toSubmodule) 1, H (a, (r • u).val) ∂μHE[d - 1]) =
        (Set.Ioo (1 : ℝ) 2).indicator
          (fun _ ↦ ∫⁻ u in Metric.sphere (0 : (W a).toSubmodule) 1, F (a, u.val) ∂μHE[d -
              1]) r := by
      intro r hr
      have hr' : 0 < r := hr
      by_cases hr12 : r ∈ Set.Ioo (1 : ℝ) 2
      · rw [Set.indicator_of_mem hr12]
        have hcongr : ∀ u ∈ Metric.sphere (0 : (W a).toSubmodule) 1,
            H (a, (r • u).val) = F (a, u.val) * ENNReal.ofReal (r ^ (d - 1))⁻¹ := fun u hu ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hu
          have hru : ‖(r • u).val‖ = r := by
            rw [Submodule.coe_smul, norm_smul, Real.norm_of_nonneg hr'.le,
              show ‖u.val‖ = 1 from hu, mul_one]
          have hmem : (a, (r • u).val) ∈ S := by rw [Set.mem_ofPred_eq, hru]; exact hr12
          dsimp only [H]; rw [Set.indicator_of_mem hmem, hru]
          rw [Submodule.coe_smul, smul_smul, inv_mul_cancel₀ hr'.ne', one_smul]
        have hmF : Measurable fun u : (W a).toSubmodule ↦ F (a, u.val) :=
          hF.comp (measurable_const.prodMk measurable_subtypeVal)
        rw [setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet hcongr,
          lintegral_mul_const (f := fun u : (W a).toSubmodule ↦ F (a, u.val)) _ hmF,
          mul_left_comm, ENNReal.ofReal_inv_of_pos (pow_pos hr' _),
          ENNReal.mul_inv_cancel
            (ENNReal.ofReal_pos.mpr (pow_pos hr' _)).ne' ENNReal.ofReal_ne_top,
          mul_one]
      · rw [Set.indicator_of_notMem hr12]
        have hzero : ∀ u ∈ Metric.sphere (0 : (W a).toSubmodule) 1, H (a, (r • u).val) = 0 :=
          fun u hu ↦ by
            rw [Metric.mem_sphere, dist_zero_right] at hu
            have hru : ‖(r • u).val‖ = r := by
              rw [Submodule.coe_smul, norm_smul, Real.norm_of_nonneg hr'.le,
                show ‖u.val‖ = 1 from hu, mul_one]
            exact Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, hru]; exact hr12) _
        rw [setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet hzero]; simp
    have hsub_ioo : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun r hr ↦ lt_trans zero_lt_one hr.1
    rw [setLIntegral_congr_fun measurableSet_Ioi hstep, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hsub_ioo, setLIntegral_const, Real.volume_Ioo]
    norm_num
  rw [heq]; exact measurable_lintegral_subspace_family hW hH

/-- Explicit integration formula for `tangentSphereProbMeasure n k hk`:
$\int f\,d\sigma_k = \omega_{n - k}^{-1} \int_{G(n, k)} \int_{S^{n-1} \cap M^\perp}
f(M + u)\,d\mathcal{H}^{n - k - 1}(u)\,d\nu_k(M)$. -/
theorem lintegral_tangentSphereProbMeasure {n k : ℕ} (hk : k < n)
    {f : AffineGrassmannian n k → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ E, f E ∂tangentSphereProbMeasure n k hk =
      ENNReal.ofReal (sphereArea (n - k))⁻¹ *
        ∫⁻ M : Grassmannian n k,
          (∫⁻ u in Metric.sphere (0 : M.toSubmoduleᗮ) 1, f (mkOfPoint M u.val) ∂μHE[n - k - 1])
          ∂Grassmannian.probMeasure n k hk.le := by
  let L₀ := Grassmannian.stdCoord n k hk.le
  have hdim₀ : Module.finrank ℝ L₀.toSubmoduleᗮ = n - k := by
    rw [finrank_orth_eq, L₀.finrank_eq]
  let φ : Grassmannian n k → ℝ≥0∞ := fun M ↦
    ∫⁻ u in Metric.sphere (0 : M.toSubmoduleᗮ) 1, f (mkOfPoint M u.val) ∂μHE[n - k - 1]
  have hpull : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      φ (Grassmannian.orthAct Q L₀) =
        ∫⁻ u : Metric.sphere (0 : L₀.toSubmoduleᗮ) 1,
          f (tangentParamMap n k hk (Q, u)) ∂(volume : Measure L₀.toSubmoduleᗮ).toSphere := by
    intro Q
    let e := orthActOrthEquiv Q L₀
    have hres₀ := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := L₀.toSubmoduleᗮ)
    rw [hdim₀] at hres₀
    have hmp_h : MeasurePreserving e
        ((μHE[n - k - 1] : Measure L₀.toSubmoduleᗮ).restrict (Metric.sphere 0 1))
        ((μHE[n - k - 1] : Measure (Grassmannian.orthAct Q L₀).toSubmoduleᗮ).restrict
          (Metric.sphere 0 1)) := by
      refine ⟨e.continuous.measurable, ?_⟩
      ext s hs
      have hpre : e ⁻¹' Metric.sphere (0 : (Grassmannian.orthAct Q L₀).toSubmoduleᗮ) 1 =
          Metric.sphere (0 : L₀.toSubmoduleᗮ) 1 := by
        ext x; rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, dist_zero_right,
          dist_zero_right, e.norm_map]
      rw [Measure.map_apply e.continuous.measurable hs,
        Measure.restrict_apply (e.continuous.measurable hs),
        Measure.restrict_apply hs, ← hpre, ← Set.preimage_inter,
        ← e.isometry.euclideanHausdorffMeasure_image, Set.image_preimage_eq _ e.surjective]
    have hm1 : Measurable fun u : (Grassmannian.orthAct Q L₀).toSubmoduleᗮ ↦
        f (mkOfPoint (Grassmannian.orthAct Q L₀) u.val) :=
      hf.comp ((continuous_mkOfPoint n k).comp
        (continuous_const.prodMk continuous_subtypeVal)).measurable
    dsimp only [φ]
    rw [← hmp_h.map_eq, lintegral_map hm1 e.continuous.measurable, hres₀,
      lintegral_map
        (f := fun u : L₀.toSubmoduleᗮ ↦ f (mkOfPoint (Grassmannian.orthAct Q L₀) (e u).val))
        (hm1.comp e.continuous.measurable) measurable_subtypeVal]
    refine lintegral_congr fun u ↦ ?_
    change f (mkOfPoint (Grassmannian.orthAct Q L₀) (e u.val).val) =
      f (orthAct Q (mkOfPoint L₀ u.val.val))
    rw [orthAct_mkOfPoint, coe_orthActOrthEquiv]
  have hmeas_φ : Measurable φ :=
    measurable_lintegral_sphere_family (Nat.sub_pos_of_lt hk)
      (Grassmannian.orthComplEquiv hk.le).continuous.measurable
      (F := fun p ↦ f (mkOfPoint p.1 p.2)) (hf.comp (measurable_mkOfPoint n k))
  have hmG : Measurable fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ Grassmannian.orthAct Q L₀ :=
    ((Grassmannian.continuous_orthAct n k).comp (continuous_id.prodMk continuous_const)).measurable
  rw [tangentSphereProbMeasure, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hf (continuous_tangentParamMap n k hk).measurable,
    lintegral_prod (fun p ↦ f (tangentParamMap n k hk p))
      (hf.comp (continuous_tangentParamMap n k hk).measurable).aemeasurable,
    Grassmannian.probMeasure_eq_map_orthogonalHaarProbMeasure hk.le L₀,
    lintegral_map hmeas_φ hmG]
  congr 1; exact lintegral_congr fun Q ↦ (hpull Q).symm

/-- Explicit $k$-dimensional Euclidean Hausdorff measure of the slice
$E \cap \overline{B}(0, R)$ for $E \in A(n, k)$ and $R \ge 0$: it equals
$\kappa_k (R^2 - \mathrm{dist}(0, E)^2)^{k/2}$ when $\mathrm{dist}(0, E) \le R$ and $0$
otherwise. -/
theorem euclideanHausdorffMeasure_inter_closedBall {n k : ℕ} (E : AffineGrassmannian n k)
    {R : ℝ} (hR : 0 ≤ R) :
    μHE[k] ((E : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R) =
      if ‖E.orthBasepoint‖ ≤ R then
        ENNReal.ofReal (unitBallVolume k * Real.sqrt (R ^ 2 - ‖E.orthBasepoint‖ ^ 2) ^ k)
      else 0 := by
  let c := E.orthBasepoint
  let W := E.toAffineSubspace.direction
  split_ifs with hle
  · let r := Real.sqrt (R ^ 2 - ‖c‖ ^ 2)
    have hsub_nonneg : 0 ≤ R ^ 2 - ‖c‖ ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg c) hle 2)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = R ^ 2 - ‖c‖ ^ 2 := Real.sq_sqrt hsub_nonneg
    have hset : (E : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R =
        c +ᵥ ((W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 r) := by
      ext y
      constructor
      · rintro ⟨hyE, hyB⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hyB
        have hw_mem : y - c ∈ W := AffineSubspace.vsub_mem_direction hyE E.orthBasepoint_mem
        have horth : ⟪c, y - c⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal W c).mp E.orthBasepoint_mem_orthogonal (y - c) hw_mem
        have hpyth : ‖c‖ ^ 2 + ‖y - c‖ ^ 2 = ‖y‖ ^ 2 := by
          have hadd : c + (y - c) = y := add_sub_cancel c y
          have hsq := norm_add_sq_real c (y - c)
          rw [hadd, horth, mul_zero, add_zero] at hsq
          exact hsq.symm
        have hw_sq : ‖y - c‖ ^ 2 ≤ r ^ 2 := by
          have hy_sq : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hyB 2
          linarith
        have hw_norm : ‖y - c‖ ≤ r := by
          nlinarith [norm_nonneg (y - c), hr_nonneg]
        refine ⟨y - c, ⟨hw_mem, ?_⟩, add_sub_cancel c y⟩
        rwa [Metric.mem_closedBall, dist_zero_right]
      · rintro ⟨w, ⟨hwW, hwB⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hwB
        have hyE : c +ᵥ w ∈ E := by
          change c + w ∈ E.toAffineSubspace
          rw [add_comm]
          exact AffineSubspace.vadd_mem_of_mem_direction hwW E.orthBasepoint_mem
        have horth : ⟪c, w⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal W c).mp E.orthBasepoint_mem_orthogonal w hwW
        have hpyth : ‖c + w‖ ^ 2 = ‖c‖ ^ 2 + ‖w‖ ^ 2 := by
          have hsq := norm_add_sq_real c w
          rwa [horth, mul_zero, add_zero] at hsq
        have hw_sq : ‖w‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hwB 2
        have hy_sq : ‖c + w‖ ^ 2 ≤ R ^ 2 := by linarith
        have hy_norm : ‖c + w‖ ≤ R := by nlinarith [norm_nonneg (c + w), hR]
        refine ⟨hyE, ?_⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hy_norm
    rw [hset]
    exact euclideanHausdorffMeasure_vadd_subspace_inter_closedBall W E.finrank_direction c
      hr_nonneg
  · have hempty : (E : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hyE hyB
      have hle' : ‖c‖ ≤ ‖y‖ := by
        have := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin n))) hyE
        rwa [infDist_zero_eq_norm_orthBasepoint, dist_zero_left] at this
      exact hle (hle'.trans hyB)
    rw [hempty, measure_empty]

/-- Borel measurability of the flat-ball Hausdorff slice volume
$E \mapsto \mathcal{H}^k(E \cap \overline{B}(0, R))$ on `AffineGrassmannian n k` for $R \ge 0$. -/
theorem measurable_euclideanHausdorffMeasure_inter_closedBall (n k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Measurable fun E : AffineGrassmannian n k ↦
      μHE[k] ((E : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R) := by
  have heq : (fun E : AffineGrassmannian n k ↦
      μHE[k] ((E : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 R)) =
      {E : AffineGrassmannian n k | ‖E.orthBasepoint‖ ≤ R}.indicator
        (fun E ↦ ENNReal.ofReal
          (unitBallVolume k * Real.sqrt (R ^ 2 - ‖E.orthBasepoint‖ ^ 2) ^ k)) := by
    funext E
    rw [euclideanHausdorffMeasure_inter_closedBall E hR]
    by_cases hle : ‖E.orthBasepoint‖ ≤ R
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, Set.indicator_of_mem hle]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim, Set.indicator_of_notMem hle]
  rw [heq]
  have hnorm : Continuous fun E : AffineGrassmannian n k ↦ ‖E.orthBasepoint‖ :=
    continuous_norm.comp (continuous_orthBasepoint n k)
  have hcont : Continuous fun E : AffineGrassmannian n k ↦
      unitBallVolume k * Real.sqrt (R ^ 2 - ‖E.orthBasepoint‖ ^ 2) ^ k :=
    continuous_const.mul ((Real.continuous_sqrt.comp (continuous_const.sub (hnorm.pow 2))).pow k)
  exact hcont.measurable.ennreal_ofReal.indicator (isClosed_le hnorm continuous_const).measurableSet

/-- Crofton flat-ball slice identity on `AffineGrassmannian n k` ($0 \le k \le n$):
$\int_{A(n, k)} \mathcal{H}^k(E \cap \overline{B}(0, 1))\,d\mu_k(E) = \kappa_n$. -/
theorem lintegral_hausdorff_inter_closedBall_measure {n k : ℕ} (hk : k ≤ n) :
    ∫⁻ E : AffineGrassmannian n k,
        μHE[k] ((E : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 1)
        ∂measure n k hk =
      ENNReal.ofReal (unitBallVolume n) := by
  rw [lintegral_measure hk
    (measurable_euclideanHausdorffMeasure_inter_closedBall n k zero_le_one)]
  have hslice : ∀ L : Grassmannian n k,
      ∫⁻ x : L.toSubmoduleᗮ,
          μHE[k] ((mkOfPoint L x.val : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 1)
          ∂volume =
        ENNReal.ofReal (unitBallVolume n) := fun L ↦ by
    let indB : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator 1
    have hindB : Measurable indB :=
      measurable_const.indicator Metric.isClosed_closedBall.measurableSet
    have hpt : ∀ x : L.toSubmoduleᗮ,
        μHE[k] ((mkOfPoint L x.val : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 1) =
          ∫⁻ w : L.toSubmodule, indB (w.val + x.val) ∂volume := fun x ↦ by
      rw [euclideanHausdorffMeasure_inter_closedBall (mkOfPoint L x.val) zero_le_one,
        orthBasepoint_mkOfPoint, Submodule.starProjection_eq_self_iff.mpr x.property]
      by_cases hx : ‖x.val‖ ≤ 1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
        let r := Real.sqrt (1 ^ 2 - ‖x.val‖ ^ 2)
        have hsub_nonneg : 0 ≤ 1 ^ 2 - ‖x.val‖ ^ 2 :=
          sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg x.val) hx 2)
        have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
        have hr_sq : r ^ 2 = 1 ^ 2 - ‖x.val‖ ^ 2 := Real.sq_sqrt hsub_nonneg
        have hcongr : ∀ w : L.toSubmodule,
            indB (w.val + x.val) = (Metric.closedBall (0 : L.toSubmodule) r).indicator 1 w :=
          fun w ↦ by
            have horth : ⟪w.val, x.val⟫_ℝ = 0 :=
                (Submodule.mem_orthogonal _ x.val).mp x.property w.val w.property
            have hpyth : ‖w.val + x.val‖ ^ 2 = ‖w‖ ^ 2 + ‖x.val‖ ^ 2 := by
              have hsq := norm_add_sq_real w.val x.val
              rw [horth, mul_zero, add_zero] at hsq
              exact hsq
            have hiff : w.val + x.val ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
                w ∈ Metric.closedBall (0 : L.toSubmodule) r := by
              rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_zero_right]
              constructor
              · intro hw1
                have h1 : ‖w.val + x.val‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw1 2
                have h2 : ‖w‖ ^ 2 ≤ r ^ 2 := by linarith
                nlinarith [norm_nonneg w, hr_nonneg]
              · intro hwr
                have h1 : ‖w‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hwr 2
                have h2 : ‖w.val + x.val‖ ^ 2 ≤ 1 ^ 2 := by linarith
                nlinarith [norm_nonneg (w.val + x.val)]
            by_cases hw : w ∈ Metric.closedBall (0 : L.toSubmodule) r
            · dsimp only [indB]
              rw [Set.indicator_of_mem (hiff.mpr hw), Set.indicator_of_mem hw,
                Pi.one_apply, Pi.one_apply]
            · dsimp only [indB]
              rw [Set.indicator_of_notMem (mt hiff.mp hw), Set.indicator_of_notMem hw]
        rw [lintegral_congr hcongr,
          lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
          volume_closedBall_submodule L.finrank_eq hr_nonneg]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
        have hzero : ∀ w : L.toSubmodule, indB (w.val + x.val) = 0 := fun w ↦ by
          have horth : ⟪w.val, x.val⟫_ℝ = 0 :=
              (Submodule.mem_orthogonal _ x.val).mp x.property w.val w.property
          have hpyth : ‖w.val + x.val‖ ^ 2 = ‖w‖ ^ 2 + ‖x.val‖ ^ 2 := by
            have hsq := norm_add_sq_real w.val x.val
            rwa [horth, mul_zero, add_zero] at hsq
          have hnmem : w.val + x.val ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right]
            intro hle
            have h1 : ‖w.val + x.val‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
            have h2 : ‖x.val‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖w‖]
            exact hx (by nlinarith [norm_nonneg x.val])
          exact Set.indicator_of_notMem hnmem _
        rw [lintegral_congr hzero, lintegral_zero]
    let φ : EuclideanSpace ℝ (Fin n) → L.toSubmodule × L.toSubmoduleᗮ :=
      WithLp.ofLp ∘ L.toSubmodule.orthogonalDecomposition
    have hmp : MeasurePreserving φ (volume : Measure (EuclideanSpace ℝ (Fin n)))
        ((volume : Measure L.toSubmodule).prod (volume : Measure L.toSubmoduleᗮ)) := by
      rw [← Measure.volume_eq_prod]
      exact (WithLp.volume_preserving_ofLp L.toSubmodule L.toSubmoduleᗮ).comp
        L.toSubmodule.orthogonalDecomposition.measurePreserving
    let F : L.toSubmodule × L.toSubmoduleᗮ → ℝ≥0∞ := fun p ↦ indB (p.1.val + p.2.val)
    have hF : Measurable F :=
      hindB.comp ((measurable_subtypeVal.comp measurable_fst).add
        (measurable_subtypeVal.comp measurable_snd))
    calc ∫⁻ x : L.toSubmoduleᗮ,
            μHE[k] ((mkOfPoint L x.val : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 1)
            ∂volume
        = ∫⁻ x : L.toSubmoduleᗮ, (∫⁻ w : L.toSubmodule, F (w, x) ∂volume) ∂volume :=
          lintegral_congr hpt
      _ = ∫⁻ p : L.toSubmodule × L.toSubmoduleᗮ, F p
            ∂((volume : Measure L.toSubmodule).prod (volume : Measure L.toSubmoduleᗮ)) :=
          (lintegral_prod_symm F hF.aemeasurable).symm
      _ = ∫⁻ z : EuclideanSpace ℝ (Fin n), indB z ∂volume := by
          rw [← hmp.map_eq, lintegral_map hF hmp.measurable]
          exact lintegral_congr fun z ↦ congrArg indB (by simp [φ])
      _ = ENNReal.ofReal (unitBallVolume n) := by
          rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
            volume_closedBall_eq_ofReal n zero_le_one, one_pow, mul_one]
  simp_rw [hslice]; simp

end RadialAndSpheres

end AffineGrassmannian

end EuclideanSpace

end
