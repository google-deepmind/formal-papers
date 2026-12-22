module

public import PaperLib.Geometry.BlaschkePetkantschin.RelativeAffineGrassmannian

import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Kiderlen's Polar Affine-to-Linear Blaschke–Petkantschin Formula

This module establishes Borel measurability of relative-affine-Grassmannian fiber integrals weighted
by powers of the distance to the origin and proves Kiderlen's polar affine-to-linear
Blaschke–Petkantschin disintegration formula (Schneider–Weil 2008, Theorem 7.2.7; Kiderlen 2013,
p. 33) expressing integration over `AffineGrassmannian n k` ($A(n, k)$) as an iterated integral
over `Grassmannian n r` ($G(n, r)$) and `AffineGrassmannian.ContainedIn L₀ k` ($A(L_0, k)$) for
$0 \le k < r \le n$, together with its codimension-one specialization $r = k + 1$.

## Main declarations

- `EuclideanSpace.AffineGrassmannian.measurable_lintegral_containedIn_infDist_mul`
- `EuclideanSpace.AffineGrassmannian.lintegral_polar_blaschke_petkantschin`
- `EuclideanSpace.AffineGrassmannian.lintegral_polar_blaschke_petkantschin_succ`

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

section PrivateHelpers

private lemma starProjection_apply_mem {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ V) (x : V) :
    W.starProjection x ∈ W :=
  (Submodule.range_starProjection W).le (LinearMap.mem_range_self W.starProjection.toLinearMap x)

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
  have h := Submodule.finrank_add_finrank_orthogonal W; rw [finrank_euclideanSpace_fin] at h; omega

private def submoduleMapLinearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (M : Submodule ℝ E) : M ≃ₗᵢ[ℝ] M.map U.toLinearMap :=
  ⟨LinearEquiv.submoduleMap U.toLinearEquiv M, fun x ↦ U.norm_map x.val⟩

private def embedSubmoduleEquiv {n m p : ℕ} {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] M) (W : Grassmannian m p) :
    W.toSubmodule ≃ₗᵢ[ℝ] (Grassmannian.embedContainedIn e W).val.toSubmodule where
  toFun x := ⟨(e x.val : EuclideanSpace ℝ (Fin n)),
    (Grassmannian.toSubmodule_embedContainedIn e W).symm ▸ Submodule.mem_map_of_mem x.property⟩
  invFun y := ⟨e.symm ⟨y.val, (Grassmannian.embedContainedIn e W).property y.property⟩, by
    rcases Submodule.mem_map.mp ((Grassmannian.toSubmodule_embedContainedIn e W).le y.property) with
      ⟨v, hv, hv_eq⟩
    simpa [← show e v = ⟨y.val, (Grassmannian.embedContainedIn e W).property y.property⟩ from
        Subtype.ext hv_eq]
      using hv⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext <| by
    change (e (e.symm ⟨y.val, (Grassmannian.embedContainedIn e W).property y.property⟩) :
      EuclideanSpace ℝ (Fin n)) = y.val
    exact congrArg Subtype.val (e.apply_symm_apply _)
  norm_map' x := e.norm_map x.val

private lemma coe_embedSubmoduleEquiv {n m p : ℕ} {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] M) (W : Grassmannian m p) (x : W.toSubmodule) :
    (embedSubmoduleEquiv e W x : EuclideanSpace ℝ (Fin n)) = (e x.val : EuclideanSpace ℝ (Fin n)) :=
  rfl

private lemma sphere_isometry_measurePreserving {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [MeasurableSpace V₁] [BorelSpace V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [MeasurableSpace V₂] [BorelSpace V₂] (d : ℕ) (e : V₁ ≃ₗᵢ[ℝ] V₂) :
    MeasurePreserving e ((μHE[d] : Measure V₁).restrict (Metric.sphere 0 1))
      ((μHE[d] : Measure V₂).restrict (Metric.sphere 0 1)) := by
  refine ⟨e.continuous.measurable, ?_⟩; ext t ht
  have hpre : e ⁻¹' Metric.sphere (0 : V₂) 1 = Metric.sphere (0 : V₁) 1 := by ext x; simp
  rw [Measure.map_apply e.continuous.measurable ht,
    Measure.restrict_apply (e.continuous.measurable ht), Measure.restrict_apply ht,
    ← hpre, ← Set.preimage_inter, ← e.isometry.euclideanHausdorffMeasure_image,
    Set.image_preimage_eq _ e.surjective]

private lemma volume_closedBall_submodule {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {k : ℕ} (hk : Module.finrank ℝ V = k) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure V) (Metric.closedBall 0 R) = ENNReal.ofReal (unitBallVolume k * R ^ k) := by
  let e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hk)).repr.symm
  have hpre : e ⁻¹' Metric.closedBall 0 R = Metric.closedBall 0 R := by ext x; simp
  rw [← e.measurePreserving.map_eq, Measure.map_apply e.continuous.measurable
    Metric.isClosed_closedBall.measurableSet, hpre, volume_closedBall_eq_ofReal k hR]

private lemma measurable_lintegral_subspace_family {α : Type*} [MeasurableSpace α] {n d : ℕ}
    {W : α → Grassmannian n d} (hW : Measurable W) {F : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable fun a : α ↦ ∫⁻ x : (W a).toSubmodule, F (a, x.val) ∂volume := by
  let P : α × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (W p.1).starProjection p.2
  have hP : Measurable P := ContinuousLinearMap.measurable_apply₂.comp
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
    funext a; let L := W a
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
    have hf2 : Measurable f2 :=
      measurable_const.indicator Metric.isClosed_closedBall.measurableSet
    have hdec : ∀ z : EuclideanSpace ℝ (Fin n), G (a, z) = f1 (φ z).1 * f2 (φ z).2 := fun z ↦ by
      have hz : z = (φ z).1.val + (φ z).2.val := by simp [φ]
      have hpr : L.starProjection z = (φ z).1.val := by
        conv_lhs => rw [hz]
        rw [Grassmannian.starProjection_def, map_add,
          Submodule.starProjection_eq_self_iff.mpr (φ z).1.property,
          starProjection_eq_zero_iff_mem_orth.mpr (φ z).2.property, add_zero]
      have horth : z - L.starProjection z = (φ z).2.val := by rw [hpr]; exact sub_eq_of_eq_add' hz
      by_cases hmem : (φ z).2 ∈ Metric.closedBall (0 : L.toSubmoduleᗮ) 1
      · have hA_mem : (a, z) ∈ A := by
          change ‖z - L.starProjection z‖ ≤ 1; simpa [horth] using hmem
        dsimp only [G, f1, f2]
        rw [Set.indicator_of_mem hA_mem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        exact congrArg (fun x ↦ F (a, x)) hpr
      · have hA_nmem : (a, z) ∉ A := by
          change ¬ ‖z - L.starProjection z‖ ≤ 1; simpa [horth] using hmem
        dsimp only [G, f2]
        rw [Set.indicator_of_notMem hA_nmem, Set.indicator_of_notMem hmem, mul_zero]
    have hpos := unitBallVolume_pos (n - d)
    have hrew : (∫⁻ z : EuclideanSpace ℝ (Fin n), f1 (φ z).1 * f2 (φ z).2 ∂volume) =
        ∫⁻ p : L.toSubmodule × L.toSubmoduleᗮ, f1 p.1 * f2 p.2 ∂(volume.map φ) :=
      (lintegral_map ((hf1.comp measurable_fst).mul (hf2.comp measurable_snd))
        hmp.measurable).symm
    have hprod : ∫⁻ z : EuclideanSpace ℝ (Fin n), G (a, z) ∂volume =
        (∫⁻ x : L.toSubmodule, f1 x ∂volume) * ENNReal.ofReal (unitBallVolume (n - d)) := by
      rw [lintegral_congr hdec, hrew, hmp.map_eq,
        lintegral_prod_mul hf1.aemeasurable hf2.aemeasurable,
        lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
        volume_closedBall_submodule (by rw [finrank_orth_eq, L.finrank_eq]) zero_le_one,
        one_pow, mul_one]
    rw [hprod, mul_comm (∫⁻ x : L.toSubmodule, f1 x ∂volume), ← mul_assoc,
      ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [heq]; exact measurable_const.mul hG.lintegral_prod_right'

private lemma lintegral_polar_submodule {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℕ}
    (hV : Module.finrank ℝ V = m) (hm : 0 < m) {f : V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : V, f x ∂volume =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) *
        (∫⁻ u in Metric.sphere (0 : V) 1, f (r • u) ∂μHE[m - 1]) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (hV.symm ▸ hm)
  have hm_prod : Measurable fun p : Metric.sphere (0 : V) 1 × ℝ ↦
      ENNReal.ofReal (p.2 ^ (m - 1)) * f (p.2 • p.1.val) :=
    ((measurable_snd.pow_const _).ennreal_ofReal).mul
      (hf.comp ((continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)).measurable))
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf, hV,
    lintegral_lintegral_swap hm_prod.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hres := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := V)
  rw [hV] at hres
  have h1 : (∫⁻ x : Metric.sphere (0 : V) 1,
      ENNReal.ofReal (r ^ (m - 1)) * f (r • x.val) ∂(volume : Measure V).toSphere) =
      ENNReal.ofReal (r ^ (m - 1)) *
        ∫⁻ x : Metric.sphere (0 : V) 1, f (r • x.val) ∂(volume : Measure V).toSphere :=
    lintegral_const_mul (ENNReal.ofReal (r ^ (m - 1)))
      ((hf.comp (measurable_const_smul r)).comp measurable_subtypeVal)
  rw [h1, hres]
  congr 1
  exact (lintegral_map (hf.comp (measurable_const_smul r)) measurable_subtypeVal).symm

private lemma measurable_lintegral_sphere_family {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (hd : 0 < d) {W : α → Grassmannian n d} (hW : Measurable W)
    {F : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun a : α ↦
      ∫⁻ u in Metric.sphere (0 : (W a).toSubmodule) 1, F (a, u.val) ∂μHE[d - 1] := by
  let S : Set (α × EuclideanSpace ℝ (Fin n)) := {p | 1 < ‖p.2‖ ∧ ‖p.2‖ < 2}
  have hnorm : Measurable fun p : α × EuclideanSpace ℝ (Fin n) ↦ ‖p.2‖ :=
    continuous_norm.measurable.comp measurable_snd
  let H : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    S.indicator fun p ↦ F (p.1, ‖p.2‖⁻¹ • p.2) * ENNReal.ofReal (‖p.2‖ ^ (d - 1))⁻¹
  have hH : Measurable H := ((hF.comp (measurable_fst.prodMk (hnorm.inv.smul measurable_snd))).mul
    ((hnorm.pow_const _).inv).ennreal_ofReal).indicator
    ((measurableSet_lt measurable_const hnorm).inter (measurableSet_lt hnorm measurable_const))
  have heq : (fun a : α ↦
      ∫⁻ u in Metric.sphere (0 : (W a).toSubmodule) 1, F (a, u.val) ∂μHE[d - 1]) =
      fun a ↦ ∫⁻ x : (W a).toSubmodule, H (a, x.val) ∂volume := by
    funext a; symm
    rw [lintegral_polar_submodule (W a).finrank_eq hd
        (f := fun x : (W a).toSubmodule ↦ H (a, x.val))
      (hH.comp (measurable_const.prodMk measurable_subtypeVal))]
    have hstep : ∀ r ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
        (∫⁻ u in Metric.sphere (0 : (W a).toSubmodule) 1, H (a, (r • u).val) ∂μHE[d - 1]) =
        (Set.Ioo (1 : ℝ) 2).indicator
          (fun _ ↦ ∫⁻ u in Metric.sphere (0 : (W a).toSubmodule) 1, F (a, u.val) ∂μHE[d - 1]) r :=
      fun r hr ↦ by
        have hru : ∀ u ∈ Metric.sphere (0 : (W a).toSubmodule) 1, ‖(r • u).val‖ = r := fun u hu ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hu
          rw [Submodule.coe_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hr),
            show ‖u.val‖ = 1 from hu, mul_one]
        by_cases hr12 : r ∈ Set.Ioo (1 : ℝ) 2
        · rw [Set.indicator_of_mem hr12]
          have hcongr : ∀ u ∈ Metric.sphere (0 : (W a).toSubmodule) 1,
              H (a, (r • u).val) = F (a, u.val) * ENNReal.ofReal (r ^ (d - 1))⁻¹ := fun u hu ↦ by
            have hmem : (a, (r • u).val) ∈ S := by rw [Set.mem_ofPred_eq, hru u hu]; exact hr12
            dsimp only [H]; rw [Set.indicator_of_mem hmem, hru u hu,
              Submodule.coe_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
          rw [setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet hcongr,
            lintegral_mul_const' (ENNReal.ofReal (r ^ (d - 1))⁻¹)
              (fun x : (W a).toSubmodule ↦ F (a, x.val)) ENNReal.ofReal_ne_top,
            mul_left_comm, ENNReal.ofReal_inv_of_pos (pow_pos hr _),
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
              ENNReal.ofReal_ne_top, mul_one]
        · rw [Set.indicator_of_notMem hr12,
            setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun u hu ↦
              Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, hru u hu]; exact hr12) _]; simp
    rw [setLIntegral_congr_fun measurableSet_Ioi hstep, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (fun _ (hr : _ ∈ Set.Ioo (1 : ℝ) 2) ↦ lt_trans zero_lt_one hr.1),
      setLIntegral_const, Real.volume_Ioo]
    norm_num
  rw [heq]; exact measurable_lintegral_subspace_family hW hH

private lemma isProbMeasure_orthogonal_orbit_eq {n : ℕ} {X : Type*} [MeasurableSpace X]
    (act : Matrix.orthogonalGroup (Fin n) ℝ → X → X)
    (hact_m : Measurable fun p : Matrix.orthogonalGroup (Fin n) ℝ × X ↦ act p.1 p.2)
    (hmul : ∀ Q R x, act Q (act R x) = act (Q * R) x)
    (x₀ : X) (htrans : ∀ x : X, ∃ Q, act Q x₀ = x)
    {ρ : Measure X} [IsProbabilityMeasure ρ] (hinv : ∀ Q, ρ.map (act Q) = ρ) :
    ρ = (MeasureTheory.orthogonalHaarProbMeasure n).map (fun Q ↦ act Q x₀) := by
  let γ := MeasureTheory.orthogonalHaarProbMeasure n; ext t ht
  let ind : X → ℝ≥0∞ := t.indicator 1
  have hind : Measurable ind := measurable_const.indicator ht
  have hF : Measurable fun p : Matrix.orthogonalGroup (Fin n) ℝ × X ↦ ind (act p.1 p.2) :=
    hind.comp hact_m
  have hLHS : ∫⁻ Q, ∫⁻ x, ind (act Q x) ∂ρ ∂γ = ρ t := by
    have hq : ∀ Q, ∫⁻ x, ind (act Q x) ∂ρ = ρ t := fun Q ↦ by
      rw [← lintegral_map (g := act Q) hind (hact_m.comp (measurable_const.prodMk measurable_id)),
        hinv Q, lintegral_indicator_one ht]
    simp [hq, γ]
  have hRHS : ∫⁻ x, ∫⁻ Q, ind (act Q x) ∂γ ∂ρ = (γ.map (fun Q ↦ act Q x₀)) t := by
    have h1 : ∀ x, ∫⁻ Q, ind (act Q x) ∂γ = (γ.map (fun Q ↦ act Q x₀)) t := fun x ↦ by
      obtain ⟨R, rfl⟩ := htrans x; simp_rw [hmul]
      rw [MeasureTheory.lintegral_mul_right_eq_self (fun Q ↦ ind (act Q x₀)) R,
        ← lintegral_map (g := fun Q ↦ act Q x₀) hind
          (hact_m.comp (measurable_id.prodMk measurable_const)), lintegral_indicator_one ht]
    simp [h1]
  have hfub := (@lintegral_prod _ _ _ _ γ ρ _ (fun p ↦ ind (act p.1 p.2)) hF.aemeasurable).symm
    |>.trans (@lintegral_prod_symm _ _ _ _ γ ρ _ _ (fun p ↦ ind (act p.1 p.2)) hF.aemeasurable)
  rwa [hLHS, hRHS] at hfub

private lemma iSup_min_infDist_eq_indicator {Z : Type*} [PseudoMetricSpace Z]
    {W : Set Z} (hW : IsOpen W) (hWc : Wᶜ.Nonempty) (z : Z) :
    (⨆ j : ℕ, ENNReal.ofReal (min 1 ((j : ℝ) * Metric.infDist z Wᶜ))) = W.indicator 1 z := by
  by_cases hz : z ∈ W
  · have hd : 0 < Metric.infDist z Wᶜ :=
      (hW.isClosed_compl.notMem_iff_infDist_pos hWc).mp fun hc ↦ hc hz
    rw [Set.indicator_of_mem hz, Pi.one_apply]
    refine le_antisymm (iSup_le fun _ ↦
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one) ?_
    obtain ⟨j, hj⟩ := exists_nat_ge (Metric.infDist z Wᶜ)⁻¹
    exact le_iSup_of_le j (by
      rw [min_eq_left ((inv_mul_cancel₀ hd.ne').symm.trans_le
        (mul_le_mul_of_nonneg_right hj hd.le)), ENNReal.ofReal_one])
  · simp [Set.indicator_of_notMem hz, Metric.infDist_zero_of_mem (show z ∈ Wᶜ from hz)]

private lemma measurable_open_of_quotient_dominated {n r : ℕ} {Y Z : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [PseudoMetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (L₀ : Grassmannian n r) (κ : Grassmannian n r → Measure Z)
    {W : Set Z} (hW : IsOpen W) {Br : Set Y} (_hBr : MeasurableSet Br)
    {μY : Measure Y} (hμY : μY Br ≠ ⊤)
    (Ψ : Matrix.orthogonalGroup (Fin n) ℝ → Y → Z) (hΨ : Continuous ↿Ψ)
    (hpull : ∀ (Q : Matrix.orthogonalGroup (Fin n) ℝ) (f : Z → ℝ≥0∞), Measurable f →
      (∀ z ∉ W, f z = 0) →
      ∫⁻ z, f z ∂κ (Grassmannian.orthAct Q L₀) = ∫⁻ y in Br, f (Ψ Q y) ∂μY) :
    Measurable fun L ↦ κ L W := by
  by_cases hW_univ : W = Set.univ
  · subst hW_univ
    have hc : ∀ L : Grassmannian n r, κ L Set.univ = μY Br := fun L ↦ by
      obtain ⟨Q, rfl⟩ := Grassmannian.exists_orthAct_eq L₀ L
      rw [← lintegral_indicator_one MeasurableSet.univ,
        hpull Q (Set.univ.indicator 1) (measurable_const.indicator MeasurableSet.univ)
          (fun _ h ↦ False.elim (h trivial))]; simp
    simp_rw [hc]; exact measurable_const
  have hWc : Wᶜ.Nonempty := Set.nonempty_compl.mpr hW_univ
  have hquot : Topology.IsQuotientMap
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ Grassmannian.orthAct Q L₀) :=
    ((Grassmannian.continuous_orthAct n r).comp
      (continuous_id.prodMk continuous_const)).isClosedMap.isQuotientMap
      ((Grassmannian.continuous_orthAct n r).comp (continuous_id.prodMk continuous_const))
      fun L ↦ Grassmannian.exists_orthAct_eq L₀ L
  let φ : ℕ → Z → ℝ≥0∞ := fun j z ↦ ENNReal.ofReal (min 1 ((j : ℝ) * Metric.infDist z Wᶜ))
  have hφ_cont : ∀ j, Continuous (φ j) := fun j ↦ ENNReal.continuous_ofReal.comp
    (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Wᶜ)))
  have hφ_mono : Monotone φ := fun _ _ hij z ↦ ENNReal.ofReal_le_ofReal
    (min_le_min_left 1 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) Metric.infDist_nonneg))
  have heq : (fun L ↦ κ L W) = fun L ↦ ⨆ j : ℕ, ∫⁻ z, φ j z ∂κ L := funext fun L ↦ by
    rw [← lintegral_iSup (fun j ↦ (hφ_cont j).measurable) hφ_mono]
    dsimp only [φ]; simp_rw [iSup_min_infDist_eq_indicator hW hWc]
    exact (lintegral_indicator_one hW.measurableSet).symm
  rw [heq]; refine Measurable.iSup fun j ↦ Continuous.measurable (hquot.continuous_iff.mpr ?_)
  have hpull_j : ((fun L ↦ ∫⁻ z, φ j z ∂κ L) ∘ fun Q ↦ Grassmannian.orthAct Q L₀) =
      fun Q ↦ ∫⁻ y in Br, φ j (Ψ Q y) ∂μY := funext fun Q ↦ hpull Q (φ j)
    (hφ_cont j).measurable fun z hz ↦ by
      simp [φ, Metric.infDist_zero_of_mem (show z ∈ Wᶜ from hz)]
  rw [hpull_j, continuous_iff_continuousAt]; intro Q₀
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Filter.Eventually.of_forall fun Q ↦ (hφ_cont j).measurable.comp
      (hΨ.comp (continuous_const.prodMk continuous_id)).measurable)
    (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one)
    (by simp [hμY]) (Filter.Eventually.of_forall fun y ↦
      ((hφ_cont j).comp (hΨ.comp (continuous_id.prodMk continuous_const))).continuousAt)

end PrivateHelpers

section PolarHelpers

private lemma lintegral_sphere_average_grassmannian {m s : ℕ} (hs : 0 < s) (hsm : s ≤ m)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hφ : Measurable φ) :
    ENNReal.ofReal (sphereArea m / sphereArea s) *
      ∫⁻ W : Grassmannian m s,
        (∫⁻ u in Metric.sphere (0 : W.toSubmodule) 1, φ u.val ∂μHE[s - 1])
        ∂Grassmannian.probMeasure m s hsm =
      ∫⁻ u in Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, φ u ∂μHE[m - 1] := by
  have hm : 0 < m := lt_of_lt_of_le hs hsm
  let W₀ := Grassmannian.stdCoord m s hsm
  let Φ : Matrix.orthogonalGroup (Fin m) ℝ × Metric.sphere (0 : W₀.toSubmodule) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    fun p ↦ ⟨MeasureTheory.orthToLinearIsometryEquiv p.1 p.2.val.val, by
      have hp := p.2.property; rw [Metric.mem_sphere, dist_zero_right] at hp ⊢
      rw [LinearIsometryEquiv.norm_map]; exact hp⟩
  have hΦ_cont : Continuous Φ :=
    (((MeasureTheory.continuous_orthToLinearIsometryEquiv m).comp continuous_fst).clm_apply
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  let μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    ENNReal.ofReal (sphereArea s)⁻¹ • ((MeasureTheory.orthogonalHaarProbMeasure m).prod
      (volume : Measure W₀.toSubmodule).toSphere).map Φ
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    have hpos := sphereArea_pos hs
    rw [smul_apply, smul_eq_mul, Measure.map_apply hΦ_cont.measurable MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      toSphere_volume_univ_eq_ofReal_sphereArea W₀.finrank_eq hs, ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]⟩
  let ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    ENNReal.ofReal (sphereArea m)⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    have hpos := sphereArea_pos hm
    rw [smul_apply, smul_eq_mul, toSphere_volume_univ_euclideanSpace hm,
      ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]⟩
  have hμ_eq_ν : μ = ν := by
    let act : Matrix.orthogonalGroup (Fin m) ℝ →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := fun Q u ↦
      ⟨MeasureTheory.orthToLinearIsometryEquiv Q u.val, by
        have hu := u.property; rw [Metric.mem_sphere, dist_zero_right] at hu ⊢
        rw [LinearIsometryEquiv.norm_map]; exact hu⟩
    have hact_cont : Continuous fun p : Matrix.orthogonalGroup (Fin m) ℝ ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦ act p.1 p.2 :=
      (((MeasureTheory.continuous_orthToLinearIsometryEquiv m).comp continuous_fst).clm_apply
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
    have hact_trans : ∀ u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        ∃ Q : Matrix.orthogonalGroup (Fin m) ℝ, act Q u = v := fun u v ↦ by
      let i₀ : Fin m := ⟨0, hm⟩
      have mkBasis : ∀ z : EuclideanSpace ℝ (Fin m), ‖z‖ = 1 →
          ∃ b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)), b i₀ = z := fun z hz ↦ by
        have ho : Orthonormal ℝ (({i₀} : Set (Fin m)).domRestrict fun _ ↦ z) := by
          rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
          have hab : a = b := (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
          subst hab; simp [hz]
        obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
          (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
        exact ⟨b, hb i₀ (Set.mem_singleton i₀)⟩
      obtain ⟨b₁, hb₁⟩ := mkBasis u.val (by simp); obtain ⟨b₂, hb₂⟩ := mkBasis v.val (by simp)
      obtain ⟨Q, hQ⟩ := MeasureTheory.orthToLinearIsometryEquiv_surjective m
        (b₁.repr.trans b₂.repr.symm)
      refine ⟨Q, Subtype.ext ?_⟩
      change MeasureTheory.orthToLinearIsometryEquiv Q u.val = v.val
      rw [hQ]; change b₂.repr.symm (b₁.repr u.val) = v.val
      rw [← hb₁, b₁.repr_self, b₂.repr_symm_single, hb₂]
    have hμ_inv : ∀ Q : Matrix.orthogonalGroup (Fin m) ℝ, μ.map (act Q) = μ := fun Q ↦ by
      have hmQ : Measurable (act Q) :=
        (hact_cont.comp (continuous_const.prodMk continuous_id)).measurable
      have hmp := (MeasureTheory.measurePreserving_mul_left
        (MeasureTheory.orthogonalHaarProbMeasure m) Q).prod
        (MeasurePreserving.id (volume : Measure W₀.toSubmodule).toSphere)
      dsimp only [μ]
      rw [Measure.map_smul, Measure.map_map hmQ hΦ_cont.measurable,
        show act Q ∘ Φ = Φ ∘ Prod.map (Q * ·) id from
          funext fun ⟨R, u⟩ ↦ Subtype.ext (by simp [act, Φ]),
        ← Measure.map_map hΦ_cont.measurable hmp.measurable, hmp.map_eq]; exact hmQ.aemeasurable
    have hν_inv : ∀ Q : Matrix.orthogonalGroup (Fin m) ℝ, ν.map (act Q) = ν := fun Q ↦ by
      have hmQ : Measurable (act Q) :=
        (hact_cont.comp (continuous_const.prodMk continuous_id)).measurable
      rw [Measure.map_smul]
      · congr 1; ext t ht
        rw [Measure.map_apply hmQ ht,
          TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
          (MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet).comap_apply,
          (MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet).comap_apply]
        have himg : Subtype.val '' (act Q ⁻¹' t) =
            (MeasureTheory.orthToLinearIsometryEquiv Q).symm '' (Subtype.val '' t) := by
          ext x; simp only [Set.mem_image, Set.mem_preimage]
          refine ⟨?_, ?_⟩
          · rintro ⟨u, hu, rfl⟩
            exact ⟨MeasureTheory.orthToLinearIsometryEquiv Q u.val, ⟨act Q u, hu, rfl⟩,
              (MeasureTheory.orthToLinearIsometryEquiv Q).symm_apply_apply u.val⟩
          · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
            exact ⟨act Q⁻¹ v, by rwa [show act Q (act Q⁻¹ v) = v by ext; simp [act]], by simp [act]⟩
        rw [himg, (MeasureTheory.orthToLinearIsometryEquiv
          Q).symm.isometry.euclideanHausdorffMeasure_image]
      · exact hmQ.aemeasurable
    let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
      ⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp⟩
    have hact_mul : ∀ Q R x, act Q (act R x) = act (Q * R) x := fun _ _ _ ↦
      Subtype.ext (by simp [act])
    exact (isProbMeasure_orthogonal_orbit_eq act hact_cont.measurable hact_mul u₀
        (fun x ↦ hact_trans u₀ x) hμ_inv).trans
      (isProbMeasure_orthogonal_orbit_eq act hact_cont.measurable hact_mul u₀
        (fun x ↦ hact_trans u₀ x) hν_inv).symm
  have hlhs : ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, φ u.val ∂ν =
      ENNReal.ofReal (sphereArea m)⁻¹ *
        ∫⁻ u in Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, φ u ∂μHE[m - 1] := by
    have hres := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := EuclideanSpace ℝ (Fin m))
    rw [finrank_euclideanSpace_fin] at hres
    rw [lintegral_smul_measure, smul_eq_mul, hres, lintegral_map hφ measurable_subtypeVal]
  have hμ_int : ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, φ u.val ∂μ =
      ENNReal.ofReal (sphereArea s)⁻¹ *
        ∫⁻ W : Grassmannian m s,
          (∫⁻ u in Metric.sphere (0 : W.toSubmodule) 1, φ u.val ∂μHE[s - 1])
          ∂Grassmannian.probMeasure m s hsm := by
    let ψ : Grassmannian m s → ℝ≥0∞ := fun W ↦
      ∫⁻ u in Metric.sphere (0 : W.toSubmodule) 1, φ u.val ∂μHE[s - 1]
    have hpull : ∀ Q : Matrix.orthogonalGroup (Fin m) ℝ, ψ (Grassmannian.orthAct Q W₀) =
        ∫⁻ u : Metric.sphere (0 : W₀.toSubmodule) 1,
          φ (Φ (Q, u)).val ∂(volume : Measure W₀.toSubmodule).toSphere := fun Q ↦ by
      let e : W₀.toSubmodule ≃ₗᵢ[ℝ] (Grassmannian.orthAct Q W₀).toSubmodule :=
        (submoduleMapLinearIsometryEquiv (MeasureTheory.orthToLinearIsometryEquiv Q)
          W₀.toSubmodule).trans
          (LinearIsometryEquiv.ofEq _ _ (Grassmannian.toSubmodule_orthAct Q W₀).symm)
      have hres₀ := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := W₀.toSubmodule)
      rw [W₀.finrank_eq] at hres₀
      dsimp only [ψ]
      rw [← (sphere_isometry_measurePreserving (s - 1) e).map_eq,
        lintegral_map (f := fun u : (Grassmannian.orthAct Q W₀).toSubmodule ↦ φ u.val)
          (hφ.comp measurable_subtypeVal) e.continuous.measurable, hres₀,
        lintegral_map (f := fun u : W₀.toSubmodule ↦ φ (e u).val)
          ((hφ.comp measurable_subtypeVal).comp e.continuous.measurable)
          measurable_subtypeVal]; rfl
    have hmeas_ψ : Measurable ψ :=
      measurable_lintegral_sphere_family hs measurable_id (hφ.comp measurable_snd)
    have hmG : Measurable fun Q : Matrix.orthogonalGroup (Fin m) ℝ ↦
        Grassmannian.orthAct Q W₀ :=
      ((Grassmannian.continuous_orthAct m s).comp
        (continuous_id.prodMk continuous_const)).measurable
    dsimp only [μ]
    rw [lintegral_smul_measure, smul_eq_mul,
      lintegral_map (f := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦ φ u.val)
        (hφ.comp measurable_subtypeVal) hΦ_cont.measurable,
      lintegral_prod (fun p ↦ φ (Φ p).val)
        ((hφ.comp measurable_subtypeVal).comp hΦ_cont.measurable).aemeasurable,
      Grassmannian.probMeasure_eq_map_orthogonalHaarProbMeasure hsm W₀, lintegral_map hmeas_ψ hmG]
    congr 1; exact lintegral_congr fun Q ↦ (hpull Q).symm
  have heq_int := congrArg (fun ρ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
    ∫⁻ u, φ u.val ∂ρ) hμ_eq_ν
  rw [hμ_int, hlhs] at heq_int
  have hpos_m := sphereArea_pos hm
  rw [div_eq_mul_inv, ENNReal.ofReal_mul hpos_m.le, mul_assoc, heq_int, ← mul_assoc,
    ENNReal.ofReal_inv_of_pos hpos_m,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos_m).ne' ENNReal.ofReal_ne_top, one_mul]

private lemma lintegral_containedInProbMeasure_orthAct {n k r : ℕ} (hk : k ≤ r) (_hr : r ≤ n)
    (L₀ : Grassmannian n r)
    (e_in : EuclideanSpace ℝ (Fin (Module.finrank ℝ L₀.toSubmodule)) ≃ₗᵢ[ℝ] L₀.toSubmodule)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {g : Grassmannian n k → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ M : Grassmannian.ContainedIn (Grassmannian.orthAct Q L₀).toSubmodule k, g M.val
        ∂Grassmannian.containedInProbMeasure (Grassmannian.orthAct Q L₀).toSubmodule k
          (hk.trans_eq (Grassmannian.orthAct Q L₀).finrank_eq.symm) =
      ∫⁻ W : Grassmannian (Module.finrank ℝ L₀.toSubmodule) k,
        g (Grassmannian.orthAct Q (Grassmannian.embedContainedIn e_in W).val)
        ∂Grassmannian.probMeasure (Module.finrank ℝ L₀.toSubmodule) k
          (hk.trans_eq L₀.finrank_eq.symm) := by
  let U := MeasureTheory.orthToLinearIsometryEquiv Q
  have hk_L₀ : k ≤ Module.finrank ℝ L₀.toSubmodule := hk.trans_eq L₀.finrank_eq.symm
  have hk_QL₀ : k ≤ Module.finrank ℝ (L₀.toSubmodule.map U.toLinearMap) := by
    rw [LinearEquiv.finrank_map_eq, L₀.finrank_eq]; exact hk
  have hcongr_sub : ∀ (T : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      T = L₀.toSubmodule.map U.toLinearMap → ∀ hkT : k ≤ Module.finrank ℝ T,
      ∫⁻ M : Grassmannian.ContainedIn T k, g M.val ∂Grassmannian.containedInProbMeasure T k hkT =
      ∫⁻ M : Grassmannian.ContainedIn (L₀.toSubmodule.map U.toLinearMap) k, g M.val
        ∂Grassmannian.containedInProbMeasure _ k hk_QL₀ := by rintro _ rfl _; rfl
  have hg_sub : Measurable fun M : Grassmannian.ContainedIn (L₀.toSubmodule.map U.toLinearMap) k ↦
      g M.val := hg.comp measurable_subtypeVal
  rw [hcongr_sub _ (Grassmannian.toSubmodule_orthAct Q L₀) _,
    ← (Grassmannian.measurePreserving_mapContainedIn U hk_L₀ hk_QL₀).map_eq,
    lintegral_map hg_sub (Grassmannian.mapContainedIn U).continuous.measurable,
    Grassmannian.containedInProbMeasure_eq_map_embedContainedIn e_in hk_L₀ hk_L₀,
    lintegral_map (f := fun M : Grassmannian.ContainedIn L₀.toSubmodule k ↦
        g (Grassmannian.mapContainedIn U M).val)
      (hg_sub.comp (Grassmannian.mapContainedIn U).continuous.measurable)
      (Grassmannian.embedContainedIn e_in).continuous.measurable]
  exact lintegral_congr fun W ↦
    congrArg g (by rw [Grassmannian.coe_mapContainedIn, ← Grassmannian.orthAct_def])

private lemma measurable_flagContainedInKernel (n k r : ℕ) (hk : k ≤ r) (hr : r ≤ n) :
    Measurable fun L : Grassmannian n r ↦
      (Grassmannian.containedInProbMeasure L.toSubmodule k
        (hk.trans_eq L.finrank_eq.symm)).map (fun M ↦ (M.val, L)) := by
  let κ : Grassmannian n r → Measure (Grassmannian n k × Grassmannian n r) := fun L ↦
    (Grassmannian.containedInProbMeasure L.toSubmodule k (hk.trans_eq L.finrank_eq.symm)).map
      (fun M ↦ (M.val, L))
  have : ∀ L, IsProbabilityMeasure (κ L) := fun _ ↦
    (Measure.isProbabilityMeasure_map_iff
      (measurable_subtypeVal.prodMk measurable_const).aemeasurable).2 inferInstance
  let L₀ := Grassmannian.stdCoord n r hr
  let e_in := (stdOrthonormalBasis ℝ L₀.toSubmodule).repr.symm
  let Φ₁ : Matrix.orthogonalGroup (Fin n) ℝ →
      Grassmannian (Module.finrank ℝ L₀.toSubmodule) k → Grassmannian n k × Grassmannian n r :=
    fun Q W ↦
      (Grassmannian.orthAct Q (Grassmannian.embedContainedIn e_in W).val, Grassmannian.orthAct Q L₀)
  have hΦ₁_cont : Continuous ↿Φ₁ :=
    ((Grassmannian.continuous_orthAct n k).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp
        ((Grassmannian.embedContainedIn e_in).continuous.comp continuous_snd)))).prodMk
      ((Grassmannian.continuous_orthAct n r).comp (continuous_fst.prodMk continuous_const))
  have hgen : (Prod.instMeasurableSpace : MeasurableSpace (Grassmannian n k × Grassmannian n r)) =
      MeasurableSpace.generateFrom {s | IsOpen s} := by
    rw [(BorelSpace.measurable_eq : (Prod.instMeasurableSpace :
        MeasurableSpace (Grassmannian n k × Grassmannian n r)) = borel _)]
    exact (TopologicalSpace.isTopologicalBasis_opens (α :=
      Grassmannian n k × Grassmannian n r)).borel_eq_generateFrom
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen isPiSystem_isOpen fun U hU ↦
    measurable_open_of_quotient_dominated (μY := Grassmannian.probMeasure
      (Module.finrank ℝ L₀.toSubmodule) k (hk.trans_eq L₀.finrank_eq.symm))
      L₀ κ hU MeasurableSet.univ (by simp) Φ₁ hΦ₁_cont fun Q f hf _ ↦ ?_
  rw [Measure.restrict_univ, lintegral_map hf (measurable_subtypeVal.prodMk measurable_const)]
  exact lintegral_containedInProbMeasure_orthAct hk hr L₀ e_in Q
    (hf.comp (measurable_id.prodMk measurable_const))

private lemma measurable_containing_lintegral {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {n k r : ℕ}
    (hk : k ≤ r) (hr : r ≤ n) {Φ : α × Grassmannian n k × Grassmannian n r → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    Measurable fun p : α × Grassmannian n k ↦
      ∫⁻ L₀ : Grassmannian.Containing p.2.toSubmodule r, Φ (p.1, p.2, L₀.val)
        ∂Grassmannian.containingProbMeasure p.2.toSubmodule r (p.2.finrank_eq.trans_le hk) hr := by
  have hkn : k ≤ n := hk.trans hr
  let dualMap : Grassmannian n (n - r) × α × Grassmannian n (n - k) →
      α × Grassmannian n k × Grassmannian n r := fun q ↦
    (q.2.1, (Grassmannian.orthComplEquiv hkn).symm q.2.2, (Grassmannian.orthComplEquiv hr).symm q.1)
  have hdual_m : Measurable dualMap := (measurable_fst.comp measurable_snd).prodMk
    (((Grassmannian.orthComplEquiv hkn).symm.continuous.measurable.comp
      (measurable_snd.comp measurable_snd)).prodMk
      ((Grassmannian.orthComplEquiv hr).symm.continuous.measurable.comp measurable_fst))
  let κ₁ : Grassmannian n k → Measure (Grassmannian n (n - r)) := fun M ↦
    (Grassmannian.containedInProbMeasure M.toSubmoduleᗮ (n - r)
      (by rw [finrank_orth_eq, M.finrank_eq]; omega)).map Subtype.val
  have hκ₁_meas : Measurable κ₁ := by
    have heq_κ₁ : ((Measure.map
        (Prod.fst : Grassmannian n (n - r) × Grassmannian n (n - k) → _)) ∘ fun M ↦
        (Grassmannian.containedInProbMeasure (Grassmannian.orthComplEquiv hkn M).toSubmodule
          (n - r) ((Nat.sub_le_sub_left hk n).trans_eq
            (Grassmannian.orthComplEquiv hkn M).finrank_eq.symm)).map
          (fun K ↦ (K.val, Grassmannian.orthComplEquiv hkn M))) = κ₁ := funext fun M ↦ by
      have hnr : n - r ≤ Module.finrank ℝ M.toSubmoduleᗮ := by
        rw [finrank_orth_eq, M.finrank_eq]; omega
      have hcongr : ∀ (T : Submodule ℝ (EuclideanSpace ℝ (Fin n))), T = M.toSubmoduleᗮ →
          ∀ hTs : n - r ≤ Module.finrank ℝ T,
          (Grassmannian.containedInProbMeasure T (n - r) hTs).map
            (fun K ↦ (K.val, Grassmannian.orthComplEquiv hkn M)) =
          (Grassmannian.containedInProbMeasure M.toSubmoduleᗮ (n - r) hnr).map
            (fun K ↦ (K.val, Grassmannian.orthComplEquiv hkn M)) := by rintro _ rfl _; rfl
      dsimp only [Function.comp_apply, κ₁]
      rw [hcongr _ (Grassmannian.toSubmodule_orthComplEquiv hkn M) _,
        Measure.map_map measurable_fst (measurable_subtypeVal.prodMk measurable_const)]; rfl
    exact heq_κ₁ ▸ ((Measure.measurable_map Prod.fst measurable_fst).comp
      ((measurable_flagContainedInKernel n (n - r) (n - k) (Nat.sub_le_sub_left hk n)
        (Nat.sub_le n k)).comp (Grassmannian.orthComplEquiv hkn).continuous.measurable))
  have : ∀ M, IsProbabilityMeasure (κ₁ M) := fun _ ↦
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).2 inferInstance
  let κp : α × Grassmannian n k →
      Measure (Grassmannian n (n - r) × α × Grassmannian n (n - k)) := fun p ↦
    (κ₁ p.2).prod (Measure.dirac (p.1, Grassmannian.orthComplEquiv hkn p.2))
  have : ∀ p, IsProbabilityMeasure (κp p) := fun p ↦
    Measure.prod.instIsProbabilityMeasure (κ₁ p.2) _
  have hκp_meas : Measurable κp := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_prod.symm isPiSystem_prod ?_
    rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [show (fun p : α × Grassmannian n k ↦ κp p (A ×ˢ B)) = fun p ↦
        (κ₁ p.2 A) * (B.indicator 1 (p.1, Grassmannian.orthComplEquiv hkn p.2)) from
      funext fun p ↦ by dsimp only [κp]; rw [Measure.prod_prod, Measure.dirac_apply' _ hB]]
    exact ((Measure.measurable_coe hA).comp (hκ₁_meas.comp measurable_snd)).mul
      ((measurable_const.indicator hB).comp (measurable_fst.prodMk
        ((Grassmannian.orthComplEquiv hkn).continuous.measurable.comp measurable_snd)))
  have heq : ((fun μ ↦ ∫⁻ q, (Φ ∘ dualMap) q ∂μ) ∘ κp) = fun p : α × Grassmannian n k ↦
      ∫⁻ L₀ : Grassmannian.Containing p.2.toSubmodule r, Φ (p.1, p.2, L₀.val)
        ∂Grassmannian.containingProbMeasure p.2.toSubmodule r (p.2.finrank_eq.trans_le hk) hr :=
    funext fun ⟨a, M⟩ ↦ by
      have hnr : n - r ≤ Module.finrank ℝ M.toSubmoduleᗮ := by
        rw [finrank_orth_eq, M.finrank_eq]; omega
      dsimp only [Function.comp_apply, κp, κ₁]
      rw [lintegral_prod (fun q ↦ Φ (dualMap q)) (hΦ.comp hdual_m).aemeasurable]
      have hdir : (fun K : Grassmannian n (n - r) ↦
          ∫⁻ q : α × Grassmannian n (n - k), Φ (dualMap (K, q))
            ∂Measure.dirac (a, Grassmannian.orthComplEquiv hkn M)) =
          fun K ↦ Φ (dualMap (K, a, Grassmannian.orthComplEquiv hkn M)) :=
        funext fun K ↦ lintegral_dirac
          (f := fun q : α × Grassmannian n (n - k) ↦ Φ (dualMap (K, q))) _
      rw [hdir, lintegral_map (f := fun K : Grassmannian n (n - r) ↦
            Φ (dualMap (K, a, Grassmannian.orthComplEquiv hkn M)))
          ((hΦ.comp hdual_m).comp (measurable_id.prodMk measurable_const)) measurable_subtypeVal,
        ← (Grassmannian.measurePreserving_orthComplContainingEquiv M.toSubmodule
          (M.finrank_eq.trans_le hk) hr hnr).map_eq,
        lintegral_map (f := fun K : Grassmannian.ContainedIn M.toSubmoduleᗮ (n - r) ↦
            Φ (dualMap (K.val, a, Grassmannian.orthComplEquiv hkn M)))
          ((hΦ.comp hdual_m).comp (measurable_subtypeVal.prodMk measurable_const))
          (Grassmannian.orthComplContainingEquiv M.toSubmodule hr).continuous.measurable]
      refine lintegral_congr fun L₀ ↦ congrArg Φ (Prod.ext rfl (Prod.ext
        ((Grassmannian.orthComplEquiv hkn).symm_apply_apply M) ?_))
      change (Grassmannian.orthComplEquiv hr).symm
        (Grassmannian.orthComplContainingEquiv M.toSubmodule hr L₀).val = L₀.val
      rw [Grassmannian.coe_orthComplContainingEquiv, Homeomorph.symm_apply_apply]
  exact heq ▸ ((Measure.measurable_lintegral (hΦ.comp hdual_m)).comp hκp_meas)

end PolarHelpers

namespace AffineGrassmannian

/-! ### 1. Kiderlen's Polar Affine-to-Linear Blaschke–Petkantschin Formula -/

section PolarBlaschkePetkantschin

/-- Measurability of the inner relative-affine-Grassmannian integral
`L₀ ↦ ∫⁻ E : ContainedIn L₀ k, ENNReal.ofReal (Metric.infDist 0 (E.1 : Set _) ^ (n - r)) * g E.1
  ∂containedInMeasure L₀ k hk`
on `Grassmannian n r` for Borel measurable `g : AffineGrassmannian n k → ℝ≥0∞`. -/
theorem measurable_lintegral_containedIn_infDist_mul {n k r : ℕ} (hk : k ≤ r) (hr : r ≤ n)
    {g : AffineGrassmannian n k → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun L₀ : Grassmannian n r ↦
      ∫⁻ E : ContainedIn L₀ k,
        ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E.val : Set _) ^ (n - r)) *
          g E.val ∂containedInMeasure L₀ k hk := by
  let L_std := Grassmannian.stdCoord n r hr
  let e_in : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L_std.toSubmodule :=
    ((stdOrthonormalBasis ℝ L_std.toSubmodule).reindex (finCongr L_std.finrank_eq)).repr.symm
  let w : AffineGrassmannian n k → ℝ≥0∞ := fun E ↦
    ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^ (n - r)) * g E
  have hw : Measurable w :=
    (((continuous_infDist_zero n k).pow (n - r)).measurable.ennreal_ofReal).mul hg
  let κ : Grassmannian n r → Measure (AffineGrassmannian n k) := fun L₀ ↦
    (containedInMeasure L₀ k hk).map Subtype.val
  have hκ_pull : ∀ (Q : Matrix.orthogonalGroup (Fin n) ℝ)
      {f : AffineGrassmannian n k → ℝ≥0∞} (hf : Measurable f),
      ∫⁻ E, f E ∂κ (Grassmannian.orthAct Q L_std) =
        ∫⁻ F : AffineGrassmannian r k, f (orthAct Q (embedContainedIn e_in F).val)
          ∂measure r k hk := fun Q f hf ↦ by
    let U := MeasureTheory.orthToLinearIsometryEquiv Q
    have hcongr : ∀ (T : Grassmannian n r), T = Grassmannian.mapLinearIsometryEquiv U L_std →
        ∫⁻ E, f E ∂((containedInMeasure T k hk).map Subtype.val) =
          ∫⁻ E, f E ∂((containedInMeasure (Grassmannian.mapLinearIsometryEquiv U L_std) k hk).map
            Subtype.val) := by rintro _ rfl; rfl
    dsimp only [κ]
    rw [hcongr _ (Grassmannian.orthAct_def Q L_std), lintegral_map hf measurable_subtypeVal,
      ← (measurePreserving_mapContainedIn (γ := k) U hk).map_eq,
      lintegral_map (hf.comp measurable_subtypeVal) (mapContainedIn U).continuous.measurable
        (f := fun E : ContainedIn (Grassmannian.mapLinearIsometryEquiv U L_std) k ↦ f E.val),
      containedInMeasure_eq_map_embedContainedIn e_in hk,
      lintegral_map ((hf.comp measurable_subtypeVal).comp
        (mapContainedIn U).continuous.measurable) (embedContainedIn e_in).continuous.measurable
        (f := fun E : ContainedIn L_std k ↦ f (mapContainedIn U E).val)]
    exact lintegral_congr fun F ↦ congrArg f (by rw [coe_mapContainedIn, ← orthAct_def])
  let B : ℕ → Set (AffineGrassmannian n k) := fun m ↦ {E | ‖E.orthBasepoint‖ < (m : ℝ) + 1}
  let Br : ℕ → Set (AffineGrassmannian r k) := fun m ↦ {F | ‖F.orthBasepoint‖ < (m : ℝ) + 1}
  have hB_open : ∀ m, IsOpen (B m) := fun _ ↦
    isOpen_lt (continuous_norm.comp (continuous_orthBasepoint n k)) continuous_const
  have hBr_open : ∀ m, IsOpen (Br m) := fun _ ↦
    isOpen_lt (continuous_norm.comp (continuous_orthBasepoint r k)) continuous_const
  have hB_pre : ∀ m Q F, orthAct Q (embedContainedIn e_in F).val ∈ B m ↔ F ∈ Br m := fun m Q F ↦ by
    simp only [B, Br, Set.mem_ofPred_eq]
    rw [orthBasepoint_orthAct, LinearIsometryEquiv.norm_map, ← infDist_zero_eq_norm_orthBasepoint,
      infDist_zero_embedContainedIn, infDist_zero_eq_norm_orthBasepoint]
  have hBr_lt : ∀ m, measure r k hk (Br m) < ⊤ := fun m ↦ by
    let param : Matrix.orthogonalGroup (Fin r) ℝ ×
        (Grassmannian.stdCoord r k hk).toSubmoduleᗮ → AffineGrassmannian r k :=
      fun p ↦ orthAct p.1 (mkOfPoint (Grassmannian.stdCoord r k hk) p.2.val)
    have hparam_cont : Continuous param := (continuous_orthAct r k).comp (continuous_fst.prodMk
      ((continuous_mkOfPoint r k).comp (continuous_const.prodMk
        (continuous_subtypeVal.comp continuous_snd))))
    rw [measure_def, Measure.map_apply hparam_cont.measurable (hBr_open m).measurableSet]
    have hpre2 : param ⁻¹' Br m = Set.univ ×ˢ
        Metric.ball (0 : (Grassmannian.stdCoord r k hk).toSubmoduleᗮ) ((m : ℝ) + 1) := by
      ext p; change ‖(orthAct p.1 (mkOfPoint _ p.2.val)).orthBasepoint‖ < _ ↔ _
      rw [orthBasepoint_orthAct, LinearIsometryEquiv.norm_map, orthBasepoint_mkOfPoint,
        Submodule.starProjection_eq_self_iff.mpr p.2.property]
      simp only [Set.mem_prod, Set.mem_univ, true_and, Metric.mem_ball, dist_zero_right]; rfl
    rw [hpre2, Measure.prod_prod, measure_univ, one_mul]; exact measure_ball_lt_top
  let Ψ : Matrix.orthogonalGroup (Fin n) ℝ → AffineGrassmannian r k → AffineGrassmannian n k :=
    fun Q F ↦ orthAct Q (embedContainedIn e_in F).val
  have hΨ : Continuous ↿Ψ := (continuous_orthAct n k).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp
      ((embedContainedIn e_in).continuous.comp continuous_snd)))
  have hκ_meas : ∀ {A : Set (AffineGrassmannian n k)}, MeasurableSet A →
      Measurable fun L₀ : Grassmannian n r ↦ κ L₀ A := fun {A} hA ↦ by
    have hB_mono : Monotone B := fun i j hij E hE ↦ by
      simp only [B, Set.mem_ofPred_eq] at hE ⊢
      linarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij]
    have hB_univ : (⋃ m : ℕ, B m) = Set.univ := Set.iUnion_eq_univ_iff.mpr fun E ↦ by
      obtain ⟨m, hm⟩ := exists_nat_gt ‖E.orthBasepoint‖; exact ⟨m, hm.trans (lt_add_one (m : ℝ))⟩
    have hκ_iSup : (fun L₀ : Grassmannian n r ↦ κ L₀ A) = fun L₀ ↦ ⨆ m : ℕ, κ L₀ (A ∩ B m) := by
      funext L₀
      conv_lhs => rw [show A = ⋃ m : ℕ, (A ∩ B m) by
        rw [← Set.inter_iUnion, hB_univ, Set.inter_univ]]
      exact Monotone.measure_iUnion (fun _ _ hij ↦ Set.inter_subset_inter_right A (hB_mono hij))
    rw [hκ_iSup]; refine Measurable.iSup fun m ↦ ?_
    let μ_m : Grassmannian n r → Measure (AffineGrassmannian n k) := fun L₀ ↦ (κ L₀).restrict (B m)
    have hμ_m_univ : ∀ L₀ : Grassmannian n r, μ_m L₀ Set.univ = measure r k hk (Br m) := fun L₀ ↦ by
      obtain ⟨Q, rfl⟩ := Grassmannian.exists_orthAct_eq L_std L₀
      dsimp only [μ_m]
      rw [Measure.restrict_apply_univ, ← lintegral_indicator_one (hB_open m).measurableSet,
        hκ_pull Q (measurable_const.indicator (hB_open m).measurableSet)
          (f := (B m).indicator (1 : AffineGrassmannian n k → ℝ≥0∞))]
      have heq_ind : (fun F : AffineGrassmannian r k ↦
          (B m).indicator (1 : AffineGrassmannian n k → ℝ≥0∞) (Ψ Q F)) =
          (Br m).indicator (1 : AffineGrassmannian r k → ℝ≥0∞) := by
        funext F; by_cases hF : F ∈ Br m
        · rw [Set.indicator_of_mem ((hB_pre m Q F).mpr hF), Set.indicator_of_mem hF]; rfl
        · rw [Set.indicator_of_notMem (mt (hB_pre m Q F).mp hF), Set.indicator_of_notMem hF]
      rw [heq_ind, lintegral_indicator_one (hBr_open m).measurableSet]
    have hμ_m_fin : ∀ L₀ : Grassmannian n r, IsFiniteMeasure (μ_m L₀) := fun L₀ ↦
      ⟨by rw [hμ_m_univ]; exact hBr_lt m⟩
    have hμ_m_meas : Measurable μ_m := by
      have hgen : (instMeasurableSpace n k : MeasurableSpace (AffineGrassmannian n k)) =
          MeasurableSpace.generateFrom {s | IsOpen s} := by
        rw [(BorelSpace.measurable_eq :
          (instMeasurableSpace n k : MeasurableSpace (AffineGrassmannian n k)) = borel _)]
        exact (TopologicalSpace.isTopologicalBasis_opens
          (α := AffineGrassmannian n k)).borel_eq_generateFrom
      refine Measurable.measure_of_isPiSystem hgen isPiSystem_isOpen (fun U hU ↦ ?_)
        (by simp_rw [hμ_m_univ]; exact measurable_const)
      have hmem_eq : (fun L₀ : Grassmannian n r ↦ μ_m L₀ U) = fun L₀ ↦ κ L₀ (U ∩ B m) := by
        funext L₀; dsimp only [μ_m]; rw [Measure.restrict_apply hU.measurableSet]
      rw [hmem_eq]
      refine measurable_open_of_quotient_dominated L_std κ (hU.inter (hB_open m))
        (hBr_open m).measurableSet (hBr_lt m).ne Ψ hΨ fun Q f hf hzero ↦ ?_
      rw [hκ_pull Q hf, ← lintegral_indicator (hBr_open m).measurableSet]
      refine lintegral_congr fun F ↦ ?_
      by_cases hF : F ∈ Br m
      · rw [Set.indicator_of_mem hF]
      · rw [Set.indicator_of_notMem hF, hzero _ fun hW ↦ hF ((hB_pre m Q F).mp hW.2)]
    have hmem_m : (fun L₀ : Grassmannian n r ↦ κ L₀ (A ∩ B m)) = fun L₀ ↦ μ_m L₀ A := by
      funext L₀; dsimp only [μ_m]; rw [Measure.restrict_apply hA]
    rw [hmem_m]; exact (Measure.measurable_coe hA).comp hμ_m_meas
  have hκ_int : ∀ {f : AffineGrassmannian n k → ℝ≥0∞}, Measurable f →
      Measurable fun L₀ : Grassmannian n r ↦ ∫⁻ E, f E ∂κ L₀ := fun {f} hf ↦ by
    refine Measurable.ennreal_induction (α := AffineGrassmannian n k)
      (motive := fun f ↦ Measurable fun L₀ : Grassmannian n r ↦ ∫⁻ E, f E ∂κ L₀)
      (fun c s hs ↦ ?_) (fun f₁ f₂ _ hf₁ hf₂ h₁ h₂ ↦ ?_) (fun f_n hf_n hmono ih ↦ ?_) hf
    · rw [show (fun L₀ : Grassmannian n r ↦ ∫⁻ E, s.indicator (fun _ ↦ c) E ∂κ L₀) =
          fun L₀ ↦ c * κ L₀ s from funext fun L₀ ↦ lintegral_indicator_const hs c]
      exact measurable_const.mul (hκ_meas hs)
    · rw [show (fun L₀ : Grassmannian n r ↦ ∫⁻ E, (f₁ + f₂) E ∂κ L₀) =
          fun L₀ ↦ (∫⁻ E, f₁ E ∂κ L₀) + (∫⁻ E, f₂ E ∂κ L₀) from
        funext fun L₀ ↦ lintegral_add_left hf₁ f₂]
      exact h₁.add h₂
    · rw [show (fun L₀ : Grassmannian n r ↦ ∫⁻ E, (fun x ↦ ⨆ n, f_n n x) E ∂κ L₀) =
          fun L₀ ↦ ⨆ i, ∫⁻ E, f_n i E ∂κ L₀ from funext fun L₀ ↦ lintegral_iSup hf_n hmono]
      exact Measurable.iSup ih
  have heq_w :
      (fun L₀ : Grassmannian n r ↦ ∫⁻ E : ContainedIn L₀ k, w E.val ∂containedInMeasure L₀ k hk) =
      fun L₀ ↦ ∫⁻ E, w E ∂κ L₀ := funext fun L₀ ↦ (lintegral_map hw measurable_subtypeVal).symm
  rw [heq_w]; exact hκ_int hw

private lemma finrank_inf_orth_eq {n k r : ℕ} {M : Grassmannian n k} {L₀ : Grassmannian n r}
    (hp : M.toSubmodule ≤ L₀.toSubmodule) :
    Module.finrank ℝ ↥(L₀.toSubmodule ⊓ M.toSubmoduleᗮ) = r - k := by
  have hkr : k ≤ r := by simpa [M.finrank_eq, L₀.finrank_eq] using Submodule.finrank_mono hp
  have hrn : r ≤ n := L₀.le_dim
  have hsup : L₀.toSubmodule ⊔ M.toSubmoduleᗮ = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]; intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have h1 : x ∈ L₀.toSubmoduleᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun y hy ↦ hx y (Submodule.mem_sup_left hy)
    have h2 : x ∈ M.toSubmoduleᗮᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun y hy ↦ hx y (Submodule.mem_sup_right hy)
    have hx1 : x ∈ M.toSubmodule := (Submodule.orthogonal_orthogonal M.toSubmodule) ▸ h2
    exact (Submodule.mem_bot ℝ).mpr
      (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp h1 x (hp hx1)))
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq L₀.toSubmodule M.toSubmoduleᗮ
  rw [hsup, finrank_top, finrank_euclideanSpace_fin, L₀.finrank_eq, finrank_orth_eq,
    M.finrank_eq] at hadd
  omega

private lemma starProjection_inf_orth_eq {n k r : ℕ} {M : Grassmannian n k} {L₀ : Grassmannian n r}
    (hp : M.toSubmodule ≤ L₀.toSubmodule) :
    (L₀.toSubmodule ⊓ M.toSubmoduleᗮ).starProjection = L₀.starProjection - M.starProjection := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx_decomp : x = (L₀.starProjection x - M.starProjection x) +
      (M.starProjection x + (x - L₀.starProjection x)) := by abel
  have h1 : L₀.starProjection x - M.starProjection x ∈ L₀.toSubmodule ⊓ M.toSubmoduleᗮ := by
    refine ⟨L₀.toSubmodule.sub_mem
      (Grassmannian.starProjection_def L₀ ▸ starProjection_apply_mem _ x)
      (hp (Grassmannian.starProjection_def M ▸ starProjection_apply_mem _ x)), ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal M.toSubmodule]; intro v hv
    have h_inner_eq : ∀ (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))), v ∈ K →
        ⟪K.starProjection x, v⟫_ℝ = ⟪x, v⟫_ℝ := fun K hvK ↦ by
      have horth :=
        (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x) v hvK
      rw [real_inner_comm, inner_sub_left] at horth; exact (sub_eq_zero.mp horth).symm
    rw [real_inner_comm, inner_sub_left, Grassmannian.starProjection_def,
      Grassmannian.starProjection_def, h_inner_eq M.toSubmodule hv,
      h_inner_eq L₀.toSubmodule (hp hv), sub_self]
  have h2 : M.starProjection x + (x - L₀.starProjection x) ∈
      (L₀.toSubmodule ⊓ M.toSubmoduleᗮ)ᗮ := by
    rw [Submodule.mem_orthogonal (L₀.toSubmodule ⊓ M.toSubmoduleᗮ)]; intro u hu
    rw [real_inner_comm, inner_add_left, Grassmannian.starProjection_def,
      Grassmannian.starProjection_def]
    have hA : ⟪M.toSubmodule.starProjection x, u⟫_ℝ = 0 :=
      real_inner_comm u _ ▸ (Submodule.mem_orthogonal _ _).mp hu.2 _ (starProjection_apply_mem _ x)
    have hB : ⟪x - L₀.toSubmodule.starProjection x, u⟫_ℝ = 0 :=
      real_inner_comm u _ ▸
        (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal x) u hu.1
    rw [hA, hB, add_zero]
  have hsum := congrArg (L₀.toSubmodule ⊓ M.toSubmoduleᗮ).starProjection hx_decomp
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr h1,
    starProjection_eq_zero_iff_mem_orth.mpr h2, add_zero] at hsum
  exact hsum

private noncomputable def orthComplementInFlag {n k r : ℕ} (hk : k ≤ r) (hr : r ≤ n)
    (p : Grassmannian n k × Grassmannian n r) : Grassmannian n (r - k) :=
  let _ := Classical.propDecidable (p.1.toSubmodule ≤ p.2.toSubmodule)
  if hp : p.1.toSubmodule ≤ p.2.toSubmodule then
    ⟨p.2.toSubmodule ⊓ p.1.toSubmoduleᗮ, finrank_inf_orth_eq hp⟩
  else Grassmannian.stdCoord n (r - k) (by omega)

private lemma orthComplementInFlag_of_le {n k r : ℕ} (hk : k ≤ r) (hr : r ≤ n)
    {M : Grassmannian n k} {L₀ : Grassmannian n r} (hp : M.toSubmodule ≤ L₀.toSubmodule) :
    orthComplementInFlag hk hr (M, L₀) =
      ⟨L₀.toSubmodule ⊓ M.toSubmoduleᗮ, finrank_inf_orth_eq hp⟩ := by
  let _ := Classical.propDecidable (M.toSubmodule ≤ L₀.toSubmodule)
  dsimp only [orthComplementInFlag]; exact dite_eq_left hp

private lemma measurable_orthComplementInFlag {n k r : ℕ} (hk : k ≤ r) (hr : r ≤ n) :
    Measurable (orthComplementInFlag (n := n) (k := k) (r := r) hk hr) := by
  let S : Set (Grassmannian n k × Grassmannian n r) := {p | p.1.toSubmodule ≤ p.2.toSubmodule}
  have hS_closed : IsClosed S := by
    have heq_S : S = {p : Grassmannian n k × Grassmannian n r |
        (p.2.starProjection).comp (p.1.starProjection) = p.1.starProjection} := by
      ext p; simp only [S, Set.mem_ofPred_eq]; constructor
      · intro hle; refine ContinuousLinearMap.ext fun x ↦ Submodule.starProjection_eq_self_iff.mpr
          (hle (by rw [Grassmannian.starProjection_def]; exact starProjection_apply_mem _ x))
      · intro hcomp x hx
        have hx1 : p.1.starProjection x = x := by
          rw [Grassmannian.starProjection_def]; exact Submodule.starProjection_eq_self_iff.mpr hx
        have hx2 : p.2.starProjection x = x := by
          simpa [hx1] using congrArg
            (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ T x) hcomp
        rw [← hx2, Grassmannian.starProjection_def]; exact starProjection_apply_mem _ x
    rw [heq_S]
    exact isClosed_eq
      ((Continuous.clm_comp ((Grassmannian.continuous_starProjection n r).comp continuous_snd)
        ((Grassmannian.continuous_starProjection n k).comp continuous_fst)))
      ((Grassmannian.continuous_starProjection n k).comp continuous_fst)
  let P_sub : Grassmannian n k × Grassmannian n r →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun p ↦ p.2.starProjection - p.1.starProjection
  let f_on : S → Grassmannian n (r - k) := fun p ↦
    (Grassmannian.homeomorphProjectionGrassmannian n (r - k)).symm ⟨P_sub p.val, by
      change P_sub p.val ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (r - k)
      rw [show P_sub p.val = (p.val.2.toSubmodule ⊓ p.val.1.toSubmoduleᗮ).starProjection from
        (starProjection_inf_orth_eq p.property).symm]
      exact (Grassmannian.toProjectionGrassmannian
        ⟨p.val.2.toSubmodule ⊓ p.val.1.toSubmoduleᗮ, finrank_inf_orth_eq p.property⟩).property⟩
  have hf_on_cont : Continuous f_on :=
    (Grassmannian.homeomorphProjectionGrassmannian n (r - k)).symm.continuous.comp
      ((((((Grassmannian.continuous_starProjection n r).comp continuous_snd).sub
        ((Grassmannian.continuous_starProjection n k).comp continuous_fst)).comp
          continuous_subtypeVal).subtype_mk _))
  intro s hs; classical
  have hpre : orthComplementInFlag (n := n) (k := k) (r := r) hk hr ⁻¹' s =
      (Subtype.val '' (f_on ⁻¹' s)) ∪ ((Sᶜ : Set _) ∩
        if Grassmannian.stdCoord n (r - k) (by omega) ∈ s then Set.univ else ∅) := by
    ext p; simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_inter_iff,
      Set.mem_compl_iff, Subtype.exists]
    by_cases hp : p ∈ S
    · have hf_eq : f_on ⟨p, hp⟩ = orthComplementInFlag hk hr p := by
        rw [orthComplementInFlag_of_le hk hr hp]
        apply (Grassmannian.homeomorphProjectionGrassmannian n (r - k)).injective
        rw [Homeomorph.apply_symm_apply, Grassmannian.coe_homeomorphProjectionGrassmannian]
        exact Subtype.ext (starProjection_inf_orth_eq hp).symm
      rw [← hf_eq]; simp [hp]
    · have hnot : orthComplementInFlag hk hr p = Grassmannian.stdCoord n (r - k) (by omega) := by
        let _ := Classical.propDecidable (p.1.toSubmodule ≤ p.2.toSubmodule)
        dsimp only [orthComplementInFlag]; exact dite_eq_right hp
      rw [hnot]; split_ifs with hs0 <;> simp [hp, hs0]
  rw [hpre]
  refine MeasurableSet.union ?_ (hS_closed.measurableSet.compl.inter (by split_ifs <;> simp))
  exact (MeasurableEmbedding.subtypeVal hS_closed.measurableSet).measurableSet_image.mpr
    (hf_on_cont.measurable hs)

private lemma polar_submodule_grassmannian_slice {m s : ℕ} (hs : 0 < s) (hsm : s ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : EuclideanSpace ℝ (Fin m), f z ∂volume =
      ENNReal.ofReal (sphereArea m / sphereArea s) *
        ∫⁻ W : Grassmannian m s,
          (∫⁻ x : W.toSubmodule, ENNReal.ofReal (‖x‖ ^ (m - s)) * f x.val ∂volume)
          ∂Grassmannian.probMeasure m s hsm := by
  have hm : 0 < m := lt_of_lt_of_le hs hsm
  rw [lintegral_polar_submodule finrank_euclideanSpace_fin hm hf]
  have h_rad : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (ρ ^ (m - 1)) *
        (∫⁻ u in Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, f (ρ • u) ∂μHE[m - 1]) =
      ENNReal.ofReal (sphereArea m / sphereArea s) *
        (ENNReal.ofReal (ρ ^ (s - 1)) *
          ∫⁻ W : Grassmannian m s,
            (∫⁻ u in Metric.sphere (0 : W.toSubmodule) 1,
              ENNReal.ofReal (ρ ^ (m - s)) * f (ρ • u.val) ∂μHE[s - 1])
            ∂Grassmannian.probMeasure m s hsm) := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := hρ
    have havg := lintegral_sphere_average_grassmannian hs hsm (hf.comp (measurable_const_smul ρ))
    dsimp only [Function.comp_apply] at havg
    rw [← havg]
    have hpow : ρ ^ (m - 1) = ρ ^ (s - 1) * ρ ^ (m - s) := by rw [← pow_add]; congr 1; omega
    have hW_eq : ∀ W : Grassmannian m s,
        (∫⁻ u in Metric.sphere (0 : W.toSubmodule) 1,
          ENNReal.ofReal (ρ ^ (m - s)) * f (ρ • u.val) ∂μHE[s - 1]) =
        ENNReal.ofReal (ρ ^ (m - s)) *
          (∫⁻ u in Metric.sphere (0 : W.toSubmodule) 1, f (ρ • u.val) ∂μHE[s - 1]) :=
      fun W ↦ lintegral_const_mul _
        ((hf.comp (measurable_const_smul ρ)).comp measurable_subtypeVal)
    simp_rw [hW_eq]
    have hm_W : Measurable fun W : Grassmannian m s ↦
        ∫⁻ u in Metric.sphere (0 : W.toSubmodule) 1, f (ρ • u.val) ∂μHE[s - 1] :=
      measurable_lintegral_sphere_family hs measurable_id
        ((hf.comp (measurable_const_smul ρ)).comp measurable_snd)
    have hpull_W : (∫⁻ W : Grassmannian m s, ENNReal.ofReal (ρ ^ (m - s)) *
          (∫⁻ u in Metric.sphere (0 : W.toSubmodule) 1, f (ρ • u.val) ∂μHE[s - 1])
          ∂Grassmannian.probMeasure m s hsm) =
        ENNReal.ofReal (ρ ^ (m - s)) *
          ∫⁻ W : Grassmannian m s,
            (∫⁻ u in Metric.sphere (0 : W.toSubmodule) 1, f (ρ • u.val) ∂μHE[s - 1])
            ∂Grassmannian.probMeasure m s hsm :=
      lintegral_const_mul _ hm_W
    rw [hpull_W, hpow, ENNReal.ofReal_mul (pow_nonneg hρ_pos.le _)]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h_rad]
  let F_polar : Grassmannian m s × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (p.2 ^ (s - 1)) *
      ∫⁻ u in Metric.sphere (0 : p.1.toSubmodule) 1,
        ENNReal.ofReal (p.2 ^ (m - s)) * f (p.2 • u.val) ∂μHE[s - 1]
  have hF_polar_in : Measurable fun p : Grassmannian m s × ℝ ↦
      ∫⁻ u in Metric.sphere (0 : p.1.toSubmodule) 1,
        ENNReal.ofReal (p.2 ^ (m - s)) * f (p.2 • u.val) ∂μHE[s - 1] :=
    measurable_lintegral_sphere_family hs measurable_fst
      (((measurable_snd.comp measurable_fst).pow_const _).ennreal_ofReal.mul
        (hf.comp ((measurable_snd.comp measurable_fst).smul measurable_snd)))
  have hF_polar : Measurable F_polar :=
    ((measurable_snd.pow_const _).ennreal_ofReal).mul hF_polar_in
  have h_rew : (fun ρ : ℝ ↦ ENNReal.ofReal (sphereArea m / sphereArea s) *
      (ENNReal.ofReal (ρ ^ (s - 1)) *
        ∫⁻ W : Grassmannian m s,
          (∫⁻ u in Metric.sphere (0 : W.toSubmodule) 1,
            ENNReal.ofReal (ρ ^ (m - s)) * f (ρ • u.val) ∂μHE[s - 1])
          ∂Grassmannian.probMeasure m s hsm)) =
      fun ρ : ℝ ↦ ENNReal.ofReal (sphereArea m / sphereArea s) *
        ∫⁻ W : Grassmannian m s, F_polar (W, ρ) ∂Grassmannian.probMeasure m s hsm :=
    funext fun ρ ↦ congrArg _
      (lintegral_const_mul _ (hF_polar_in.comp (measurable_id.prodMk measurable_const))).symm
  rw [h_rew, lintegral_const_mul _ hF_polar.lintegral_prod_left']
  congr 1
  rw [lintegral_lintegral_swap (f := fun ρ W ↦ F_polar (W, ρ))
    (hF_polar.comp measurable_swap).aemeasurable]
  refine lintegral_congr fun W ↦ ?_
  let fw : W.toSubmodule → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖x‖ ^ (m - s)) * f x.val
  have hfw : Measurable fw :=
    ((continuous_norm.pow _).measurable.ennreal_ofReal).mul (hf.comp measurable_subtypeVal)
  change _ = ∫⁻ x : W.toSubmodule, fw x ∂volume
  rw [lintegral_polar_submodule W.finrank_eq hs hfw]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦
    congrArg (ENNReal.ofReal (ρ ^ (s - 1)) * ·)
      (setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun u hu ↦ ?_)
  rw [Metric.mem_sphere, dist_zero_right] at hu
  have hnorm : ‖ρ • u‖ = ρ := by rw [norm_smul, Real.norm_of_nonneg (le_of_lt hρ), hu, mul_one]
  dsimp only [fw]; rw [hnorm]; rfl

private lemma containedIn_orth_embed_lintegral {n k r : ℕ} (hkr : k < r) (hr : r ≤ n)
    {w : AffineGrassmannian n k → ℝ≥0∞} (hw : Measurable w)
    (M : Grassmannian n k) (eM : EuclideanSpace ℝ (Fin (n - k)) ≃ₗᵢ[ℝ] M.toSubmoduleᗮ) :
    (∫⁻ K : Grassmannian.ContainedIn M.toSubmoduleᗮ (r - Module.finrank ℝ M.toSubmodule),
        (∫⁻ y : K.val.toSubmodule, w (mkOfPoint M y.val) ∂volume)
        ∂Grassmannian.containedInProbMeasure M.toSubmoduleᗮ (r - Module.finrank ℝ M.toSubmodule)
          (by rw [finrank_orth_eq, M.finrank_eq]; omega)) =
      ∫⁻ W : Grassmannian (n - k) (r - k),
        (∫⁻ x : W.toSubmodule, w (mkOfPoint M (eM x.val).val) ∂volume)
        ∂Grassmannian.probMeasure (n - k) (r - k) (by omega) := by
  have hm_orth : Module.finrank ℝ M.toSubmoduleᗮ = n - k := by rw [finrank_orth_eq, M.finrank_eq]
  have hrk_le : r - k ≤ n - k := by omega
  have hcongr_k : ∀ (d : ℕ), d = r - k → (hle : d ≤ Module.finrank ℝ M.toSubmoduleᗮ) →
      (∫⁻ K : Grassmannian.ContainedIn M.toSubmoduleᗮ d,
          (∫⁻ y : K.val.toSubmodule, w (mkOfPoint M y.val) ∂volume)
          ∂Grassmannian.containedInProbMeasure M.toSubmoduleᗮ d hle) =
        ∫⁻ W : Grassmannian (n - k) (r - k),
          (∫⁻ x : W.toSubmodule, w (mkOfPoint M (eM x.val).val) ∂volume)
          ∂Grassmannian.probMeasure (n - k) (r - k) hrk_le := by
    rintro _ rfl hle
    have hm_K2 : Measurable fun K : Grassmannian.ContainedIn M.toSubmoduleᗮ (r - k) ↦
        ∫⁻ y : K.val.toSubmodule, w (mkOfPoint M y.val) ∂volume :=
      measurable_lintegral_subspace_family measurable_subtypeVal
        (hw.comp ((continuous_mkOfPoint n k).comp
          (continuous_const.prodMk continuous_snd)).measurable)
    rw [Grassmannian.containedInProbMeasure_eq_map_embedContainedIn eM hrk_le hle,
      lintegral_map hm_K2 (Grassmannian.embedContainedIn eM).continuous.measurable]
    refine lintegral_congr fun W ↦ ?_
    have hm_sub : Measurable fun y : (Grassmannian.embedContainedIn eM W).val.toSubmodule ↦
        w (mkOfPoint M y.val) :=
      hw.comp ((continuous_mkOfPoint n k).comp
        (continuous_const.prodMk continuous_subtypeVal)).measurable
    rw [← (embedSubmoduleEquiv eM W).measurePreserving.map_eq,
      lintegral_map hm_sub (embedSubmoduleEquiv eM W).continuous.measurable]
    refine lintegral_congr fun x ↦ congrArg (fun z ↦ w (mkOfPoint M z)) ?_
    exact (coe_embedSubmoduleEquiv eM W x).symm
  exact hcongr_k _ (by rw [M.finrank_eq]) (by rw [hm_orth, M.finrank_eq]; omega)

private noncomputable def polarFlagWeight {n k r : ℕ} (w : AffineGrassmannian n k → ℝ≥0∞)
    (hk : k ≤ r) (hr : r ≤ n) (p : Grassmannian n k × Grassmannian n r) : ℝ≥0∞ :=
  ∫⁻ y : (orthComplementInFlag hk hr p).toSubmodule, w (mkOfPoint p.1 y.val) ∂volume

private lemma measurable_polarFlagWeight {n k r : ℕ} {w : AffineGrassmannian n k → ℝ≥0∞}
    (hw : Measurable w) (hk : k ≤ r) (hr : r ≤ n) :
    Measurable (polarFlagWeight w hk hr) :=
  measurable_lintegral_subspace_family (measurable_orthComplementInFlag hk hr)
    (hw.comp ((continuous_mkOfPoint n k).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).measurable)

private lemma polarFlagWeight_eq {n k r : ℕ} {w : AffineGrassmannian n k → ℝ≥0∞}
    (hk : k ≤ r) (hr : r ≤ n) (M : Grassmannian n k)
    (L₀ : Grassmannian.Containing M.toSubmodule r) :
    (∫⁻ y : ↥(L₀.val.toSubmodule ⊓ M.toSubmoduleᗮ), w (mkOfPoint M y.val) ∂volume) =
      polarFlagWeight w hk hr (M, L₀.val) := by
  have hsub : (orthComplementInFlag hk hr (M, L₀.val)).toSubmodule =
      L₀.val.toSubmodule ⊓ M.toSubmoduleᗮ := by
    rw [orthComplementInFlag_of_le hk hr L₀.property]
  have hcongr_vol : ∀ (S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))), S₁ = S₂ →
      (∫⁻ y : S₁, w (mkOfPoint M y.val) ∂volume) =
        ∫⁻ y : S₂, w (mkOfPoint M y.val) ∂volume := by rintro _ _ rfl; rfl
  exact (hcongr_vol _ _ hsub).symm

private lemma polar_blaschke_petkantschin_inner_M {n k r : ℕ} (hkr : k < r) (hr : r ≤ n)
    {g : AffineGrassmannian n k → ℝ≥0∞} (hg : Measurable g) (M : Grassmannian n k) :
    let w : AffineGrassmannian n k → ℝ≥0∞ := fun E ↦
      ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^ (n - r)) * g E
    (∫⁻ x : M.toSubmoduleᗮ, g (mkOfPoint M x.val) ∂volume) =
      ENNReal.ofReal (sphereArea (n - k) / sphereArea (r - k)) *
        ∫⁻ L₀ : Grassmannian.Containing M.toSubmodule r,
          polarFlagWeight w hkr.le hr (M, L₀.val)
          ∂Grassmannian.containingProbMeasure M.toSubmodule r
            (M.finrank_eq.trans_le hkr.le) hr := by
  intro w
  have hw : Measurable w :=
    (((continuous_infDist_zero n k).pow (n - r)).measurable.ennreal_ofReal).mul hg
  have hrk_pos : 0 < r - k := by omega
  have hrk_le : r - k ≤ n - k := by omega
  have hm_orth : Module.finrank ℝ M.toSubmoduleᗮ = n - k := by rw [finrank_orth_eq, M.finrank_eq]
  let eM : EuclideanSpace ℝ (Fin (n - k)) ≃ₗᵢ[ℝ] M.toSubmoduleᗮ :=
    ((stdOrthonormalBasis ℝ M.toSubmoduleᗮ).reindex (finCongr hm_orth)).repr.symm
  let gM : EuclideanSpace ℝ (Fin (n - k)) → ℝ≥0∞ := fun z ↦ g (mkOfPoint M (eM z).val)
  have hgM : Measurable gM :=
    hg.comp ((continuous_mkOfPoint n k).comp (continuous_const.prodMk
      (continuous_subtypeVal.comp eM.continuous))).measurable
  have hM_vol : (∫⁻ x : M.toSubmoduleᗮ, g (mkOfPoint M x.val) ∂volume) =
      ∫⁻ z : EuclideanSpace ℝ (Fin (n - k)), gM z ∂volume := by
    have hm_M : Measurable fun x : M.toSubmoduleᗮ ↦ g (mkOfPoint M x.val) :=
      hg.comp ((continuous_mkOfPoint n k).comp
        (continuous_const.prodMk continuous_subtypeVal)).measurable
    rw [← eM.measurePreserving.map_eq,
      lintegral_map (f := fun x : M.toSubmoduleᗮ ↦ g (mkOfPoint M x.val))
        hm_M eM.continuous.measurable]
  rw [hM_vol, polar_submodule_grassmannian_slice hrk_pos hrk_le hgM]
  have hdim_sub : n - k - (r - k) = n - r := by omega
  simp_rw [hdim_sub]
  congr 1
  have hM_le : Module.finrank ℝ M.toSubmodule ≤ r := M.finrank_eq.trans_le hkr.le
  have hM_orth_le : r - Module.finrank ℝ M.toSubmodule ≤ Module.finrank ℝ M.toSubmoduleᗮ := by
    rw [hm_orth, M.finrank_eq]; omega
  have h_sub_eq :
      (∫⁻ L₀ : Grassmannian.Containing M.toSubmodule r, polarFlagWeight w hkr.le hr (M, L₀.val)
        ∂Grassmannian.containingProbMeasure M.toSubmodule r hM_le hr) =
      ∫⁻ K : Grassmannian.ContainedIn M.toSubmoduleᗮ (r - Module.finrank ℝ M.toSubmodule),
        (∫⁻ y : K.val.toSubmodule, w (mkOfPoint M y.val) ∂volume)
        ∂Grassmannian.containedInProbMeasure M.toSubmoduleᗮ (r - Module.finrank ℝ M.toSubmodule)
          hM_orth_le := by
    have hm_K : Measurable fun L₀ : Grassmannian.Containing M.toSubmodule r ↦
        polarFlagWeight w hkr.le hr (M, L₀.val) :=
      (measurable_polarFlagWeight hw hkr.le hr).comp
        (measurable_const.prodMk measurable_subtypeVal)
    rw [Grassmannian.lintegral_containingProbMeasure_eq_containedInProbMeasure M.toSubmodule
      hM_le hr hM_orth_le hm_K]
    refine lintegral_congr fun K ↦ ?_
    have hsup_inf : (M.toSubmodule ⊔ K.val.toSubmodule) ⊓ M.toSubmoduleᗮ = K.val.toSubmodule := by
      ext z; simp only [Submodule.mem_inf, Submodule.mem_sup]
      constructor
      · rintro ⟨⟨m, hm_m, v, hv_k, hmv⟩, hz_orth⟩
        have hm0 : m = 0 := by
          have hdiff : m = z - v := eq_sub_of_add_eq hmv
          exact (Submodule.mem_bot ℝ).mp (by
            have := M.toSubmoduleᗮ.sub_mem hz_orth (K.property hv_k)
            rw [← hdiff] at this
            exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp this m hm_m))
        subst hm0; rw [zero_add] at hmv; exact hmv ▸ hv_k
      · intro hz; exact ⟨⟨0, M.toSubmodule.zero_mem, z, hz, zero_add z⟩, K.property hz⟩
    have hcongr_vol : ∀ (S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))), S₁ = S₂ →
        (∫⁻ y : S₁, w (mkOfPoint M y.val) ∂volume) =
          ∫⁻ y : S₂, w (mkOfPoint M y.val) ∂volume := by rintro _ _ rfl; rfl
    rw [← polarFlagWeight_eq hkr.le hr M ⟨_, le_sup_left⟩]
    exact hcongr_vol _ _ hsup_inf
  rw [h_sub_eq, containedIn_orth_embed_lintegral hkr hr hw M eM]
  refine lintegral_congr fun W ↦ lintegral_congr fun x ↦ ?_
  have hinf : Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
      ((mkOfPoint M (eM x.val).val : AffineGrassmannian n k) : Set _) = ‖x‖ := by
    rw [infDist_zero_eq_norm_orthBasepoint, orthBasepoint_mkOfPoint,
      Submodule.starProjection_eq_self_iff.mpr (eM x.val).property]
    exact (eM.norm_map x.val).trans rfl
  dsimp only [w, gM]
  rw [← hinf]

/-- **Kiderlen's polar affine-to-linear Blaschke–Petkantschin formula** (Schneider–Weil 2008,
Theorem 7.2.7; Kiderlen 2013, p. 33): for all integers `0 ≤ k < r ≤ n` and every Borel
measurable `g : AffineGrassmannian n k → ℝ≥0∞`,
$$\int_{A(n, k)} g(E)\, d\mu_k(E)
  = \frac{\omega_{n-k}}{\omega_{r-k}} \int_{G(n, r)} \int_{A(L_0, k)} d(0, E)^{n - r}\,
      g(E)\, d\mu_k^{L_0}(E)\, d\nu_r(L_0).$$ -/
theorem lintegral_polar_blaschke_petkantschin {n k r : ℕ} (hkr : k < r) (hr : r ≤ n)
    {g : AffineGrassmannian n k → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ E : AffineGrassmannian n k, g E ∂measure n k (hkr.le.trans hr) =
      ENNReal.ofReal (sphereArea (n - k) / sphereArea (r - k)) *
        ∫⁻ L₀ : Grassmannian n r,
          (∫⁻ E : ContainedIn L₀ k,
            ENNReal.ofReal
                (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E.val : Set _) ^ (n - r)) *
              g E.val ∂containedInMeasure L₀ k hkr.le)
          ∂Grassmannian.probMeasure n r hr := by
  have hkn : k ≤ n := hkr.le.trans hr
  let w : AffineGrassmannian n k → ℝ≥0∞ := fun E ↦
    ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^ (n - r)) * g E
  have hw : Measurable w :=
    (((continuous_infDist_zero n k).pow (n - r)).measurable.ennreal_ofReal).mul hg
  have hΦ_meas : Measurable (polarFlagWeight w hkr.le hr) :=
    measurable_polarFlagWeight hw hkr.le hr
  rw [lintegral_measure hkn hg]
  simp_rw [polar_blaschke_petkantschin_inner_M hkr hr hg]
  let Φu : Unit × Grassmannian n k × Grassmannian n r → ℝ≥0∞ :=
    fun q ↦ polarFlagWeight w hkr.le hr q.2
  have hinner_meas : Measurable fun M : Grassmannian n k ↦
      ∫⁻ L₀ : Grassmannian.Containing M.toSubmodule r,
        polarFlagWeight w hkr.le hr (M, L₀.val)
        ∂Grassmannian.containingProbMeasure M.toSubmodule r
          (M.finrank_eq.trans_le hkr.le) hr :=
    (measurable_containing_lintegral hkr.le hr (Φ := Φu)
      (hΦ_meas.comp measurable_snd)).comp ((measurable_const (a := ())).prodMk measurable_id)
  rw [lintegral_const_mul _ hinner_meas,
    Grassmannian.lintegral_flag_probMeasure_swap hkr.le hr hΦ_meas]
  congr 1
  refine lintegral_congr fun L₀ ↦ ?_
  change _ = ∫⁻ E : ContainedIn L₀ k, w E.val ∂containedInMeasure L₀ k hkr.le
  rw [lintegral_containedInMeasure L₀ hkr.le (f := fun E : ContainedIn L₀ k ↦ w E.val)
    (hw.comp measurable_subtypeVal)]
  refine lintegral_congr fun M ↦ (polarFlagWeight_eq hkr.le hr M.val ⟨L₀, M.property⟩).symm

/-- Specialized `r = k + 1` form of Kiderlen's polar Blaschke–Petkantschin formula (`ω_1 = 2`). -/
theorem lintegral_polar_blaschke_petkantschin_succ {n k : ℕ} (hkn : k + 1 ≤ n)
    {g : AffineGrassmannian n k → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ E : AffineGrassmannian n k, g E ∂measure n k (Nat.le_of_succ_le hkn) =
      ENNReal.ofReal (sphereArea (n - k) / 2) *
        ∫⁻ L₀ : Grassmannian n (k + 1),
          (∫⁻ E : ContainedIn L₀ k,
            ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E.val : Set _) ^
                (n - (k + 1))) *
              g E.val ∂containedInMeasure L₀ k (Nat.le_succ k))
          ∂Grassmannian.probMeasure n (k + 1) hkn := by
  simpa [Nat.add_sub_cancel_left, sphereArea_one] using
    lintegral_polar_blaschke_petkantschin (Nat.lt_succ_self k) hkn hg

end PolarBlaschkePetkantschin

end AffineGrassmannian

end EuclideanSpace

end
