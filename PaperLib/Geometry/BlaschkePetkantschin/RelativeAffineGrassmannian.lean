module

public import PaperLib.Geometry.BlaschkePetkantschin.AffineGrassmannian

import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Relative Euclidean Affine Grassmannians and Incidence Fubini

This module develops the relative Euclidean affine Grassmannian
`EuclideanSpace.AffineGrassmannian.ContainedIn L₀ γ` ($A(L_0, \gamma)$ for $L_0 \in G(n, r)$),
its isometric chart `embedContainedIn`, its motion-invariant measure `containedInMeasure`
($\mu_\gamma^{L_0}$) with $\mathrm{O}(n)$-equivariance and orthogonal disintegration, the linear
Grassmannian flag Fubini symmetry `Grassmannian.lintegral_flag_probMeasure_swap`, and the joint
spherical–Grassmannian incidence Fubini formula
`Grassmannian.lintegral_sphere_grassmannian_incidence`.

## Main declarations

- `EuclideanSpace.AffineGrassmannian.ContainedIn`, `mem_containedIn_iff`,
  `isClosed_setOf_subset_grassmannian`, `embedContainedIn`, `coe_embedContainedIn`,
  `infDist_zero_embedContainedIn`, `containedInMeasure`, `containedInMeasure_def`,
  `instSigmaFiniteContainedInMeasure`, `containedInMeasure_eq_map_embedContainedIn`,
  `mapContainedIn`, `coe_mapContainedIn`, `measurePreserving_mapContainedIn`,
  `lintegral_containedInMeasure`
- `EuclideanSpace.Grassmannian.lintegral_flag_probMeasure_swap`,
  `EuclideanSpace.Grassmannian.lintegral_sphere_grassmannian_incidence`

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
    simpa [← show e v =
        ⟨y.val, (Grassmannian.embedContainedIn e W).property y.property⟩ from Subtype.ext hv_eq]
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
  rw [lintegral_const_mul (ENNReal.ofReal (r ^ (m - 1)))
      (f := fun x : Metric.sphere (0 : V) 1 ↦ f (r • x.val))
      ((hf.comp (measurable_const_smul r)).comp measurable_subtypeVal), hres]
  exact congrArg (ENNReal.ofReal (r ^ (m - 1)) * ·)
    (lintegral_map (f := fun u : V ↦ f (r • u))
      (hf.comp (measurable_const_smul r)) measurable_subtypeVal).symm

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
    rw [lintegral_polar_submodule (W a).finrank_eq hd (f :=
        fun x : (W a).toSubmodule ↦ H (a, x.val))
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

namespace AffineGrassmannian

/-! ### 1. Relative Affine Grassmannians `ContainedIn L₀ γ` and Measure Disintegration -/

section RelativeAffine

/-- Relative affine Grassmannian $A(L_0, \gamma) = \{E \in A(n, \gamma) : E \subseteq L_0\}$. -/
abbrev ContainedIn {n r : ℕ} (L₀ : Grassmannian n r) (γ : ℕ) : Type :=
  {E : AffineGrassmannian n γ // (E : Set (EuclideanSpace ℝ (Fin n))) ⊆ (L₀ : Set _)}

/-- Membership criterion for an affine subspace `E` to lie in a linear subspace `L₀`. -/
theorem mem_containedIn_iff {n r γ : ℕ} (L₀ : Grassmannian n r)
    (E : AffineGrassmannian n γ) :
    (E : Set (EuclideanSpace ℝ (Fin n))) ⊆ (L₀ : Set (EuclideanSpace ℝ (Fin n))) ↔
      E.directionGrassmannian.toSubmodule ≤ L₀.toSubmodule ∧
        E.orthBasepoint ∈ L₀.toSubmodule := by
  rw [toSubmodule_directionGrassmannian]
  refine ⟨fun hsub ↦ ⟨fun w hw ↦ ?_, hsub E.orthBasepoint_mem⟩, fun ⟨hdir, hpt⟩ y hy ↦ ?_⟩
  · simpa [vadd_eq_add] using L₀.toSubmodule.sub_mem
      (hsub (AffineSubspace.vadd_mem_of_mem_direction hw E.orthBasepoint_mem))
      (hsub E.orthBasepoint_mem)
  · simpa [vsub_eq_sub] using L₀.toSubmodule.add_mem
      (hdir (AffineSubspace.vsub_mem_direction hy E.orthBasepoint_mem)) hpt

/-- `{E : AffineGrassmannian n γ | (E : Set _) ⊆ (L₀ : Set _)}` is closed in
`AffineGrassmannian n γ`. -/
theorem isClosed_setOf_subset_grassmannian {n r : ℕ} (L₀ : Grassmannian n r) (γ : ℕ) :
    IsClosed {E : AffineGrassmannian n γ |
      (E : Set (EuclideanSpace ℝ (Fin n))) ⊆ (L₀ : Set (EuclideanSpace ℝ (Fin n)))} := by
  rw [show {E : AffineGrassmannian n γ |
        (E : Set (EuclideanSpace ℝ (Fin n))) ⊆ (L₀ : Set (EuclideanSpace ℝ (Fin n)))} =
      (directionGrassmannian ⁻¹' {M : Grassmannian n γ | M.toSubmodule ≤ L₀.toSubmodule}) ∩
        (orthBasepoint ⁻¹' (L₀.toSubmodule : Set (EuclideanSpace ℝ (Fin n)))) from
    Set.ext fun E ↦ mem_containedIn_iff L₀ E]
  exact ((Grassmannian.isClosed_setOf_toSubmodule_le L₀.toSubmodule γ).preimage
    (continuous_directionGrassmannian n γ)).inter
    (L₀.toSubmodule.isClosed_of_finiteDimensional.preimage (continuous_orthBasepoint n γ))

private def embedContainedInBase {n r γ : ℕ} {L₀ : Grassmannian n r}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L₀.toSubmodule) (F : AffineGrassmannian r γ) :
    AffineGrassmannian n γ :=
  mkOfPoint (Grassmannian.embedContainedIn e F.directionGrassmannian).val
    (e F.orthBasepoint : EuclideanSpace ℝ (Fin n))

private lemma coe_embedContainedInBase {n r γ : ℕ} {L₀ : Grassmannian n r}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L₀.toSubmodule) (F : AffineGrassmannian r γ) :
    (embedContainedInBase e F : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x : EuclideanSpace ℝ (Fin r) ↦ (e x : EuclideanSpace ℝ (Fin n))) ''
        (F : Set (EuclideanSpace ℝ (Fin r))) := by
  ext y
  rw [SetLike.mem_coe, embedContainedInBase, mem_mkOfPoint_iff, ← Grassmannian.mem_toSubmodule,
    Grassmannian.toSubmodule_embedContainedIn, Submodule.mem_map]
  refine ⟨fun ⟨w, hw, hw_eq⟩ ↦ ⟨w + F.orthBasepoint, ?_, ?_⟩, fun ⟨x, hx, hx_eq⟩ ↦ ?_⟩
  · have hw' : w ∈ F.toAffineSubspace.direction := by rwa [← toSubmodule_directionGrassmannian]
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hw' F.orthBasepoint_mem
  · change (e (w + F.orthBasepoint) : EuclideanSpace ℝ (Fin n)) = y
    rw [map_add, Submodule.coe_add]
    change (L₀.toSubmodule.subtype ∘ₗ e.toLinearIsometry.toLinearMap) w +
      (e F.orthBasepoint : EuclideanSpace ℝ (Fin n)) = y
    rw [hw_eq, sub_add_cancel]
  · refine ⟨x - F.orthBasepoint, ?_, ?_⟩
    · rw [toSubmodule_directionGrassmannian]
      exact AffineSubspace.vsub_mem_direction hx F.orthBasepoint_mem
    · change (e (x - F.orthBasepoint) : EuclideanSpace ℝ (Fin n)) =
        y - (e F.orthBasepoint : EuclideanSpace ℝ (Fin n))
      rw [map_sub, Submodule.coe_sub, ← hx_eq]

private lemma orthBasepoint_embedContainedInBase {n r γ : ℕ} {L₀ : Grassmannian n r}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L₀.toSubmodule) (F : AffineGrassmannian r γ) :
    (embedContainedInBase e F).orthBasepoint = (e F.orthBasepoint : EuclideanSpace ℝ (Fin n)) := by
  symm; rw [eq_orthBasepoint_iff]
  refine ⟨self_mem_mkOfPoint _ _, (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ ?_⟩
  rw [← toSubmodule_directionGrassmannian, embedContainedInBase, directionGrassmannian_mkOfPoint,
    Grassmannian.toSubmodule_embedContainedIn, Submodule.mem_map] at hw
  rcases hw with ⟨v, hv, rfl⟩
  have hv' : v ∈ F.toAffineSubspace.direction := by rwa [← toSubmodule_directionGrassmannian]
  change ⟪e v, e F.orthBasepoint⟫_ℝ = 0
  rw [e.inner_map_map]
  exact (Submodule.mem_orthogonal _ _).mp F.orthBasepoint_mem_orthogonal v hv'

private def embedContainedInInv {n r γ : ℕ} {L₀ : Grassmannian n r}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L₀.toSubmodule) (E : ContainedIn L₀ γ) :
    AffineGrassmannian r γ :=
  let h := (mem_containedIn_iff L₀ E.val).mp E.property
  mkOfPoint ((Grassmannian.embedContainedIn e).symm ⟨E.val.directionGrassmannian, h.1⟩)
    (e.symm ⟨E.val.orthBasepoint, h.2⟩)

/-- Isometric chart homeomorphism `AffineGrassmannian r γ ≃ₜ ContainedIn L₀ γ` induced by
`e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L₀.toSubmodule`. -/
def embedContainedIn {n r γ : ℕ} {L₀ : Grassmannian n r}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L₀.toSubmodule) :
    AffineGrassmannian r γ ≃ₜ ContainedIn L₀ γ where
  toFun F := ⟨embedContainedInBase e F, by
    rw [coe_embedContainedInBase]; rintro _ ⟨x, _, rfl⟩; exact (e x).property⟩
  invFun := embedContainedInInv e
  left_inv F := by
    apply directionGrassmannian_prod_orthBasepoint_injective r γ
    have hdir_eq : (embedContainedInBase e F).directionGrassmannian =
        (Grassmannian.embedContainedIn e F.directionGrassmannian).val :=
      directionGrassmannian_mkOfPoint _ _
    have hdir : (Grassmannian.embedContainedIn e).symm
        ⟨(embedContainedInBase e F).directionGrassmannian,
          hdir_eq ▸ (Grassmannian.embedContainedIn e F.directionGrassmannian).property⟩ =
        F.directionGrassmannian :=
      (congrArg (Grassmannian.embedContainedIn e).symm (Subtype.ext hdir_eq)).trans
        ((Grassmannian.embedContainedIn e).symm_apply_apply _)
    refine Prod.ext
      (by dsimp only [embedContainedInInv]; rw [directionGrassmannian_mkOfPoint, hdir]) ?_
    dsimp only [embedContainedInInv]; rw [orthBasepoint_mkOfPoint]
    have h1 := orthBasepoint_embedContainedInBase e F
    rw [show e.symm ⟨(embedContainedInBase e F).orthBasepoint, h1 ▸ (e F.orthBasepoint).property⟩ =
        F.orthBasepoint from e.injective (Subtype.ext (by simpa using h1)), hdir,
      toSubmodule_directionGrassmannian]
    exact Submodule.starProjection_eq_self_iff.mpr F.orthBasepoint_mem_orthogonal
  right_inv E := by
    apply Subtype.ext
    apply directionGrassmannian_prod_orthBasepoint_injective n γ
    refine Prod.ext ?_ ?_
    · change (embedContainedInBase e (embedContainedInInv e E)).directionGrassmannian =
        E.val.directionGrassmannian
      dsimp only [embedContainedInBase, embedContainedInInv]
      rw [directionGrassmannian_mkOfPoint, directionGrassmannian_mkOfPoint]
      exact congrArg Subtype.val ((Grassmannian.embedContainedIn e).apply_symm_apply _)
    · change (embedContainedInBase e (embedContainedInInv e E)).orthBasepoint = E.val.orthBasepoint
      rw [orthBasepoint_embedContainedInBase]
      have h := (mem_containedIn_iff L₀ E.val).mp E.property
      have horth : e.symm ⟨E.val.orthBasepoint, h.2⟩ ∈
          ((Grassmannian.embedContainedIn e).symm
            ⟨E.val.directionGrassmannian, h.1⟩).toSubmoduleᗮ := by
        rw [Submodule.mem_orthogonal]; intro v hv
        have hev : (e v : EuclideanSpace ℝ (Fin n)) ∈ E.val.toAffineSubspace.direction := by
          have hsub := congrArg (fun K : Grassmannian.ContainedIn L₀.toSubmodule γ ↦
              K.val.toSubmodule)
            ((Grassmannian.embedContainedIn e).apply_symm_apply ⟨E.val.directionGrassmannian, h.1⟩)
          rw [Grassmannian.toSubmodule_embedContainedIn] at hsub
          rw [← toSubmodule_directionGrassmannian]
          exact hsub ▸ (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
        rw [← e.inner_map_map, e.apply_symm_apply]
        exact (Submodule.mem_orthogonal _ _).mp E.val.orthBasepoint_mem_orthogonal _ hev
      dsimp only [embedContainedInInv]
      rw [orthBasepoint_mkOfPoint, Submodule.starProjection_eq_self_iff.mpr horth,
        e.apply_symm_apply]
  continuous_toFun := by
    let ι := isClosedEmbedding_directionGrassmannian_prod_orthBasepoint n γ
    exact (ι.isEmbedding.continuous_iff.mpr
      ((((Grassmannian.embedContainedIn e).continuous.comp
        (continuous_directionGrassmannian r γ)).subtypeVal.prodMk
        (continuous_subtypeVal.comp (e.continuous.comp (continuous_orthBasepoint r γ))))
        |>.congr fun F ↦ Prod.ext (directionGrassmannian_mkOfPoint _ _).symm
          (orthBasepoint_embedContainedInBase e F).symm)).subtype_mk _
  continuous_invFun := by
    let ι := isClosedEmbedding_directionGrassmannian_prod_orthBasepoint r γ
    refine ι.isEmbedding.continuous_iff.mpr ?_
    have h1 : Continuous fun E : ContainedIn L₀ γ ↦ (Grassmannian.embedContainedIn e).symm
        ⟨E.val.directionGrassmannian, ((mem_containedIn_iff L₀ E.val).mp E.property).1⟩ :=
      (Grassmannian.embedContainedIn e).symm.continuous.comp
        (((continuous_directionGrassmannian n γ).comp continuous_subtypeVal).subtype_mk _)
    have h2 : Continuous fun E : ContainedIn L₀ γ ↦
        e.symm ⟨E.val.orthBasepoint, ((mem_containedIn_iff L₀ E.val).mp E.property).2⟩ :=
      e.symm.continuous.comp
        (((continuous_orthBasepoint n γ).comp continuous_subtypeVal).subtype_mk _)
    refine (h1.prodMk (h2.sub ((Grassmannian.continuous_starProjection r γ |>.comp h1).clm_apply
      h2))).congr fun E ↦ Prod.ext (directionGrassmannian_mkOfPoint _ _).symm ?_
    dsimp only [Function.comp_apply, embedContainedInInv]
    rw [orthBasepoint_mkOfPoint, ← ContinuousLinearMap.starProjection_orthCompl,
      ContinuousLinearMap.orthCompl_apply]
    change _ - (Grassmannian.starProjection _) _ = _; rw [Grassmannian.starProjection_def]

private lemma embedContainedIn_apply {n r γ : ℕ} {L₀ : Grassmannian n r}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L₀.toSubmodule) (F : AffineGrassmannian r γ) :
    (embedContainedIn e F).val = embedContainedInBase e F :=
  rfl

/-- Set coercion of `embedContainedIn e F`. -/
@[simp, grind =] theorem coe_embedContainedIn {n r γ : ℕ} {L₀ : Grassmannian n r}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L₀.toSubmodule) (F : AffineGrassmannian r γ) :
    ((embedContainedIn e F).val : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x : EuclideanSpace ℝ (Fin r) ↦ (e x : EuclideanSpace ℝ (Fin n))) ''
        (F : Set (EuclideanSpace ℝ (Fin r))) := by
  rw [embedContainedIn_apply]; exact coe_embedContainedInBase e F

/-- Origin-distance preservation under `embedContainedIn`. -/
theorem infDist_zero_embedContainedIn {n r γ : ℕ} {L₀ : Grassmannian n r}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L₀.toSubmodule) (F : AffineGrassmannian r γ) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        ((embedContainedIn e F).val : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.infDist (0 : EuclideanSpace ℝ (Fin r)) (F : Set (EuclideanSpace ℝ (Fin r))) := by
  rw [infDist_zero_eq_norm_orthBasepoint, infDist_zero_eq_norm_orthBasepoint,
    embedContainedIn_apply, orthBasepoint_embedContainedInBase]
  exact e.norm_map F.orthBasepoint

/-- Intrinsic motion-invariant Borel measure $\mu_\gamma^{L_0}$ on `ContainedIn L₀ γ`. -/
def containedInMeasure {n r : ℕ} (L₀ : Grassmannian n r) (γ : ℕ) (hγ : γ ≤ r) :
    Measure (ContainedIn L₀ γ) :=
  (measure r γ hγ).map (embedContainedIn
    (((stdOrthonormalBasis ℝ L₀.toSubmodule).reindex (finCongr L₀.finrank_eq)).repr.symm))

/-- Definitional unfolding of `AffineGrassmannian.containedInMeasure`. -/
theorem containedInMeasure_def {n r : ℕ} (L₀ : Grassmannian n r) (γ : ℕ) (hγ : γ ≤ r) :
    containedInMeasure L₀ γ hγ =
      (measure r γ hγ).map (embedContainedIn
        (((stdOrthonormalBasis ℝ L₀.toSubmodule).reindex (finCongr L₀.finrank_eq)).repr.symm)) := by
  rfl

/-- `containedInMeasure L₀ γ hγ` is $\sigma$-finite. -/
instance instSigmaFiniteContainedInMeasure {n r : ℕ} (L₀ : Grassmannian n r) (γ : ℕ)
    (hγ : γ ≤ r) : SigmaFinite (containedInMeasure L₀ γ hγ) := by
  rw [containedInMeasure_def]
  exact MeasurableEquiv.sigmaFinite_map (embedContainedIn _).toMeasurableEquiv

/-- Independence of isometric chart `e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L₀.toSubmodule` for
`containedInMeasure L₀ γ hγ`. -/
theorem containedInMeasure_eq_map_embedContainedIn {n r γ : ℕ} {L₀ : Grassmannian n r}
    (e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L₀.toSubmodule) (hγ : γ ≤ r) :
    containedInMeasure L₀ γ hγ = (measure r γ hγ).map (embedContainedIn e) := by
  let e₀ := ((stdOrthonormalBasis ℝ L₀.toSubmodule).reindex (finCongr L₀.finrank_eq)).repr.symm
  have hcomp : ⇑(embedContainedIn (γ := γ) e) =
      ⇑(embedContainedIn (γ := γ) e₀) ∘ ⇑(mapLinearIsometryEquiv (q := γ) (e.trans e₀.symm)) := by
    funext F; apply Subtype.ext; apply SetLike.coe_injective
    rw [Function.comp_apply, coe_embedContainedIn, coe_embedContainedIn,
      coe_mapLinearIsometryEquiv, Set.image_image]
    refine congrArg (· '' (F : Set (EuclideanSpace ℝ (Fin r)))) (funext fun x ↦ ?_)
    change (e x : EuclideanSpace ℝ (Fin n)) = (e₀ (e₀.symm (e x)) : EuclideanSpace ℝ (Fin n))
    rw [e₀.apply_symm_apply]
  rw [hcomp, ← Measure.map_map (embedContainedIn e₀).continuous.measurable
    (mapLinearIsometryEquiv (e.trans e₀.symm)).continuous.measurable,
    (measurePreserving_mapLinearIsometryEquiv hγ (e.trans e₀.symm)).map_eq, containedInMeasure_def]

/-- Homeomorphism `ContainedIn L₀ γ ≃ₜ ContainedIn (Grassmannian.mapLinearIsometryEquiv U L₀) γ`
induced by a linear isometry equivalence `U`. -/
def mapContainedIn {n r γ : ℕ} {L₀ : Grassmannian n r}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ContainedIn L₀ γ ≃ₜ ContainedIn (Grassmannian.mapLinearIsometryEquiv U L₀) γ where
  toFun E := ⟨mapLinearIsometryEquiv U E.val, by
    rw [coe_mapLinearIsometryEquiv]; rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, ← Grassmannian.mem_toSubmodule,
      Grassmannian.toSubmodule_mapLinearIsometryEquiv, Submodule.mem_map]
    exact ⟨x, E.property hx, rfl⟩⟩
  invFun E := ⟨mapLinearIsometryEquiv U.symm E.val, by
    rw [coe_mapLinearIsometryEquiv]; rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ (Grassmannian.mapLinearIsometryEquiv U L₀).toSubmodule := E.property hy
    rw [Grassmannian.toSubmodule_mapLinearIsometryEquiv, Submodule.mem_map] at hy'
    rcases hy' with ⟨x, hx, rfl⟩; simpa using hx⟩
  left_inv E := Subtype.ext <| by
    change (mapLinearIsometryEquiv U.symm) (mapLinearIsometryEquiv U E.val) = E.val
    rw [← mapLinearIsometryEquiv_symm]; exact (mapLinearIsometryEquiv U).symm_apply_apply E.val
  right_inv E := Subtype.ext <| by
    change (mapLinearIsometryEquiv U) (mapLinearIsometryEquiv U.symm E.val) = E.val
    rw [← mapLinearIsometryEquiv_symm]; exact (mapLinearIsometryEquiv U).apply_symm_apply E.val
  continuous_toFun :=
    ((mapLinearIsometryEquiv U).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((mapLinearIsometryEquiv U.symm).continuous.comp continuous_subtypeVal).subtype_mk _

/-- Underlying affine subspace coercion of `mapContainedIn U E`. -/
@[simp, grind =] theorem coe_mapContainedIn {n r γ : ℕ} {L₀ : Grassmannian n r}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (E : ContainedIn L₀ γ) :
    (mapContainedIn U E).val = mapLinearIsometryEquiv U E.val := by
  rfl

/-- Linear-isometry ($\mathrm{O}(n)$ and $\mathrm{SO}(n)$) equivariance of `containedInMeasure`. -/
theorem measurePreserving_mapContainedIn {n r γ : ℕ} {L₀ : Grassmannian n r}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (hγ : γ ≤ r) :
    MeasurePreserving (mapContainedIn (γ := γ) U) (containedInMeasure L₀ γ hγ)
      (containedInMeasure (Grassmannian.mapLinearIsometryEquiv U L₀) γ hγ) where
  measurable := (mapContainedIn U).continuous.measurable
  map_eq := by
    let e₀ := ((stdOrthonormalBasis ℝ L₀.toSubmodule).reindex (finCongr L₀.finrank_eq)).repr.symm
    let e₁ : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ]
        (Grassmannian.mapLinearIsometryEquiv U L₀).toSubmodule :=
      e₀.trans ((submoduleMapLinearIsometryEquiv U L₀.toSubmodule).trans
        (LinearIsometryEquiv.ofEq _ _ (Grassmannian.toSubmodule_mapLinearIsometryEquiv U L₀).symm))
    have hcomp : ⇑(mapContainedIn (γ := γ) U) ∘ ⇑(embedContainedIn e₀) =
        ⇑(embedContainedIn e₁) := by
      funext F; apply Subtype.ext; apply SetLike.coe_injective
      rw [Function.comp_apply, coe_mapContainedIn, coe_mapLinearIsometryEquiv,
        coe_embedContainedIn, coe_embedContainedIn, Set.image_image]; rfl
    rw [containedInMeasure_def, Measure.map_map (mapContainedIn U).continuous.measurable
      (embedContainedIn e₀).continuous.measurable, hcomp,
      ← containedInMeasure_eq_map_embedContainedIn e₁ hγ]

/-- Disintegration (`lintegral` form) of `containedInMeasure L₀ γ hγ` along relative linear
directions `M ∈ Grassmannian.ContainedIn L₀.toSubmodule γ` and orthogonal translations
`x ∈ L₀.toSubmodule ⊓ M.1.toSubmoduleᗮ`. -/
theorem lintegral_containedInMeasure {n r γ : ℕ} (L₀ : Grassmannian n r) (hγ : γ ≤ r)
    {f : ContainedIn L₀ γ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ E : ContainedIn L₀ γ, f E ∂containedInMeasure L₀ γ hγ =
      ∫⁻ M : Grassmannian.ContainedIn L₀.toSubmodule γ,
        (∫⁻ x : (L₀.toSubmodule ⊓ M.val.toSubmoduleᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
          f ⟨mkOfPoint M.val x.val, (mem_containedIn_iff L₀ _).mpr ⟨by simp [M.property], by
            rw [orthBasepoint_mkOfPoint, Submodule.starProjection_eq_self_iff.mpr x.property.2]
            exact x.property.1⟩⟩ ∂volume)
        ∂Grassmannian.containedInProbMeasure L₀.toSubmodule γ (hγ.trans_eq L₀.finrank_eq.symm) := by
  let e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L₀.toSubmodule :=
    ((stdOrthonormalBasis ℝ L₀.toSubmodule).reindex (finCongr L₀.finrank_eq)).repr.symm
  rw [containedInMeasure_def, lintegral_map hf (embedContainedIn e).continuous.measurable,
    lintegral_measure hγ (hf.comp (embedContainedIn e).continuous.measurable)
      (f := fun F ↦ f (embedContainedIn e F)),
    Grassmannian.containedInProbMeasure_eq_map_embedContainedIn e hγ
      (hγ.trans_eq L₀.finrank_eq.symm)]
  let sliceInt : Grassmannian.ContainedIn L₀.toSubmodule γ → ℝ≥0∞ := fun M ↦
    ∫⁻ x : (L₀.toSubmodule ⊓ M.val.toSubmoduleᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      f ⟨mkOfPoint M.val x.val, (mem_containedIn_iff L₀ _).mpr ⟨by simp [M.property], by
        rw [orthBasepoint_mkOfPoint, Submodule.starProjection_eq_self_iff.mpr x.property.2]
        exact x.property.1⟩⟩ ∂volume
  change _ = ∫⁻ M, sliceInt M ∂_
  have hinner : ∀ W : Grassmannian r γ,
      ∫⁻ y : W.toSubmoduleᗮ, f (embedContainedIn e (mkOfPoint W y.val)) ∂volume =
        sliceInt (Grassmannian.embedContainedIn e W) := fun W ↦ by
    let Wemb := (Grassmannian.embedContainedIn e W).val
    let ψ : W.toSubmoduleᗮ ≃ₗᵢ[ℝ]
        (L₀.toSubmodule ⊓ Wemb.toSubmoduleᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :=
      { toFun := fun y ↦ ⟨(e y.val : EuclideanSpace ℝ (Fin n)), (e y.val).property,
          (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ by
            rcases Submodule.mem_map.mp (Grassmannian.toSubmodule_embedContainedIn e W ▸ hw) with
              ⟨v, hv, rfl⟩
            change ⟪e v, e y.val⟫_ℝ = 0
            rw [e.inner_map_map]; exact (Submodule.mem_orthogonal _ _).mp y.property v hv⟩
        invFun := fun x ↦ ⟨e.symm ⟨x.val, x.property.1⟩,
            (Submodule.mem_orthogonal _ _).mpr fun v hv ↦ by
          have hev : (e v : EuclideanSpace ℝ (Fin n)) ∈ Wemb.toSubmodule := by
            change (e v : EuclideanSpace ℝ (Fin n)) ∈
              (Grassmannian.embedContainedIn e W).val.toSubmodule
            rw [Grassmannian.toSubmodule_embedContainedIn, Submodule.mem_map]; exact ⟨v, hv, rfl⟩
          rw [← e.inner_map_map, e.apply_symm_apply]
          exact (Submodule.mem_orthogonal _ _).mp x.property.2 _ hev⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp)
        left_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.val)
        right_inv := fun x ↦ Subtype.ext <| by
          change (e (e.symm ⟨x.val, x.property.1⟩) : EuclideanSpace ℝ (Fin n)) = x.val
          rw [e.apply_symm_apply]
        norm_map' := fun y ↦ e.norm_map y.val }
    have hm_rhs : Measurable fun x : (L₀.toSubmodule ⊓ Wemb.toSubmoduleᗮ :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) ↦
        f ⟨mkOfPoint Wemb x.val, (mem_containedIn_iff L₀ _).mpr ⟨by
          rw [directionGrassmannian_mkOfPoint]; exact
              (Grassmannian.embedContainedIn e W).property, by
          rw [orthBasepoint_mkOfPoint, Submodule.starProjection_eq_self_iff.mpr x.property.2]
          exact x.property.1⟩⟩ :=
      hf.comp (((continuous_mkOfPoint n γ).comp
        (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _).measurable
    dsimp only [sliceInt]
    rw [← ψ.measurePreserving.map_eq, lintegral_map hm_rhs ψ.continuous.measurable]
    refine lintegral_congr fun y ↦ congrArg f (Subtype.ext (SetLike.coe_injective ?_))
    have hψy : (ψ y : EuclideanSpace ℝ (Fin n)) = (e y.val : EuclideanSpace ℝ (Fin n)) := rfl
    rw [coe_embedContainedIn]; ext z
    simp only [Set.mem_image, SetLike.mem_coe, mem_mkOfPoint_iff, ← Grassmannian.mem_toSubmodule]
    rw [hψy]
    have hWsub : Wemb.toSubmodule =
        Submodule.map (L₀.toSubmodule.subtype ∘ₗ e.toLinearIsometry.toLinearMap) W.toSubmodule :=
      Grassmannian.toSubmodule_embedContainedIn e W
    have hmemb : ∀ v : EuclideanSpace ℝ (Fin n),
        v ∈ Wemb.toSubmodule ↔ ∃ w ∈ W.toSubmodule, (e w : EuclideanSpace ℝ (Fin n)) = v :=
      fun v ↦ by rw [hWsub, Submodule.mem_map]; rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hmemb]
      refine ⟨x - y.val, hx, ?_⟩
      rw [map_sub, Submodule.coe_sub]
    · intro hz
      obtain ⟨w, hw, hw_eq⟩ := (hmemb _).mp hz
      refine ⟨w + y.val, by simpa [add_sub_cancel_right] using hw, ?_⟩
      rw [map_add, Submodule.coe_add, hw_eq, sub_add_cancel]
  have hmeas_outer : Measurable sliceInt := by
    have hpull : sliceInt =
        (fun W : Grassmannian r γ ↦
          ∫⁻ y : W.toSubmoduleᗮ, f (embedContainedIn e (mkOfPoint W y.val)) ∂volume) ∘
          (Grassmannian.embedContainedIn e).symm := by
      funext M
      rw [Function.comp_apply, hinner _, (Grassmannian.embedContainedIn e).apply_symm_apply M]
    rw [hpull]
    exact (measurable_lintegral_orthBasepoint
      (hf.comp (embedContainedIn e).continuous.measurable)).comp
      (Grassmannian.embedContainedIn e).symm.continuous.measurable
  rw [lintegral_map hmeas_outer (Grassmannian.embedContainedIn e).continuous.measurable]
  exact lintegral_congr hinner

end RelativeAffine

end AffineGrassmannian

section FlagAndSphereFubini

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

private lemma exists_orthAct_flag_eq {n k r : ℕ} {M₁ M₂ : Grassmannian n k}
    {L₁ L₂ : Grassmannian n r} (h₁ : M₁.toSubmodule ≤ L₁.toSubmodule)
    (h₂ : M₂.toSubmodule ≤ L₂.toSubmodule) :
    ∃ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      Grassmannian.orthAct Q M₁ = M₂ ∧ Grassmannian.orthAct Q L₁ = L₂ := by
  obtain ⟨Q₀, hQ₀⟩ := Grassmannian.exists_orthAct_eq L₁ L₂
  let M₁' := Grassmannian.orthAct Q₀ M₁
  have h₁' : M₁'.toSubmodule ≤ L₂.toSubmodule := by
    rw [← hQ₀, Grassmannian.toSubmodule_orthAct, Grassmannian.toSubmodule_orthAct]
    exact Submodule.map_mono h₁
  let e : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] L₂.toSubmodule :=
    ((stdOrthonormalBasis ℝ L₂.toSubmodule).reindex (finCongr L₂.finrank_eq)).repr.symm
  let emb := Grassmannian.embedContainedIn (p := k) e
  obtain ⟨R, hR⟩ := Grassmannian.exists_orthAct_eq (emb.symm ⟨M₁', h₁'⟩) (emb.symm ⟨M₂, h₂⟩)
  let U_L : L₂.toSubmodule ≃ₗᵢ[ℝ] L₂.toSubmodule :=
    e.symm.trans ((MeasureTheory.orthToLinearIsometryEquiv R).trans e)
  let U_prod : WithLp 2 (L₂.toSubmodule × L₂.toSubmoduleᗮ) ≃ₗᵢ[ℝ]
      WithLp 2 (L₂.toSubmodule × L₂.toSubmoduleᗮ) :=
    { toLinearEquiv := (WithLp.linearEquiv 2 ℝ _).trans
        ((LinearEquiv.prodCongr U_L.toLinearEquiv (LinearEquiv.refl ℝ _)).trans
          (WithLp.linearEquiv 2 ℝ _).symm)
      norm_map' := fun p ↦ by
        change ‖WithLp.toLp 2 (U_L p.ofLp.1, p.ofLp.2)‖ = ‖p‖
        rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]; simp }
  let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    L₂.toSubmodule.orthogonalDecomposition.trans
      (U_prod.trans L₂.toSubmodule.orthogonalDecomposition.symm)
  have hU_on_L : ∀ x : L₂.toSubmodule, U x.val = (U_L x).val := fun x ↦ by
    have hx : L₂.toSubmodule.orthogonalDecomposition x.val =
        WithLp.toLp 2 (x, (0 : L₂.toSubmoduleᗮ)) := by
      apply L₂.toSubmodule.orthogonalDecomposition.symm.injective
      rw [L₂.toSubmodule.orthogonalDecomposition.symm_apply_apply,
        Submodule.orthogonalDecomposition_symm_apply]; simp
    change L₂.toSubmodule.orthogonalDecomposition.symm
      (U_prod (L₂.toSubmodule.orthogonalDecomposition x.val)) = (U_L x).val
    rw [hx]; simp [U_prod]
  obtain ⟨Q₁, hQ₁⟩ := MeasureTheory.orthToLinearIsometryEquiv_surjective n U
  refine ⟨Q₁ * Q₀, ?_, ?_⟩
  · rw [Grassmannian.orthAct_mul]
    have hM_sub := congrArg (fun K : Grassmannian.ContainedIn L₂.toSubmodule k ↦ K.val.toSubmodule)
      (show emb (Grassmannian.orthAct R (emb.symm ⟨M₁', h₁'⟩)) = ⟨M₂, h₂⟩ by
        rw [hR, emb.apply_symm_apply])
    rw [Grassmannian.toSubmodule_embedContainedIn, Grassmannian.toSubmodule_orthAct] at hM_sub
    apply Grassmannian.ext
    rw [Grassmannian.toSubmodule_orthAct, hQ₁, ← hM_sub,
      ← congrArg (fun K : Grassmannian.ContainedIn L₂.toSubmodule k ↦ K.val.toSubmodule)
        (emb.apply_symm_apply ⟨M₁', h₁'⟩),
      Grassmannian.toSubmodule_embedContainedIn, ← Submodule.map_comp, ← Submodule.map_comp]
    refine congrArg (Submodule.map · _) (LinearMap.ext fun w ↦ ?_)
    change U (e w).val = (e (MeasureTheory.orthToLinearIsometryEquiv R w)).val
    rw [hU_on_L (e w)]
    change (e (MeasureTheory.orthToLinearIsometryEquiv R (e.symm (e w)))).val = _
    rw [e.symm_apply_apply]
  · rw [Grassmannian.orthAct_mul, hQ₀]; apply Grassmannian.ext
    rw [Grassmannian.toSubmodule_orthAct, hQ₁]
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (LinearEquiv.finrank_map_eq U.toLinearEquiv L₂.toSubmodule)
    rintro _ ⟨x, hx, rfl⟩
    change U x ∈ L₂.toSubmodule; rw [hU_on_L ⟨x, hx⟩]; exact (U_L ⟨x, hx⟩).property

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

private lemma measurable_containedIn_lintegral {n k r : ℕ} (hk : k ≤ r) (hr : r ≤ n)
    {Φ : Grassmannian n k × Grassmannian n r → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun L : Grassmannian n r ↦
      ∫⁻ M : Grassmannian.ContainedIn L.toSubmodule k, Φ (M.val, L)
        ∂Grassmannian.containedInProbMeasure L.toSubmodule k (hk.trans_eq L.finrank_eq.symm) :=
  (show ((fun μ ↦ ∫⁻ x, Φ x ∂μ) ∘ fun L : Grassmannian n r ↦
      (Grassmannian.containedInProbMeasure L.toSubmodule k
        (hk.trans_eq L.finrank_eq.symm)).map (fun M ↦ (M.val, L))) = _ from
    funext fun _ ↦ lintegral_map hΦ (measurable_subtypeVal.prodMk measurable_const)) ▸
    (Measure.measurable_lintegral hΦ).comp (measurable_flagContainedInKernel n k r hk hr)

private lemma lintegral_containing_congr {n r : ℕ}
    {M₁ M₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hM : M₁ = M₂) (h₁ : Module.finrank ℝ M₁ ≤ r) (h₂ : Module.finrank ℝ M₂ ≤ r) (hr : r ≤ n)
    (f : Grassmannian n r → ℝ≥0∞) :
    (∫⁻ L : Grassmannian.Containing M₁ r, f L.val
        ∂Grassmannian.containingProbMeasure M₁ r h₁ hr) =
      ∫⁻ L : Grassmannian.Containing M₂ r, f L.val
        ∂Grassmannian.containingProbMeasure M₂ r h₂ hr := by
  subst hM; rfl

end FlagAndSphereFubini

namespace Grassmannian

/-! ### 2. Flag Fubini and Spherical–Grassmannian Incidence Fubini -/

/-- Flag Fubini symmetry between upper (`Grassmannian.Containing`) and lower
(`Grassmannian.ContainedIn`) Haar probability averages on nested linear Grassmannians. -/
theorem lintegral_flag_probMeasure_swap {n k r : ℕ} (hk : k ≤ r) (hr : r ≤ n)
    {Φ : Grassmannian n k × Grassmannian n r → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ M : Grassmannian n k,
        (∫⁻ L : Grassmannian.Containing M.toSubmodule r, Φ (M, L.val)
          ∂Grassmannian.containingProbMeasure M.toSubmodule r (M.finrank_eq.trans_le hk) hr)
        ∂Grassmannian.probMeasure n k (hk.trans hr) =
      ∫⁻ L : Grassmannian n r,
        (∫⁻ M : Grassmannian.ContainedIn L.toSubmodule k, Φ (M.val, L)
          ∂Grassmannian.containedInProbMeasure L.toSubmodule k (hk.trans_eq L.finrank_eq.symm))
        ∂Grassmannian.probMeasure n r hr := by
  let S : Set (Grassmannian n k × Grassmannian n r) := {p | p.1.toSubmodule ≤ p.2.toSubmodule}
  let Fl := ↥S
  let M₀ := Grassmannian.stdCoord n k (hk.trans hr)
  let L₀ := Grassmannian.stdCoord n r hr
  have h₀ : M₀.toSubmodule ≤ L₀.toSubmodule := by
    intro x hx
    rw [Grassmannian.toSubmodule_stdCoord, ← MeasureTheory.range_stdCoordProj] at hx ⊢
    rcases LinearMap.mem_range.mp hx with ⟨y, rfl⟩
    refine LinearMap.mem_range.mpr ⟨(MeasureTheory.stdCoordProj n k (hk.trans hr)).val y, ?_⟩
    apply WithLp.ofLp_injective 2; ext i
    change ((MeasureTheory.stdCoordProj n r hr).val
        ((MeasureTheory.stdCoordProj n k (hk.trans hr)).val y)).ofLp i =
      ((MeasureTheory.stdCoordProj n k (hk.trans hr)).val y).ofLp i
    rw [MeasureTheory.stdCoordProj_apply_ofLp, MeasureTheory.stdCoordProj_apply_ofLp]
    by_cases h1 : i.val < k
    · simp [h1, lt_of_lt_of_le h1 hk]
    · simp only [h1, ↓reduceIte]; split_ifs <;> rfl
  let f₀ : Fl := ⟨(M₀, L₀), h₀⟩
  let act : Matrix.orthogonalGroup (Fin n) ℝ → Fl → Fl := fun Q p ↦
    ⟨(Grassmannian.orthAct Q p.val.1, Grassmannian.orthAct Q p.val.2), by
      change (Grassmannian.orthAct Q p.val.1).toSubmodule ≤
          (Grassmannian.orthAct Q p.val.2).toSubmodule
      rw [Grassmannian.toSubmodule_orthAct, Grassmannian.toSubmodule_orthAct]
      exact Submodule.map_mono p.property⟩
  have hact_cont : Continuous fun q : Matrix.orthogonalGroup (Fin n) ℝ × Fl ↦ act q.1 q.2 :=
    (((Grassmannian.continuous_orthAct n k).comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)))).prodMk
      ((Grassmannian.continuous_orthAct n r).comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd))))).subtype_mk _
  let e_in := (stdOrthonormalBasis ℝ L₀.toSubmodule).repr.symm
  let Φ₁ : Matrix.orthogonalGroup (Fin n) ℝ ×
      Grassmannian (Module.finrank ℝ L₀.toSubmodule) k → Fl := fun p ↦
    act p.1 ⟨((Grassmannian.embedContainedIn e_in p.2).val, L₀),
      (Grassmannian.embedContainedIn e_in p.2).property⟩
  have hΦ₁_cont : Continuous Φ₁ := hact_cont.comp (continuous_fst.prodMk
    (((continuous_subtypeVal.comp ((Grassmannian.embedContainedIn e_in).continuous.comp
      continuous_snd)).prodMk continuous_const).subtype_mk _))
  let μ₁ : Measure Fl := ((MeasureTheory.orthogonalHaarProbMeasure n).prod
    (Grassmannian.probMeasure (Module.finrank ℝ L₀.toSubmodule) k
      (hk.trans_eq L₀.finrank_eq.symm))).map Φ₁
  let e_out := (stdOrthonormalBasis ℝ M₀.toSubmoduleᗮ).repr.symm
  have hkr_orth : r - Module.finrank ℝ M₀.toSubmodule ≤ Module.finrank ℝ M₀.toSubmoduleᗮ := by
    rw [finrank_orth_eq, M₀.finrank_eq]; omega
  let Φ₂ : Matrix.orthogonalGroup (Fin n) ℝ ×
      Grassmannian (Module.finrank ℝ M₀.toSubmoduleᗮ) (r - Module.finrank ℝ M₀.toSubmodule) → Fl :=
    fun p ↦ act p.1 ⟨(M₀, (Grassmannian.embedContaining e_out (M₀.finrank_eq.trans_le hk) p.2).val),
      (Grassmannian.embedContaining e_out (M₀.finrank_eq.trans_le hk) p.2).property⟩
  have hΦ₂_cont : Continuous Φ₂ := hact_cont.comp (continuous_fst.prodMk
    ((continuous_const.prodMk (continuous_subtypeVal.comp
      ((Grassmannian.embedContaining e_out (M₀.finrank_eq.trans_le hk)).continuous.comp
        continuous_snd))).subtype_mk _))
  let μ₂ : Measure Fl := ((MeasureTheory.orthogonalHaarProbMeasure n).prod
    (Grassmannian.probMeasure (Module.finrank ℝ M₀.toSubmoduleᗮ)
      (r - Module.finrank ℝ M₀.toSubmodule) hkr_orth)).map Φ₂
  have hact_mul : ∀ Q R (p : Fl), act Q (act R p) = act (Q * R) p := fun _ _ _ ↦ Subtype.ext
    (Prod.ext (Grassmannian.orthAct_mul _ _ _).symm (Grassmannian.orthAct_mul _ _ _).symm)
  have htrans : ∀ p : Fl, ∃ Q, act Q f₀ = p := fun p ↦ by
    obtain ⟨R, hRM, hRL⟩ := exists_orthAct_flag_eq f₀.property p.property
    exact ⟨R, Subtype.ext (Prod.ext hRM hRL)⟩
  have hinv_map : ∀ {Z : Type} [MeasurableSpace Z] (νZ : Measure Z) [SFinite νZ]
      (Ψ : Matrix.orthogonalGroup (Fin n) ℝ × Z → Fl) (hΨ : Measurable Ψ)
      (hcomp : ∀ Q, act Q ∘ Ψ = Ψ ∘ Prod.map (Q * ·) id)
      (Q : Matrix.orthogonalGroup (Fin n) ℝ),
      (((MeasureTheory.orthogonalHaarProbMeasure n).prod νZ).map Ψ).map (act Q) =
        ((MeasureTheory.orthogonalHaarProbMeasure n).prod νZ).map Ψ :=
    fun νZ _ Ψ hΨ hcomp Q ↦ by
    have hmp := (MeasureTheory.measurePreserving_mul_left
      (MeasureTheory.orthogonalHaarProbMeasure n) Q).prod (MeasurePreserving.id νZ)
    have hmQ : Measurable (act Q) :=
      (hact_cont.comp (continuous_const.prodMk continuous_id)).measurable
    rw [Measure.map_map hmQ hΨ, hcomp Q, ← Measure.map_map hΨ hmp.measurable, hmp.map_eq]
  have hμ_orb : ∀ {Z : Type} [MeasurableSpace Z] (νZ : Measure Z) [IsProbabilityMeasure νZ]
      (Ψ : Matrix.orthogonalGroup (Fin n) ℝ × Z → Fl) (hΨ : Measurable Ψ),
      (∀ Q, act Q ∘ Ψ = Ψ ∘ Prod.map (Q * ·) id) →
      (((MeasureTheory.orthogonalHaarProbMeasure n).prod νZ).map Ψ) =
        (MeasureTheory.orthogonalHaarProbMeasure n).map (fun Q ↦ act Q f₀) :=
    fun νZ _ Ψ hΨ hcomp ↦ by
      have : IsProbabilityMeasure (((MeasureTheory.orthogonalHaarProbMeasure n).prod νZ).map Ψ) :=
        (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
      exact isProbMeasure_orthogonal_orbit_eq act hact_cont.measurable hact_mul f₀ htrans
        (hinv_map _ Ψ hΨ hcomp)
  have hμ₁_eq := hμ_orb (Grassmannian.probMeasure (Module.finrank ℝ L₀.toSubmodule) k
      (hk.trans_eq L₀.finrank_eq.symm)) Φ₁ hΦ₁_cont.measurable
    fun Q ↦ funext fun ⟨R, _⟩ ↦ hact_mul Q R _
  have hμ₂_eq := hμ_orb (Grassmannian.probMeasure (Module.finrank ℝ M₀.toSubmoduleᗮ)
      (r - Module.finrank ℝ M₀.toSubmodule) hkr_orth) Φ₂
    hΦ₂_cont.measurable fun Q ↦ funext fun ⟨R, _⟩ ↦ hact_mul Q R _
  have hint_eq := congrArg (fun ρ : Measure Fl ↦ ∫⁻ p : Fl, Φ p.val ∂ρ) (hμ₂_eq.trans hμ₁_eq.symm)
  have h_eval₁ : ∫⁻ p : Fl, Φ p.val ∂μ₁ =
      ∫⁻ L : Grassmannian n r,
        (∫⁻ M : Grassmannian.ContainedIn L.toSubmodule k, Φ (M.val, L)
          ∂Grassmannian.containedInProbMeasure L.toSubmodule k (hk.trans_eq L.finrank_eq.symm))
        ∂Grassmannian.probMeasure n r hr := by
    have hψ₁_meas : Measurable fun L : Grassmannian n r ↦
        ∫⁻ M : Grassmannian.ContainedIn L.toSubmodule k, Φ (M.val, L)
          ∂Grassmannian.containedInProbMeasure L.toSubmodule k (hk.trans_eq L.finrank_eq.symm) :=
      measurable_containedIn_lintegral hk hr hΦ
    have hmL : Measurable fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ Grassmannian.orthAct Q L₀ :=
      ((Grassmannian.continuous_orthAct n r).comp
        (continuous_id.prodMk continuous_const)).measurable
    dsimp only [μ₁]
    rw [lintegral_map (f := fun p : Fl ↦ Φ p.val)
        (hΦ.comp measurable_subtypeVal) hΦ₁_cont.measurable,
      lintegral_prod (fun p ↦ Φ (Φ₁ p).val)
        ((hΦ.comp measurable_subtypeVal).comp hΦ₁_cont.measurable).aemeasurable,
      Grassmannian.probMeasure_eq_map_orthogonalHaarProbMeasure hr L₀, lintegral_map hψ₁_meas hmL]
    refine lintegral_congr fun Q ↦ ?_
    have hrew := lintegral_containedInProbMeasure_orthAct hk hr L₀ e_in Q
      (g := fun M ↦ Φ (M, Grassmannian.orthAct Q L₀))
      (hΦ.comp (measurable_id.prodMk measurable_const))
    exact hrew.symm.trans (lintegral_congr fun W ↦ rfl)
  have h_eval₂ : ∫⁻ p : Fl, Φ p.val ∂μ₂ =
      ∫⁻ M : Grassmannian n k,
        (∫⁻ L : Grassmannian.Containing M.toSubmodule r, Φ (M, L.val)
          ∂Grassmannian.containingProbMeasure M.toSubmodule r (M.finrank_eq.trans_le hk) hr)
        ∂Grassmannian.probMeasure n k (hk.trans hr) := by
    let Φu : Unit × Grassmannian n k × Grassmannian n r → ℝ≥0∞ := fun q ↦ Φ q.2
    have hψ₂_meas : Measurable fun M : Grassmannian n k ↦
        ∫⁻ L : Grassmannian.Containing M.toSubmodule r, Φ (M, L.val)
          ∂Grassmannian.containingProbMeasure M.toSubmodule r (M.finrank_eq.trans_le hk) hr :=
      (measurable_containing_lintegral hk hr (hΦ.comp measurable_snd)
        (Φ := Φu)).comp ((measurable_const (a := ())).prodMk measurable_id)
    have hmM : Measurable fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        Grassmannian.orthAct Q M₀ :=
      ((Grassmannian.continuous_orthAct n k).comp
        (continuous_id.prodMk continuous_const)).measurable
    dsimp only [μ₂]
    rw [lintegral_map (f := fun p : Fl ↦ Φ p.val)
        (hΦ.comp measurable_subtypeVal) hΦ₂_cont.measurable,
      lintegral_prod (fun p ↦ Φ (Φ₂ p).val)
        ((hΦ.comp measurable_subtypeVal).comp hΦ₂_cont.measurable).aemeasurable,
      Grassmannian.probMeasure_eq_map_orthogonalHaarProbMeasure (hk.trans hr) M₀,
      lintegral_map hψ₂_meas hmM]
    refine lintegral_congr fun Q ↦ ?_
    let U := MeasureTheory.orthToLinearIsometryEquiv Q
    have hM₀_r : Module.finrank ℝ M₀.toSubmodule ≤ r := M₀.finrank_eq.trans_le hk
    have hQM₀_r : Module.finrank ℝ (M₀.toSubmodule.map U.toLinearMap) ≤ r := by
      rw [LinearEquiv.finrank_map_eq, M₀.finrank_eq]; exact hk
    have hΦ_Q : Measurable fun L :
        Grassmannian.Containing (M₀.toSubmodule.map U.toLinearMap) r ↦
        Φ (Grassmannian.orthAct Q M₀, L.val) :=
      hΦ.comp (measurable_const.prodMk measurable_subtypeVal)
    rw [lintegral_containing_congr (Grassmannian.toSubmodule_orthAct Q M₀) _ hQM₀_r hr
        (fun L ↦ Φ (Grassmannian.orthAct Q M₀, L)),
      ← (Grassmannian.measurePreserving_mapContaining U hM₀_r hQM₀_r hr).map_eq,
      lintegral_map hΦ_Q (Grassmannian.mapContaining U).continuous.measurable,
      Grassmannian.containingProbMeasure_eq_map_embedContaining e_out hM₀_r hr hkr_orth,
      lintegral_map (f := fun L : Grassmannian.Containing M₀.toSubmodule r ↦
          Φ (Grassmannian.orthAct Q M₀, (Grassmannian.mapContaining U L).val))
        (hΦ_Q.comp (Grassmannian.mapContaining U).continuous.measurable)
        (Grassmannian.embedContaining e_out hM₀_r).continuous.measurable]
    exact lintegral_congr fun W ↦ congrArg Φ
      (Prod.ext rfl (by rw [Grassmannian.coe_mapContaining, ← Grassmannian.orthAct_def]))
  rwa [h_eval₂, h_eval₁] at hint_eq

/-- Joint spherical–Grassmannian incidence Fubini theorem (Schneider–Weil Theorem 7.1.1):
for `1 ≤ s ≤ m` and Borel measurable `ψ : EuclideanSpace ℝ (Fin m) × Grassmannian m s → ℝ≥0∞`,
integrating `ψ(u, L)` over `u ∈ S^{m-1} ∩ L` and `L ∈ G(m, s)` equals
`(ω_s / ω_m)` times the integral over `u ∈ S^{m-1}` and `L ∈ G(ℝu, s)`. -/
theorem lintegral_sphere_grassmannian_incidence {m s : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    {ψ : EuclideanSpace ℝ (Fin m) × Grassmannian m s → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ L : Grassmannian m s,
        (∫⁻ u in Metric.sphere (0 : L.toSubmodule) 1, ψ (u.val, L) ∂μHE[s - 1])
        ∂Grassmannian.probMeasure m s hsm =
      ENNReal.ofReal (sphereArea s / sphereArea m) *
        ∫⁻ u in Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          (∫⁻ L : Grassmannian.Containing (ℝ ∙ u) s, ψ (u, L.val)
            ∂Grassmannian.containingProbMeasure (ℝ ∙ u) s
              (le_trans (by simpa using finrank_span_le_card ({u} : Set _)) hs) hsm)
          ∂μHE[m - 1] := by
  have hm : 0 < m := lt_of_lt_of_le hs hsm; have h1m : 1 ≤ m := hs.trans hsm
  have hpos_m := sphereArea_pos hm; have hpos_s := sphereArea_pos hs
  have hpos_1 : 0 < sphereArea 1 := sphereArea_pos one_pos
  let F : Grassmannian m 1 × Grassmannian m s → ℝ≥0∞ := fun p ↦
    ∫⁻ u in Metric.sphere (0 : p.1.toSubmodule) 1, ψ (u.val, p.2) ∂μHE[0]
  have hF_meas : Measurable F := by
    simpa [F] using measurable_lintegral_sphere_family (d := 1) one_pos measurable_fst
      (hψ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hinner_L : ∀ L : Grassmannian m s,
      ∫⁻ u in Metric.sphere (0 : L.toSubmodule) 1, ψ (u.val, L) ∂μHE[s - 1] =
        ENNReal.ofReal (sphereArea s / sphereArea 1) *
          ∫⁻ ℓ : Grassmannian.ContainedIn L.toSubmodule 1, F (ℓ.val, L)
            ∂Grassmannian.containedInProbMeasure L.toSubmodule 1 (hs.trans_eq L.finrank_eq.symm) :=
    fun L ↦ by
      let eL : EuclideanSpace ℝ (Fin s) ≃ₗᵢ[ℝ] L.toSubmodule :=
        ((stdOrthonormalBasis ℝ L.toSubmodule).reindex (finCongr L.finrank_eq)).repr.symm
      have hLHS_eL : ∫⁻ u in Metric.sphere (0 : L.toSubmodule) 1, ψ (u.val, L) ∂μHE[s - 1] =
          ∫⁻ u in Metric.sphere (0 : EuclideanSpace ℝ (Fin s)) 1, ψ ((eL u).val, L) ∂μHE[s -
              1] := by
        rw [← (sphere_isometry_measurePreserving (s - 1) eL).map_eq,
          lintegral_map (hψ.comp (measurable_subtypeVal.prodMk measurable_const))
            eL.continuous.measurable (f := fun u : L.toSubmodule ↦ ψ (u.val, L))]
      have hφL : Measurable fun u : EuclideanSpace ℝ (Fin s) ↦ ψ ((eL u).val, L) :=
        hψ.comp ((continuous_subtypeVal.comp eL.continuous).measurable.prodMk measurable_const)
      rw [hLHS_eL, ← lintegral_sphere_average_grassmannian one_pos hs hφL,
        Grassmannian.containedInProbMeasure_eq_map_embedContainedIn eL hs
          (hs.trans_eq L.finrank_eq.symm),
        lintegral_map (hF_meas.comp (measurable_subtypeVal.prodMk measurable_const))
          (Grassmannian.embedContainedIn eL).continuous.measurable
          (f := fun ℓ : Grassmannian.ContainedIn L.toSubmodule 1 ↦ F (ℓ.val, L))]
      congr 1; refine lintegral_congr fun W ↦ ?_
      dsimp only [F, Function.comp_apply]
      rw [← (sphere_isometry_measurePreserving 0 (embedSubmoduleEquiv eL W)).map_eq,
        lintegral_map (hψ.comp (measurable_subtypeVal.prodMk measurable_const))
          (embedSubmoduleEquiv eL W).continuous.measurable
          (f := fun u : (Grassmannian.embedContainedIn eL W).val.toSubmodule ↦ ψ (u.val, L))]
      exact lintegral_congr fun u ↦
        congrArg (fun z ↦ ψ (z, L)) (coe_embedSubmoduleEquiv eL W u).symm
  have houter_L :
      ∫⁻ L : Grassmannian m s,
        (∫⁻ u in Metric.sphere (0 : L.toSubmodule) 1, ψ (u.val, L) ∂μHE[s - 1])
        ∂Grassmannian.probMeasure m s hsm =
      ENNReal.ofReal (sphereArea s / sphereArea 1) *
        ∫⁻ ℓ : Grassmannian m 1,
          (∫⁻ L : Grassmannian.Containing ℓ.toSubmodule s, F (ℓ, L.val)
            ∂Grassmannian.containingProbMeasure ℓ.toSubmodule s (ℓ.finrank_eq.trans_le hs) hsm)
          ∂Grassmannian.probMeasure m 1 h1m := by
    simp_rw [hinner_L]
    have hm_in : Measurable fun L : Grassmannian m s ↦
        ∫⁻ ℓ : Grassmannian.ContainedIn L.toSubmodule 1, F (ℓ.val, L)
          ∂Grassmannian.containedInProbMeasure L.toSubmodule 1 (hs.trans_eq L.finrank_eq.symm) :=
      measurable_containedIn_lintegral hs hsm hF_meas
    rw [lintegral_const_mul _ hm_in, lintegral_flag_probMeasure_swap hs hsm hF_meas]
  let spanLine : EuclideanSpace ℝ (Fin m) → Grassmannian m 1 := fun u ↦
    if hu : u = 0 then Grassmannian.stdCoord m 1 h1m else ⟨ℝ ∙ u, finrank_span_singleton hu⟩
  have hspan_eq : ∀ {u : EuclideanSpace ℝ (Fin m)}, u ≠ 0 →
      (spanLine u).toSubmodule = ℝ ∙ u := fun hu ↦ by simp [spanLine, hu]
  have hspan_meas : Measurable spanLine := by
    let P : EuclideanSpace ℝ (Fin m) →
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) := fun u ↦
      (‖u‖ ^ 2)⁻¹ • (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ (EuclideanSpace ℝ (Fin m)))
        (ContinuousLinearMap.id ℝ ℝ) u).comp
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u))
    refine measurable_of_measurable_on_compl_singleton 0 ?_
    have hcomp_eq : ({x : EuclideanSpace ℝ (Fin m) | x ≠ 0}.domRestrict spanLine) =
        fun x ↦ (Grassmannian.homeomorphProjectionGrassmannian m 1).symm ⟨P x.val, by
          have hstar : (ℝ ∙ x.val).starProjection = P x.val := ContinuousLinearMap.ext fun w ↦ by
            rw [Submodule.starProjection_singleton]; simp [P, div_eq_inv_mul, smul_smul]
          exact hstar ▸ (Grassmannian.toProjectionGrassmannian
            ⟨ℝ ∙ x.val, finrank_span_singleton x.property⟩).property⟩ := funext fun x ↦ by
      apply (Grassmannian.homeomorphProjectionGrassmannian m 1).injective
      rw [Homeomorph.apply_symm_apply, Grassmannian.coe_homeomorphProjectionGrassmannian]
      refine Subtype.ext (ContinuousLinearMap.ext fun w ↦ ?_)
      change (spanLine x.val).toSubmodule.starProjection w = P x.val w
      rw [hspan_eq x.property, Submodule.starProjection_singleton]
      simp [P, div_eq_inv_mul, smul_smul]
    rw [hcomp_eq]
    have hP_meas : Measurable P := (measurable_norm.pow_const 2).inv.smul
      ((ContinuousLinearMap.continuous _).clm_comp (LinearIsometryEquiv.continuous _)).measurable
    exact (Grassmannian.homeomorphProjectionGrassmannian m 1).symm.continuous.measurable.comp
      (Measurable.subtype_mk (hP_meas.comp measurable_subtypeVal))
  have hinner_ell : ∀ ℓ : Grassmannian m 1,
      ∫⁻ L : Grassmannian.Containing ℓ.toSubmodule s, F (ℓ, L.val)
          ∂Grassmannian.containingProbMeasure ℓ.toSubmodule s (ℓ.finrank_eq.trans_le hs) hsm =
        ∫⁻ u in Metric.sphere (0 : ℓ.toSubmodule) 1,
          (∫⁻ L : Grassmannian.Containing (ℝ ∙ u.val) s, ψ (u.val, L.val)
            ∂Grassmannian.containingProbMeasure (ℝ ∙ u.val) s
              (le_trans (by simpa using finrank_span_le_card ({u.val} : Set _)) hs) hsm) ∂μHE[0] :=
    fun ℓ ↦ by
      let u₀ : ℓ.toSubmodule :=
        ((stdOrthonormalBasis ℝ ℓ.toSubmodule).reindex (finCongr ℓ.finrank_eq)).repr.symm
          (EuclideanSpace.single 0 1)
      have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀]
      have hsph_eq : Metric.sphere (0 : ℓ.toSubmodule) 1 = {u₀, -u₀} := by
        ext v; refine ⟨fun hv ↦ ?_, by rintro (rfl | rfl) <;> simp [hu₀_norm]⟩
        rw [Metric.mem_sphere, dist_zero_right] at hv
        obtain ⟨_, _, hw⟩ := finrank_eq_one_iff'.mp ℓ.finrank_eq
        obtain ⟨a, ha⟩ := hw u₀; obtain ⟨b, hb⟩ := hw v
        have ha0 : a ≠ 0 := fun h ↦ by
          subst h; rw [zero_smul] at ha; exact absurd (ha ▸ hu₀_norm) (by norm_num)
        have hc : (b / a) • u₀ = v := by rw [← ha, ← hb, smul_smul, div_mul_cancel₀ _ ha0]
        have hcs : |b / a| = 1 := by
          have hn : ‖(b / a) • u₀‖ = 1 := hc ▸ hv
          rwa [norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one] at hn
        rcases abs_eq zero_le_one |>.mp hcs with h1 | h1
        · left; rw [h1, one_smul] at hc; exact hc.symm
        · right; rw [h1, neg_one_smul] at hc; exact hc.symm
      have hne : u₀ ≠ -u₀ := fun h ↦ by
        have h2 : ‖(2 : ℝ) • u₀‖ = 0 := by
          rw [show (2 : ℝ) • u₀ = 0 from by
            calc (2 : ℝ) • u₀ = u₀ + u₀ := two_smul ℝ u₀
              _ = u₀ + -u₀ := by conv_rhs => rw [← h]
              _ = 0 := add_neg_cancel u₀, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu₀_norm, mul_one] at h2; norm_num at h2
      have hspan_u₀ : (ℝ ∙ u₀.val) = ℓ.toSubmodule := Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr u₀.property)
        (by rw [finrank_span_singleton
          (fun h ↦ by have : u₀ = 0 := Subtype.ext h; simp [this] at hu₀_norm), ℓ.finrank_eq])
      have hspan_neg : (ℝ ∙ (-u₀).val) = ℓ.toSubmodule := by
        have : (ℝ ∙ (-u₀).val) = ℝ ∙ u₀.val := by
          ext z; simp only [Submodule.mem_span_singleton, Submodule.coe_neg, smul_neg]
          exact ⟨fun ⟨a, ha⟩ ↦ ⟨-a, by simpa [neg_smul] using ha⟩,
            fun ⟨a, ha⟩ ↦ ⟨-a, by simpa [neg_smul] using ha⟩⟩
        rw [this, hspan_u₀]
      have hsph_int : ∀ g : ℓ.toSubmodule → ℝ≥0∞,
          (∫⁻ u in Metric.sphere (0 : ℓ.toSubmodule) 1, g u ∂μHE[0]) = g u₀ + g (-u₀) := fun g ↦ by
        rw [hsph_eq, Set.insert_eq, Measure.restrict_union (Set.disjoint_singleton.mpr hne)
          (measurableSet_singleton (-u₀)), lintegral_add_measure, lintegral_singleton,
          lintegral_singleton, Measure.euclideanHausdorffMeasure_zero,
          Measure.hausdorffMeasure_zero_singleton, Measure.hausdorffMeasure_zero_singleton,
          mul_one, mul_one]
      have hF_eval : ∀ L : Grassmannian.Containing ℓ.toSubmodule s,
          F (ℓ, L.val) = ψ (u₀.val, L.val) + ψ ((-u₀).val, L.val) :=
              fun L ↦ hsph_int (fun u ↦ ψ (u.val, L.val))
      rw [lintegral_congr hF_eval,
        lintegral_add_left (f :=
            fun a : Grassmannian.Containing ℓ.toSubmodule s ↦ ψ (u₀.val, a.val))
          (hψ.comp (measurable_const.prodMk measurable_subtypeVal)) (fun a ↦ ψ ((-u₀).val, a.val)),
        hsph_int]
      exact congrArg₂ HAdd.hAdd
        (lintegral_containing_congr hspan_u₀ _ _ hsm (fun L ↦ ψ (u₀.val, L))).symm
        (lintegral_containing_congr hspan_neg _ _ hsm (fun L ↦ ψ ((-u₀).val, L))).symm
  let G : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun u ↦
    ∫⁻ L : Grassmannian.Containing (ℝ ∙ u) s, ψ (u, L.val)
      ∂Grassmannian.containingProbMeasure (ℝ ∙ u) s
        (le_trans (by simpa using finrank_span_le_card ({u} : Set _)) hs) hsm
  have hG_meas : Measurable G := by
    let Φu : EuclideanSpace ℝ (Fin m) × Grassmannian m 1 × Grassmannian m s → ℝ≥0∞ :=
      fun q ↦ ψ (q.1, q.2.2)
    let φ' : EuclideanSpace ℝ (Fin m) × Grassmannian m 1 → ℝ≥0∞ := fun p ↦
      ∫⁻ L : Grassmannian.Containing p.2.toSubmodule s, Φu (p.1, p.2, L.val)
        ∂Grassmannian.containingProbMeasure p.2.toSubmodule s (p.2.finrank_eq.trans_le hs) hsm
    have hφ'_meas : Measurable φ' := measurable_containing_lintegral hs hsm
      (hψ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    refine measurable_of_measurable_on_compl_singleton 0 ?_
    have heq_nz : ({x : EuclideanSpace ℝ (Fin m) | x ≠ 0}.domRestrict G) =
        fun x ↦ φ' (x.val, spanLine x.val) := funext fun x ↦ by
      exact (lintegral_containing_congr (hspan_eq x.property) _ _ hsm (fun L ↦ ψ (x.val, L))).symm
    rw [heq_nz]
    exact hφ'_meas.comp (measurable_subtypeVal.prodMk (hspan_meas.comp measurable_subtypeVal))
  have hcomb :
      ∫⁻ ℓ : Grassmannian m 1,
        (∫⁻ L : Grassmannian.Containing ℓ.toSubmodule s, F (ℓ, L.val)
          ∂Grassmannian.containingProbMeasure ℓ.toSubmodule s (ℓ.finrank_eq.trans_le hs) hsm)
        ∂Grassmannian.probMeasure m 1 h1m =
      ENNReal.ofReal (sphereArea 1 / sphereArea m) *
        ∫⁻ u in Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, G u ∂μHE[m - 1] := by
    simp_rw [hinner_ell]; symm
    change ENNReal.ofReal (sphereArea 1 / sphereArea m) *
        ∫⁻ u in Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, G u ∂μHE[m - 1] = _
    rw [← lintegral_sphere_average_grassmannian one_pos h1m hG_meas, ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg hpos_1.le hpos_m.le),
      show (sphereArea 1 / sphereArea m) * (sphereArea m / sphereArea 1) = 1 by field_simp,
      ENNReal.ofReal_one, one_mul]; rfl
  rw [houter_L, hcomb, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hpos_s.le hpos_1.le),
    show (sphereArea s / sphereArea 1) * (sphereArea 1 / sphereArea m) =
      sphereArea s / sphereArea m by field_simp]

end Grassmannian

end EuclideanSpace

end
