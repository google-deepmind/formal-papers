module

public import PaperLib.Geometry.BlaschkePetkantschin.RelativeAffineGrassmannian
public import PaperLib.Geometry.BlaschkePetkantschin.SubspaceIntersection

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Relative Containing Affine Grassmannians and Iterated Disintegration

This module proves that the top-dimensional affine Grassmannian `AffineGrassmannian n n` is a
subsingleton whose invariant measure is the Dirac mass at
`mkOfPoint (Grassmannian.stdCoord n n le_rfl) 0`, defines the relative containing affine
Grassmannian `EuclideanSpace.AffineGrassmannian.Containing` ($A(E, p)$) together with its
compactness, homeomorphism `mkContainingEquiv` with `Grassmannian.Containing`, and intrinsic
invariant probability measure `containingMeasure` ($\mu_p^E$), and establishes the iterated flag
disintegration formula `lintegral_measure_containingMeasure` (Schneider–Weil 2008, Eq. 13.14 /
Eq. 7.3) under standard Lean axioms.

## Main declarations

- `EuclideanSpace.AffineGrassmannian.subsingleton_self`,
  `EuclideanSpace.AffineGrassmannian.measure_self_eq_dirac`
- `EuclideanSpace.AffineGrassmannian.Containing`,
  `EuclideanSpace.AffineGrassmannian.mem_containing_iff`,
  `EuclideanSpace.AffineGrassmannian.isClosed_setOf_subset`,
  `EuclideanSpace.AffineGrassmannian.instCompactSpaceContaining`,
  `EuclideanSpace.AffineGrassmannian.mkContainingEquiv`,
  `EuclideanSpace.AffineGrassmannian.coe_mkContainingEquiv`,
  `EuclideanSpace.AffineGrassmannian.directionGrassmannian_mkContainingEquiv`,
  `EuclideanSpace.AffineGrassmannian.coe_mkContainingEquiv_symm`,
  `EuclideanSpace.AffineGrassmannian.containingMeasure`,
  `EuclideanSpace.AffineGrassmannian.containingMeasure_def`,
  `EuclideanSpace.AffineGrassmannian.instIsProbabilityMeasureContainingMeasure`,
  `EuclideanSpace.AffineGrassmannian.lintegral_containingMeasure`,
  `EuclideanSpace.AffineGrassmannian.lintegral_measure_containingMeasure`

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

/-! ### 2. Relative Containing Affine Grassmannians and Iterated Disintegration -/

namespace AffineGrassmannian

section PrivateHelpers

private lemma finrank_orth_eq {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Module.finrank ℝ Wᗮ = n - Module.finrank ℝ W := by
  have h := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_euclideanSpace_fin] at h
  omega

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




private def comapSubtypeLinearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A K : Submodule ℝ E} (hA : A ≤ K) :
    A.comap K.subtype ≃ₗᵢ[ℝ] A :=
  { toFun := fun x ↦ ⟨(x : K), x.property⟩
    invFun := fun y ↦ ⟨⟨(y : E), hA y.property⟩, y.property⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    norm_map' := fun _ ↦ rfl }

private def submoduleMapLinearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (M : Submodule ℝ E) : M ≃ₗᵢ[ℝ] M.map U.toLinearMap :=
  ⟨LinearEquiv.submoduleMap U.toLinearEquiv M, fun x ↦ U.norm_map x.val⟩

private lemma map_orthogonal_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (W : Submodule ℝ E) : (W.map U.toLinearMap)ᗮ = Wᗮ.map U.toLinearMap := by
  ext y; simp only [Submodule.mem_orthogonal, Submodule.mem_map]
  refine ⟨fun hy ↦ ⟨U.symm y, fun w hw ↦ ?_, U.apply_symm_apply y⟩, ?_⟩
  · rw [← U.inner_map_map w (U.symm y), U.apply_symm_apply]; exact hy (U w) ⟨w, hw, rfl⟩
  · rintro ⟨x, hx, rfl⟩ _ ⟨w, hw, rfl⟩
    change ⟪U w, U x⟫_ℝ = 0; rw [U.inner_map_map]; exact hx w hw

private lemma lintegral_containingProbMeasure_congr {n p : ℕ}
    {M₁ M₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hM : M₁ = M₂)
    (h₁ : Module.finrank ℝ M₁ ≤ p) (h₂ : Module.finrank ℝ M₂ ≤ p) (hp : p ≤ n)
    (f : Grassmannian n p → ℝ≥0∞) :
    (∫⁻ L : Grassmannian.Containing M₁ p, f L.val
        ∂Grassmannian.containingProbMeasure M₁ p h₁ hp) =
      ∫⁻ L : Grassmannian.Containing M₂ p, f L.val
        ∂Grassmannian.containingProbMeasure M₂ p h₂ hp := by
  subst hM; rfl

private lemma measurable_orthSlice_prob {n a b : ℕ} (ha : a ≤ n)
    (κ : Grassmannian n a → Measure (Grassmannian n b))
    [∀ M, IsProbabilityMeasure (κ M)]
    (hact : ∀ (Q : Matrix.orthogonalGroup (Fin n) ℝ) (M : Grassmannian n a),
      κ (Grassmannian.orthAct Q M) = (κ M).map (Grassmannian.orthAct Q)) :
    Measurable κ := by
  let M₀ := Grassmannian.stdCoord n a ha
  have hquot : Topology.IsQuotientMap
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ Grassmannian.orthAct Q M₀) := by
    have hc : Continuous fun Q ↦ Grassmannian.orthAct Q M₀ :=
      (Grassmannian.continuous_orthAct n a).comp (continuous_id.prodMk continuous_const)
    exact hc.isClosedMap.isQuotientMap hc fun M ↦ Grassmannian.exists_orthAct_eq M₀ M
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    rfl isPiSystem_isOpen fun U hU ↦ ?_
  by_cases hU_univ : U = Set.univ
  · subst hU_univ; simp
  have hUc_ne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hU_univ
  let g : ℕ → Grassmannian n b → ℝ≥0∞ :=
    fun k L ↦ ENNReal.ofReal (min 1 ((k : ℝ) * Metric.infDist L Uᶜ))
  have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k ↦ ENNReal.continuous_ofReal.comp
    (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ)))
  have hg_mono : Monotone g := fun _ _ hij L ↦ ENNReal.ofReal_le_ofReal
    (min_le_min_left 1 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) Metric.infDist_nonneg))
  have hg_sup : ∀ L : Grassmannian n b, (⨆ k : ℕ, g k L) = U.indicator 1 L := fun L ↦ by
    by_cases hL : L ∈ U
    · have hd_pos : 0 < Metric.infDist L Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp fun hc ↦ hc hL
      rw [Set.indicator_of_mem hL, Pi.one_apply]
      refine le_antisymm (iSup_le fun _ ↦
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one) ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (Metric.infDist L Uᶜ)⁻¹
      exact le_iSup_of_le k (by
        dsimp only [g]
        rw [min_eq_left ((inv_mul_cancel₀ hd_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_right hk hd_pos.le)), ENNReal.ofReal_one])
    · simp [g, Set.indicator_of_notMem hL, Metric.infDist_zero_of_mem (show L ∈ Uᶜ from hL)]
  have heq : (fun M : Grassmannian n a ↦ κ M U) =
      fun M ↦ ⨆ k : ℕ, ∫⁻ L, g k L ∂κ M := by
    funext M; rw [← lintegral_iSup (fun k ↦ (hg_cont k).measurable) hg_mono]; simp_rw [hg_sup]
    exact (lintegral_indicator_one hU.measurableSet).symm
  rw [heq]; refine Measurable.iSup fun k ↦ Continuous.measurable (hquot.continuous_iff.mpr ?_)
  have hpull : ((fun M : Grassmannian n a ↦ ∫⁻ L, g k L ∂κ M) ∘
      fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ Grassmannian.orthAct Q M₀) =
      fun Q ↦ ∫⁻ L, g k (Grassmannian.orthAct Q L) ∂κ M₀ := funext fun Q ↦ by
    have hmQ : Measurable (Grassmannian.orthAct Q : Grassmannian n b → Grassmannian n b) :=
      ((Grassmannian.continuous_orthAct n b).comp
        (continuous_const.prodMk continuous_id)).measurable
    rw [Function.comp_apply, hact Q M₀, lintegral_map (hg_cont k).measurable hmQ]
  rw [hpull, continuous_iff_continuousAt]; intro Q₀
  exact tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Filter.Eventually.of_forall fun Q ↦ (hg_cont k).measurable.comp
      ((Grassmannian.continuous_orthAct n b).comp
        (continuous_const.prodMk continuous_id)).measurable)
    (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one)
    (by simp) (Filter.Eventually.of_forall fun _ ↦
      ((hg_cont k).comp ((Grassmannian.continuous_orthAct n b).comp
        (continuous_id.prodMk continuous_const))).continuousAt)

private def containingSliceMeasure (n γ p : ℕ) (hγp : γ ≤ p) (hp : p ≤ n)
    (M : Grassmannian n γ) : Measure (Grassmannian n p) :=
  (Grassmannian.containingProbMeasure M.toSubmodule p (M.finrank_eq.trans_le hγp) hp).map
    Subtype.val

private instance instIsProbabilityMeasureContainingSliceMeasure (n γ p : ℕ) (hγp : γ ≤ p)
    (hp : p ≤ n) (M : Grassmannian n γ) :
    IsProbabilityMeasure (containingSliceMeasure n γ p hγp hp M) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).2 inferInstance

private lemma containingSliceMeasure_orthAct {n γ p : ℕ} (hγp : γ ≤ p) (hp : p ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (M : Grassmannian n γ) :
    containingSliceMeasure n γ p hγp hp (Grassmannian.orthAct Q M) =
      (containingSliceMeasure n γ p hγp hp M).map (Grassmannian.orthAct Q) := by
  let U := MeasureTheory.orthToLinearIsometryEquiv Q
  have hMp : Module.finrank ℝ M.toSubmodule ≤ p := M.finrank_eq.trans_le hγp
  have hQMp : Module.finrank ℝ (M.toSubmodule.map U.toLinearMap) ≤ p := by
    rw [LinearEquiv.finrank_map_eq, M.finrank_eq]; exact hγp
  have hcomm : (Subtype.val :
      Grassmannian.Containing (M.toSubmodule.map U.toLinearMap) p → Grassmannian n p) ∘
      Grassmannian.mapContaining U = Grassmannian.orthAct Q ∘ Subtype.val :=
    funext fun L ↦ Grassmannian.coe_mapContaining U L
  have hcongr : ∀ (S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (hS : S = M.toSubmodule.map U.toLinearMap) (hSp : Module.finrank ℝ S ≤ p),
      (Grassmannian.containingProbMeasure S p hSp hp).map Subtype.val =
        (Grassmannian.containingProbMeasure (M.toSubmodule.map U.toLinearMap) p hQMp hp).map
          Subtype.val := by rintro _ rfl _; rfl
  have hmQ : Measurable (Grassmannian.orthAct Q : Grassmannian n p → Grassmannian n p) :=
    ((Grassmannian.continuous_orthAct n p).comp (continuous_const.prodMk continuous_id)).measurable
  rw [containingSliceMeasure, containingSliceMeasure,
    hcongr _ (Grassmannian.toSubmodule_orthAct Q M) _,
    ← (Grassmannian.measurePreserving_mapContaining U hMp hQMp hp).map_eq,
    Measure.map_map measurable_subtypeVal (by fun_prop), hcomm,
    ← Measure.map_map hmQ measurable_subtypeVal]

private lemma measurable_containingProbMeasure_lintegral {α : Type} [MeasurableSpace α]
    {n γ p : ℕ} (hγp : γ ≤ p) (hp : p ≤ n) {w : α → Grassmannian n γ} (hw : Measurable w)
    {Φ : α × Grassmannian n p → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun a : α ↦
      ∫⁻ L : Grassmannian.Containing (w a).toSubmodule p, Φ (a, L.val)
        ∂Grassmannian.containingProbMeasure (w a).toSubmodule p
          ((w a).finrank_eq.trans_le hγp) hp := by
  let κ : ProbabilityTheory.Kernel (Grassmannian n γ) (Grassmannian n p) :=
    ⟨containingSliceMeasure n γ p hγp hp,
      measurable_orthSlice_prob (hγp.trans hp) _ (containingSliceMeasure_orthAct hγp hp)⟩
  have hker : ProbabilityTheory.IsMarkovKernel (κ.comap w hw) :=
    ⟨fun _ ↦ by dsimp [κ, ProbabilityTheory.Kernel.comap]; infer_instance⟩
  have heq : (fun a : α ↦
      ∫⁻ L : Grassmannian.Containing (w a).toSubmodule p, Φ (a, L.val)
        ∂Grassmannian.containingProbMeasure (w a).toSubmodule p
          ((w a).finrank_eq.trans_le hγp) hp) =
      fun a ↦ ∫⁻ b : Grassmannian n p, Φ (a, b) ∂(κ.comap w hw) a := funext fun a ↦ by
    dsimp only [ProbabilityTheory.Kernel.comap_apply, κ, containingSliceMeasure]
    exact (lintegral_map (hΦ.comp (measurable_const.prodMk measurable_id))
      measurable_subtypeVal).symm
  rw [heq]
  exact Measurable.lintegral_kernel_prod_right' (κ := κ.comap w hw) hΦ

private def containedInSliceMeasure (n p γ : ℕ) (hγ : γ ≤ p) (L : Grassmannian n p) :
    Measure (Grassmannian n γ) :=
  (Grassmannian.containedInProbMeasure L.toSubmodule γ (hγ.trans_eq L.finrank_eq.symm)).map
    Subtype.val

private instance instIsProbabilityMeasureContainedInSliceMeasure (n p γ : ℕ) (hγ : γ ≤ p)
    (L : Grassmannian n p) :
    IsProbabilityMeasure (containedInSliceMeasure n p γ hγ L) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).2 inferInstance

private lemma containedInSliceMeasure_orthAct {n p γ : ℕ} (hγ : γ ≤ p)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (L : Grassmannian n p) :
    containedInSliceMeasure n p γ hγ (Grassmannian.orthAct Q L) =
      (containedInSliceMeasure n p γ hγ L).map (Grassmannian.orthAct Q) := by
  let U := MeasureTheory.orthToLinearIsometryEquiv Q
  have hγL : γ ≤ Module.finrank ℝ L.toSubmodule := hγ.trans_eq L.finrank_eq.symm
  have hγQL : γ ≤ Module.finrank ℝ (L.toSubmodule.map U.toLinearMap) := by
    rw [LinearEquiv.finrank_map_eq, L.finrank_eq]; exact hγ
  have hcomm : (Subtype.val :
      Grassmannian.ContainedIn (L.toSubmodule.map U.toLinearMap) γ → Grassmannian n γ) ∘
      Grassmannian.mapContainedIn U = Grassmannian.orthAct Q ∘ Subtype.val :=
    funext fun M ↦ Grassmannian.coe_mapContainedIn U M
  have hcongr : ∀ (S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (hS : S = L.toSubmodule.map U.toLinearMap) (hSγ : γ ≤ Module.finrank ℝ S),
      (Grassmannian.containedInProbMeasure S γ hSγ).map Subtype.val =
        (Grassmannian.containedInProbMeasure (L.toSubmodule.map U.toLinearMap) γ hγQL).map
          Subtype.val := by rintro _ rfl _; rfl
  have hmQ : Measurable (Grassmannian.orthAct Q : Grassmannian n γ → Grassmannian n γ) :=
    ((Grassmannian.continuous_orthAct n γ).comp (continuous_const.prodMk continuous_id)).measurable
  rw [containedInSliceMeasure, containedInSliceMeasure,
    hcongr _ (Grassmannian.toSubmodule_orthAct Q L) _,
    ← (Grassmannian.measurePreserving_mapContainedIn U hγL hγQL).map_eq,
    Measure.map_map measurable_subtypeVal (by fun_prop), hcomm,
    ← Measure.map_map hmQ measurable_subtypeVal]

private lemma measurable_containedInProbMeasure_lintegral {α : Type} [MeasurableSpace α]
    {n p γ : ℕ} (hγ : γ ≤ p) (hp : p ≤ n) {w : α → Grassmannian n p} (hw : Measurable w)
    {Φ : α × Grassmannian n γ → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun a : α ↦
      ∫⁻ M : Grassmannian.ContainedIn (w a).toSubmodule γ, Φ (a, M.val)
        ∂Grassmannian.containedInProbMeasure (w a).toSubmodule γ
          (hγ.trans_eq (w a).finrank_eq.symm) := by
  let κ : ProbabilityTheory.Kernel (Grassmannian n p) (Grassmannian n γ) :=
    ⟨containedInSliceMeasure n p γ hγ,
      measurable_orthSlice_prob hp _ (containedInSliceMeasure_orthAct hγ)⟩
  have hker : ProbabilityTheory.IsMarkovKernel (κ.comap w hw) :=
    ⟨fun _ ↦ by dsimp [κ, ProbabilityTheory.Kernel.comap]; infer_instance⟩
  have heq : (fun a : α ↦
      ∫⁻ M : Grassmannian.ContainedIn (w a).toSubmodule γ, Φ (a, M.val)
        ∂Grassmannian.containedInProbMeasure (w a).toSubmodule γ
          (hγ.trans_eq (w a).finrank_eq.symm)) =
      fun a ↦ ∫⁻ b : Grassmannian n γ, Φ (a, b) ∂(κ.comap w hw) a := funext fun a ↦ by
    dsimp only [ProbabilityTheory.Kernel.comap_apply, κ, containedInSliceMeasure]
    exact (lintegral_map (hΦ.comp (measurable_const.prodMk measurable_id))
      measurable_subtypeVal).symm
  rw [heq]
  exact Measurable.lintegral_kernel_prod_right' (κ := κ.comap w hw) hΦ

private lemma starProjection_inf_orth_eq_sub {n : ℕ}
    {M L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hML : M ≤ L) :
    (L ⊓ Mᗮ).starProjection = L.starProjection - M.starProjection := by
  refine ContinuousLinearMap.ext fun x ↦ Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨L.sub_mem (Submodule.starProjection_apply_mem L x)
      (hML (Submodule.starProjection_apply_mem M x)),
      (Submodule.mem_orthogonal M _).mpr fun v hv ↦ ?_⟩ fun z hz ↦ ?_
  · have h1 : ⟪L.starProjection x, v⟫_ℝ = ⟪x, v⟫_ℝ := by
      have h0 := (Submodule.mem_orthogonal L _).mp
        (Submodule.sub_starProjection_mem_orthogonal x) v (hML hv)
      rw [real_inner_comm, inner_sub_left] at h0; exact (sub_eq_zero.mp h0).symm
    have h2 : ⟪M.starProjection x, v⟫_ℝ = ⟪x, v⟫_ℝ := by
      have h0 := (Submodule.mem_orthogonal M _).mp
        (Submodule.sub_starProjection_mem_orthogonal x) v hv
      rw [real_inner_comm, inner_sub_left] at h0; exact (sub_eq_zero.mp h0).symm
    rw [sub_apply, real_inner_comm, inner_sub_left, h1, h2, sub_self]
  · have hsub : x - (L.starProjection x - M.starProjection x) =
        (x - L.starProjection x) + M.starProjection x := by abel
    rw [sub_apply, hsub, inner_add_left]
    have hA : ⟪x - L.starProjection x, z⟫_ℝ = 0 :=
      real_inner_comm z _ ▸
        (Submodule.mem_orthogonal L _).mp (Submodule.sub_starProjection_mem_orthogonal x) z hz.1
    have hB : ⟪M.starProjection x, z⟫_ℝ = 0 :=
      real_inner_comm z _ ▸
        (Submodule.mem_orthogonal M _).mp hz.2 _ (Submodule.starProjection_apply_mem M x)
    rw [hA, hB, add_zero]

private lemma finrank_inf_orth_eq_sub {n γ p : ℕ} {M : Grassmannian n γ}
    {L : Grassmannian n p} (hML : M.toSubmodule ≤ L.toSubmodule) :
    Module.finrank ℝ ↥(L.toSubmodule ⊓ M.toSubmoduleᗮ) = p - γ := by
  have hsup : L.toSubmodule ⊔ M.toSubmoduleᗮ = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]; intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have h1 : x ∈ L.toSubmoduleᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun y hy ↦ hx y (Submodule.mem_sup_left hy)
    have h2 : x ∈ M.toSubmodule := (Submodule.orthogonal_orthogonal M.toSubmodule) ▸
      (Submodule.mem_orthogonal _ _).mpr fun y hy ↦ hx y (Submodule.mem_sup_right hy)
    exact (Submodule.mem_bot ℝ).mpr
      (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp h1 x (hML h2)))
  have hγp : γ ≤ p := by simpa [M.finrank_eq, L.finrank_eq] using Submodule.finrank_mono hML
  have hγn : γ ≤ n := M.le_dim
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq L.toSubmodule M.toSubmoduleᗮ
  rw [hsup, finrank_top, finrank_euclideanSpace_fin, L.finrank_eq, finrank_orth_eq,
    M.finrank_eq] at hadd
  omega

private noncomputable def orthComplementInFlag {n γ p : ℕ} (hγp : γ ≤ p) (hp : p ≤ n)
    (q : Grassmannian n γ × Grassmannian n p) : Grassmannian n (p - γ) :=
  let _ := Classical.propDecidable (q.1.toSubmodule ≤ q.2.toSubmodule)
  if hq : q.1.toSubmodule ≤ q.2.toSubmodule then
    ⟨q.2.toSubmodule ⊓ q.1.toSubmoduleᗮ, finrank_inf_orth_eq_sub hq⟩
  else Grassmannian.stdCoord n (p - γ) (by omega)

private lemma orthComplementInFlag_of_le {n γ p : ℕ} (hγp : γ ≤ p) (hp : p ≤ n)
    {M : Grassmannian n γ} {L : Grassmannian n p} (hq : M.toSubmodule ≤ L.toSubmodule) :
    orthComplementInFlag hγp hp (M, L) =
      ⟨L.toSubmodule ⊓ M.toSubmoduleᗮ, finrank_inf_orth_eq_sub hq⟩ := by
  let _ := Classical.propDecidable (M.toSubmodule ≤ L.toSubmodule)
  dsimp only [orthComplementInFlag]; exact dite_eq_left hq

private lemma measurable_orthComplementInFlag {n γ p : ℕ} (hγp : γ ≤ p) (hp : p ≤ n) :
    Measurable (orthComplementInFlag (n := n) (γ := γ) (p := p) hγp hp) := by
  let S : Set (Grassmannian n γ × Grassmannian n p) := {q | q.1.toSubmodule ≤ q.2.toSubmodule}
  have hS_closed : IsClosed S := by
    have heq : S = {q : Grassmannian n γ × Grassmannian n p |
        q.2.starProjection.comp q.1.starProjection = q.1.starProjection} := by
      ext q; simp only [S, Set.mem_ofPred_eq]; constructor
      · intro hle; refine ContinuousLinearMap.ext fun x ↦ Submodule.starProjection_eq_self_iff.mpr
          (hle (by
            rw [Grassmannian.starProjection_def]
            exact Submodule.starProjection_apply_mem _ x))
      · intro hcomp x hx
        have hx1 : q.1.starProjection x = x := by
          rw [Grassmannian.starProjection_def]; exact Submodule.starProjection_eq_self_iff.mpr hx
        have hx2 : q.2.starProjection x = x := by
          simpa [hx1] using congrArg
            (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ T x) hcomp
        rw [← hx2, Grassmannian.starProjection_def]; exact Submodule.starProjection_apply_mem _ x
    rw [heq]
    exact isClosed_eq
      (Continuous.clm_comp ((Grassmannian.continuous_starProjection n p).comp continuous_snd)
        ((Grassmannian.continuous_starProjection n γ).comp continuous_fst))
      ((Grassmannian.continuous_starProjection n γ).comp continuous_fst)
  let P_sub : Grassmannian n γ × Grassmannian n p →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun q ↦ q.2.starProjection - q.1.starProjection
  let f_on : S → Grassmannian n (p - γ) := fun q ↦
    (Grassmannian.homeomorphProjectionGrassmannian n (p - γ)).symm ⟨P_sub q.val, by
      change P_sub q.val ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (p - γ)
      rw [show P_sub q.val = (q.val.2.toSubmodule ⊓ q.val.1.toSubmoduleᗮ).starProjection from
        (starProjection_inf_orth_eq_sub q.property).symm]
      exact (Grassmannian.toProjectionGrassmannian
        ⟨q.val.2.toSubmodule ⊓ q.val.1.toSubmoduleᗮ, finrank_inf_orth_eq_sub q.property⟩).property⟩
  have hf_on_cont : Continuous f_on :=
    (Grassmannian.homeomorphProjectionGrassmannian n (p - γ)).symm.continuous.comp
      ((((((Grassmannian.continuous_starProjection n p).comp continuous_snd).sub
        ((Grassmannian.continuous_starProjection n γ).comp continuous_fst)).comp
          continuous_subtypeVal).subtype_mk _))
  intro s hs; classical
  have hpre : orthComplementInFlag (n := n) (γ := γ) (p := p) hγp hp ⁻¹' s =
      (Subtype.val '' (f_on ⁻¹' s)) ∪ ((Sᶜ : Set _) ∩
        if Grassmannian.stdCoord n (p - γ) (by omega) ∈ s then Set.univ else ∅) := by
    ext q; simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_inter_iff,
      Set.mem_compl_iff, Subtype.exists]
    by_cases hq : q ∈ S
    · have hf_eq : f_on ⟨q, hq⟩ = orthComplementInFlag hγp hp q := by
        rw [orthComplementInFlag_of_le hγp hp hq]
        apply (Grassmannian.homeomorphProjectionGrassmannian n (p - γ)).injective
        rw [Homeomorph.apply_symm_apply, Grassmannian.coe_homeomorphProjectionGrassmannian]
        exact Subtype.ext (starProjection_inf_orth_eq_sub hq).symm
      rw [← hf_eq]; simp [hq]
    · have hnot : orthComplementInFlag hγp hp q = Grassmannian.stdCoord n (p - γ) (by omega) := by
        let _ := Classical.propDecidable (q.1.toSubmodule ≤ q.2.toSubmodule)
        dsimp only [orthComplementInFlag]; exact dite_eq_right hq
      rw [hnot]; split_ifs with hs0 <;> simp [hq, hs0]
  rw [hpre]
  refine MeasurableSet.union ?_ (hS_closed.measurableSet.compl.inter (by split_ifs <;> simp))
  exact (MeasurableEmbedding.subtypeVal hS_closed.measurableSet).measurableSet_image.mpr
    (hf_on_cont.measurable hs)

end PrivateHelpers

section ContainingMeasure

/-- Top-dimensional affine Grassmannian `AffineGrassmannian n n` is a subsingleton (`{⊤}`). -/
theorem subsingleton_self (n : ℕ) : Subsingleton (AffineGrassmannian n n) := by
  refine ⟨fun E₁ E₂ ↦ SetLike.coe_injective ?_⟩
  have huniv : ∀ E : AffineGrassmannian n n,
      (E : Set (EuclideanSpace ℝ (Fin n))) = Set.univ := fun E ↦ by
    have htop : E.toAffineSubspace.direction = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [E.finrank_direction, finrank_euclideanSpace_fin])
    obtain ⟨x, hx⟩ := E.nonempty
    refine Set.eq_univ_of_forall fun y ↦ ?_
    have hy : y -ᵥ x ∈ E.toAffineSubspace.direction := htop ▸ Submodule.mem_top
    simpa using AffineSubspace.vadd_mem_of_mem_direction hy hx
  rw [huniv E₁, huniv E₂]

private lemma volume_orth_eq_one_of_finrank_eq {n : ℕ} (L : Grassmannian n n) :
    (volume : Measure L.toSubmoduleᗮ) Set.univ = 1 := by
  have h0 : Module.finrank ℝ L.toSubmoduleᗮ = 0 := by
    rw [finrank_orth_eq, L.finrank_eq, Nat.sub_self]
  let e : EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] L.toSubmoduleᗮ :=
    ((stdOrthonormalBasis ℝ L.toSubmoduleᗮ).reindex (finCongr h0)).repr.symm
  have hmp : MeasurePreserving (WithLp.ofLp ∘ e.symm)
      (volume : Measure L.toSubmoduleᗮ) (volume : Measure (Fin 0 → ℝ)) :=
    (PiLp.volume_preserving_ofLp (Fin 0)).comp e.symm.measurePreserving
  have hpre := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
  have hvol0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_of_empty, Measure.dirac_apply' _ MeasurableSet.univ]
    simp
  rw [Set.preimage_univ, hvol0] at hpre
  exact hpre

/-- At top dimension `n`, `measure n n le_rfl` is the Dirac mass at
`mkOfPoint (Grassmannian.stdCoord n n le_rfl) 0`. -/
theorem measure_self_eq_dirac (n : ℕ) :
    measure n n le_rfl = Measure.dirac (mkOfPoint (Grassmannian.stdCoord n n le_rfl) 0) := by
  have huniv : measure n n le_rfl Set.univ = 1 := by
    rw [← lintegral_one, lintegral_measure le_rfl measurable_const]
    have hinner : ∀ L : Grassmannian n n,
        (∫⁻ _ : L.toSubmoduleᗮ, (1 : ℝ≥0∞) ∂volume) = 1 := fun L ↦ by
      rw [lintegral_one, volume_orth_eq_one_of_finrank_eq L]
    simp_rw [hinner, lintegral_one, measure_univ]
  ext s hs
  let _ : Subsingleton (AffineGrassmannian n n) := subsingleton_self n
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨E, hE⟩
  · simp
  · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun F ↦ Subsingleton.elim F E ▸ hE
    subst hs_univ
    rw [huniv, Measure.dirac_apply' _ MeasurableSet.univ]
    simp

/-- Relative containing affine Grassmannian
$A(E, p) = \{F \in A(n, p) : E \subseteq F\}$. -/
abbrev Containing {n γ : ℕ} (E : AffineGrassmannian n γ) (p : ℕ) : Type :=
  {F : AffineGrassmannian n p //
    (E : Set (EuclideanSpace ℝ (Fin n))) ⊆ (F : Set (EuclideanSpace ℝ (Fin n)))}

/-- Membership criterion for `E ⊆ F` in `AffineGrassmannian`. -/
theorem mem_containing_iff {n γ p : ℕ} (E : AffineGrassmannian n γ)
    (F : AffineGrassmannian n p) :
    (E : Set (EuclideanSpace ℝ (Fin n))) ⊆ (F : Set (EuclideanSpace ℝ (Fin n))) ↔
      E.directionGrassmannian.toSubmodule ≤ F.directionGrassmannian.toSubmodule ∧
        E.orthBasepoint ∈ F := by
  rw [toSubmodule_directionGrassmannian, toSubmodule_directionGrassmannian]
  refine ⟨fun hsub ↦ ⟨fun w hw ↦ ?_, hsub E.orthBasepoint_mem⟩, fun ⟨hdir, hpt⟩ y hy ↦ ?_⟩
  · simpa [vadd_eq_add] using AffineSubspace.vsub_mem_direction
      (hsub (AffineSubspace.vadd_mem_of_mem_direction hw E.orthBasepoint_mem))
      (hsub E.orthBasepoint_mem)
  · simpa [vsub_eq_sub] using AffineSubspace.vadd_mem_of_mem_direction
      (hdir (AffineSubspace.vsub_mem_direction hy E.orthBasepoint_mem)) hpt

/-- `{F : AffineGrassmannian n p | (E : Set _) ⊆ (F : Set _)}` is closed in
`AffineGrassmannian n p`. -/
theorem isClosed_setOf_subset {n γ : ℕ} (E : AffineGrassmannian n γ) (p : ℕ) :
    IsClosed {F : AffineGrassmannian n p |
      (E : Set (EuclideanSpace ℝ (Fin n))) ⊆ (F : Set (EuclideanSpace ℝ (Fin n)))} := by
  have hmem : ∀ F : AffineGrassmannian n p,
      E.orthBasepoint ∈ F ↔
        F.directionGrassmannian.starProjection E.orthBasepoint =
          E.orthBasepoint - F.orthBasepoint := fun F ↦ by
    have h0 : F.directionGrassmannian.starProjection F.orthBasepoint = 0 := by
      rw [Grassmannian.starProjection_def, toSubmodule_directionGrassmannian,
        Submodule.starProjection_apply_eq_zero_iff]
      exact F.orthBasepoint_mem_orthogonal
    conv_lhs => rw [← mkOfPoint_directionGrassmannian_orthBasepoint F]
    rw [mem_mkOfPoint_iff, ← Grassmannian.mem_toSubmodule,
      ← Submodule.starProjection_eq_self_iff, ← Grassmannian.starProjection_def, map_sub, h0,
      sub_zero]
  have heq : {F : AffineGrassmannian n p |
        (E : Set (EuclideanSpace ℝ (Fin n))) ⊆ (F : Set (EuclideanSpace ℝ (Fin n)))} =
      (directionGrassmannian ⁻¹'
        {L : Grassmannian n p | E.directionGrassmannian.toSubmodule ≤ L.toSubmodule}) ∩
      {F : AffineGrassmannian n p |
        F.directionGrassmannian.starProjection E.orthBasepoint =
          E.orthBasepoint - F.orthBasepoint} := by
    ext F; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [mem_containing_iff, hmem F]
  rw [heq]
  refine
    ((Grassmannian.isClosed_setOf_le_toSubmodule E.directionGrassmannian.toSubmodule p).preimage
      (continuous_directionGrassmannian n p)).inter (isClosed_eq ?_ ?_)
  · exact ((Grassmannian.continuous_starProjection n p).comp
      (continuous_directionGrassmannian n p)).clm_apply continuous_const
  · exact continuous_const.sub (continuous_orthBasepoint n p)

/-- Canonical homeomorphism `Grassmannian.Containing E.directionGrassmannian.toSubmodule p ≃ₜ
AffineGrassmannian.Containing E p` sending `L ↦ mkOfPoint L.1 E.orthBasepoint`. -/
def mkContainingEquiv {n γ p : ℕ} (E : AffineGrassmannian n γ) :
    Grassmannian.Containing E.directionGrassmannian.toSubmodule p ≃ₜ
      AffineGrassmannian.Containing E p where
  toFun L := ⟨mkOfPoint L.val E.orthBasepoint, (mem_containing_iff E _).mpr
    ⟨by simpa using L.property, self_mem_mkOfPoint L.val E.orthBasepoint⟩⟩
  invFun F := ⟨F.val.directionGrassmannian, ((mem_containing_iff E F.val).mp F.property).1⟩
  left_inv L := Subtype.ext (directionGrassmannian_mkOfPoint L.val E.orthBasepoint)
  right_inv F := Subtype.ext <| by
    have hmem : E.orthBasepoint ∈ F.val := ((mem_containing_iff E F.val).mp F.property).2
    conv_rhs => rw [← mkOfPoint_directionGrassmannian_orthBasepoint F.val]
    rw [mkOfPoint_eq_iff]
    refine ⟨rfl, ?_⟩
    dsimp only
    rw [toSubmodule_directionGrassmannian F.val, orthBasepoint_eq_starProjection_of_mem hmem]
    exact (Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)).symm
  continuous_toFun :=
    ((continuous_mkOfPoint n p).comp
      (continuous_subtypeVal.prodMk continuous_const)).subtype_mk _
  continuous_invFun :=
    ((continuous_directionGrassmannian n p).comp continuous_subtypeVal).subtype_mk _

/-- Underlying affine subspace of `mkContainingEquiv E L`. -/
@[simp, grind =] theorem coe_mkContainingEquiv {n γ p : ℕ} (E : AffineGrassmannian n γ)
    (L : Grassmannian.Containing E.directionGrassmannian.toSubmodule p) :
    (mkContainingEquiv E L).val = mkOfPoint L.val E.orthBasepoint := by
  unfold mkContainingEquiv; rfl

/-- Direction Grassmannian of `mkContainingEquiv E L`. -/
@[grind =] theorem directionGrassmannian_mkContainingEquiv {n γ p : ℕ}
    (E : AffineGrassmannian n γ)
    (L : Grassmannian.Containing E.directionGrassmannian.toSubmodule p) :
    (mkContainingEquiv E L).val.directionGrassmannian = L.val :=
  directionGrassmannian_mkOfPoint L.val E.orthBasepoint

/-- Underlying linear subspace of `(mkContainingEquiv E).symm F`. -/
@[simp, grind =] theorem coe_mkContainingEquiv_symm {n γ p : ℕ}
    (E : AffineGrassmannian n γ) (F : Containing E p) :
    ((mkContainingEquiv E).symm F).val = F.val.directionGrassmannian := by
  unfold mkContainingEquiv; rfl

/-- `Containing E p` is compact. -/
instance instCompactSpaceContaining {n γ : ℕ} (E : AffineGrassmannian n γ) (p : ℕ) :
    CompactSpace (Containing E p) :=
  (mkContainingEquiv E).compactSpace

/-- Canonical invariant probability measure $\mu_p^E$ on `Containing E p`. -/
def containingMeasure {n γ : ℕ} (E : AffineGrassmannian n γ) (p : ℕ)
    (hγp : γ ≤ p) (hp : p ≤ n) : Measure (Containing E p) :=
  (Grassmannian.containingProbMeasure E.directionGrassmannian.toSubmodule p
    (E.directionGrassmannian.finrank_eq.trans_le hγp) hp).map (mkContainingEquiv E)

/-- Definitional unfolding of `AffineGrassmannian.containingMeasure`. -/
theorem containingMeasure_def {n γ : ℕ} (E : AffineGrassmannian n γ) (p : ℕ)
    (hγp : γ ≤ p) (hp : p ≤ n) :
    containingMeasure E p hγp hp =
      (Grassmannian.containingProbMeasure E.directionGrassmannian.toSubmodule p
        (E.directionGrassmannian.finrank_eq.trans_le hγp) hp).map (mkContainingEquiv E) := by
  simp [containingMeasure]

/-- `containingMeasure E p hγp hp` is a probability measure. -/
instance instIsProbabilityMeasureContainingMeasure {n γ : ℕ} (E : AffineGrassmannian n γ)
    (p : ℕ) (hγp : γ ≤ p) (hp : p ≤ n) :
    IsProbabilityMeasure (containingMeasure E p hγp hp) :=
  (Measure.isProbabilityMeasure_map_iff (mkContainingEquiv E).continuous.measurable.aemeasurable).2
    inferInstance

/-- Disintegration (`lintegral` form) of `containingMeasure E p hγp hp` via
`mkContainingEquiv E`. -/
theorem lintegral_containingMeasure {n γ : ℕ} (E : AffineGrassmannian n γ) (p : ℕ)
    (hγp : γ ≤ p) (hp : p ≤ n) {f : Containing E p → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ F : Containing E p, f F ∂containingMeasure E p hγp hp =
      ∫⁻ L : Grassmannian.Containing E.directionGrassmannian.toSubmodule p,
        f (mkContainingEquiv E L)
        ∂Grassmannian.containingProbMeasure E.directionGrassmannian.toSubmodule p
          (E.directionGrassmannian.finrank_eq.trans_le hγp) hp := by
  rw [containingMeasure_def, lintegral_map hf (mkContainingEquiv E).continuous.measurable]

private lemma lintegral_orth_split_containedIn {n γ p : ℕ} (L : Grassmannian n p)
    (M : Grassmannian.ContainedIn L.toSubmodule γ)
    {Φ : AffineGrassmannian n γ × AffineGrassmannian n p → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ t : M.val.toSubmoduleᗮ, Φ (mkOfPoint M.val t.val, mkOfPoint L t.val) ∂volume =
      ∫⁻ x : L.toSubmoduleᗮ,
        (∫⁻ u : (L.toSubmodule ⊓ M.val.toSubmoduleᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
          Φ (vadd x.val (mkOfPoint M.val u.val), mkOfPoint L x.val) ∂volume) ∂volume := by
  let A := L.toSubmoduleᗮ
  let B := (L.toSubmodule ⊓ M.val.toSubmoduleᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
  let ψ : WithLp 2 (A × B) ≃ₗᵢ[ℝ] M.val.toSubmoduleᗮ :=
    { toFun := fun q ↦ ⟨q.ofLp.1.val + q.ofLp.2.val,
        M.val.toSubmoduleᗮ.add_mem
          (Submodule.orthogonal_le M.property q.ofLp.1.property) q.ofLp.2.property.2⟩
      invFun := fun t ↦ WithLp.toLp 2
        (⟨L.toSubmoduleᗮ.starProjection t.val, Submodule.starProjection_apply_mem _ _⟩,
         ⟨L.toSubmodule.starProjection t.val, Submodule.starProjection_apply_mem _ _, by
           have hsub : L.toSubmodule.starProjection t.val =
             t.val - L.toSubmoduleᗮ.starProjection t.val := by
             rw [← ContinuousLinearMap.starProjection_orthCompl,
               ContinuousLinearMap.orthCompl_apply,
               sub_sub_cancel]
           rw [hsub]
           exact M.val.toSubmoduleᗮ.sub_mem t.property
             (Submodule.orthogonal_le M.property (Submodule.starProjection_apply_mem _ _))⟩)
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_add_add_comm])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_add])
      left_inv := fun q ↦ by
        apply WithLp.ofLp_injective 2; ext
        · have h1 : L.toSubmoduleᗮ.starProjection (q.ofLp.1.val + q.ofLp.2.val) = q.ofLp.1.val := by
            rw [map_add, Submodule.starProjection_eq_self_iff.mpr q.ofLp.1.property,
              starProjection_eq_zero_iff_mem_orth.mpr
                (Submodule.le_orthogonal_orthogonal L.toSubmodule q.ofLp.2.property.1), add_zero]
          exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp _) h1
        · have h2 : L.toSubmodule.starProjection (q.ofLp.1.val + q.ofLp.2.val) = q.ofLp.2.val := by
            rw [map_add, starProjection_eq_zero_iff_mem_orth.mpr q.ofLp.1.property,
              Submodule.starProjection_eq_self_iff.mpr q.ofLp.2.property.1, zero_add]
          exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp _) h2
      right_inv := fun t ↦ Subtype.ext <| by
        change L.toSubmoduleᗮ.starProjection t.val + L.toSubmodule.starProjection t.val = t.val
        rw [← ContinuousLinearMap.starProjection_orthCompl, ContinuousLinearMap.orthCompl_apply,
          sub_add_cancel]
      norm_map' := fun q ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have horth : ⟪q.ofLp.1.val, q.ofLp.2.val⟫_ℝ = 0 :=
          real_inner_comm q.ofLp.2.val q.ofLp.1.val ▸
            (Submodule.mem_orthogonal L.toSubmodule q.ofLp.1.val).mp q.ofLp.1.property q.ofLp.2.val
              q.ofLp.2.property.1
        rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity)]
        change ‖q.ofLp.1.val + q.ofLp.2.val‖ ^ 2 = ‖q.ofLp.1.val‖ ^ 2 + ‖q.ofLp.2.val‖ ^ 2
        simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth }
  have hm_t : Measurable fun t : M.val.toSubmoduleᗮ ↦
      Φ (mkOfPoint M.val t.val, mkOfPoint L t.val) :=
    hΦ.comp (((continuous_mkOfPoint n γ).comp
      (continuous_const.prodMk continuous_subtypeVal)).prodMk
      ((continuous_mkOfPoint n p).comp
        (continuous_const.prodMk continuous_subtypeVal))).measurable
  have hm_lp : Measurable fun q : WithLp 2 (A × B) ↦
      Φ (mkOfPoint M.val (ψ q).val, mkOfPoint L (ψ q).val) := hm_t.comp ψ.continuous.measurable
  have hm_prod : Measurable fun p : A × B ↦
      Φ (vadd p.1.val (mkOfPoint M.val p.2.val), mkOfPoint L p.1.val) := by
    have h1 : Continuous fun q : A × B ↦ vadd q.1.val (mkOfPoint M.val q.2.val) :=
      (continuous_vadd n γ).comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        ((continuous_mkOfPoint n γ).comp ((continuous_const (y := M.val)).prodMk
          (continuous_subtypeVal.comp continuous_snd))))
    have h2 : Continuous fun q : A × B ↦ mkOfPoint L q.1.val :=
      (continuous_mkOfPoint n p).comp ((continuous_const (y := L)).prodMk
        (continuous_subtypeVal.comp continuous_fst))
    exact hΦ.comp (h1.prodMk h2).measurable
  have hlp_eq :
      (∫⁻ a : WithLp 2 (A × B), Φ (mkOfPoint M.val (ψ a).val, mkOfPoint L (ψ a).val) ∂volume) =
      ∫⁻ q : A × B, Φ (mkOfPoint M.val (ψ (WithLp.toLp 2 q)).val,
        mkOfPoint L (ψ (WithLp.toLp 2 q)).val) ∂volume := by
    rw [← (WithLp.volume_preserving_toLp A B).map_eq,
      lintegral_map hm_lp (WithLp.measurable_toLp 2 (A × B))]
  rw [← ψ.measurePreserving.map_eq, lintegral_map hm_t ψ.continuous.measurable, hlp_eq,
    Measure.volume_eq_prod A B]
  change ∫⁻ q : A × B, Φ (mkOfPoint M.val (ψ (WithLp.toLp 2 q)).val,
      mkOfPoint L (ψ (WithLp.toLp 2 q)).val) ∂((volume : Measure A).prod (volume : Measure B)) = _
  have hcongr : (fun q : A × B ↦ Φ (mkOfPoint M.val (ψ (WithLp.toLp 2 q)).val,
      mkOfPoint L (ψ (WithLp.toLp 2 q)).val)) =
      fun q : A × B ↦ Φ (vadd q.1.val (mkOfPoint M.val q.2.val), mkOfPoint L q.1.val) :=
        funext fun ⟨x, u⟩ ↦ by
    have h1 : mkOfPoint M.val (x.val + u.val) = vadd x.val (mkOfPoint M.val u.val) :=
      (vadd_mkOfPoint x.val M.val u.val).symm
    have h2 : mkOfPoint L (x.val + u.val) = mkOfPoint L x.val := by
      rw [mkOfPoint_eq_iff]; refine ⟨rfl, ?_⟩
      rw [map_add, starProjection_eq_zero_iff_mem_orth.mpr
        (Submodule.le_orthogonal_orthogonal L.toSubmodule u.property.1), add_zero]
    exact congrArg₂ (fun a b ↦ Φ (a, b)) h1 h2
  rw [hcongr]
  exact lintegral_prod _ hm_prod.aemeasurable

/-- **Iterated Flag Disintegration of Affine Grassmannian Measures** (Schneider–Weil 2008,
Eq. (7.3) / Eq. (13.14)): for $0 \le \gamma \le p \le n$ and Borel measurable
`Φ : AffineGrassmannian n γ × AffineGrassmannian n p → ℝ≥0∞`, integrating `Φ(E, F)` against
`containingMeasure E p` then `measure n γ` equals integrating `Φ(F.orthBasepoint +ᵥ E', F)`
against `containedInMeasure F.directionGrassmannian γ` then `measure n p`. -/
theorem lintegral_measure_containingMeasure {n γ p : ℕ} (hγp : γ ≤ p) (hp : p ≤ n)
    {Φ : AffineGrassmannian n γ × AffineGrassmannian n p → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ E : AffineGrassmannian n γ,
        (∫⁻ F : Containing E p, Φ (E, F.val) ∂containingMeasure E p hγp hp)
        ∂measure n γ (hγp.trans hp) =
      ∫⁻ F : AffineGrassmannian n p,
        (∫⁻ E : ContainedIn F.directionGrassmannian γ,
          Φ (vadd F.orthBasepoint E.val, F)
          ∂containedInMeasure F.directionGrassmannian γ
            hγp)
        ∂measure n p hp := by
  have hLHS_rew : ∀ E : AffineGrassmannian n γ,
      (∫⁻ F : Containing E p, Φ (E, F.val) ∂containingMeasure E p hγp hp) =
      ∫⁻ L : Grassmannian.Containing E.directionGrassmannian.toSubmodule p,
        Φ (E, mkOfPoint L.val E.orthBasepoint)
        ∂Grassmannian.containingProbMeasure E.directionGrassmannian.toSubmodule p
          (E.directionGrassmannian.finrank_eq.trans_le hγp) hp := fun E ↦
    lintegral_containingMeasure E p hγp hp
      (hΦ.comp (measurable_const.prodMk measurable_subtypeVal))
  simp_rw [hLHS_rew]
  let Φ₁ : AffineGrassmannian n γ × Grassmannian n p → ℝ≥0∞ :=
    fun q ↦ Φ (q.1, mkOfPoint q.2 q.1.orthBasepoint)
  have hΦ₁ : Measurable Φ₁ :=
    hΦ.comp (measurable_fst.prodMk ((measurable_mkOfPoint n p).comp
      (measurable_snd.prodMk ((measurable_orthBasepoint n γ).comp measurable_fst))))
  have hm_LHS : Measurable fun E : AffineGrassmannian n γ ↦
      ∫⁻ L : Grassmannian.Containing E.directionGrassmannian.toSubmodule p,
        Φ (E, mkOfPoint L.val E.orthBasepoint)
        ∂Grassmannian.containingProbMeasure E.directionGrassmannian.toSubmodule p
          (E.directionGrassmannian.finrank_eq.trans_le hγp) hp :=
    measurable_containingProbMeasure_lintegral hγp hp (measurable_directionGrassmannian n γ) hΦ₁
  rw [lintegral_measure (hγp.trans hp) hm_LHS]
  have hLHS_mid :
      (∫⁻ M : Grassmannian n γ,
        (∫⁻ t : M.toSubmoduleᗮ,
          (∫⁻ L : Grassmannian.Containing (mkOfPoint M t.val).directionGrassmannian.toSubmodule p,
            Φ (mkOfPoint M t.val, mkOfPoint L.val (mkOfPoint M t.val).orthBasepoint)
            ∂Grassmannian.containingProbMeasure
              (mkOfPoint M t.val).directionGrassmannian.toSubmodule p
              ((mkOfPoint M t.val).directionGrassmannian.finrank_eq.trans_le hγp) hp) ∂volume)
        ∂Grassmannian.probMeasure n γ (hγp.trans hp)) =
      ∫⁻ M : Grassmannian n γ,
        (∫⁻ L : Grassmannian.Containing M.toSubmodule p,
          (∫⁻ t : M.toSubmoduleᗮ, Φ (mkOfPoint M t.val, mkOfPoint L.val t.val) ∂volume)
          ∂Grassmannian.containingProbMeasure M.toSubmodule p (M.finrank_eq.trans_le hγp) hp)
        ∂Grassmannian.probMeasure n γ (hγp.trans hp) := by
    refine lintegral_congr fun M ↦ ?_
    have hcongr_t : ∀ t : M.toSubmoduleᗮ,
        (∫⁻ L : Grassmannian.Containing (mkOfPoint M t.val).directionGrassmannian.toSubmodule p,
          Φ (mkOfPoint M t.val, mkOfPoint L.val (mkOfPoint M t.val).orthBasepoint)
          ∂Grassmannian.containingProbMeasure
            (mkOfPoint M t.val).directionGrassmannian.toSubmodule p
            ((mkOfPoint M t.val).directionGrassmannian.finrank_eq.trans_le hγp) hp) =
        ∫⁻ L : Grassmannian.Containing M.toSubmodule p,
          Φ (mkOfPoint M t.val, mkOfPoint L.val t.val)
          ∂Grassmannian.containingProbMeasure M.toSubmodule p (M.finrank_eq.trans_le hγp) hp :=
      fun t ↦ by
        have ht : (mkOfPoint M t.val).orthBasepoint = t.val := by
          rw [orthBasepoint_mkOfPoint, Submodule.starProjection_eq_self_iff.mpr t.property]
        simp_rw [ht]
        exact lintegral_containingProbMeasure_congr
          (congrArg Grassmannian.toSubmodule (directionGrassmannian_mkOfPoint M t.val))
          _ _ hp (fun L ↦ Φ (mkOfPoint M t.val, mkOfPoint L t.val))
    simp_rw [hcongr_t]
    have hm_pair : Measurable fun q : M.toSubmoduleᗮ × Grassmannian.Containing M.toSubmodule p ↦
        Φ (mkOfPoint M q.1.val, mkOfPoint q.2.val q.1.val) :=
      hΦ.comp (((continuous_mkOfPoint n γ).comp
        (continuous_const.prodMk continuous_subtypeVal)).comp continuous_fst |>.prodMk
        ((continuous_mkOfPoint n p).comp ((continuous_subtypeVal.comp continuous_snd).prodMk
          (continuous_subtypeVal.comp continuous_fst)))).measurable
    exact lintegral_lintegral_swap hm_pair.aemeasurable
  rw [hLHS_mid]
  let Ψ_flag : Grassmannian n γ × Grassmannian n p → ℝ≥0∞ :=
    fun q ↦ ∫⁻ t : q.1.toSubmoduleᗮ, Φ (mkOfPoint q.1 t.val, mkOfPoint q.2 t.val) ∂volume
  have hΨ_flag : Measurable Ψ_flag :=
    measurable_lintegral_subspace_family (W :=
      Grassmannian.orthComplEquiv (hγp.trans hp) ∘ Prod.fst)
      ((Grassmannian.orthComplEquiv (hγp.trans hp)).continuous.measurable.comp measurable_fst)
      (hΦ.comp (((measurable_mkOfPoint n γ).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        ((measurable_mkOfPoint n p).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
  change (∫⁻ M : Grassmannian n γ,
      (∫⁻ L : Grassmannian.Containing M.toSubmodule p, Ψ_flag (M, L.val)
        ∂Grassmannian.containingProbMeasure M.toSubmodule p (M.finrank_eq.trans_le hγp) hp)
      ∂Grassmannian.probMeasure n γ (hγp.trans hp)) = _
  rw [Grassmannian.lintegral_flag_probMeasure_swap hγp hp hΨ_flag]
  have hRHS_mid :
      (∫⁻ L : Grassmannian n p,
        (∫⁻ M : Grassmannian.ContainedIn L.toSubmodule γ,
          (∫⁻ t : M.val.toSubmoduleᗮ, Φ (mkOfPoint M.val t.val, mkOfPoint L t.val) ∂volume)
          ∂Grassmannian.containedInProbMeasure L.toSubmodule γ
            (hγp.trans_eq L.finrank_eq.symm))
        ∂Grassmannian.probMeasure n p hp) =
      ∫⁻ L : Grassmannian n p,
        (∫⁻ x : L.toSubmoduleᗮ,
          (∫⁻ E : ContainedIn L γ, Φ (vadd x.val E.val, mkOfPoint L x.val)
            ∂containedInMeasure L γ hγp) ∂volume)
        ∂Grassmannian.probMeasure n p hp := by
    refine lintegral_congr fun L ↦ ?_
    simp_rw [lintegral_orth_split_containedIn L _ hΦ]
    let W_sub : Grassmannian.ContainedIn L.toSubmodule γ → Grassmannian n (p - γ) :=
      fun M ↦ orthComplementInFlag hγp hp (M.val, L)
    have hW_sub : Measurable W_sub :=
      (measurable_orthComplementInFlag hγp hp).comp (measurable_subtypeVal.prodMk measurable_const)
    have hm_pair : Measurable fun q : Grassmannian.ContainedIn L.toSubmodule γ × L.toSubmoduleᗮ ↦
        ∫⁻ u : (L.toSubmodule ⊓ q.1.val.toSubmoduleᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
          Φ (vadd q.2.val (mkOfPoint q.1.val u.val), mkOfPoint L q.2.val) ∂volume := by
      have hfam := measurable_lintegral_subspace_family
        (α := Grassmannian.ContainedIn L.toSubmodule γ × L.toSubmoduleᗮ)
        (W := W_sub ∘ Prod.fst)
        (hW_sub.comp measurable_fst)
        (hΦ.comp (((measurable_vadd n γ).comp
          ((measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)).prodMk
            ((measurable_mkOfPoint n γ).comp
              ((measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)).prodMk
                measurable_snd)))).prodMk
          ((measurable_mkOfPoint n p).comp
            ((measurable_const (a := L)).prodMk (measurable_subtypeVal.comp
              (measurable_snd.comp measurable_fst))))))
      have heq_f : (fun q : Grassmannian.ContainedIn L.toSubmodule γ × L.toSubmoduleᗮ ↦
          ∫⁻ u : (W_sub q.1).toSubmodule,
            Φ (vadd q.2.val (mkOfPoint q.1.val u.val), mkOfPoint L q.2.val) ∂volume) =
          fun q ↦ ∫⁻ u : (L.toSubmodule ⊓ q.1.val.toSubmoduleᗮ :
              Submodule ℝ (EuclideanSpace ℝ (Fin n))),
            Φ (vadd q.2.val (mkOfPoint q.1.val u.val), mkOfPoint L q.2.val) ∂volume :=
        funext fun ⟨M, x⟩ ↦ by
          have hcongr_u : ∀ (S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))), S₁ = S₂ →
              (∫⁻ u : S₁, Φ (vadd x.val (mkOfPoint M.val u.val), mkOfPoint L x.val) ∂volume) =
              ∫⁻ u : S₂, Φ (vadd x.val (mkOfPoint M.val u.val), mkOfPoint L x.val) ∂volume := by
            rintro _ _ rfl; rfl
          exact hcongr_u _ _
            (congrArg Grassmannian.toSubmodule (orthComplementInFlag_of_le hγp hp M.property))
      rw [← heq_f]
      exact hfam
    rw [lintegral_lintegral_swap hm_pair.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have hm_x : Measurable fun E : ContainedIn L γ ↦ Φ (vadd x.val E.val, mkOfPoint L x.val) :=
      hΦ.comp (((continuous_vadd n γ).comp
        (continuous_const.prodMk continuous_subtypeVal)).prodMk continuous_const).measurable
    exact (lintegral_containedInMeasure L hγp hm_x).symm
  rw [hRHS_mid]
  have hm_RHS : Measurable fun F : AffineGrassmannian n p ↦
      ∫⁻ E : ContainedIn F.directionGrassmannian γ, Φ (vadd F.orthBasepoint E.val, F)
        ∂containedInMeasure F.directionGrassmannian γ hγp := by
    have hrew : (fun F : AffineGrassmannian n p ↦
        ∫⁻ E : ContainedIn F.directionGrassmannian γ, Φ (vadd F.orthBasepoint E.val, F)
          ∂containedInMeasure F.directionGrassmannian γ
            hγp) =
        fun F ↦ ∫⁻ M : Grassmannian.ContainedIn F.directionGrassmannian.toSubmodule γ,
          (∫⁻ u : (F.directionGrassmannian.toSubmodule ⊓ M.val.toSubmoduleᗮ :
              Submodule ℝ (EuclideanSpace ℝ (Fin n))),
            Φ (vadd F.orthBasepoint (mkOfPoint M.val u.val), F) ∂volume)
          ∂Grassmannian.containedInProbMeasure F.directionGrassmannian.toSubmodule γ
            (hγp.trans_eq F.directionGrassmannian.finrank_eq.symm) := funext fun F ↦ by
      have hm_F : Measurable fun E : ContainedIn F.directionGrassmannian γ ↦
          Φ (vadd F.orthBasepoint E.val, F) :=
        hΦ.comp (((continuous_vadd n γ).comp
          (continuous_const.prodMk continuous_subtypeVal)).prodMk continuous_const).measurable
      exact lintegral_containedInMeasure F.directionGrassmannian
        hγp hm_F
    rw [hrew]
    let W_FM : AffineGrassmannian n p × Grassmannian n γ → Grassmannian n (p - γ) :=
      fun q ↦ orthComplementInFlag hγp hp (q.2, q.1.directionGrassmannian)
    have hW_FM : Measurable W_FM :=
      (measurable_orthComplementInFlag hγp hp).comp
        (measurable_snd.prodMk ((measurable_directionGrassmannian n p).comp measurable_fst))
    let H_FM : AffineGrassmannian n p × Grassmannian n γ → ℝ≥0∞ := fun q ↦
      ∫⁻ u : (W_FM q).toSubmodule,
        Φ (vadd q.1.orthBasepoint (mkOfPoint q.2 u.val), q.1) ∂volume
    have hmk_FM : Measurable fun q : (AffineGrassmannian n p × Grassmannian n γ) ×
        EuclideanSpace ℝ (Fin n) ↦ mkOfPoint q.1.2 q.2 :=
      (measurable_mkOfPoint n γ).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have horth_FM : Measurable fun q : (AffineGrassmannian n p × Grassmannian n γ) ×
        EuclideanSpace ℝ (Fin n) ↦ q.1.1.orthBasepoint :=
      (measurable_orthBasepoint n p).comp (measurable_fst.comp measurable_fst)
    have hv_FM : Measurable fun q : (AffineGrassmannian n p × Grassmannian n γ) ×
        EuclideanSpace ℝ (Fin n) ↦ vadd q.1.1.orthBasepoint (mkOfPoint q.1.2 q.2) :=
      (measurable_vadd n γ).comp (horth_FM.prodMk hmk_FM)
    have hΦ_FM : Measurable fun q : (AffineGrassmannian n p × Grassmannian n γ) ×
        EuclideanSpace ℝ (Fin n) ↦
        Φ (vadd q.1.1.orthBasepoint (mkOfPoint q.1.2 q.2), q.1.1) :=
      hΦ.comp (hv_FM.prodMk (measurable_fst.comp measurable_fst))
    have hH_FM : Measurable H_FM :=
      measurable_lintegral_subspace_family (W := W_FM) hW_FM hΦ_FM
    have hcongr_F : (fun F : AffineGrassmannian n p ↦
        ∫⁻ M : Grassmannian.ContainedIn F.directionGrassmannian.toSubmodule γ,
          H_FM (F, M.val)
          ∂Grassmannian.containedInProbMeasure F.directionGrassmannian.toSubmodule γ
            (hγp.trans_eq F.directionGrassmannian.finrank_eq.symm)) =
        fun F ↦ ∫⁻ M : Grassmannian.ContainedIn F.directionGrassmannian.toSubmodule γ,
          (∫⁻ u : (F.directionGrassmannian.toSubmodule ⊓ M.val.toSubmoduleᗮ :
              Submodule ℝ (EuclideanSpace ℝ (Fin n))),
            Φ (vadd F.orthBasepoint (mkOfPoint M.val u.val), F) ∂volume)
          ∂Grassmannian.containedInProbMeasure F.directionGrassmannian.toSubmodule γ
            (hγp.trans_eq F.directionGrassmannian.finrank_eq.symm) := funext fun F ↦ by
      refine lintegral_congr fun M ↦ ?_
      have hcongr_u : ∀ (S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))), S₁ = S₂ →
          (∫⁻ u : S₁, Φ (vadd F.orthBasepoint (mkOfPoint M.val u.val), F) ∂volume) =
          ∫⁻ u : S₂, Φ (vadd F.orthBasepoint (mkOfPoint M.val u.val), F) ∂volume := by
        rintro _ _ rfl; rfl
      exact hcongr_u _ _
        (congrArg Grassmannian.toSubmodule (orthComplementInFlag_of_le hγp hp M.property))
    rw [← hcongr_F]
    exact measurable_containedInProbMeasure_lintegral hγp hp
      (measurable_directionGrassmannian n p) hH_FM
  rw [lintegral_measure hp hm_RHS]
  refine lintegral_congr fun L ↦ lintegral_congr fun x ↦ ?_
  have hx : (mkOfPoint L x.val).orthBasepoint = x.val := by
    rw [orthBasepoint_mkOfPoint, Submodule.starProjection_eq_self_iff.mpr x.property]
  simp_rw [hx]
  have hL : (mkOfPoint L x.val).directionGrassmannian = L := directionGrassmannian_mkOfPoint L x.val
  have hcongr_L : ∀ (L' : Grassmannian n p) (hL' : L' = L) (hγL' : γ ≤ p),
      (∫⁻ E : ContainedIn L' γ, Φ (vadd x.val E.val, mkOfPoint L x.val)
        ∂containedInMeasure L' γ hγL') =
      ∫⁻ E : ContainedIn L γ, Φ (vadd x.val E.val, mkOfPoint L x.val)
        ∂containedInMeasure L γ hγp := by rintro _ rfl _; rfl
  exact (hcongr_L _ hL _).symm

end ContainingMeasure

end AffineGrassmannian

end EuclideanSpace

end
