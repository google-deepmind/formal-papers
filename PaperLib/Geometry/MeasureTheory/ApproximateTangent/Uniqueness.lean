module

public import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Basic

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.DensityTheorem
import TauCeti.Analysis.Calculus.FDeriv.ImageCone
import TauCeti.Geometry.Euclidean.Volume.Density
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz

/-!
# Transverse, Almost-Everywhere, and Lipschitz-Graph Uniqueness of Approximate Tangent Planes

Off-center Lebesgue density-one points (`MeasureTheory.ae_offCenter_density_one`), transverse
pointwise uniqueness of approximate tangent planes
(`IsApproximateTangentPlaneAt.eq_bot_of_disjoint`, `unique_of_le_one`, `unique_of_finrank_eq`),
unconditional `μHE[k]`-almost everywhere uniqueness and measurable canonical projections on
countably `k`-rectifiable sets
(`TauCeti.CountablyRectifiable.ae_unique_isApproximateTangentPlaneAt`,
`ae_isApproximateTangentPlaneAt_approxTangentPlane`,
`exists_measurable_ae_eq_approxTangentProjection`,
`aestronglyMeasurable_approxTangentProjection`), and Lipschitz graphs with their almost-everywhere
unique approximate tangent plane (`MeasureTheory.lipschitzGraph`,
`MeasureTheory.lipschitzGraphLinearSubspace`, `MeasureTheory.ae_approxTangentPlane_lipschitzGraph`,
`MeasureTheory.exists_lipschitzWith_ae_approxTangentPlane_lipschitzGraph`).

## Main declarations

- `MeasureTheory.ae_offCenter_density_one`: Lebesgue-a.e. off-center closed-ball density `1`.
- `MeasureTheory.IsApproximateTangentPlaneAt.eq_bot_of_disjoint`,
  `MeasureTheory.IsApproximateTangentPlaneAt.unique_of_le_one`,
  `MeasureTheory.IsApproximateTangentPlaneAt.unique_of_finrank_eq`: transverse and extreme-dimension
  pointwise uniqueness of approximate tangent planes.
- `TauCeti.CountablyRectifiable.ae_unique_isApproximateTangentPlaneAt`,
  `TauCeti.CountablyRectifiable.ae_isApproximateTangentPlaneAt_approxTangentPlane`,
  `TauCeti.CountablyRectifiable.exists_measurable_ae_eq_approxTangentProjection`,
  `TauCeti.CountablyRectifiable.aestronglyMeasurable_approxTangentProjection`: unconditional
  `μHE[k]`-a.e. uniqueness and measurability of canonical approximate tangent projections.
- `MeasureTheory.lipschitzGraph`, `MeasureTheory.lipschitzGraphLinearSubspace`,
  `MeasureTheory.biLipschitzOnWith_lipschitzGraph`,
  `MeasureTheory.isCountableLipschitzImage_lipschitzGraph`,
  `MeasureTheory.ae_approxTangentPlane_lipschitzGraph`,
  `MeasureTheory.exists_lipschitzWith_ae_approxTangentPlane_lipschitzGraph`: Lipschitz graphs,
  bi-Lipschitz parametrization, strict rectifiability, and a.e. unique approximate tangent plane.
-/

@[expose] public section
open Set Filter Metric Module Topology MeasureTheory Measure
open scoped InnerProductSpace ENNReal NNReal

/-! ### Transverse Uniqueness and Unconditional `μHE[k]`-a.e. Uniqueness -/
namespace MeasureTheory
private lemma norm_orth_starProjection_eq_infDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E) (v : E) :
    ‖Wᗮ.starProjection v‖ = infDist v (W : Set E) := by
  rw [Wᗮ.norm_starProjection_eq_infDist, Submodule.orthogonal_orthogonal]

private lemma norm_starProjection_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E) (v : E) :
    ‖W.starProjection v‖ ≤ ‖v‖ :=
  (W.starProjection.le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg v) W.starProjection_norm_le)

/-- At Lebesgue-almost every `u ∈ A`, the relative volume of `A` in every shrinking closed ball
`closedBall (w ρ) (δ ρ)` containing `u` within `m * δ ρ` tends to `1`. -/
theorem ae_offCenter_density_one {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] (A : Set U) :
    ∀ᵐ u ∂volume, u ∈ A → ∀ (m : ℕ) (w : ℝ → U) (δ : ℝ → ℝ),
      Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝[>] 0) →
      (∀ᶠ ρ in 𝓝[>] (0 : ℝ), u ∈ closedBall (w ρ) ((m : ℝ) * δ ρ)) →
      Tendsto (fun ρ ↦ volume (A ∩ closedBall (w ρ) (δ ρ)) / volume (closedBall (w ρ) (δ ρ)))
        (𝓝[>] 0) (𝓝 1) := by
  have hm (m : ℕ) : ∀ᵐ u ∂volume, u ∈ A → ∀ (w : ℝ → U) (δ : ℝ → ℝ),
      Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝[>] 0) →
      (∀ᶠ ρ in 𝓝[>] (0 : ℝ), u ∈ closedBall (w ρ) ((m : ℝ) * δ ρ)) →
      Tendsto (fun ρ ↦ volume (A ∩ closedBall (w ρ) (δ ρ)) / volume (closedBall (w ρ) (δ ρ)))
        (𝓝[>] 0) (𝓝 1) := by
    have h0 := nonpos_iff_eq_zero.mp ((Measure.le_restrict_apply _ _).trans_eq
      (ae_iff.mp (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume A m)))
    rw [ae_iff]
    refine measure_mono_null (fun u hu ↦ ?_) h0
    exact ⟨fun hall ↦ (not_imp.mp hu).2 fun w δ hδ hmem ↦ hall w δ hδ hmem, (not_imp.mp hu).1⟩
  filter_upwards [ae_all_iff.mpr hm] with u hu huA m using hu m huA

section PointwiseUniqueness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- **Transverse pointwise uniqueness of approximate tangent planes.** If `P₁` and `P₂` are
approximate tangent `k`-planes of `M` at `x` with `P₁ ⊓ P₂ = ⊥`, then `k = 0` and `P₁ = ⊥ = P₂`. -/
theorem IsApproximateTangentPlaneAt.eq_bot_of_disjoint {k : ℕ} {M : Set E} {x : E}
    {P₁ P₂ : Submodule ℝ E} (h₁ : IsApproximateTangentPlaneAt k M x P₁)
    (h₂ : IsApproximateTangentPlaneAt k M x P₂) (hdisj : P₁ ⊓ P₂ = ⊥) :
    k = 0 ∧ P₁ = ⊥ ∧ P₂ = ⊥ := by
  rw [isApproximateTangentPlaneAt_iff] at h₁ h₂; rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨rfl, Submodule.finrank_eq_zero.mp h₁.1, Submodule.finrank_eq_zero.mp h₂.1⟩
  exfalso; have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (lt_of_lt_of_le (Nat.pos_of_ne_zero hk0) (h₁.1 ▸ P₁.finrank_le))
  let φ : E → ℝ := fun v ↦ max ‖P₁ᗮ.starProjection v‖ ‖P₂ᗮ.starProjection v‖
  obtain ⟨v₀, hv₀S, hv₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (P₁ᗮ.starProjection.continuous.norm.max P₂ᗮ.starProjection.continuous.norm).continuousOn
  have hv₀_pos : 0 < φ v₀ := by
    by_contra hle; have h0 := not_lt.mp hle
    have hv (W : Submodule ℝ E) (hW : ‖Wᗮ.starProjection v₀‖ ≤ 0) : v₀ ∈ W :=
      Submodule.orthogonal_orthogonal W ▸
        (Submodule.starProjection_apply_eq_zero_iff Wᗮ).mp (norm_le_zero_iff.mp hW)
    have hv0 : v₀ = 0 := (Submodule.mem_bot ℝ).mp (hdisj ▸
      Submodule.mem_inf.mpr ⟨hv P₁ ((le_max_left _ _).trans h0),
        hv P₂ ((le_max_right _ _).trans h0)⟩)
    exact one_ne_zero ((mem_sphere_zero_iff_norm.mp hv₀S).symm.trans (by simp [hv0]))
  let ε₀ : ℝ := φ v₀ / 3; have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hsing : μHE[k] ({x} : Set E) = 0 := by
    have hle := ((LipschitzWith.const x).lipschitzOnWith (s := ({0} : Set
      (EuclideanSpace ℝ (Fin k))))).euclideanHausdorffMeasure_image_le k
    rwa [show (fun _ : EuclideanSpace ℝ (Fin k) ↦ x) '' {0} = {x} by simp,
      ENNReal.coe_zero, zero_pow hk0, zero_mul, nonpos_iff_eq_zero] at hle
  have hcov (r : ℝ) : M ∩ closedBall x r ⊆ ({x} : Set E) ∪
      ({z ∈ M ∩ closedBall x r | ε₀ * dist z x < infDist (z - x) (P₁ : Set E)} ∪
       {z ∈ M ∩ closedBall x r | ε₀ * dist z x < infDist (z - x) (P₂ : Set E)}) := fun z hz ↦ by
    rcases eq_or_ne z x with rfl | hzx; · exact Or.inl rfl
    right; have hnz : 0 < ‖z - x‖ := norm_sub_pos_iff.mpr hzx; let u : E := ‖z - x‖⁻¹ • (z - x)
    have hscale (W : Submodule ℝ E) :
        ‖Wᗮ.starProjection u‖ * ‖z - x‖ = infDist (z - x) (W : Set E) := by
      rw [← norm_orth_starProjection_eq_infDist W (z - x)]; dsimp only [u]
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnz.le),
        mul_right_comm, inv_mul_cancel₀ hnz.ne', one_mul]
    have hmin_le : φ v₀ ≤ φ u :=
      hv₀_min (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (sub_ne_zero.mpr hzx)))
    have hmax_gt : ε₀ * dist z x <
        max (infDist (z - x) (P₁ : Set E)) (infDist (z - x) (P₂ : Set E)) := by
      rw [dist_eq_norm, ← hscale P₁, ← hscale P₂, ← max_mul_of_nonneg _ _ hnz.le]
      exact mul_lt_mul_of_pos_right (by dsimp [ε₀]; linarith) hnz
    exact (lt_max_iff.mp hmax_gt).imp (⟨hz, ·⟩) (⟨hz, ·⟩)
  have hlim0 : Tendsto (fun r ↦ μHE[k] (M ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (h₁.2.2 ε₀ hε₀).add (h₂.2.2 ε₀ hε₀))
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun r ↦ ?_)
    rw [← ENNReal.add_div]; gcongr
    exact ((measure_mono (hcov r)).trans (measure_union_le _ _)).trans
      (by rw [hsing, zero_add]; exact measure_union_le _ _)
  exact lt_irrefl 0 (hlim0.limsup_eq ▸ h₁.2.1)

/-- Pointwise uniqueness of approximate tangent `k`-planes for `k ≤ 1`. -/
theorem IsApproximateTangentPlaneAt.unique_of_le_one {k : ℕ} {M : Set E} {x : E}
    {P₁ P₂ : Submodule ℝ E} (hk : k ≤ 1) (h₁ : IsApproximateTangentPlaneAt k M x P₁)
    (h₂ : IsApproximateTangentPlaneAt k M x P₂) : P₁ = P₂ := by
  have hdim₁ : finrank ℝ P₁ = k := (isApproximateTangentPlaneAt_iff.mp h₁).1
  have hdim₂ : finrank ℝ P₂ = k := (isApproximateTangentPlaneAt_iff.mp h₂).1
  interval_cases k
  · exact (Submodule.finrank_eq_zero.mp hdim₁).trans (Submodule.finrank_eq_zero.mp hdim₂).symm
  · by_contra hne
    refine Nat.one_ne_zero (IsApproximateTangentPlaneAt.eq_bot_of_disjoint h₁ h₂ ?_).1
    by_contra hbot; have hpos : 0 < finrank ℝ ↥(P₁ ⊓ P₂) :=
      Nat.pos_of_ne_zero fun h0 ↦ hbot (Submodule.finrank_eq_zero.mp h0)
    have hle₁ : finrank ℝ ↥(P₁ ⊓ P₂) ≤ finrank ℝ P₁ := Submodule.finrank_mono inf_le_left
    have heq_dim : finrank ℝ ↥(P₁ ⊓ P₂) = 1 := by omega
    exact hne ((Submodule.eq_of_le_of_finrank_eq inf_le_left (heq_dim.trans hdim₁.symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq inf_le_right (heq_dim.trans hdim₂.symm)))

/-- Pointwise uniqueness of approximate tangent `k`-planes in top dimension `k = finrank ℝ E`. -/
theorem IsApproximateTangentPlaneAt.unique_of_finrank_eq {M : Set E} {x : E}
    {P₁ P₂ : Submodule ℝ E} (h₁ : IsApproximateTangentPlaneAt (finrank ℝ E) M x P₁)
    (h₂ : IsApproximateTangentPlaneAt (finrank ℝ E) M x P₂) : P₁ = P₂ :=
  (Submodule.eq_top_of_finrank_eq (isApproximateTangentPlaneAt_iff.mp h₁).1).trans
    (Submodule.eq_top_of_finrank_eq (isApproximateTangentPlaneAt_iff.mp h₂).1).symm

/-- Unified patch tangency and uniqueness at a Vitali density-one point with injective `fderiv`. -/
private lemma patch_isApproximateTangentPlaneAt_and_unique {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    {M : Set E} {A : Set U} {f : U → E} {K L : ℝ≥0} (hf : LipschitzOnWith K f A)
    (hanti : AntilipschitzWith L (A.domRestrict f)) (hfM : f '' A ⊆ M) {u₀ : U} (hu₀ : u₀ ∈ A)
    (hdens : ∀ (m : ℕ) (w : ℝ → U) (δ : ℝ → ℝ), Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝[>] 0) →
      (∀ᶠ ρ in 𝓝[>] (0 : ℝ), u₀ ∈ closedBall (w ρ) ((m : ℝ) * δ ρ)) →
      Tendsto (fun ρ ↦ volume (A ∩ closedBall (w ρ) (δ ρ)) / volume (closedBall (w ρ) (δ ρ)))
        (𝓝[>] 0) (𝓝 1))
    {D : U →L[ℝ] E} (hdiff : HasFDerivWithinAt f D A u₀) (hinj : Function.Injective D) :
    IsApproximateTangentPlaneAt (finrank ℝ U) (f '' A) (f u₀) (LinearMap.range D.toLinearMap) ∧
      ∀ P, IsApproximateTangentPlaneAt (finrank ℝ U) M (f u₀) P →
        P = LinearMap.range D.toLinearMap := by
  let k := finrank ℝ U; let K' : ℝ≥0 := max K (max ‖D‖₊ 1); let L' : ℝ≥0 := max L 1
  have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hL' : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf' : LipschitzOnWith K' f A := hf.weaken (le_max_left _ _)
  have hanti' : AntilipschitzWith L' (A.domRestrict f) := fun x y ↦
    (hanti x y).trans (by gcongr; exact le_max_left _ _)
  let eU : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] U := (stdOrthonormalBasis ℝ U).repr.symm
  have hvol_eucl (r : ℝ) : volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) =
      volume (closedBall (0 : U) r) := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      ← eU.isometry.euclideanHausdorffMeasure_image,
      (by simp : eU '' closedBall 0 r = closedBall (0 : U) r),
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hd₀ : Tendsto (fun r ↦ μHE[k] (A ∩ closedBall u₀ r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 1) :=
    (hdens 0 (fun _ ↦ u₀) id tendsto_id (Eventually.of_forall fun _ ↦ by simp)).congr fun r ↦ by
      dsimp only [id_eq]
      rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hvol_eucl,
        Measure.addHaar_closedBall_center volume u₀ r]
  have hdim₀ : finrank ℝ ↥(LinearMap.range D.toLinearMap) = k := LinearMap.finrank_range_of_inj hinj
  refine ⟨isApproximateTangentPlaneAt_iff.mpr ⟨hdim₀, ?_, fun ε hε ↦ ?_⟩, fun P hP ↦ ?_⟩
  · exact ((ENNReal.inv_pos.mpr (ENNReal.pow_ne_top ENNReal.coe_ne_top)).trans_le
      (hf'.le_liminf_euclideanHausdorffMeasure_image_inter_closedBall_div
        hanti' hL' hK' hu₀ hd₀)).trans_le
      (liminf_le_limsup ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩
        ⟨0, Eventually.of_forall fun _ ↦ zero_le⟩)
  · obtain ⟨r₀, hr₀, hcone⟩ := hdiff.exists_pos_forall_infDist_range_le hu₀ hanti hε
    refine tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ?_)
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨_, hr⟩
    have hempty : {z ∈ f '' A ∩ closedBall (f u₀) r | ε * dist z (f u₀) <
        infDist (z - f u₀) (LinearMap.range D.toLinearMap : Set E)} = ∅ :=
      eq_empty_of_forall_notMem fun z ⟨⟨hzA, hzB⟩, hlt⟩ ↦
        not_lt_of_ge (hcone z hzA ((mem_closedBall.mp hzB).trans_lt hr)) hlt
    change μHE[k] _ / _ = 0; rw [hempty, measure_empty, ENNReal.zero_div]
  · rw [isApproximateTangentPlaneAt_iff] at hP; by_contra hne
    obtain ⟨w, ⟨v, hv : D v = w⟩, hwP⟩ := not_le_iff_exists_mem_notMem.mp fun hle ↦
      hne (Submodule.eq_of_le_of_finrank_eq hle (hdim₀.trans hP.1.symm)).symm
    have hv_ne : v ≠ 0 := by rintro rfl; rw [map_zero] at hv; exact hwP (hv ▸ P.zero_mem)
    let vhat : U := ‖v‖⁻¹ • v; have hvhat : ‖vhat‖ = 1 := norm_smul_inv_norm hv_ne
    let d₀ : ℝ := ‖Pᗮ.starProjection (D vhat)‖
    have hd₀_pos : 0 < d₀ := by
      by_contra hle
      have hmem : D vhat ∈ P := Submodule.orthogonal_orthogonal P ▸
        (Submodule.starProjection_apply_eq_zero_iff Pᗮ).mp (norm_le_zero_iff.mp (not_lt.mp hle))
      have : ‖v‖ • D vhat ∈ P := P.smul_mem ‖v‖ hmem
      rw [map_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv_ne), hv] at this; exact hwP this
    have hD_le : ‖D‖ ≤ K' :=
      (coe_nnNorm D).symm ▸ NNReal.coe_le_coe.mpr ((le_max_left ‖D‖₊ 1).trans (le_max_right K _))
    let η : ℝ := d₀ / 6; have hη : 0 < η := by dsimp [η]; linarith
    let δ : ℝ := min (1 / 4 : ℝ) (η / (K' : ℝ))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hη (NNReal.coe_pos.mpr hK'))
    have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
    have hK'δ : (K' : ℝ) * δ ≤ η := (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (by positivity)).trans_eq (mul_div_cancel₀ η (NNReal.coe_pos.mpr hK').ne')
    obtain ⟨ρ₀, hρ₀, hρ₀_ball⟩ := Metric.eventually_nhds_iff_ball.mp
      (eventually_nhdsWithin_iff.mp (hdiff.isLittleO.bound hη))
    let ε₁ : ℝ := η / (2 * (K' : ℝ)); let wρ (ρ : ℝ) : U := u₀ + (ρ / 2) • vhat
    have : Nonempty U := ⟨u₀⟩
    have hinjA : InjOn f A := injOn_iff_injective.mpr hanti'.injective
    have hinv : LipschitzOnWith L' (Function.invFunOn f A) (f '' A) :=
      lipschitzOnWith_iff_restrict.mpr (hanti'.to_rightInvOn' (fun _ hy ↦ Function.invFunOn_mem hy)
        fun _ hy ↦ Function.invFunOn_eq hy)
    have hlim1 : Tendsto (fun ρ ↦ volume (A ∩ closedBall (wρ ρ) (δ * ρ)) /
        volume (closedBall (wρ ρ) (δ * ρ))) (𝓝[>] 0) (𝓝 1) := by
      refine hdens ⌈(2 * δ)⁻¹⌉₊ wρ (fun ρ ↦ δ * ρ)
        (tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero hδ).ge) ?_
      filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      rw [mem_closedBall, dist_eq_norm, show u₀ - wρ ρ = -((ρ / 2) • vhat) by dsimp [wρ]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hvhat, mul_one]
      have hceil : (1 : ℝ) / 2 ≤ ⌈(2 * δ)⁻¹⌉₊ * δ := by
        have := (inv_le_iff_one_le_mul₀' (by positivity : 0 < 2 * δ)).mp (Nat.le_ceil _)
        linarith
      nlinarith
    have hcone_comp := (hP.2.2 ε₁ (div_pos hη (by positivity))).comp (tendsto_iff_comap.mpr
      (comap_mulLeft_nhdsGT_zero (NNReal.coe_pos.mpr hK')).ge)
    let C : ℝ≥0∞ := ENNReal.ofReal (((L' : ℝ) * (K' : ℝ) / δ) ^ k)
    have hlim0 : Tendsto (fun ρ ↦ volume (A ∩ closedBall (wρ ρ) (δ * ρ)) /
        volume (closedBall (wρ ρ) (δ * ρ))) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (mul_zero C ▸ ENNReal.Tendsto.const_mul hcone_comp (a := C)
          (Or.inr ENNReal.ofReal_ne_top))
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ ⟨hρ_pos, hρ_lt⟩
      have hB_sub : closedBall (wρ ρ) (δ * ρ) ⊆ closedBall u₀ ρ := fun u hu ↦ by
        rw [mem_closedBall, dist_eq_norm] at hu ⊢
        have h1 := norm_add_le (u - wρ ρ) ((ρ / 2) • vhat)
        rw [show u - wρ ρ + (ρ / 2) • vhat = u - u₀ by dsimp [wρ]; abel,
          norm_smul, Real.norm_of_nonneg (by positivity), hvhat, mul_one] at h1; nlinarith
      have himg_cone : f '' (A ∩ closedBall (wρ ρ) (δ * ρ)) ⊆
          {z ∈ M ∩ closedBall (f u₀) ((K' : ℝ) * ρ) |
            ε₁ * dist z (f u₀) < infDist (z - f u₀) (P : Set E)} := by
        rintro _ ⟨u, ⟨huA, huB⟩, rfl⟩; have hu_ball := hB_sub huB
        have hdist_fu : dist (f u) (f u₀) ≤ (K' : ℝ) * ρ :=
          (hf'.dist_le_mul u huA u₀ hu₀).trans (by gcongr; exact mem_closedBall.mp hu_ball)
        refine ⟨⟨hfM ⟨u, huA, rfl⟩, mem_closedBall.mpr hdist_fu⟩, ?_⟩
        rw [← norm_orth_starProjection_eq_infDist P (f u - f u₀)]
        have hdec : (ρ / 2) • D vhat =
            (f u - f u₀) - (D (u - wρ ρ) + (f u - f u₀ - D (u - u₀))) := by
          rw [show D (u - u₀) = (ρ / 2) • D vhat + D (u - wρ ρ) by
            rw [show u - u₀ = (ρ / 2) • vhat + (u - wρ ρ) by dsimp [wρ]; abel, map_add, map_smul]]
          abel
        have h1 : ‖Pᗮ.starProjection ((ρ / 2) • D vhat)‖ = 3 * η * ρ := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
          change (ρ / 2) * d₀ = 3 * (d₀ / 6) * ρ; ring
        have h2 : ‖Pᗮ.starProjection (D (u - wρ ρ))‖ ≤ η * ρ :=
          (norm_starProjection_apply_le Pᗮ _).trans <| (D.le_opNorm _).trans <|
            (mul_le_mul hD_le (by simpa [dist_eq_norm] using mem_closedBall.mp huB) (norm_nonneg _)
              (by positivity)).trans <| by rw [← mul_assoc]; gcongr
        have h3 : ‖Pᗮ.starProjection (f u - f u₀ - D (u - u₀))‖ ≤ η * ρ :=
          (norm_starProjection_apply_le Pᗮ _).trans <|
            (hρ₀_ball u (mem_ball.mpr ((mem_closedBall.mp hu_ball).trans_lt hρ_lt)) huA).trans <| by
              gcongr; simpa [dist_eq_norm] using mem_closedBall.mp hu_ball
        have htri : ‖Pᗮ.starProjection ((ρ / 2) • D vhat)‖ ≤ ‖Pᗮ.starProjection (f u - f u₀)‖ +
            (‖Pᗮ.starProjection (D (u - wρ ρ))‖ +
              ‖Pᗮ.starProjection (f u - f u₀ - D (u - u₀))‖) := by
          rw [hdec, map_sub, map_add]
          exact (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        have hε₁_le : ε₁ * dist (f u) (f u₀) ≤ (η / 2) * ρ :=
          (mul_le_mul_of_nonneg_left hdist_fu (by positivity)).trans_eq
            (by have : (K' : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hK').ne'; dsimp [ε₁]; field_simp)
        nlinarith
      have hmeas_AB : volume (A ∩ closedBall (wρ ρ) (δ * ρ)) ≤
          ENNReal.ofReal ((L' : ℝ) ^ k) * μHE[k] (f '' (A ∩ closedBall (wρ ρ) (δ * ρ))) := by
        rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
          ENNReal.ofReal_pow (NNReal.coe_nonneg L'), ENNReal.ofReal_coe_nnreal]
        calc μHE[k] (A ∩ closedBall (wρ ρ) (δ * ρ))
            = μHE[k] (Function.invFunOn f A '' (f '' (A ∩ closedBall (wρ ρ) (δ * ρ)))) := by
                rw [hinjA.leftInvOn_invFunOn.image_image' inter_subset_left]
          _ ≤ (L' : ℝ≥0∞) ^ k * μHE[k] (f '' (A ∩ closedBall (wρ ρ) (δ * ρ))) :=
              (hinv.mono (image_mono inter_subset_left)).euclideanHausdorffMeasure_image_le k
      have hvol_ratio : volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ((K' : ℝ) * ρ)) =
          ENNReal.ofReal (((K' : ℝ) / δ) ^ k) * volume (closedBall (wρ ρ) (δ * ρ)) := by
        rw [hvol_eucl, Measure.addHaar_closedBall_center volume (wρ ρ),
          show (K' : ℝ) * ρ = ((K' : ℝ) / δ) * (δ * ρ) by field_simp [hδ.ne'],
          Measure.addHaar_closedBall_mul volume 0 (by positivity) (by positivity)]
      dsimp only [Function.comp_apply, C]
      have hKd_pos : 0 < ((K' : ℝ) / δ) ^ k := pow_pos (div_pos (NNReal.coe_pos.mpr hK') hδ) k
      rw [hvol_ratio, div_eq_mul_inv (volume _), div_eq_mul_inv (μHE[finrank ℝ U] _),
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hKd_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc, ← mul_assoc]
      have hC_eq : ENNReal.ofReal (((L' : ℝ) * (K' : ℝ) / δ) ^ k) *
          (ENNReal.ofReal (((K' : ℝ) / δ) ^ k))⁻¹ = ENNReal.ofReal ((L' : ℝ) ^ k) := by
        rw [← ENNReal.ofReal_inv_of_pos hKd_pos, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [mul_div_assoc, mul_pow, mul_assoc, mul_inv_cancel₀ hKd_pos.ne', mul_one]
      rw [mul_right_comm _ _ (ENNReal.ofReal (((K' : ℝ) / δ) ^ k))⁻¹, hC_eq]
      have hstep : volume (A ∩ closedBall (wρ ρ) (δ * ρ)) ≤ ENNReal.ofReal ((L' : ℝ) ^ k) *
          μHE[finrank ℝ U] {z ∈ M ∩ closedBall (f u₀) ((K' : ℝ) * ρ) |
            ε₁ * dist z (f u₀) < infDist (z - f u₀) (P : Set E)} :=
        hmeas_AB.trans (by gcongr)
      gcongr
    exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)
end PointwiseUniqueness
end MeasureTheory

namespace TauCeti.CountablyRectifiable
section AeUniqueness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- **Unconditional `μHE[k]`-almost everywhere uniqueness of approximate tangent planes.** On any
countably `k`-rectifiable subset `M ⊆ E` (without measurability or local finiteness hypotheses),
approximate tangent `k`-planes of `M` are `μHE[k]`-almost everywhere unique on `M`. -/
theorem ae_unique_isApproximateTangentPlaneAt {k : ℕ} {M : Set E}
    (hM : TauCeti.CountablyRectifiable k M) :
    ∀ᵐ x ∂μHE[k], x ∈ M → ∀ P₁ P₂ : Submodule ℝ E,
      MeasureTheory.IsApproximateTangentPlaneAt k M x P₁ →
      MeasureTheory.IsApproximateTangentPlaneAt k M x P₂ → P₁ = P₂ := by
  obtain ⟨A, f, _, hbi, hcover⟩ := hM.exists_bilipschitz_cover; choose K L hLip hAnti using hbi
  let B (n : ℕ) : Set (EuclideanSpace ℝ (Fin k)) := A n ∩ f n ⁻¹' M
  have hAntiB (n : ℕ) : AntilipschitzWith (L n) ((B n).domRestrict (f n)) := fun x y ↦
    hAnti n ⟨x.val, x.property.1⟩ ⟨y.val, y.property.1⟩
  have hfBM (n : ℕ) : f n '' B n ⊆ M := by rintro _ ⟨_, hu, rfl⟩; exact hu.2
  have hcovB : μHE[k] (M \ ⋃ n, f n '' B n) = 0 := by
    refine measure_mono_null ?_ hcover; rintro y ⟨hyM, hy⟩; refine ⟨hyM, fun h ↦ hy ?_⟩
    obtain ⟨n, u, huA, rfl⟩ := mem_iUnion.mp h; exact mem_iUnion.mpr ⟨n, u, ⟨huA, hyM⟩, rfl⟩
  have hpatch (n : ℕ) : ∀ᵐ y ∂μHE[k], y ∈ f n '' B n → ∀ P₁ P₂ : Submodule ℝ E,
      MeasureTheory.IsApproximateTangentPlaneAt k M y P₁ →
      MeasureTheory.IsApproximateTangentPlaneAt k M y P₂ → P₁ = P₂ := by
    let D₁ := {u | ¬ (u ∈ B n → ∀ (m : ℕ) (w : ℝ → EuclideanSpace ℝ (Fin k)) (δ : ℝ → ℝ),
      Tendsto δ (𝓝[>] 0) (𝓝[>] 0) → (∀ᶠ ρ in 𝓝[>] (0 : ℝ), u ∈ closedBall (w ρ) ((m : ℝ) * δ ρ)) →
      Tendsto (fun ρ ↦ volume (B n ∩ closedBall (w ρ) (δ ρ)) / volume (closedBall (w ρ) (δ ρ)))
        (𝓝[>] 0) (𝓝 1))}
    let R := {u | DifferentiableAt ℝ (f n) u ∧ (fderiv ℝ (f n) u).normDet ≠ 0}
    have hD₁_vol : volume D₁ = 0 := ae_iff.mp (MeasureTheory.ae_offCenter_density_one (B n))
    have hD₁_img : μHE[k] (f n '' D₁) = 0 := by
      have hle := ((hLip n).lipschitzOnWith (s := D₁)).euclideanHausdorffMeasure_image_le k
      rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hD₁_vol, mul_zero,
        nonpos_iff_eq_zero] at hle
    have hR_img : μHE[k] (f n '' Rᶜ) = 0 := by
      simpa only [finrank_euclideanSpace_fin] using
        (hLip n).euclideanHausdorffMeasure_image_compl_setOf_regular
    rw [ae_iff]; refine measure_mono_null (fun y hy ↦ ?_) (measure_union_null hD₁_img hR_img)
    obtain ⟨⟨u, huB, rfl⟩, hfail⟩ := not_imp.mp hy
    by_cases huD : u ∈ D₁; · exact Or.inl ⟨u, huD, rfl⟩
    by_cases huR : u ∈ R
    · refine False.elim (hfail fun P₁ P₂ hP₁ hP₂ ↦ ?_)
      have hdens := (not_not.mp huD) huB
      have hinj := ((fderiv ℝ (f n) u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp huR.2
      have hguniq := (MeasureTheory.patch_isApproximateTangentPlaneAt_and_unique
        (hLip n).lipschitzOnWith (hAntiB n) (hfBM n) huB hdens
        huR.1.hasFDerivAt.hasFDerivWithinAt hinj).2
      exact (hguniq P₁ (by simpa only [finrank_euclideanSpace_fin] using hP₁)).trans
        (hguniq P₂ (by simpa only [finrank_euclideanSpace_fin] using hP₂)).symm
    · exact Or.inr ⟨u, huR, rfl⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcovB, ae_all_iff.mpr hpatch] with x hcov hx hxM
  obtain ⟨n, hxn⟩ := mem_iUnion.mp (not_not.mp fun h ↦ hcov ⟨hxM, h⟩); exact hx n hxn

/-- `approxTangentPlane k M x` is `μHE[k]`-a.e. the unique approximate tangent `k`-plane of `M`. -/
theorem ae_isApproximateTangentPlaneAt_approxTangentPlane {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hM : TauCeti.CountablyRectifiable k M)
    (hMm : NullMeasurableSet M μHE[k]) :
    ∀ᵐ x ∂μHE[k], x ∈ M →
      MeasureTheory.IsApproximateTangentPlaneAt k M x (MeasureTheory.approxTangentPlane k M x) ∧
        ∀ P, MeasureTheory.IsApproximateTangentPlaneAt k M x P →
          P = MeasureTheory.approxTangentPlane k M x := by
  obtain ⟨_, _, hex⟩ := MeasureTheory.exists_measurable_approximateTangentProjection hM hMm
  filter_upwards [hex, hM.ae_unique_isApproximateTangentPlaneAt] with x hx huniq hxM
  obtain ⟨P₀, hP₀, _⟩ := hx hxM
  have heq := MeasureTheory.approxTangentPlane_eq_of_unique hP₀ fun Q hQ ↦ huniq hxM Q P₀ hQ hP₀
  exact ⟨heq ▸ hP₀, fun P hP ↦ (huniq hxM P P₀ hP hP₀).trans heq.symm⟩

/-- Borel measurable `Q` agreeing `(μHE[k].restrict M)`-a.e. with `approxTangentProjection k M`. -/
theorem exists_measurable_ae_eq_approxTangentProjection {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hM : TauCeti.CountablyRectifiable k M)
    (hMm : NullMeasurableSet M μHE[k]) :
    ∃ Q : E → E →L[ℝ] E, Measurable Q ∧
      Q =ᵐ[μHE[k].restrict M] MeasureTheory.approxTangentProjection k M ∧
      ∀ᵐ x ∂μHE[k], x ∈ M → Q x ∈ MeasureTheory.projectionGrassmannian E k := by
  obtain ⟨Q, hQm, hQ⟩ := MeasureTheory.exists_measurable_approximateTangentProjection hM hMm
  have hae : ∀ᵐ x ∂μHE[k], x ∈ M → Q x = MeasureTheory.approxTangentProjection k M x ∧
      Q x ∈ MeasureTheory.projectionGrassmannian E k := by
    filter_upwards [hQ, hM.ae_isApproximateTangentPlaneAt_approxTangentPlane hMm] with x hx hu hxM
    obtain ⟨P, hP, hQP⟩ := hx hxM; obtain ⟨hTan, hPeq⟩ := hu hxM
    rw [hQP, hPeq P hP, ← MeasureTheory.approxTangentProjection_def]
    exact ⟨rfl, MeasureTheory.starProjection_mem_projectionGrassmannian_iff.mpr
      (MeasureTheory.isApproximateTangentPlaneAt_iff.mp hTan).1⟩
  refine ⟨Q, hQm, ?_, hae.mono fun x hx hxM ↦ (hx hxM).2⟩
  rw [Filter.EventuallyEq, ae_restrict_iff'₀ hMm]; exact hae.mono fun x hx hxM ↦ (hx hxM).1

/-- Strong measurability of `approxTangentProjection k M` with respect to `μHE[k].restrict M`. -/
theorem aestronglyMeasurable_approxTangentProjection {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] (hM : TauCeti.CountablyRectifiable k M)
    (hMm : NullMeasurableSet M μHE[k]) :
    AEStronglyMeasurable (MeasureTheory.approxTangentProjection k M) (μHE[k].restrict M) :=
  let ⟨_, hQm, hQeq, _⟩ := hM.exists_measurable_ae_eq_approxTangentProjection hMm
  hQm.aestronglyMeasurable.congr hQeq
end AeUniqueness
end TauCeti.CountablyRectifiable

namespace MeasureTheory
/-! ### Lipschitz Graphs: Strict Rectifiability and Unique Approximate Tangent Plane -/
section LipschitzGraphDefs
/-- The `ℓ²`-graph `Γ_Φ(s) := {(x, Φ x) ∈ E ×₂ F | x ∈ s}` of a map `Φ : E → F` over `s ⊆ E`. -/
def lipschitzGraph {E F : Type*} (Φ : E → F) (s : Set E) : Set (WithLp 2 (E × F)) :=
  (fun x ↦ WithLp.toLp 2 (x, Φ x)) '' s

/-- Unfolding definition of `MeasureTheory.lipschitzGraph`. -/
theorem lipschitzGraph_def {E F : Type*} (Φ : E → F) (s : Set E) :
    lipschitzGraph Φ s = (fun x ↦ WithLp.toLp 2 (x, Φ x)) '' s := rfl

/-- Membership characterization of `MeasureTheory.lipschitzGraph`. -/
@[simp, grind =] theorem mem_lipschitzGraph {E F : Type*} {Φ : E → F} {s : Set E}
    {p : WithLp 2 (E × F)} : p ∈ lipschitzGraph Φ s ↔ ∃ x ∈ s, WithLp.toLp 2 (x, Φ x) = p := Iff.rfl

/-- Linear graph subspace `{(u, L u) ∈ E ×₂ F | u ∈ E}` of `L : E →L[ℝ] F` in `WithLp 2 (E × F)`. -/
noncomputable def lipschitzGraphLinearSubspace {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    Submodule ℝ (WithLp 2 (E × F)) :=
  LinearMap.range (((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ E).prod L)).toLinearMap)

/-- Unfolding definition of `MeasureTheory.lipschitzGraphLinearSubspace`. -/
theorem lipschitzGraphLinearSubspace_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) : lipschitzGraphLinearSubspace L =
      LinearMap.range (((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ E).prod L)).toLinearMap) := rfl

/-- Membership characterization of `MeasureTheory.lipschitzGraphLinearSubspace`. -/
@[simp, grind =] theorem mem_lipschitzGraphLinearSubspace {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F}
    {p : WithLp 2 (E × F)} : p ∈ lipschitzGraphLinearSubspace L ↔ p.ofLp.2 = L p.ofLp.1 := by
  simp only [lipschitzGraphLinearSubspace, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe]
  exact ⟨by rintro ⟨u, rfl⟩; rfl, fun h ↦ ⟨p.ofLp.1, WithLp.ofLp_injective 2 (Prod.ext rfl h.symm)⟩⟩

/-- For `K`-Lipschitz `Φ` on `s`, `x ↦ WithLp.toLp 2 (x, Φ x)` is `(1, √(1 + K²))`-bi-Lipschitz. -/
theorem biLipschitzOnWith_lipschitzGraph {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {Φ : E → F} {s : Set E} {K : ℝ≥0} (hΦ : LipschitzOnWith K Φ s) :
    BiLipschitzOnWith 1 (Real.toNNReal √(1 + (K : ℝ) ^ 2)) (fun x ↦ WithLp.toLp 2 (x, Φ x)) s := by
  rw [biLipschitzOnWith_iff_dist]; intro x hx y hy; refine ⟨?_, ?_⟩
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      mul_pow, Real.sq_sqrt (by positivity)]
    have hlip : ‖Φ x - Φ y‖ ≤ (K : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hΦ.dist_le_mul x hx y hy
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq (mul_pow _ _ 2)
    change ‖x - y‖ ^ 2 + ‖Φ x - Φ y‖ ^ 2 ≤ _; nlinarith

/-- If `Φ` is `K`-Lipschitz on `s ⊆ E`, `lipschitzGraph Φ s` is `(finrank ℝ E)`-rectifiable. -/
theorem isCountableLipschitzImage_lipschitzGraph {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] {Φ : E → F} {s : Set E}
    {K : ℝ≥0} (hΦ : LipschitzOnWith K Φ s) :
    IsCountableLipschitzImage (finrank ℝ E) (lipschitzGraph Φ s) := by
  let eE : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  have hs : IsCountableLipschitzImage (finrank ℝ E) s :=
    eE.surjective.image_preimage s ▸ (IsCountableLipschitzImage.euclidean _).image
      eE.isometry.lipschitzWith.lipschitzOnWith
  exact hs.image (biLipschitzOnWith_iff.mp (biLipschitzOnWith_lipschitzGraph hΦ)).2
end LipschitzGraphDefs

section LipschitzGraph
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
/-- **Approximate tangent plane of a Lipschitz graph.** For `Φ : E → F` that is `K`-Lipschitz on
`s ⊆ E` and any globally `K'`-Lipschitz map `Φ' : E → F` agreeing with `Φ` on `s`, at
Lebesgue-almost every `x ∈ s`, `lipschitzGraphLinearSubspace (fderiv ℝ Φ' x)` is the unique
approximate tangent `(finrank ℝ E)`-plane of `lipschitzGraph Φ s` at `(x, Φ x)`. -/
theorem ae_approxTangentPlane_lipschitzGraph {Φ Φ' : E → F} {s : Set E} {K K' : ℝ≥0}
    (hΦ : LipschitzOnWith K Φ s) (hΦ' : LipschitzWith K' Φ') (heq : EqOn Φ' Φ s) :
    ∀ᵐ x ∂volume, x ∈ s →
      IsApproximateTangentPlaneAt (finrank ℝ E) (lipschitzGraph Φ s)
        (WithLp.toLp 2 (x, Φ x)) (lipschitzGraphLinearSubspace (fderiv ℝ Φ' x)) ∧
      (∀ P, IsApproximateTangentPlaneAt (finrank ℝ E) (lipschitzGraph Φ s)
        (WithLp.toLp 2 (x, Φ x)) P → P = lipschitzGraphLinearSubspace (fderiv ℝ Φ' x)) ∧
      approxTangentPlane (finrank ℝ E) (lipschitzGraph Φ s) (WithLp.toLp 2 (x, Φ x)) =
        lipschitzGraphLinearSubspace (fderiv ℝ Φ' x) := by
  let γ : E → WithLp 2 (E × F) := fun y ↦ WithLp.toLp 2 (y, Φ y)
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap
  have hbi := biLipschitzOnWith_iff.mp (biLipschitzOnWith_lipschitzGraph hΦ)
  have hanti : AntilipschitzWith 1 (s.domRestrict γ) := fun u v ↦ hbi.1 u.property v.property
  filter_upwards [ae_offCenter_density_one s, hΦ'.ae_differentiableAt] with x hdens hdiff hxs
  let G : E →L[ℝ] WithLp 2 (E × F) := e.comp ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ Φ' x))
  have hinjG : Function.Injective G := fun _ _ h ↦ congrArg (fun p : WithLp 2 (E × F) ↦ p.ofLp.1) h
  have hγ_eq : EqOn γ (fun y ↦ WithLp.toLp 2 (y, Φ' y)) s :=
    fun y hy ↦ congrArg (fun w ↦ WithLp.toLp 2 (y, w)) (heq hy).symm
  have hγ_fderiv : HasFDerivWithinAt γ G s x := (e.hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk hdiff.hasFDerivAt)).hasFDerivWithinAt.congr hγ_eq (hγ_eq hxs)
  obtain ⟨hTan, hall⟩ := patch_isApproximateTangentPlaneAt_and_unique hbi.2 hanti Subset.rfl hxs
    (hdens hxs) hγ_fderiv hinjG
  exact ⟨hTan, hall, approxTangentPlane_eq_of_unique hTan hall⟩

/-- **Existence of a global Lipschitz extension with graph approximate tangent formula.** Given only
`hΦ : LipschitzOnWith K Φ s`, there exists a globally Lipschitz map `Φ' : E → F` agreeing with `Φ`
on `s` (with Lipschitz constant `lipschitzExtensionConstant F * K`) whose Fréchet derivative yields
the unique approximate tangent `(finrank ℝ E)`-plane of `lipschitzGraph Φ s` at Lebesgue-almost
every `x ∈ s`. -/
theorem exists_lipschitzWith_ae_approxTangentPlane_lipschitzGraph {Φ : E → F} {s : Set E} {K : ℝ≥0}
    (hΦ : LipschitzOnWith K Φ s) :
    ∃ Φ' : E → F, LipschitzWith (lipschitzExtensionConstant F * K) Φ' ∧ EqOn Φ' Φ s ∧
      ∀ᵐ x ∂volume, x ∈ s →
        IsApproximateTangentPlaneAt (finrank ℝ E) (lipschitzGraph Φ s)
          (WithLp.toLp 2 (x, Φ x)) (lipschitzGraphLinearSubspace (fderiv ℝ Φ' x)) ∧
        (∀ P, IsApproximateTangentPlaneAt (finrank ℝ E) (lipschitzGraph Φ s)
          (WithLp.toLp 2 (x, Φ x)) P → P = lipschitzGraphLinearSubspace (fderiv ℝ Φ' x)) ∧
        approxTangentPlane (finrank ℝ E) (lipschitzGraph Φ s) (WithLp.toLp 2 (x, Φ x)) =
          lipschitzGraphLinearSubspace (fderiv ℝ Φ' x) := by
  obtain ⟨Φ', hΦ', heq⟩ := hΦ.extend_finite_dimension
  exact ⟨Φ', hΦ', heq.symm, ae_approxTangentPlane_lipschitzGraph hΦ hΦ' heq.symm⟩
end LipschitzGraph
end MeasureTheory
