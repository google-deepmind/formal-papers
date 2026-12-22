module

public import PaperLib.Geometry.MeasureTheory.TangentialDerivative.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph

import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Pushforward of Approximate Tangent Planes and Explicit Tangential Jacobians

On finite-dimensional real inner product spaces `E` and `F` equipped with their Borel measurable
structures, we establish uniqueness of approximate tangential derivatives under approximate tangent
plane uniqueness, explicit formulas for `MeasureTheory.approxTangentialFDeriv` and
`MeasureTheory.approxTangentialJacobian`, pushforward stability of
`MeasureTheory.IsApproximateTangentPlaneAt` under differentiable locally bi-Lipschitz maps and
`C¹`-diffeomorphisms, explicit line (`k = 1`) and hyperplane (`k = finrank ℝ E - 1`) orientation
and tangential Jacobian identities, and concrete anisotropic planar examples.

## Main declarations

- `MeasureTheory.IsApproxTangentialFDerivAt.unique_of_unique_plane`,
  `MeasureTheory.approxTangentialFDeriv_eq_comp_starProjection`,
  `MeasureTheory.approxTangentialJacobian_eq_normDet_comp_subtypeL`:
  pointwise uniqueness of approximate tangential derivatives and explicit tangential derivative and
  area Jacobian formulas at unique approximate tangent points.
- `MeasureTheory.ae_approxTangentialJacobian_eq_normDet_comp_subtypeL`,
  `MeasureTheory.ae_approxTangentialJacobian_eq_normDet_approxTangentPlane`:
  `μHE[k]`-almost-everywhere tangential Jacobian formulas on countably `k`-rectifiable sets.
- `MeasureTheory.IsApproximateTangentPlaneAt.image_of_hasFDerivWithinAt`,
  `MeasureTheory.IsApproximateTangentPlaneAt.diffeomorph_image_of_ne_zero`,
  `MeasureTheory.IsApproximateTangentPlaneAt.diffeomorph_image`:
  pushforward of approximate tangent `k`-planes under injective within-set differentiable locally
  bi-Lipschitz maps and `C¹`-diffeomorphisms.
- `MeasureTheory.normDet_comp_span_singleton_subtypeL`,
  `MeasureTheory.map_span_singleton_eq_span_norm_inv_smul`,
  `MeasureTheory.map_orthogonal_span_singleton`,
  `MeasureTheory.map_orthogonal_span_singleton_unit`,
  `MeasureTheory.normDet_comp_orthogonal_span_singleton_subtypeL`:
  explicit unit-line (`k = 1`) and hyperplane (`k = finrank ℝ E - 1`) orientation and norm
  determinant formulas.
- `MeasureTheory.exists_anisotropic_pushforward_euclideanSpace_fin_two`,
  `MeasureTheory.exists_not_isApproximateTangentPlaneAt_zero_image_euclideanSpace_fin_two`:
  concrete anisotropic diffeomorphism example and non-injective projection counterexample in
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Pierre-Louis Antonsanti, Joan Glaunès, Thomas Benseghir, Vincent Jugnon, Irène Kaltenmark,
  *Partial Matching in the Space of Varifolds*, arXiv:2103.12441 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Set Filter Metric Module Topology MeasureTheory Measure
open scoped InnerProductSpace ENNReal NNReal Manifold ContDiff

namespace MeasureTheory

/-! ### Part 1: Uniqueness of Tangential Derivatives and Explicit Tangential Jacobians -/

section TangentialJacobianFormulas

private lemma slab_volume_div_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u : E} (hu : ‖u‖ = 1) (x : E)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    let ε : ℝ := 1 / (4 * (N : ℝ))
    volume {z ∈ closedBall x r | |⟪u, z - x⟫_ℝ| ≤ ε * r} /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r) ≤
        ((2 : ℝ≥0∞) ^ finrank ℝ E) / (N : ℝ≥0∞) := by
  intro ε
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let S : Set E := {z ∈ closedBall x r | |⟪u, z - x⟫_ℝ| ≤ ε * r}
  have hS_eq : S = closedBall x r ∩ {z : E | |⟪u, z - x⟫_ℝ| ≤ ε * r} := rfl
  have hSm : MeasurableSet S := hS_eq ▸ isClosed_closedBall.measurableSet.inter
    (isClosed_le (continuous_const.inner (continuous_id'.sub continuous_const)).abs
      continuous_const).measurableSet
  let shift (j : Fin N) (z : E) : E := z + ((j.val : ℝ) * (3 * ε * r)) • u
  have hdisj : Pairwise fun i j : Fin N ↦ Disjoint (shift i '' S) (shift j '' S) := by
    intro i j hij; rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    have hdiff : (((i.val : ℝ) - (j.val : ℝ)) * (3 * ε * r)) • u = (y₂ - x) - (y₁ - x) := by
      have hsub := congrArg (· - y₁ - ((j.val : ℝ) * (3 * ε * r)) • u) heq
      dsimp only [shift] at hsub
      calc (((i.val : ℝ) - (j.val : ℝ)) * (3 * ε * r)) • u
          = ((i.val : ℝ) * (3 * ε * r)) • u - ((j.val : ℝ) * (3 * ε * r)) • u := by
              rw [sub_mul, sub_smul]
        _ = y₂ - y₁ := by abel_nf at hsub ⊢; exact hsub.symm
        _ = (y₂ - x) - (y₁ - x) := by abel
    have hinner := congrArg (fun v ↦ |⟪u, v⟫_ℝ|) hdiff
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, abs_mul,
      abs_of_pos (by positivity : 0 < 3 * ε * r), inner_sub_right] at hinner
    have hij_ge : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hltR : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have hgtR : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonneg (by linarith)]
        linarith
    have h1 : 3 * ε * r ≤ |(i.val : ℝ) - (j.val : ℝ)| * (3 * ε * r) :=
      le_mul_of_one_le_left (by positivity) hij_ge
    have h2 : |⟪u, y₂ - x⟫_ℝ - ⟪u, y₁ - x⟫_ℝ| ≤ 2 * ε * r :=
      (abs_sub _ _).trans (by linarith [hy₁.2, hy₂.2])
    linarith [mul_pos hε_pos hr]
  have hsub_ball : (⋃ j : Fin N, shift j '' S) ⊆ closedBall x (2 * r) := by
    rintro _ ⟨_, ⟨j, rfl⟩, y, hy, rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    have hj_lt : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt.le
    have hstep : (j.val : ℝ) * (3 * ε * r) ≤ r := by
      have : (j.val : ℝ) * (3 * ε * r) ≤ (N : ℝ) * (3 * (1 / (4 * (N : ℝ))) * r) := by
        dsimp [ε]; gcongr
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      linarith [show (N : ℝ) * (3 * (1 / (4 * (N : ℝ))) * r) = (3 / 4 : ℝ) * r by field_simp]
    calc ‖shift j y - x‖ = ‖(y - x) + ((j.val : ℝ) * (3 * ε * r)) • u‖ := by
            dsimp [shift]; congr 1; abel
      _ ≤ ‖y - x‖ + ‖((j.val : ℝ) * (3 * ε * r)) • u‖ := norm_add_le _ _
      _ = dist y x + (j.val : ℝ) * (3 * ε * r) := by
            rw [dist_eq_norm, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
      _ ≤ r + r := add_le_add (mem_closedBall.mp hy.1) hstep
      _ = 2 * r := by ring
  have hshift_eq (j : Fin N) : shift j '' S = (· + -(((j.val : ℝ) * (3 * ε * r)) • u)) ⁻¹' S := by
    ext z; simp [shift]
  have hmeas_shift (j : Fin N) : MeasurableSet (shift j '' S) :=
    hshift_eq j ▸ hSm.preimage (measurable_id.add_const _)
  have hvol_shift (j : Fin N) : volume (shift j '' S) = volume S := by
    rw [hshift_eq j, measure_preimage_add_right]
  have hsum : (N : ℝ≥0∞) * volume S ≤ volume (closedBall x (2 * r)) := by
    calc (N : ℝ≥0∞) * volume S
        = ∑ _j : Fin N, volume S := by simp
      _ = ∑ j : Fin N, volume (shift j '' S) := by simp_rw [hvol_shift]
      _ = volume (⋃ j : Fin N, shift j '' S) :=
            (tsum_fintype _).symm.trans (measure_iUnion hdisj hmeas_shift).symm
      _ ≤ volume (closedBall x (2 * r)) := measure_mono hsub_ball
  let eE : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  have hvol_eucl : volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r) =
      volume (closedBall (0 : E) r) := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      ← eE.isometry.euclideanHausdorffMeasure_image,
      (by simp : eE '' closedBall 0 r = closedBall (0 : E) r),
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hvol_two : volume (closedBall x (2 * r)) =
      ((2 : ℝ≥0∞) ^ finrank ℝ E) * volume (closedBall (0 : E) r) := by
    rw [Measure.addHaar_closedBall_center volume x (2 * r),
      Measure.addHaar_closedBall_mul volume 0 zero_le_two hr.le,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hN_ne : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change volume S / volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r) ≤
    ((2 : ℝ≥0∞) ^ finrank ℝ E) / (N : ℝ≥0∞)
  rw [hvol_eucl, ENNReal.div_le_iff_le_mul (Or.inr (ENNReal.div_ne_top (ENNReal.pow_ne_top
    ENNReal.ofNat_ne_top) hN_ne)) (Or.inl measure_closedBall_lt_top.ne)]
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hN_ne)
    (Or.inl (ENNReal.natCast_ne_top N)), mul_comm _ (N : ℝ≥0∞), ← hvol_two]
  exact hsum

/-- **Pointwise uniqueness of approximate tangential derivatives under tangent-plane uniqueness.**
If `M` admits a unique approximate tangent `k`-plane `P` at `x`, then `f : E → F` admits at most
one approximate tangential derivative along `M` at `x`. -/
theorem IsApproxTangentialFDerivAt.unique_of_unique_plane {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E → F} {M : Set E} {x : E}
    {P : Submodule ℝ E} {L₁ L₂ : E →L[ℝ] F} (hP : IsApproximateTangentPlaneAt k M x P)
    (hP_uniq : ∀ Q, IsApproximateTangentPlaneAt k M x Q → Q = P)
    (h₁ : IsApproxTangentialFDerivAt k f M L₁ x)
    (h₂ : IsApproxTangentialFDerivAt k f M L₂ x) : L₁ = L₂ := by
  obtain ⟨P₁, hP₁, hcomp₁, herr₁⟩ := isApproxTangentialFDerivAt_iff.mp h₁
  obtain ⟨P₂, hP₂, hcomp₂, herr₂⟩ := isApproxTangentialFDerivAt_iff.mp h₂
  rw [hP_uniq P₁ hP₁] at hcomp₁; rw [hP_uniq P₂ hP₂] at hcomp₂
  obtain ⟨hdimP, hdensP, hconeP⟩ := isApproximateTangentPlaneAt_iff.mp hP
  by_contra hne
  let Δ : E →L[ℝ] F := L₁ - L₂
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hne
  have hΔ_comp : Δ.comp P.starProjection = Δ := by
    dsimp [Δ]; rw [ContinuousLinearMap.sub_comp, hcomp₁, hcomp₂]
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : E, Δ z₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΔ_ne (ContinuousLinearMap.ext hall)
  let v₀ : P := P.orthogonalProjectionOnto z₀
  have hv₀_ne : Δ (v₀ : E) ≠ 0 := by
    have heq : Δ (v₀ : E) = Δ z₀ := by
      dsimp only [v₀]
      rw [← Submodule.starProjection_apply, ← ContinuousLinearMap.comp_apply, hΔ_comp]
    exact heq.symm ▸ hz₀
  obtain ⟨ξ, hξ_norm, hξ_val⟩ := exists_dual_vector ℝ (Δ (v₀ : E)) (norm_ne_zero_iff.mpr hv₀_ne)
  let ℓ : StrongDual ℝ P := (ξ.comp Δ).comp P.subtypeL
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by
    have hv := ContinuousLinearMap.ext_iff.mp h0 v₀
    simp only [ℓ, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      zero_apply] at hv
    rw [hξ_val, RCLike.ofReal_real_eq_id, id_eq, norm_eq_zero] at hv
    exact hv₀_ne hv
  let w : P := (InnerProductSpace.toDual ℝ P).symm ℓ
  have hw_ne : w ≠ 0 := by simpa [w] using hℓ_ne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let uP : P := ‖w‖⁻¹ • w
  have huP_norm : ‖uP‖ = 1 := norm_smul_inv_norm hw_ne
  let u : E := (uP : E)
  have hu_norm : ‖u‖ = 1 := huP_norm
  have hinner_le (v : E) : |⟪u, v⟫_ℝ| ≤ ‖w‖⁻¹ * ‖Δ v‖ := by
    have hproj : ⟪u, v⟫_ℝ = ⟪uP, P.orthogonalProjectionOnto v⟫_ℝ := by
      change ⟪u, v⟫_ℝ = ⟪(uP : E), (P.orthogonalProjectionOnto v : E)⟫_ℝ
      rw [← Submodule.starProjection_apply, ← P.inner_starProjection_left_eq_right,
        P.starProjection_eq_self_iff.mpr uP.property]
    have hval : ⟪uP, P.orthogonalProjectionOnto v⟫_ℝ = ‖w‖⁻¹ * ξ (Δ v) := by
      dsimp only [uP]
      rw [inner_smul_left, RCLike.conj_to_real,
        show ⟪w, P.orthogonalProjectionOnto v⟫_ℝ = ℓ (P.orthogonalProjectionOnto v) from
          InnerProductSpace.toDual_symm_apply,
        show ℓ (P.orthogonalProjectionOnto v) = ξ ((Δ.comp P.starProjection) v) from rfl, hΔ_comp]
    rw [hproj, hval, abs_mul, abs_of_pos (inv_pos.mpr hw_pos)]
    gcongr
    exact (Real.norm_eq_abs _).symm.trans_le ((ξ.le_opNorm (Δ v)).trans (by rw [hξ_norm, one_mul]))
  have herr_Δ (ε : ℝ) (hε : 0 < ε) : Tendsto (fun r ↦
      μHE[k] {z ∈ M ∩ closedBall x r | ε * dist z x < ‖Δ (z - x)‖} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((add_zero (0 : ℝ≥0∞)) ▸ (herr₁ (ε / 2) (half_pos hε)).add (herr₂ (ε / 2) (half_pos hε)))
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun r ↦ ?_)
    rw [← ENNReal.add_div]; gcongr
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rintro z ⟨hzM, hlt⟩
    by_contra hnot; rw [mem_union, not_or] at hnot
    have h1 : ‖f z - f x - L₁ (z - x)‖ ≤ (ε / 2) * dist z x :=
      not_lt.mp fun h ↦ hnot.1 ⟨hzM, h⟩
    have h2 : ‖f z - f x - L₂ (z - x)‖ ≤ (ε / 2) * dist z x :=
      not_lt.mp fun h ↦ hnot.2 ⟨hzM, h⟩
    have htri : ‖Δ (z - x)‖ ≤ ‖f z - f x - L₂ (z - x)‖ + ‖f z - f x - L₁ (z - x)‖ := by
      have heq : Δ (z - x) = (f z - f x - L₂ (z - x)) - (f z - f x - L₁ (z - x)) := by
        dsimp [Δ]; rw [sub_apply]; abel
      exact heq ▸ norm_sub_le _ _
    linarith
  have herr_u (ε : ℝ) (hε : 0 < ε) : Tendsto (fun r ↦
      μHE[k] {z ∈ M ∩ closedBall x r | ε * dist z x < |⟪u, z - x⟫_ℝ|} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (herr_Δ (‖w‖ * ε) (mul_pos hw_pos hε))
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun r ↦ ?_)
    refine ENNReal.div_le_div_right (measure_mono fun z hz ↦ ?_) _
    refine ⟨hz.1, ?_⟩
    have hbd := hinner_le (z - x)
    have : ‖w‖ * (ε * dist z x) < ‖w‖ * (‖w‖⁻¹ * ‖Δ (z - x)‖) :=
      mul_lt_mul_of_pos_left (hz.2.trans_le hbd) hw_pos
    rwa [← mul_assoc ‖w‖ ‖w‖⁻¹, mul_inv_cancel₀ hw_pos.ne', one_mul, ← mul_assoc] at this
  have hk_pos : 1 ≤ k := by
    have : 0 < finrank ℝ P := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨uP, norm_ne_zero_iff.mp
      (huP_norm.trans_ne one_ne_zero)⟩
    omega
  rcases lt_or_eq_of_le (hdimP ▸ P.finrank_le) with hk_lt | hk_eq
  · let Q' : Submodule ℝ E := ((ℝ ∙ uP)ᗮ : Submodule ℝ P).map P.subtype
    have hQ'_le : Q' ≤ P := Submodule.map_subtype_le P _
    have hQ'_dim : finrank ℝ Q' = k - 1 := by
      have heq : finrank ℝ Q' = finrank ℝ ↥((ℝ ∙ uP)ᗮ : Submodule ℝ P) :=
        (Submodule.equivMapOfInjective P.subtype Subtype.val_injective
          ((ℝ ∙ uP)ᗮ : Submodule ℝ P)).finrank_eq.symm
      have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ uP)
      have hspan : finrank ℝ ↥(ℝ ∙ uP) = 1 :=
        finrank_span_singleton (norm_ne_zero_iff.mp (huP_norm.trans_ne one_ne_zero))
      omega
    have hPorth_pos : 0 < finrank ℝ ↥Pᗮ := by
      have := Submodule.finrank_add_finrank_orthogonal P; omega
    obtain ⟨n₀, hn₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hPorth_pos
    let n : E := (n₀ : E)
    have hn_ne : n ≠ 0 := fun h0 ↦ hn₀_ne (Subtype.ext h0)
    let Q : Submodule ℝ E := Q' ⊔ (ℝ ∙ n)
    have hinf_bot : Q' ⊓ (ℝ ∙ n) = ⊥ := by
      rw [eq_bot_iff]; intro y hy
      have hyP : y ∈ P := hQ'_le hy.1
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy.2
      have hyPorth : c • n ∈ Pᗮ := Pᗮ.smul_mem c n₀.property
      have hmem : c • n ∈ P ⊓ Pᗮ := Submodule.mem_inf.mpr ⟨hyP, hyPorth⟩
      rwa [P.inf_orthogonal_eq_bot] at hmem
    have hQ_dim : finrank ℝ Q = k := by
      have hsup : finrank ℝ Q + finrank ℝ ↥(Q' ⊓ (ℝ ∙ n)) =
          finrank ℝ Q' + finrank ℝ ↥(ℝ ∙ n) :=
        Submodule.finrank_sup_add_finrank_inf_eq Q' (ℝ ∙ n)
      rw [hinf_bot, finrank_bot, add_zero, hQ'_dim, finrank_span_singleton hn_ne] at hsup
      omega
    have hQ_tan : IsApproximateTangentPlaneAt k M x Q := by
      refine isApproximateTangentPlaneAt_iff.mpr ⟨hQ_dim, hdensP, fun ε hε ↦ ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((add_zero (0 : ℝ≥0∞)) ▸ (hconeP (ε / 2) (half_pos hε)).add (herr_u (ε / 2) (half_pos hε)))
        (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun r ↦ ?_)
      rw [← ENNReal.add_div]; gcongr
      refine (measure_mono ?_).trans (measure_union_le _ _)
      rintro z ⟨hzM, hlt⟩
      let qP : P :=
        P.orthogonalProjectionOnto (z - x) - ⟪uP, P.orthogonalProjectionOnto (z - x)⟫_ℝ • uP
      have hqP_mem : qP ∈ ((ℝ ∙ uP)ᗮ : Submodule ℝ P) := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        change ⟪uP, P.orthogonalProjectionOnto (z - x) -
          ⟪uP, P.orthogonalProjectionOnto (z - x)⟫_ℝ • uP⟫_ℝ = 0
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          huP_norm, one_pow, mul_one, sub_self]
      have hq_mem : (qP : E) ∈ Q := Submodule.mem_sup_left ⟨qP, hqP_mem, rfl⟩
      have hdist_Q : infDist (z - x) (Q : Set E) ≤ infDist (z - x) (P : Set E) +
          |⟪u, z - x⟫_ℝ| := by
        have hproj_u : ⟪uP, P.orthogonalProjectionOnto (z - x)⟫_ℝ = ⟪u, z - x⟫_ℝ := by
          change ⟪(uP : E), (P.orthogonalProjectionOnto (z - x) : E)⟫_ℝ = ⟪u, z - x⟫_ℝ
          rw [← Submodule.starProjection_apply, ← P.inner_starProjection_left_eq_right,
            P.starProjection_eq_self_iff.mpr uP.property]
        have hdecomp : (z - x) - (qP : E) = Pᗮ.starProjection (z - x) + ⟪u, z - x⟫_ℝ • u := by
          change (z - x) - (P.starProjection (z - x) -
            ⟪uP, P.orthogonalProjectionOnto (z - x)⟫_ℝ • u) = _
          rw [hproj_u, P.starProjection_orthogonal_val]; abel
        have horth := Pᗮ.norm_starProjection_eq_infDist (z - x)
        rw [Submodule.orthogonal_orthogonal] at horth
        calc infDist (z - x) (Q : Set E) ≤ dist (z - x) (qP : E) :=
              infDist_le_dist_of_mem hq_mem
          _ = ‖(z - x) - (qP : E)‖ := dist_eq_norm _ _
          _ ≤ ‖Pᗮ.starProjection (z - x)‖ + ‖⟪u, z - x⟫_ℝ • u‖ := hdecomp ▸ norm_add_le _ _
          _ = infDist (z - x) (P : Set E) + |⟪u, z - x⟫_ℝ| := by
              rw [horth, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
      by_contra hnot; rw [mem_union, not_or] at hnot
      have h1 : infDist (z - x) (P : Set E) ≤ (ε / 2) * dist z x :=
        not_lt.mp fun h ↦ hnot.1 ⟨hzM, h⟩
      have h2 : |⟪u, z - x⟫_ℝ| ≤ (ε / 2) * dist z x :=
        not_lt.mp fun h ↦ hnot.2 ⟨hzM, h⟩
      linarith
    have hQP := hP_uniq Q hQ_tan
    have hnP : n ∈ P := hQP ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self n)
    have hn_bot : n ∈ (⊥ : Submodule ℝ E) :=
      P.inf_orthogonal_eq_bot ▸ Submodule.mem_inf.mpr ⟨hnP, n₀.property⟩
    exact hn_ne ((Submodule.mem_bot ℝ).mp hn_bot)
  · subst hk_eq
    obtain ⟨c, hc_pos, hc_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdensP
    have hc_real : 0 < (c : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hc_pos)
    let N : ℕ := ⌈(2 : ℝ) ^ finrank ℝ E / (c : ℝ)⌉₊ + 1
    have hN_ge : 1 ≤ N := Nat.le_add_left 1 _
    let ε : ℝ := 1 / (4 * (N : ℝ))
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hratio_le : ((2 : ℝ≥0∞) ^ finrank ℝ E) / (N : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by
      have hN_gt : (2 : ℝ) ^ finrank ℝ E / (c : ℝ) < (N : ℝ) := by
        dsimp [N]; push_cast; linarith [Nat.le_ceil ((2 : ℝ) ^ finrank ℝ E / (c : ℝ))]
      have hmul : (2 : ℝ) ^ finrank ℝ E ≤ (c : ℝ) * (N : ℝ) := by
        linarith [(div_lt_iff₀ hc_real).mp hN_gt]
      rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
        (Or.inl (ENNReal.natCast_ne_top N))]
      have hcast : ((2 : ℝ≥0∞) ^ finrank ℝ E) = ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) := by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      have hcastR : (c : ℝ≥0∞) * (N : ℝ≥0∞) = ENNReal.ofReal ((c : ℝ) * (N : ℝ)) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_natCast]
      rw [hcast, hcastR]; exact ENNReal.ofReal_le_ofReal hmul
    let g (r : ℝ) : ℝ≥0∞ :=
      μHE[finrank ℝ E] {z ∈ M ∩ closedBall x r | ε * dist z x < |⟪u, z - x⟫_ℝ|} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r)
    have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0) := herr_u ε hε_pos
    have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        μHE[finrank ℝ E] (M ∩ closedBall x r) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r) ≤
            g r + (c : ℝ≥0∞) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hcov : M ∩ closedBall x r ⊆
          {z ∈ M ∩ closedBall x r | ε * dist z x < |⟪u, z - x⟫_ℝ|} ∪
            {z ∈ closedBall x r | |⟪u, z - x⟫_ℝ| ≤ ε * r} := fun z hz ↦ by
        rcases lt_or_ge (ε * dist z x) |⟪u, z - x⟫_ℝ| with hlt | hge
        · exact Or.inl ⟨hz, hlt⟩
        · exact Or.inr ⟨hz.2, hge.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz.2)
            hε_pos.le)⟩
      calc μHE[finrank ℝ E] (M ∩ closedBall x r) /
              volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r)
          ≤ (μHE[finrank ℝ E] {z ∈ M ∩ closedBall x r | ε * dist z x < |⟪u, z - x⟫_ℝ|} +
              μHE[finrank ℝ E] {z ∈ closedBall x r | |⟪u, z - x⟫_ℝ| ≤ ε * r}) /
                volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r) := by
            gcongr; exact (measure_mono hcov).trans (measure_union_le _ _)
        _ = g r + volume {z ∈ closedBall x r | |⟪u, z - x⟫_ℝ| ≤ ε * r} /
              volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r) := by
            rw [ENNReal.add_div]; congr 1
            rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E)]
        _ ≤ g r + (c : ℝ≥0∞) := by
            gcongr; exact (slab_volume_div_le hu_norm x hN_ge hr).trans hratio_le
    have hgc_lim : Tendsto (fun r ↦ g r + (c : ℝ≥0∞)) (𝓝[>] 0) (𝓝 (c : ℝ≥0∞)) := by
      simpa using hg_lim.add (tendsto_const_nhds (x := (c : ℝ≥0∞)))
    have hls_le : limsup (fun r ↦ μHE[finrank ℝ E] (M ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) r)) (𝓝[>] 0) ≤
          (c : ℝ≥0∞) :=
      (limsup_le_limsup hbound).trans_eq hgc_lim.limsup_eq
    exact not_lt_of_ge hls_le hc_lt

/-- Explicit formula for `approxTangentialFDeriv` when `f` has Fréchet derivative `D` within `M` at
`x` and `P` is the unique approximate tangent `k`-plane of `M` at `x`. -/
theorem approxTangentialFDeriv_eq_comp_starProjection {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E → F} {M : Set E} {D : E →L[ℝ] F}
    {x : E} {P : Submodule ℝ E} (hf : HasFDerivWithinAt f D M x)
    (hP : IsApproximateTangentPlaneAt k M x P)
    (hP_uniq : ∀ Q, IsApproximateTangentPlaneAt k M x Q → Q = P) :
    approxTangentialFDeriv k f M x = D.comp P.starProjection :=
  approxTangentialFDeriv_eq_of_unique hP hP_uniq (hf.isApproxTangentialFDerivAt hP)
    fun _ hL' ↦ IsApproxTangentialFDerivAt.unique_of_unique_plane hP hP_uniq hL'
      (hf.isApproxTangentialFDerivAt hP)

/-- Explicit formula `J^M_k f(x) = (D ∘ P.subtypeL).normDet` when `f` has Fréchet derivative `D`
within `M` at `x` and `P` is the unique approximate tangent `k`-plane of `M` at `x`. -/
theorem approxTangentialJacobian_eq_normDet_comp_subtypeL {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ} {f : E → F} {M : Set E}
    {D : E →L[ℝ] F} {x : E} {P : Submodule ℝ E} (hf : HasFDerivWithinAt f D M x)
    (hP : IsApproximateTangentPlaneAt k M x P)
    (hP_uniq : ∀ Q, IsApproximateTangentPlaneAt k M x Q → Q = P) :
    approxTangentialJacobian k f M x = (D.comp P.subtypeL).normDet := by
  rw [approxTangentialJacobian_def, approxTangentialFDeriv_eq_comp_starProjection hf hP hP_uniq,
    approxTangentPlane_eq_of_unique hP hP_uniq, ContinuousLinearMap.comp_assoc]
  have hsub : P.starProjection.comp P.subtypeL = P.subtypeL := by
    ext p; exact P.starProjection_eq_self_iff.mpr p.property
  rw [hsub]

/-- Almost-everywhere tangential Jacobian formula on a `μHE[k]`-null-measurable countably
`k`-rectifiable subset `M ⊆ E`. -/
theorem ae_approxTangentialJacobian_eq_normDet_comp_subtypeL {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ} {M : Set E} {f : E → F}
    {D : E → E →L[ℝ] F} (hM : TauCeti.CountablyRectifiable k M) (hMm : NullMeasurableSet M μHE[k])
    (hf : ∀ x ∈ M, HasFDerivWithinAt f (D x) M x) :
    ∀ᵐ x ∂(μHE[k].restrict M), ∀ P : Submodule ℝ E,
      IsApproximateTangentPlaneAt k M x P →
        approxTangentialJacobian k f M x = ((D x).comp P.subtypeL).normDet := by
  rw [ae_restrict_iff'₀ hMm]
  filter_upwards [hM.ae_unique_isApproximateTangentPlaneAt] with x huniq hxM P hP
  exact approxTangentialJacobian_eq_normDet_comp_subtypeL (hf x hxM) hP
    fun Q hQ ↦ huniq hxM Q P hQ hP

/-- Almost-everywhere existence of the canonical approximate tangent `k`-plane and explicit
tangential Jacobian formula on a locally finite countably `k`-rectifiable subset `M ⊆ E`. -/
theorem ae_approxTangentialJacobian_eq_normDet_approxTangentPlane {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ} {M : Set E}
    [IsLocallyFiniteMeasure (μHE[k].restrict M)] {f : E → F} {D : E → E →L[ℝ] F}
    (hM : TauCeti.CountablyRectifiable k M) (hMm : NullMeasurableSet M μHE[k])
    (hf : ∀ x ∈ M, HasFDerivWithinAt f (D x) M x) :
    ∀ᵐ x ∂(μHE[k].restrict M), IsApproximateTangentPlaneAt k M x (approxTangentPlane k M x) ∧
      approxTangentialJacobian k f M x =
        ((D x).comp (approxTangentPlane k M x).subtypeL).normDet := by
  rw [ae_restrict_iff'₀ hMm]
  filter_upwards [hM.ae_isApproximateTangentPlaneAt_approxTangentPlane hMm] with x hx hxM
  obtain ⟨hTan, huniq⟩ := hx hxM
  exact ⟨hTan, approxTangentialJacobian_eq_normDet_comp_subtypeL (hf x hxM) hTan huniq⟩

end TangentialJacobianFormulas

/-! ### Part 2: Pushforward under Differentiable Bi-Lipschitz Maps and Diffeomorphisms -/

section Pushforward

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

private lemma volume_closedBall_fin_mul (k : ℕ) {c : ℝ≥0} (hc : 0 < (c : ℝ)) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ((c : ℝ) * ρ)) =
      ((c : ℝ≥0∞) ^ k) * volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ) := by
  rw [Measure.addHaar_closedBall_mul volume (0 : EuclideanSpace ℝ (Fin k)) hc.le hρ.le,
    finrank_euclideanSpace_fin, ENNReal.ofReal_pow (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]

/-- **Pushforward of approximate tangent `k`-planes under locally bi-Lipschitz maps.**
If `x ∈ M`, `P` is an approximate tangent `k`-plane of `M` at `x`, `f` has injective Fréchet
derivative `D` within `M` at `x`, and `f` is locally bi-Lipschitz on `M ∩ closedBall x r` with
local image-ball pullback control at `f x`, then `P.map D.toLinearMap` is an approximate tangent
`k`-plane of `f '' M` at `f x`. -/
theorem IsApproximateTangentPlaneAt.image_of_hasFDerivWithinAt {k : ℕ} {M : Set E} {x : E}
    {P : Submodule ℝ E} {f : E → F} {D : E →L[ℝ] F} (hx : x ∈ M)
    (hP : IsApproximateTangentPlaneAt k M x P) (hinj : Function.Injective D)
    (hf : HasFDerivWithinAt f D M x)
    (hbi : ∃ r > 0, ∃ K L : ℝ≥0, LipschitzOnWith K f (M ∩ closedBall x r) ∧
      AntilipschitzWith L ((M ∩ closedBall x r).domRestrict f) ∧
      ∃ δ > 0, (f '' M) ∩ closedBall (f x) δ ⊆ f '' (M ∩ closedBall x r)) :
    IsApproximateTangentPlaneAt k (f '' M) (f x) (P.map D.toLinearMap) := by
  obtain ⟨hdim, hdens, hcone⟩ := isApproximateTangentPlaneAt_iff.mp hP
  obtain ⟨r₀, hr₀, K, L, hLip, hAnti, δ₀, hδ₀, hpull⟩ := hbi
  let K' : ℝ≥0 := max K 1
  let L' : ℝ≥0 := max L 1
  have hK' : 0 < (K' : ℝ) := by
    dsimp [K']; exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hL' : 0 < (L' : ℝ) := by
    dsimp [L']; exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  let B₀ : Set E := M ∩ closedBall x r₀
  have hxB₀ : x ∈ B₀ := ⟨hx, mem_closedBall_self hr₀.le⟩
  have : Nonempty E := ⟨x⟩
  have hLip' : LipschitzOnWith K' f B₀ := hLip.weaken (le_max_left K 1)
  have hAnti' : AntilipschitzWith L' (B₀.domRestrict f) := fun a b ↦
    (hAnti a b).trans (by gcongr; exact le_max_left L 1)
  have hinjB₀ : InjOn f B₀ := injOn_iff_injective.mpr hAnti'.injective
  have hinv : LipschitzOnWith L' (Function.invFunOn f B₀) (f '' B₀) :=
    lipschitzOnWith_iff_restrict.mpr (hAnti'.to_rightInvOn' (fun _ hy ↦ Function.invFunOn_mem hy)
      fun _ hy ↦ Function.invFunOn_eq hy)
  let C : ℝ≥0∞ := ((K' : ℝ≥0∞) ^ k) * ((L' : ℝ≥0∞) ^ k)
  have hC_top : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  refine isApproximateTangentPlaneAt_iff.mpr ⟨?_, ?_, fun ε hε ↦ ?_⟩
  · exact (Submodule.equivMapOfInjective D.toLinearMap hinj P).finrank_eq.symm.trans hdim
  · let φ (t : ℝ) : ℝ≥0∞ :=
      μHE[k] ((f '' M) ∩ closedBall (f x) t) / volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) t)
    let ψ (ρ : ℝ) : ℝ≥0∞ :=
      μHE[k] (M ∩ closedBall x ρ) / volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ)
    by_contra hle
    have hls0 : limsup φ (𝓝[>] 0) ≤ 0 := not_lt.mp hle
    have hφ_lim : Tendsto φ (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_le_liminf_of_limsup_le bot_le hls0
        ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩ ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩
    have hφ_comp : Tendsto (fun ρ ↦ C * φ ((K' : ℝ) * ρ)) (𝓝[>] 0) (𝓝 0) :=
      mul_zero C ▸ ENNReal.Tendsto.const_mul
        (hφ_lim.comp (tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero hK').ge)) (Or.inr hC_top)
    have hψ_lim : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hφ_comp
        (Eventually.of_forall fun _ ↦ bot_le) ?_
      filter_upwards [Ioo_mem_nhdsGT hr₀] with ρ ⟨hρ_pos, hρ_lt⟩
      have hsubB₀ : M ∩ closedBall x ρ ⊆ B₀ :=
        inter_subset_inter_right M (closedBall_subset_closedBall hρ_lt.le)
      have himg_sub : f '' (M ∩ closedBall x ρ) ⊆ (f '' M) ∩ closedBall (f x) ((K' : ℝ) * ρ) := by
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨⟨z, hz.1, rfl⟩, mem_closedBall.mpr ?_⟩
        exact (hLip'.dist_le_mul z (hsubB₀ hz) x hxB₀).trans
          (by gcongr; exact mem_closedBall.mp hz.2)
      have hmeas_le : μHE[k] (M ∩ closedBall x ρ) ≤
          ((L' : ℝ≥0∞) ^ k) * μHE[k] ((f '' M) ∩ closedBall (f x) ((K' : ℝ) * ρ)) := by
        calc μHE[k] (M ∩ closedBall x ρ)
            = μHE[k] (Function.invFunOn f B₀ '' (f '' (M ∩ closedBall x ρ))) := by
                rw [hinjB₀.leftInvOn_invFunOn.image_image' hsubB₀]
          _ ≤ ((L' : ℝ≥0∞) ^ k) * μHE[k] (f '' (M ∩ closedBall x ρ)) :=
                (hinv.mono (image_mono hsubB₀)).euclideanHausdorffMeasure_image_le k
          _ ≤ ((L' : ℝ≥0∞) ^ k) * μHE[k] ((f '' M) ∩ closedBall (f x) ((K' : ℝ) * ρ)) := by
                gcongr
      have hK'_pow_ne : ((K' : ℝ≥0∞) ^ k) ≠ 0 :=
        pow_ne_zero k (ENNReal.coe_ne_zero.mpr (NNReal.coe_pos.mp hK').ne')
      have hK'_pow_top : ((K' : ℝ≥0∞) ^ k) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
      dsimp only [ψ, φ, C]
      rw [volume_closedBall_fin_mul k hK' hρ_pos, div_eq_mul_inv (μHE[k] ((f '' M) ∩ _)),
        ENNReal.mul_inv (Or.inl hK'_pow_ne) (Or.inl hK'_pow_top)]
      calc μHE[k] (M ∩ closedBall x ρ) / volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ)
          ≤ (((L' : ℝ≥0∞) ^ k) * μHE[k] ((f '' M) ∩ closedBall (f x) ((K' : ℝ) * ρ))) *
              (volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ))⁻¹ := by
                rw [div_eq_mul_inv]; gcongr
        _ = 1 * (((L' : ℝ≥0∞) ^ k) * μHE[k] ((f '' M) ∩ closedBall (f x) ((K' : ℝ) * ρ)) *
              (volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ))⁻¹) := (one_mul _).symm
        _ = (((K' : ℝ≥0∞) ^ k) * ((K' : ℝ≥0∞) ^ k)⁻¹) *
              (((L' : ℝ≥0∞) ^ k) * μHE[k] ((f '' M) ∩ closedBall (f x) ((K' : ℝ) * ρ)) *
                (volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ))⁻¹) := by
              rw [ENNReal.mul_inv_cancel hK'_pow_ne hK'_pow_top]
        _ = (((K' : ℝ≥0∞) ^ k) * ((L' : ℝ≥0∞) ^ k)) *
              (μHE[k] ((f '' M) ∩ closedBall (f x) ((K' : ℝ) * ρ)) *
                ((((K' : ℝ≥0∞) ^ k)⁻¹ *
                  (volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ))⁻¹))) := by ring
    exact hdens.ne' hψ_lim.limsup_eq
  · let η : ℝ := ε / (2 * (L' : ℝ))
    have hη : 0 < η := div_pos hε (by positivity)
    let ε₀ : ℝ := ε / (2 * (L' : ℝ) * (‖D‖ + 1))
    have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
    obtain ⟨r₁, hr₁, hrem⟩ := Metric.eventually_nhds_iff_ball.mp
      (eventually_nhdsWithin_iff.mp (hf.isLittleO.bound hη))
    let ρ_max : ℝ := min δ₀ (min r₀ r₁ / (L' : ℝ))
    have hρ_max : 0 < ρ_max := lt_min hδ₀ (div_pos (lt_min hr₀ hr₁) hL')
    have hcone_comp : Tendsto (fun ρ ↦ C * (μHE[k] {z ∈ M ∩ closedBall x ((L' : ℝ) * ρ) |
        ε₀ * dist z x < infDist (z - x) (P : Set E)} /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ((L' : ℝ) * ρ)))) (𝓝[>] 0) (𝓝 0) :=
      mul_zero C ▸ ENNReal.Tendsto.const_mul
        ((hcone ε₀ hε₀).comp (tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero hL').ge))
        (Or.inr hC_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcone_comp
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hρ_max] with ρ ⟨hρ_pos, hρ_lt⟩
    have hρ_δ₀ : ρ < δ₀ := hρ_lt.trans_le (min_le_left _ _)
    have hLρ_lt : (L' : ℝ) * ρ < min r₀ r₁ := by
      have := hρ_lt.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ hL', mul_comm] at this
    have hLρ_r₀ : (L' : ℝ) * ρ < r₀ := hLρ_lt.trans_le (min_le_left _ _)
    have hLρ_r₁ : (L' : ℝ) * ρ < r₁ := hLρ_lt.trans_le (min_le_right _ _)
    let E_cone : Set E := {z ∈ M ∩ closedBall x ((L' : ℝ) * ρ) |
      ε₀ * dist z x < infDist (z - x) (P : Set E)}
    let F_cone : Set F := {y ∈ (f '' M) ∩ closedBall (f x) ρ |
      ε * dist y (f x) < infDist (y - f x) (P.map D.toLinearMap : Set F)}
    have hE_sub : E_cone ⊆ B₀ := fun z hz ↦
      ⟨hz.1.1, closedBall_subset_closedBall hLρ_r₀.le hz.1.2⟩
    have hF_sub : F_cone ⊆ f '' E_cone := by
      rintro y ⟨⟨hyM, hyB⟩, hlt⟩
      have hy_pull : y ∈ f '' B₀ :=
        hpull ⟨hyM, closedBall_subset_closedBall hρ_δ₀.le hyB⟩
      obtain ⟨z, hzB₀, rfl⟩ := hy_pull
      have hdist_zx : dist z x ≤ (L' : ℝ) * dist (f z) (f x) :=
        hAnti'.le_mul_dist ⟨z, hzB₀⟩ ⟨x, hxB₀⟩
      have hz_ball : z ∈ closedBall x ((L' : ℝ) * ρ) :=
        mem_closedBall.mpr (hdist_zx.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hyB)
          hL'.le))
      refine ⟨z, ⟨⟨hzB₀.1, hz_ball⟩, ?_⟩, rfl⟩
      have hz_r₁ : z ∈ ball x r₁ :=
        mem_ball.mpr ((mem_closedBall.mp hz_ball).trans_lt hLρ_r₁)
      have hfz_rem : ‖f z - f x - D (z - x)‖ ≤ η * dist z x := by
        simpa only [dist_eq_norm] using hrem z hz_r₁ hzB₀.1
      let p : E := P.starProjection (z - x)
      have hDp_mem : D p ∈ P.map D.toLinearMap := ⟨p, P.starProjection_apply_mem _, rfl⟩
      have horth := Pᗮ.norm_starProjection_eq_infDist (z - x)
      rw [Submodule.orthogonal_orthogonal] at horth
      have hinf_le : infDist (f z - f x) (P.map D.toLinearMap : Set F) ≤
          η * dist z x + (‖D‖ + 1) * infDist (z - x) (P : Set E) := by
        have hsplit : (f z - f x) - D p =
            (f z - f x - D (z - x)) + D (Pᗮ.starProjection (z - x)) := by
          simp only [p, P.starProjection_orthogonal_val, map_sub]; abel
        calc infDist (f z - f x) (P.map D.toLinearMap : Set F)
            ≤ dist (f z - f x) (D p) := infDist_le_dist_of_mem hDp_mem
          _ = ‖(f z - f x) - D p‖ := dist_eq_norm _ _
          _ ≤ ‖f z - f x - D (z - x)‖ + ‖D (Pᗮ.starProjection (z - x))‖ := hsplit ▸ norm_add_le _ _
          _ ≤ η * dist z x + (‖D‖ + 1) * infDist (z - x) (P : Set E) :=
                add_le_add hfz_rem ((horth ▸ D.le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) infDist_nonneg))
      have hlow : (ε / (L' : ℝ)) * dist z x ≤ ε * dist (f z) (f x) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hL', mul_assoc, mul_comm (dist (f z) (f x))]
        exact mul_le_mul_of_nonneg_left hdist_zx hε.le
      have hstrict : (ε / (L' : ℝ) - η) * dist z x < (‖D‖ + 1) * infDist (z - x) (P : Set E) := by
        linarith [hlow.trans_lt (hlt.trans_le hinf_le)]
      have hcoef : (ε / (L' : ℝ) - η) = (‖D‖ + 1) * ε₀ := by
        have hD1 : (‖D‖ + 1 : ℝ) ≠ 0 := by positivity
        have hL0 : (L' : ℝ) ≠ 0 := hL'.ne'
        dsimp [η, ε₀]; field_simp; ring
      rw [hcoef, mul_assoc] at hstrict
      exact lt_of_mul_lt_mul_left hstrict (by positivity)
    have hmeas_le : μHE[k] F_cone ≤ ((K' : ℝ≥0∞) ^ k) * μHE[k] E_cone :=
      (measure_mono hF_sub).trans ((hLip'.mono hE_sub).euclideanHausdorffMeasure_image_le k)
    have hL'_pow_ne : ((L' : ℝ≥0∞) ^ k) ≠ 0 :=
      pow_ne_zero k (ENNReal.coe_ne_zero.mpr (NNReal.coe_pos.mp hL').ne')
    have hL'_pow_top : ((L' : ℝ≥0∞) ^ k) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    dsimp only [C]
    rw [volume_closedBall_fin_mul k hL' hρ_pos, div_eq_mul_inv (μHE[k] E_cone),
      ENNReal.mul_inv (Or.inl hL'_pow_ne) (Or.inl hL'_pow_top)]
    calc μHE[k] F_cone / volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ)
        ≤ (((K' : ℝ≥0∞) ^ k) * μHE[k] E_cone) *
            (volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ))⁻¹ := by
              rw [div_eq_mul_inv]; gcongr
      _ = 1 * ((((K' : ℝ≥0∞) ^ k) * μHE[k] E_cone) *
            (volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ))⁻¹) := (one_mul _).symm
      _ = (((L' : ℝ≥0∞) ^ k) * ((L' : ℝ≥0∞) ^ k)⁻¹) *
            ((((K' : ℝ≥0∞) ^ k) * μHE[k] E_cone) *
              (volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ))⁻¹) := by
            rw [ENNReal.mul_inv_cancel hL'_pow_ne hL'_pow_top]
      _ = (((K' : ℝ≥0∞) ^ k) * ((L' : ℝ≥0∞) ^ k)) *
            (μHE[k] E_cone * ((((L' : ℝ≥0∞) ^ k)⁻¹ *
              (volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ))⁻¹))) := by ring

private lemma one_le_withTop_enat_of_ne_zero {n : ℕ∞ω} (hn : n ≠ 0) : (1 : ℕ∞ω) ≤ n := by
  cases n with
  | top => exact le_top
  | coe m =>
    cases m with
    | top => exact WithTop.coe_le_coe.mpr le_top
    | coe d =>
      cases d with
      | zero => exact absurd rfl hn
      | succ d => exact WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.succ_pos d)

private lemma diffeomorph_forward {n : ℕ∞ω} (φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F n) (hn : n ≠ 0)
    {k : ℕ} {M : Set E} {x : E} {P : Submodule ℝ E} (hx : x ∈ M)
    (hP : IsApproximateTangentPlaneAt k M x P) :
    IsApproximateTangentPlaneAt k (φ '' M) (φ x) (P.map (fderiv ℝ φ x).toLinearMap) := by
  have hn1 : (1 : ℕ∞ω) ≤ n := one_le_withTop_enat_of_ne_zero hn
  have hφ1 : ContDiff ℝ 1 φ := φ.contDiff.of_le hn1
  have hψ1 : ContDiff ℝ 1 φ.symm := φ.symm.contDiff.of_le hn1
  have hφ_diff : Differentiable ℝ φ := hφ1.differentiable one_ne_zero
  have hψ_diff : Differentiable ℝ φ.symm := hψ1.differentiable one_ne_zero
  have hinv_deriv : (fderiv ℝ φ.symm (φ x)).comp (fderiv ℝ φ x) = ContinuousLinearMap.id ℝ E := by
    have hcomp := (hψ_diff (φ x)).hasFDerivAt.comp x (hφ_diff x).hasFDerivAt
    have hid : φ.symm ∘ φ = id := funext φ.symm_apply_apply
    rw [hid] at hcomp
    exact hcomp.unique (hasFDerivAt_id x)
  have hinj : Function.Injective (fderiv ℝ φ x) :=
    Function.LeftInverse.injective fun v ↦ by
      simpa using ContinuousLinearMap.ext_iff.mp hinv_deriv v
  obtain ⟨K, hK⟩ := (isCompact_closedBall x 1).bddAbove_image
    (continuous_nnNorm.comp (hφ1.continuous_fderiv one_ne_zero)).continuousOn
  have hLip_ball : LipschitzOnWith K φ (closedBall x 1) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun z _ ↦ hφ_diff z)
      (fun z hz ↦ hK ⟨z, hz, rfl⟩) (convex_closedBall x 1)
  obtain ⟨L, hL⟩ := (isCompact_closedBall (φ x) ((K : ℝ) + 1)).bddAbove_image
    (continuous_nnNorm.comp (hψ1.continuous_fderiv one_ne_zero)).continuousOn
  have hLip_symm : LipschitzOnWith L φ.symm (closedBall (φ x) ((K : ℝ) + 1)) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun y _ ↦ hψ_diff y)
      (fun y hy ↦ hL ⟨y, hy, rfl⟩) (convex_closedBall (φ x) ((K : ℝ) + 1))
  have hφ_maps : ∀ z ∈ closedBall x 1, φ z ∈ closedBall (φ x) ((K : ℝ) + 1) := fun z hz ↦ by
    refine mem_closedBall.mpr
      ((hLip_ball.dist_le_mul z hz x (mem_closedBall_self zero_le_one)).trans ?_)
    have hKd : (K : ℝ) * dist z x ≤ (K : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (NNReal.coe_nonneg K)
    linarith
  have hAnti_M : AntilipschitzWith L ((M ∩ closedBall x 1).domRestrict φ) := fun a b ↦ by
    have h := hLip_symm (hφ_maps a.val a.property.2) (hφ_maps b.val b.property.2)
    rw [φ.symm_apply_apply, φ.symm_apply_apply] at h
    exact h
  let δ : ℝ := min 1 (((L : ℝ) + 1)⁻¹)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine hP.image_of_hasFDerivWithinAt hx hinj (hφ_diff x).hasFDerivAt.hasFDerivWithinAt
    ⟨1, zero_lt_one, K, L, hLip_ball.mono inter_subset_right, hAnti_M, δ, hδ, ?_⟩
  rintro _ ⟨⟨z, hzM, rfl⟩, hyB⟩
  refine ⟨z, ⟨hzM, mem_closedBall.mpr ?_⟩, rfl⟩
  have hφz_in : φ z ∈ closedBall (φ x) ((K : ℝ) + 1) :=
    mem_closedBall.mpr ((mem_closedBall.mp hyB).trans
      ((min_le_left _ _).trans (by linarith [NNReal.coe_nonneg K])))
  have hdist := hLip_symm.dist_le_mul (φ z) hφz_in (φ x)
    (mem_closedBall_self (by positivity))
  rw [φ.symm_apply_apply, φ.symm_apply_apply] at hdist
  calc dist z x ≤ (L : ℝ) * dist (φ z) (φ x) := hdist
    _ ≤ ((L : ℝ) + 1) * (((L : ℝ) + 1)⁻¹) :=
          mul_le_mul (by linarith) ((mem_closedBall.mp hyB).trans (min_le_right _ _))
            dist_nonneg (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-- **Diffeomorphism invariance of approximate tangent `k`-planes.** For any `C^n`-diffeomorphism
`φ : E → F` with `n ≠ 0` and any `x ∈ M`, `P` is an approximate tangent `k`-plane of `M` at `x`
if and only if `P.map (fderiv ℝ φ x).toLinearMap` is an approximate tangent `k`-plane of `φ '' M`
at `φ x`. -/
theorem IsApproximateTangentPlaneAt.diffeomorph_image_of_ne_zero {n : ℕ∞ω}
    (φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F n) (hn : n ≠ 0) {k : ℕ} {M : Set E} {x : E}
    {P : Submodule ℝ E} (hx : x ∈ M) :
    IsApproximateTangentPlaneAt k M x P ↔
      IsApproximateTangentPlaneAt k (φ '' M) (φ x) (P.map (fderiv ℝ φ x).toLinearMap) := by
  refine ⟨diffeomorph_forward φ hn hx, fun himg ↦ ?_⟩
  have hn1 : (1 : ℕ∞ω) ≤ n := one_le_withTop_enat_of_ne_zero hn
  have hφ_diff : Differentiable ℝ φ := (φ.contDiff.of_le hn1).differentiable one_ne_zero
  have hψ_diff : Differentiable ℝ φ.symm := (φ.symm.contDiff.of_le hn1).differentiable one_ne_zero
  have hinv_deriv : (fderiv ℝ φ.symm (φ x)).comp (fderiv ℝ φ x) = ContinuousLinearMap.id ℝ E := by
    have hcomp := (hψ_diff (φ x)).hasFDerivAt.comp x (hφ_diff x).hasFDerivAt
    have hid : φ.symm ∘ φ = id := funext φ.symm_apply_apply
    rw [hid] at hcomp; exact hcomp.unique (hasFDerivAt_id x)
  have hφx : φ x ∈ φ '' M := ⟨x, hx, rfl⟩
  have hback := diffeomorph_forward φ.symm hn hφx himg
  have himg_eq : φ.symm '' (φ '' M) = M := by
    ext z; simp
  have hmap_eq :
      (P.map (fderiv ℝ φ x).toLinearMap).map (fderiv ℝ φ.symm (φ x)).toLinearMap = P := by
    rw [← Submodule.map_comp]
    change P.map (((fderiv ℝ φ.symm (φ x)).comp (fderiv ℝ φ x)).toLinearMap) = P
    rw [hinv_deriv]; exact Submodule.map_id P
  rwa [himg_eq, φ.symm_apply_apply, hmap_eq] at hback

/-- **`C¹`-diffeomorphism invariance of approximate tangent `k`-planes.** -/
theorem IsApproximateTangentPlaneAt.diffeomorph_image (φ : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F 1)
    {k : ℕ} {M : Set E} {x : E} {P : Submodule ℝ E} (hx : x ∈ M) :
    IsApproximateTangentPlaneAt k M x P ↔
      IsApproximateTangentPlaneAt k (φ '' M) (φ x) (P.map (fderiv ℝ φ x).toLinearMap) :=
  IsApproximateTangentPlaneAt.diffeomorph_image_of_ne_zero φ one_ne_zero hx

end Pushforward

/-! ### Part 3: Explicit Line (`k = 1`) and Hyperplane (`k = finrank ℝ E - 1`) Formulas -/

section LineAndHyperplaneFormulas

/-- Along the `1`-dimensional line `ℝ ∙ u` spanned by a unit vector `‖u‖ = 1`, the norm determinant
of `D` restricted to `ℝ ∙ u` equals `‖D u‖`. -/
theorem normDet_comp_span_singleton_subtypeL {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u : E} (hu : ‖u‖ = 1) (D : E →L[ℝ] F) :
    (D.comp (ℝ ∙ u).subtypeL).normDet = ‖D u‖ := by
  let u₀ : ↥(ℝ ∙ u) := ⟨u, Submodule.mem_span_singleton_self u⟩
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have horth : Orthonormal ℝ (fun _ : Unit ↦ u₀) :=
    orthonormal_iff_ite.mpr fun i j ↦ by
      simp [Subsingleton.elim i j, u₀, hu]
  have hcard : Fintype.card Unit = finrank ℝ ↥(ℝ ∙ u) := by
    rw [Fintype.card_unit, finrank_span_singleton hu_ne]
  let b_bas : Basis Unit ℝ ↥(ℝ ∙ u) := basisOfOrthonormalOfCardEqFinrank horth hcard
  let b : OrthonormalBasis Unit ℝ ↥(ℝ ∙ u) :=
    b_bas.toOrthonormalBasis ((coe_basisOfOrthonormalOfCardEqFinrank horth hcard).symm ▸ horth)
  have hb : b () = u₀ := by
    rw [Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hsq := ((D.comp (ℝ ∙ u).subtypeL).toLinearMap).normDet_sq_eq_det_gram b
  rw [Matrix.det_unique] at hsq
  simp only [Matrix.gram_apply, hb, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, u₀, real_inner_self_eq_norm_sq,
    RCLike.ofReal_real_eq_id, id_eq] at hsq
  exact (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (norm_nonneg (D u))).mp hsq

/-- Under an injective continuous linear map `D`, the image of `ℝ ∙ u` (`‖u‖ = 1`) is spanned by
the unit vector `‖D u‖⁻¹ • D u`. -/
theorem map_span_singleton_eq_span_norm_inv_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E} (hu : ‖u‖ = 1)
    {D : E →L[ℝ] F} (hinj : Function.Injective D) :
    D u ≠ 0 ∧ ‖‖D u‖⁻¹ • D u‖ = 1 ∧ (ℝ ∙ u).map D.toLinearMap = ℝ ∙ (‖D u‖⁻¹ • D u) := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hDu_ne : D u ≠ 0 := fun h0 ↦ hu_ne (hinj (h0.trans D.map_zero.symm))
  refine ⟨hDu_ne, norm_smul_inv_norm hDu_ne, ?_⟩
  rw [Submodule.map_span, Set.image_singleton, ContinuousLinearMap.coe_coe,
    Submodule.span_singleton_smul_eq (inv_ne_zero (norm_ne_zero_iff.mpr hDu_ne)).isUnit]

/-- Under a continuous linear equivalence `D : E ≃L[ℝ] E`, the image of the hyperplane `(ℝ ∙ u)ᗮ`
is `(ℝ ∙ (D.symm.toContinuousLinearMap.adjoint u))ᗮ`. -/
theorem map_orthogonal_span_singleton {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : E) (D : E ≃L[ℝ] E) :
    ((ℝ ∙ u)ᗮ).map D.toLinearMap = (ℝ ∙ (D.symm.toContinuousLinearMap.adjoint u))ᗮ := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_orthogonal_singleton_iff_inner_right]
  refine ⟨?_, fun hy ↦ ⟨D.symm y, ?_, D.apply_symm_apply y⟩⟩
  · rintro ⟨z, hz, rfl⟩
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪u, D.symm (D z)⟫_ℝ = 0
    rw [D.symm_apply_apply]
    exact hz
  · rwa [ContinuousLinearMap.adjoint_inner_left] at hy

/-- Unit-normal pushforward formula for `(ℝ ∙ u)ᗮ` under `D : E ≃L[ℝ] E` when `‖u‖ = 1`. -/
theorem map_orthogonal_span_singleton_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u : E} (hu : ‖u‖ = 1) (D : E ≃L[ℝ] E) :
    D.symm.toContinuousLinearMap.adjoint u ≠ 0 ∧
      ‖‖D.symm.toContinuousLinearMap.adjoint u‖⁻¹ •
        D.symm.toContinuousLinearMap.adjoint u‖ = 1 ∧
      ((ℝ ∙ u)ᗮ).map D.toLinearMap =
        (ℝ ∙ (‖D.symm.toContinuousLinearMap.adjoint u‖⁻¹ •
          D.symm.toContinuousLinearMap.adjoint u))ᗮ := by
  let v : E := D.symm.toContinuousLinearMap.adjoint u
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 : ⟪v, D u⟫_ℝ = 1 := by
      dsimp [v]; rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe,
        D.symm_apply_apply, real_inner_self_eq_norm_sq, hu, one_pow]
    rw [h0, inner_zero_left] at h1; exact zero_ne_one h1
  refine ⟨hv_ne, norm_smul_inv_norm hv_ne, ?_⟩
  rw [map_orthogonal_span_singleton,
    Submodule.span_singleton_smul_eq (inv_ne_zero (norm_ne_zero_iff.mpr hv_ne)).isUnit]

private noncomputable def unitOrthOrthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {w : E} (hw : ‖w‖ = 1) {m : ℕ}
    (bw : OrthonormalBasis (Fin m) ℝ ↥((ℝ ∙ w)ᗮ)) : OrthonormalBasis (Unit ⊕ Fin m) ℝ E := by
  let fw : Unit ⊕ Fin m → E := Sum.elim (fun _ ↦ w) (fun i ↦ (bw i : E))
  have horth : Orthonormal ℝ fw := orthonormal_iff_ite.mpr fun r c ↦ by
    cases r with
    | inl u₁ =>
      cases c with
      | inl u₂ => simp [fw, Subsingleton.elim u₁ u₂, hw]
      | inr j =>
        simp [fw, Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bw j).property]
    | inr i =>
      cases c with
      | inl _ =>
        simp [fw, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bw i).property]
      | inr j =>
        simpa [fw] using orthonormal_iff_ite.mp bw.orthonormal i j
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have hm : m = finrank ℝ ↥((ℝ ∙ w)ᗮ) := by
    simpa using (finrank_eq_card_basis bw.toBasis).symm
  have hcard : Fintype.card (Unit ⊕ Fin m) = finrank ℝ E := by
    have horth_dim := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
    rw [finrank_span_singleton hw_ne] at horth_dim
    simp [hm, horth_dim]
  exact (basisOfOrthonormalOfCardEqFinrank horth hcard).toOrthonormalBasis
    ((coe_basisOfOrthonormalOfCardEqFinrank horth hcard).symm ▸ horth)

private lemma unitOrthOrthonormalBasis_inl {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {w : E} (hw : ‖w‖ = 1) {m : ℕ}
    (bw : OrthonormalBasis (Fin m) ℝ ↥((ℝ ∙ w)ᗮ)) :
    unitOrthOrthonormalBasis hw bw (Sum.inl ()) = w := by
  simp [unitOrthOrthonormalBasis, Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank]

private lemma unitOrthOrthonormalBasis_inr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {w : E} (hw : ‖w‖ = 1) {m : ℕ}
    (bw : OrthonormalBasis (Fin m) ℝ ↥((ℝ ∙ w)ᗮ)) (i : Fin m) :
    unitOrthOrthonormalBasis hw bw (Sum.inr i) = (bw i : E) := by
  simp [unitOrthOrthonormalBasis, Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank]

/-- **Cofactor / hyperplane tangential Jacobian identity.** For `‖u‖ = 1` and `D : E ≃L[ℝ] E`, the
norm determinant of `D` restricted to `(ℝ ∙ u)ᗮ` equals
`|D.toLinearMap.det| * ‖D.symm.toContinuousLinearMap.adjoint u‖`. -/
theorem normDet_comp_orthogonal_span_singleton_subtypeL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u : E} (hu : ‖u‖ = 1) (D : E ≃L[ℝ] E) :
    (D.toContinuousLinearMap.comp (ℝ ∙ u)ᗮ.subtypeL).normDet =
      |D.toLinearMap.det| * ‖D.symm.toContinuousLinearMap.adjoint u‖ := by
  let v : E := D.symm.toContinuousLinearMap.adjoint u
  obtain ⟨hv_ne, he, hmap_e⟩ := map_orthogonal_span_singleton_unit hu D
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let e : E := ‖v‖⁻¹ • v
  let Hu : Submodule ℝ E := (ℝ ∙ u)ᗮ
  let He : Submodule ℝ E := (ℝ ∙ e)ᗮ
  have hmem_He (w : Hu) : D w ∈ He := by
    change D w ∈ (ℝ ∙ e)ᗮ
    rw [← hmap_e]
    exact ⟨w, w.property, rfl⟩
  let T : Hu →ₗ[ℝ] He := (D.toLinearMap.comp Hu.subtype).codRestrict He hmem_He
  have hT_normDet : T.normDet = (D.toContinuousLinearMap.comp Hu.subtypeL).normDet := by
    let bu0 := stdOrthonormalBasis ℝ Hu
    have h1 := T.normDet_sq_eq_det_gram bu0
    have h2 := ((D.toContinuousLinearMap.comp Hu.subtypeL).toLinearMap).normDet_sq_eq_det_gram bu0
    have hgram : Matrix.gram ℝ (fun i ↦ T (bu0 i)) =
        Matrix.gram ℝ (fun i ↦ (D.toContinuousLinearMap.comp Hu.subtypeL) (bu0 i)) := by
      ext i j; rfl
    rw [hgram] at h1
    have hsq : T.normDet ^ 2 = (D.toContinuousLinearMap.comp Hu.subtypeL).normDet ^ 2 :=
      RCLike.ofReal_injective (K := ℝ) (h1.trans h2.symm)
    exact (sq_eq_sq₀ T.normDet_nonneg (LinearMap.normDet_nonneg _)).mp hsq
  have hdim_eq : finrank ℝ Hu = finrank ℝ He := by
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton hu_ne] at h1
    rw [finrank_span_singleton he_ne] at h2
    dsimp only [Hu, He]
    omega
  let bu : OrthonormalBasis (Fin (finrank ℝ Hu)) ℝ Hu := stdOrthonormalBasis ℝ Hu
  let be : OrthonormalBasis (Fin (finrank ℝ Hu)) ℝ He :=
    (stdOrthonormalBasis ℝ He).reindex (finCongr hdim_eq.symm)
  let Bu := unitOrthOrthonormalBasis hu bu
  let Be := unitOrthOrthonormalBasis he be
  let A₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ ‖v‖⁻¹
  let A₂₁ : Matrix (Fin (finrank ℝ Hu)) Unit ℝ := Matrix.of fun i _ ↦ ⟪(be i : E), D u⟫_ℝ
  have hmat : D.toLinearMap.toMatrix Bu.toBasis Be.toBasis =
      Matrix.fromBlocks A₁₁ 0 A₂₁ (T.toMatrix bu.toBasis be.toBasis) := by
    refine Matrix.ext fun r c ↦ ?_
    rw [LinearMap.toMatrix_apply, Be.coe_toBasis_repr_apply, Be.repr_apply_apply,
      Bu.coe_toBasis]
    cases r with
    | inl u₁ =>
      cases c with
      | inl u₂ =>
        rw [Subsingleton.elim u₁ (), Subsingleton.elim u₂ (), Matrix.fromBlocks_apply₁₁,
          unitOrthOrthonormalBasis_inl, unitOrthOrthonormalBasis_inl]
        dsimp [A₁₁, e, v]
        rw [inner_smul_left, RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearEquiv.coe_coe, D.symm_apply_apply, real_inner_self_eq_norm_sq, hu,
          one_pow, mul_one]
      | inr j =>
        rw [Subsingleton.elim u₁ (), Matrix.fromBlocks_apply₁₂,
          unitOrthOrthonormalBasis_inl, unitOrthOrthonormalBasis_inr]
        simpa using Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hmem_He (bu j))
    | inr i =>
      cases c with
      | inl u₂ =>
        rw [Subsingleton.elim u₂ (), Matrix.fromBlocks_apply₂₁,
          unitOrthOrthonormalBasis_inr, unitOrthOrthonormalBasis_inl]
        rfl
      | inr j =>
        rw [Matrix.fromBlocks_apply₂₂, unitOrthOrthonormalBasis_inr, unitOrthOrthonormalBasis_inr,
          LinearMap.toMatrix_apply, be.coe_toBasis_repr_apply, be.repr_apply_apply,
          bu.coe_toBasis]
        rfl
  have hdet_mat : (D.toLinearMap.toMatrix Bu.toBasis Be.toBasis).det =
      ‖v‖⁻¹ * (T.toMatrix bu.toBasis be.toBasis).det := by
    rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]; rfl
  have hnormD : |D.toLinearMap.det| = ‖v‖⁻¹ * T.normDet := by
    have h1 := D.toLinearMap.normDet_eq_norm_det
    have h2 := D.toLinearMap.normDet_eq_norm_det_toMatrix Bu Be
    have h3 := T.normDet_eq_norm_det_toMatrix bu be
    rw [Real.norm_eq_abs] at h1 h2 h3
    rw [← h1, h2, hdet_mat, abs_mul, abs_of_pos (inv_pos.mpr hv_pos), ← h3]
  rw [← hT_normDet, hnormD, mul_comm (‖v‖⁻¹), mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one]

end LineAndHyperplaneFormulas

/-! ### Part 4: Concrete Anisotropic Planar Witnesses -/

section PlanarWitnesses

/-- Concrete anisotropic scaling `(x₀, x₁) ↦ (2 * x₀, 3 * x₁)` (`e.toDiffeomorph`) on the diagonal
unit line `ℝ ∙ (√2⁻¹, √2⁻¹)` in `EuclideanSpace ℝ (Fin 2)`, verifying the pushed-forward
approximate tangent line, pushed-forward normal line, and exact tangential Jacobian `√(13 / 2)`. -/
theorem exists_anisotropic_pushforward_euclideanSpace_fin_two :
    ∃ (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (u : EuclideanSpace ℝ (Fin 2)),
      (∀ p, e p 0 = 2 * p 0 ∧ e p 1 = 3 * p 1) ∧
      u 0 = (√2)⁻¹ ∧ u 1 = (√2)⁻¹ ∧ ‖u‖ = 1 ∧
      IsApproximateTangentPlaneAt 1
        (e.toDiffeomorph '' ((ℝ ∙ u : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))) 0 (ℝ ∙ ((√(13 / 2))⁻¹ • e u)) ∧
      ((ℝ ∙ u)ᗮ).map e.toLinearMap = (ℝ ∙ (e.symm.toContinuousLinearMap.adjoint u))ᗮ ∧
      approxTangentialJacobian 1 (⇑e)
        ((ℝ ∙ u : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) 0 =
          √(13 / 2) := by
  let f_lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 * p 0, 3 * p 1]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp <;> ring }
  let g_lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(2 : ℝ)⁻¹ * q 0, (3 : ℝ)⁻¹ * q 1]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp <;> ring }
  let e_alg : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofLinearMap f_lin g_lin
      (by ext p i; fin_cases i <;> simp [f_lin, g_lin])
      (by ext p i; fin_cases i <;> simp [f_lin, g_lin])
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e_alg.toContinuousLinearEquiv
  let u : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(√2)⁻¹, (√2)⁻¹]
  have he_coord (p : EuclideanSpace ℝ (Fin 2)) : e p 0 = 2 * p 0 ∧ e p 1 = 3 * p 1 :=
    ⟨rfl, rfl⟩
  have hu0 : u 0 = (√2)⁻¹ := rfl
  have hu1 : u 1 = (√2)⁻¹ := rfl
  have hu_norm : ‖u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hu0, hu1]
    simp only [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have heu_norm : ‖e u‖ = √(13 / 2) := by
    refine (sq_eq_sq₀ (norm_nonneg (e u)) (Real.sqrt_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, (he_coord u).1, (he_coord u).2, hu0, hu1,
      Real.sq_sqrt (by norm_num)]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm.trans_ne one_ne_zero)
  have hTan_u : IsApproximateTangentPlaneAt 1
      ((ℝ ∙ u : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) 0
      (ℝ ∙ u) :=
    isApproximateTangentPlaneAt_submodule (ℝ ∙ u) (finrank_span_singleton hu_ne)
      (Submodule.zero_mem _)
  have hfderiv_e : fderiv ℝ (⇑e.toDiffeomorph) 0 = e.toContinuousLinearMap := by
    rw [ContinuousLinearEquiv.coe_toDiffeomorph]
    exact e.toContinuousLinearMap.hasFDerivAt.fderiv
  have hPush := (IsApproximateTangentPlaneAt.diffeomorph_image_of_ne_zero e.toDiffeomorph
    (by simp) (Submodule.zero_mem (ℝ ∙ u))).mp hTan_u
  rw [hfderiv_e, show e.toDiffeomorph 0 = 0 from map_zero e,
    (map_span_singleton_eq_span_norm_inv_smul hu_norm e.injective).2.2] at hPush
  change IsApproximateTangentPlaneAt 1
    (e.toDiffeomorph '' ((ℝ ∙ u : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))) 0 (ℝ ∙ (‖e u‖⁻¹ • e u)) at hPush
  rw [heu_norm] at hPush
  have hJac : approxTangentialJacobian 1 (⇑e)
      ((ℝ ∙ u : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) 0 =
        √(13 / 2) := by
    rw [approxTangentialJacobian_eq_normDet_comp_subtypeL
      e.hasFDerivAt.hasFDerivWithinAt hTan_u
      (fun _ hQ ↦ IsApproximateTangentPlaneAt.unique_of_le_one le_rfl hQ hTan_u),
      normDet_comp_span_singleton_subtypeL hu_norm, ContinuousLinearEquiv.coe_coe, heu_norm]
  exact ⟨e, u, he_coord, hu0, hu1, hu_norm, hPush, map_orthogonal_span_singleton u e, hJac⟩

/-- Negative planar witness: the non-injective projection `0` maps the diagonal unit line onto
`{0}`, failing to preserve any `1`-dimensional approximate tangent plane at `0`. -/
theorem exists_not_isApproximateTangentPlaneAt_zero_image_euclideanSpace_fin_two :
    ∃ (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (M : Set (EuclideanSpace ℝ (Fin 2))) (P : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ M ∧ IsApproximateTangentPlaneAt 1 M 0 P ∧
      ∀ Q, ¬ IsApproximateTangentPlaneAt 1 (D '' M) (D 0) Q := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have := congrFun (congrArg WithLp.ofLp h0) 0; simp [u] at this
  let P : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ u
  refine ⟨0, (P : Set (EuclideanSpace ℝ (Fin 2))), P, P.zero_mem,
    isApproximateTangentPlaneAt_submodule P (finrank_span_singleton hu_ne) P.zero_mem,
    fun Q hQ ↦ ?_⟩
  have himg : ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ''
      (P : Set (EuclideanSpace ℝ (Fin 2)))) = {0} := by
    ext z; simp only [mem_image, zero_apply, mem_singleton_iff]
    exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hz ↦ ⟨0, P.zero_mem, hz.symm⟩⟩
  rw [himg, zero_apply] at hQ
  exact not_isApproximateTangentPlaneAt_singleton le_rfl hQ

end PlanarWitnesses

end MeasureTheory
