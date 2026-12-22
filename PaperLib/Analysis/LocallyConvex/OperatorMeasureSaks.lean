module

public import PaperLib.Analysis.LocallyConvex.DualSaks
public import PaperLib.Analysis.LocallyConvex.SaksCompleteness
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
import TauCeti.Topology.Order.DecreasingRearrangement

/-!
# Operator and Compact Radon-Measure Saks Spaces

We construct and analyze three canonical operator and measure-theoretic classes of Saks spaces over
`𝕜` (`[RCLike 𝕜]`) or `ℝ`, establishing completeness, semi-reflexivity, submixed coincidence
(`γ_s = γ`), mixed-topology identifications, and C-sequentiality:

1. **Strong operator topology Saks spaces `(ℒ(X; Y), ‖·‖, τ_sot)`**: completeness of the mixed
   space, compactness of the closed unit ball, `γ_s = γ`, and semi-reflexivity when `Y` is
   finite-dimensional, and C-sequentiality when `X` is separable.
2. **Symmetric strong operator topology Saks spaces `(ℒ(H), ‖·‖, τ_{sot*})`**: completeness,
   C-sequentiality for separable Hilbert spaces `H`, isometric predual identification
   `ℒ(H) ≃ₗᵢ[𝕜] StrongDual 𝕜 S₁(H)` via the trace-class pairing, and semi-reflexivity for every
   Hilbert space `H`.
3. **Compact Radon signed-measure Saks spaces `(RadonSignedMeasure K, ‖·‖, σ(M_t(K), C(K)))`**:
   transport of the weak\* Saks structure along the signed Riesz–Markov isometric isomorphism for
   compact metric spaces `K`, yielding compactness of the unit ball, completeness,
   semi-reflexivity, `γ_s = γ`, compact-convergence identification, and C-sequentiality.

All results are proved under standard Lean axioms.

## Main declarations

* `LocallyConvex.sotSaks`, `LocallyConvex.completeSpace_sotSaks_mixed`,
  `LocallyConvex.isCompact_closedBall_sotSaks`,
  `LocallyConvex.submixedTopology_eq_mixedTopology_sotSaks`,
  `LocallyConvex.isSemiReflexive_sotSaks_mixed`, `LocallyConvex.isCSequential_sotSaks_mixed`.
* `LocallyConvex.sotStarSaks`, `LocallyConvex.completeSpace_sotStarSaks_mixed`,
  `LocallyConvex.isCSequential_sotStarSaks_mixed`, `LocallyConvex.traceClassDualEquiv`,
  `LocallyConvex.isSemiReflexive_sotStarSaks_mixed`.
* `LocallyConvex.radonMeasureSaks`, `LocallyConvex.isCompact_closedBall_radonMeasureSaks`,
  `LocallyConvex.completeSpace_radonMeasureSaks_mixed`,
  `LocallyConvex.isSemiReflexive_radonMeasureSaks_mixed`,
  `LocallyConvex.submixedTopology_eq_mixedTopology_radonMeasureSaks`,
  `LocallyConvex.mixedTopology_radonMeasureSaks_eq_compactConvergence`,
  `LocallyConvex.isCSequential_radonMeasureSaks_mixed`.

## References

* Karsten Kruse, Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous
  semigroups*, arXiv:2206.00887 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Set Topology
open scoped ComplexOrder ENNReal NNReal Pointwise Uniformity InnerProductSpace

namespace LocallyConvex

universe u v w

/-! ### 1. Strong Operator Topology Saks Space `(ℒ(X; Y), ‖·‖, τ_sot)` -/

section SOTSaks

variable (𝕜 : Type u) [RCLike 𝕜] (X : Type v) (Y : Type w)
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [CompleteSpace Y]

/-- The strong operator topology Saks space `(ℒ(X; Y), ‖·‖, τ_sot)`. -/
def sotSaks : SaksSpace 𝕜 (X →L[𝕜] Y) :=
  ⟨TopologicalSpace.induced
    (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) X Y) inferInstance,
    (isNormingSeminormSystem_sotFinsetSeminorms 𝕜 X Y).isHausdorffLCS,
    (isNormingSeminormSystem_sotFinsetSeminorms 𝕜 X Y).norm_le,
    ⟨sotFinsetSeminorms 𝕜 X Y, isNormingSeminormSystem_sotFinsetSeminorms 𝕜 X Y⟩⟩

@[simp]
theorem sotSaks_coarseTopology :
    (sotSaks 𝕜 X Y).coarseTopology = TopologicalSpace.induced
      (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) X Y) inferInstance := by rfl

/-- The mixed strong operator space `(sotSaks 𝕜 X Y).Mixed` is complete. -/
theorem completeSpace_sotSaks_mixed : CompleteSpace (sotSaks 𝕜 X Y).Mixed := by
  refine (sotSaks 𝕜 X Y).completeSpace_mixed_iff_isComplete_closedBall.mpr ?_
  intro ℱ hℱ_cauchy hℱ_le
  have _ : ℱ.NeBot := hℱ_cauchy.1
  have hℱ_B₁ : toWithLinTop 𝕜 (sotSaks 𝕜 X Y).coarseTopology ''
      Metric.closedBall (0 : X →L[𝕜] Y) 1 ∈ ℱ := Filter.le_principal_iff.mp hℱ_le
  have hind : @Topology.IsInducing (sotSaks 𝕜 X Y).Coarse (X → Y) inferInstance inferInstance
      (fun T x ↦ (toWithLinTop 𝕜 (sotSaks 𝕜 X Y).coarseTopology).symm T x) :=
    ⟨sot_induced_eq_pi 𝕜 X Y⟩
  let ev (x : X) : (sotSaks 𝕜 X Y).Coarse →+ Y :=
    ⟨⟨fun T ↦ (toWithLinTop 𝕜 (sotSaks 𝕜 X Y).coarseTopology).symm T x, rfl⟩, fun _ _ ↦ rfl⟩
  have hev_uc (x : X) : UniformContinuous (ev x) :=
    AddMonoidHom.uniformContinuous_of_continuousAt_zero (ev x)
      (((continuous_apply x).comp hind.continuous).continuousAt)
  have hex (x : X) : ∃ y : Y, Tendsto (ev x) ℱ (𝓝 y) :=
    cauchy_iff_exists_le_nhds.mp (hℱ_cauchy.map (hev_uc x))
  choose L hL using hex
  let T₀ : X →L[𝕜] Y := LinearMap.mkContinuous
    { toFun := L
      map_add' := fun x₁ x₂ ↦ tendsto_nhds_unique (hL (x₁ + x₂))
        (((hL x₁).add (hL x₂)).congr fun T ↦ by
          change ((toWithLinTop 𝕜 _).symm T) x₁ + ((toWithLinTop 𝕜 _).symm T) x₂ = _
          exact (map_add _ x₁ x₂).symm)
      map_smul' := fun c x ↦ tendsto_nhds_unique (hL (c • x))
        (((hL x).const_smul c).congr fun T ↦ by
          change c • ((toWithLinTop 𝕜 _).symm T) x = _
          exact (map_smul _ c x).symm) }
    1 fun x ↦ by
      rw [one_mul]
      have hmem := (Metric.isClosed_closedBall (x := (0 : Y)) (ε := ‖x‖)).mem_of_tendsto (hL x)
        (Filter.eventually_map.mpr (Filter.mem_of_superset hℱ_B₁ <| by
          rintro _ ⟨T, hT, rfl⟩
          change ev x (toWithLinTop 𝕜 _ T) ∈ Metric.closedBall (0 : Y) ‖x‖
          rw [Metric.mem_closedBall, dist_zero_right] at hT ⊢
          exact (T.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hT (norm_nonneg x)).trans_eq
            (one_mul _))))
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hT₀_mem : T₀ ∈ Metric.closedBall (0 : X →L[𝕜] Y) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine ⟨toWithLinTop 𝕜 (sotSaks 𝕜 X Y).coarseTopology T₀, ⟨T₀, hT₀_mem, rfl⟩, ?_⟩
  rw [← Filter.tendsto_id', hind.tendsto_nhds_iff, tendsto_pi_nhds]
  exact hL

/-- When `Y` is finite-dimensional, `Metric.closedBall (0 : X →L[𝕜] Y) 1` is `τ_sot`-compact. -/
theorem isCompact_closedBall_sotSaks [FiniteDimensional 𝕜 Y] :
    @IsCompact (X →L[𝕜] Y) (sotSaks 𝕜 X Y).coarseTopology
      (Metric.closedBall (0 : X →L[𝕜] Y) 1) := by
  have _ : ProperSpace Y := FiniteDimensional.proper 𝕜 Y
  let _ : TopologicalSpace (X →L[𝕜] Y) := (sotSaks 𝕜 X Y).coarseTopology
  let Φ : (X →L[𝕜] Y) → (X → Y) := fun T x ↦ T x
  have hind : Topology.IsInducing Φ := ⟨sot_induced_eq_pi 𝕜 X Y⟩
  rw [hind.isCompact_iff]
  let P : Set (X → Y) := Set.univ.pi fun x : X ↦ Metric.closedBall (0 : Y) ‖x‖
  have hP_cpt : IsCompact P := isCompact_univ_pi fun x ↦ isCompact_closedBall (0 : Y) ‖x‖
  have himg_eq : Φ '' Metric.closedBall (0 : X →L[𝕜] Y) 1 = P ∩
      (⋂ x : X, ⋂ y : X, {f : X → Y | f (x + y) = f x + f y}) ∩
      (⋂ c : 𝕜, ⋂ x : X, {f : X → Y | f (c • x) = c • f x}) := by
    ext f; simp only [mem_image, mem_inter_iff, mem_iInter, mem_ofPred_eq, P, Set.mem_pi,
      Set.mem_univ, Metric.mem_closedBall, dist_zero_right, true_implies, Φ]
    constructor
    · rintro ⟨T, hT, rfl⟩
      exact ⟨⟨fun x ↦ (T.le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right hT (norm_nonneg x)).trans_eq (one_mul _)),
        fun x y ↦ map_add T x y⟩, fun c x ↦ map_smul T c x⟩
    · rintro ⟨⟨hbd, hadd⟩, hsmul⟩
      refine ⟨LinearMap.mkContinuous ⟨⟨f, hadd⟩, hsmul⟩ 1 (fun x ↦ by simpa using hbd x),
        LinearMap.mkContinuous_norm_le _ zero_le_one _, rfl⟩
  rw [himg_eq]
  have hcl₁ : IsClosed (⋂ x : X, ⋂ y : X, {f : X → Y | f (x + y) = f x + f y}) :=
    isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
  have hcl₂ : IsClosed (⋂ c : 𝕜, ⋂ x : X, {f : X → Y | f (c • x) = c • f x}) :=
    isClosed_iInter fun c ↦ isClosed_iInter fun x ↦
      isClosed_eq (continuous_apply (c • x)) ((continuous_apply x).const_smul c)
  exact (hP_cpt.inter_right hcl₁).inter_right hcl₂

/-- When `Y` is finite-dimensional, `(sotSaks 𝕜 X Y).submixedTopology` equals
`(sotSaks 𝕜 X Y).mixedTopology`. -/
theorem submixedTopology_eq_mixedTopology_sotSaks [FiniteDimensional 𝕜 Y] :
    (sotSaks 𝕜 X Y).submixedTopology = (sotSaks 𝕜 X Y).mixedTopology :=
  (sotSaks 𝕜 X Y).submixedTopology_eq_mixedTopology_of_isCompact_closedBall
    (isCompact_closedBall_sotSaks 𝕜 X Y)

/-- When `Y` is finite-dimensional, `(sotSaks 𝕜 X Y).Mixed` is semi-reflexive. -/
theorem isSemiReflexive_sotSaks_mixed [FiniteDimensional 𝕜 Y] :
    IsSemiReflexive 𝕜 (sotSaks 𝕜 X Y).Mixed :=
  (sotSaks 𝕜 X Y).isSemiReflexive_mixed_of_isCompact_closedBall_coarse
    (isCompact_closedBall_sotSaks 𝕜 X Y)

/-- When `X` is separable, `(sotSaks 𝕜 X Y).Mixed` is C-sequential. -/
theorem isCSequential_sotSaks_mixed [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [TopologicalSpace.SeparableSpace X] : IsCSequential (sotSaks 𝕜 X Y).Mixed := by
  classical
  refine (sotSaks 𝕜 X Y).isCSequential_mixed_of_isCountablyGenerated_nhds_zero_closedBall ?_
  let B₁ : Set (X →L[𝕜] Y) := Metric.closedBall (0 : X →L[𝕜] Y) 1
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  let U : ℕ × ℕ → Set B₁ := fun nm ↦
    {T : B₁ | ∀ k < nm.1, ‖T.val (u k)‖ < (nm.2 + 1 : ℝ)⁻¹}
  have hbasis : (@nhds B₁ (TopologicalSpace.induced Subtype.val (sotSaks 𝕜 X Y).coarseTopology)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩).HasBasis (fun _ : ℕ × ℕ ↦ True) U := by
    rw [@nhds_induced (X →L[𝕜] Y) B₁ (sotSaks 𝕜 X Y).coarseTopology Subtype.val
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩, sotSaks_coarseTopology]
    refine Filter.hasBasis_iff.mpr fun V ↦ ⟨fun hV ↦ ?_, fun ⟨⟨n, m⟩, _, hnm⟩ ↦ ?_⟩
    · obtain ⟨W, hW_nhds, hWV⟩ := Filter.mem_comap.mp hV
      rw [nhds_induced] at hW_nhds
      obtain ⟨W', hW'_nhds, hW'W⟩ := Filter.mem_comap.mp hW_nhds
      obtain ⟨⟨S, VY⟩, ⟨_, hVY_nhds⟩, hSV⟩ :=
        PointwiseConvergenceCLM.hasBasis_nhds_zero.mem_iff.mp hW'_nhds
      obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hVY_nhds
      have happrox (x : S) : ∃ k : ℕ, ‖x.val - u k‖ < ε / 2 := by
        obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
          Metric.mem_closure_iff.mp (hu x.val) (ε / 2) (half_pos hε_pos)
        exact ⟨k, by simpa [dist_eq_norm] using hk⟩
      choose k_of hk_of using happrox
      let _ : Fintype S := Fintype.ofFinite S
      let n : ℕ := 1 + Finset.univ.sup k_of
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
      refine ⟨(n, m), trivial, fun T hTU ↦ hWV (hW'W (hSV fun x hxS ↦ hball ?_))⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hk_lt : k_of ⟨x, hxS⟩ < n :=
        Nat.lt_one_add_iff.mpr (Finset.le_sup (f := k_of) (Finset.mem_univ (⟨x, hxS⟩ : S)))
      have hTu : ‖T.val (u (k_of ⟨x, hxS⟩))‖ < (m + 1 : ℝ)⁻¹ := hTU _ hk_lt
      have hm_lt : (m + 1 : ℝ)⁻¹ < ε / 2 := by
        rw [inv_lt_comm₀ (by positivity) (half_pos hε_pos), inv_div]; linarith
      have hT_norm : ‖T.val‖ ≤ 1 := by
        have h := T.property; rwa [Metric.mem_closedBall, dist_zero_right] at h
      have hdiff : ‖T.val (x - u (k_of ⟨x, hxS⟩))‖ < ε / 2 :=
        ((T.val.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)).trans_eq
          (one_mul _))).trans_lt (hk_of ⟨x, hxS⟩)
      have htri : ‖T.val x‖ ≤ ‖T.val (u (k_of ⟨x, hxS⟩))‖ + ‖T.val (x - u (k_of ⟨x, hxS⟩))‖ :=
        (show T.val x = T.val (u (k_of ⟨x, hxS⟩)) + T.val (x - u (k_of ⟨x, hxS⟩)) by
          rw [← map_add, add_sub_cancel]) ▸ norm_add_le _ _
      exact calc ‖T.val x‖ ≤ ‖T.val (u (k_of ⟨x, hxS⟩))‖ + ‖T.val (x - u (k_of ⟨x, hxS⟩))‖ := htri
        _ < (m + 1 : ℝ)⁻¹ + ε / 2 := add_lt_add hTu hdiff
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hm_lt le_rfl
        _ = ε := add_halves ε
    · refine Filter.mem_comap.mpr ⟨{T : X →L[𝕜] Y | ∀ k < n, ‖T (u k)‖ < (m + 1 : ℝ)⁻¹}, ?_, hnm⟩
      rw [nhds_induced]
      refine Filter.mem_comap.mpr ⟨{T : X →Lₚₜ[𝕜] Y | ∀ x ∈ u '' {k | k < n},
        T x ∈ Metric.ball (0 : Y) (m + 1 : ℝ)⁻¹}, ?_, fun T hT k hk ↦ ?_⟩
      · exact PointwiseConvergenceCLM.hasBasis_nhds_zero.mem_of_mem
          (i := (u '' {k | k < n}, Metric.ball (0 : Y) (m + 1 : ℝ)⁻¹))
          ⟨(Set.finite_lt_nat n).image u,
            Metric.ball_mem_nhds (0 : Y) (inv_pos.mpr (Nat.cast_add_one_pos m))⟩
      · have h := hT (u k) ⟨k, hk, rfl⟩
        rwa [Metric.mem_ball, dist_zero_right] at h
  exact hbasis.isCountablyGenerated

end SOTSaks

/-! ### 2. Symmetric Strong Operator Topology Saks Space `(ℒ(H), ‖·‖, τ_{sot*})` -/

section SOTStarSaks

variable (𝕜 : Type u) [RCLike 𝕜] (H : Type v)
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private def sotStarMap (R : H →L[𝕜] H) : Bool × H → H :=
  fun p ↦ if p.1 then ContinuousLinearMap.adjoint R p.2 else R p.2

@[instance_reducible]
private def sotStarTop : TopologicalSpace (H →L[𝕜] H) :=
  TopologicalSpace.induced (sotStarMap 𝕜 H) inferInstance

private def sotStarSeminorm (p : Bool × H) : Seminorm 𝕜 (H →L[𝕜] H) :=
  Seminorm.ofSMulLE (𝕜 := 𝕜) (fun R : H →L[𝕜] H ↦ ‖sotStarMap 𝕜 H R p‖)
    (by cases hb : p.1 <;> simp [sotStarMap, hb])
    (fun R₁ R₂ ↦ by
      cases hb : p.1 with
      | false =>
        simp only [sotStarMap, hb, Bool.false_eq_true, ↓reduceIte, add_apply]
        exact norm_add_le (R₁ p.2) (R₂ p.2)
      | true =>
        simp only [sotStarMap, hb, ↓reduceIte, map_add, add_apply]
        exact norm_add_le (ContinuousLinearMap.adjoint R₁ p.2)
          (ContinuousLinearMap.adjoint R₂ p.2))
    (fun c R ↦ by
      cases hb : p.1 with
      | false =>
        simp only [sotStarMap, hb, Bool.false_eq_true, ↓reduceIte, smul_apply, norm_smul, le_rfl]
      | true =>
        simp only [sotStarMap, hb, ↓reduceIte, map_smulₛₗ, smul_apply, norm_smul,
          starRingEnd_apply]
        rw [norm_star])

@[simp]
private lemma sotStarSeminorm_apply (p : Bool × H) (R : H →L[𝕜] H) :
    sotStarSeminorm 𝕜 H p R = ‖sotStarMap 𝕜 H R p‖ := by rfl

private lemma withSeminorms_sotStar :
    WithSeminorms (fun p : Bool × H ↦
      (sotStarSeminorm 𝕜 H p).comp (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm.toLinearMap) := by
  let _ : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
  let _ : IsScalarTower ℝ 𝕜 H := IsScalarTower.restrictScalars ℝ 𝕜 H
  let _ : NormedSpace ℝ (H →L[𝕜] H) := NormedSpace.restrictScalars ℝ 𝕜 (H →L[𝕜] H)
  let pPi : SeminormFamily ℝ (Bool × H → H) (Σ _ : Bool × H, Unit) :=
    fun ⟨p, _⟩ ↦ (normSeminorm ℝ H).comp (LinearMap.proj p)
  have hws_pi : WithSeminorms pPi :=
    withSeminorms_pi (p := fun _ : Bool × H ↦ fun _ : Unit ↦ normSeminorm ℝ H)
      (fun _ ↦ norm_withSeminorms ℝ H)
  let coeLin : WithLinTop (sotStarTop 𝕜 H) →ₗ[ℝ] (Bool × H → H) :=
    { toFun := fun R ↦ sotStarMap 𝕜 H ((toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm R)
      map_add' := fun R₁ R₂ ↦ funext fun p ↦ by
        cases hb : p.1 with
        | false =>
          simp only [sotStarMap, hb, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, map_add,
            add_apply]
        | true =>
          simp only [sotStarMap, hb, ↓reduceIte, Pi.add_apply, map_add, add_apply]
      map_smul' := fun r R ↦ funext fun p ↦ by
        let A := (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm R
        have hr : r • A = (r : 𝕜) • A :=
          ContinuousLinearMap.ext fun x ↦ RCLike.real_smul_eq_coe_smul r (A x)
        have hsm : (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm (r • R) = r • A := rfl
        cases hb : p.1 with
        | false =>
          simp only [sotStarMap, hb, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply,
            RingHom.id_apply, hsm]
          rw [hr, smul_apply]
          exact (RCLike.real_smul_eq_coe_smul r (A p.2)).symm
        | true =>
          simp only [sotStarMap, hb, ↓reduceIte, Pi.smul_apply, RingHom.id_apply, hsm]
          rw [hr, map_smulₛₗ, smul_apply, RCLike.conj_ofReal]
          exact (RCLike.real_smul_eq_coe_smul r _).symm }
  have hws_r : WithSeminorms (fun p : Bool × H ↦
      ((sotStarSeminorm 𝕜 H p).comp
        (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm.toLinearMap).restrictScalars ℝ) :=
    (LinearMap.withSeminorms_induced hws_pi coeLin).congr
      (fun p ↦ ⟨{⟨p, ()⟩}, 1, fun R ↦ by
        simp only [Finset.sup_singleton, one_smul]
        exact le_rfl⟩)
      (fun ⟨p, _⟩ ↦ ⟨{p}, 1, fun R ↦ by
        simp only [Finset.sup_singleton, one_smul]
        exact le_rfl⟩)
  have htop_eq : (inferInstance : TopologicalSpace (WithLinTop (sotStarTop 𝕜 H))) =
      (SeminormFamily.moduleFilterBasis (𝕜 := 𝕜) (fun p : Bool × H ↦
        (sotStarSeminorm 𝕜 H p).comp
          (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm.toLinearMap)).topology := by
    have htg₁ : IsTopologicalAddGroup (WithLinTop (sotStarTop 𝕜 H)) := hws_r.isTopologicalAddGroup
    have h1 (U : Set (WithLinTop (sotStarTop 𝕜 H))) := hws_r.mem_nhds_iff 0 U
    let τ₂ := (SeminormFamily.moduleFilterBasis (𝕜 := 𝕜) (fun p : Bool × H ↦
      (sotStarSeminorm 𝕜 H p).comp
        (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm.toLinearMap)).topology
    have htg₂ : @IsTopologicalAddGroup (WithLinTop (sotStarTop 𝕜 H)) τ₂ _ :=
      (SeminormFamily.moduleFilterBasis _).toAddGroupFilterBasis.isTopologicalAddGroup
    refine @IsTopologicalAddGroup.ext (WithLinTop (sotStarTop 𝕜 H)) _ _ _ htg₁ htg₂ ?_
    ext U
    have hws_k := WithSeminorms.mk (topology := τ₂) (p := fun p : Bool × H ↦
      (sotStarSeminorm 𝕜 H p).comp (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm.toLinearMap) rfl
    have hball (s : Finset (Bool × H)) (r : ℝ) :
        (s.sup fun p ↦ Seminorm.restrictScalars ℝ
          ((sotStarSeminorm 𝕜 H p).comp
            (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm.toLinearMap)).ball 0 r =
        (s.sup fun p ↦ (sotStarSeminorm 𝕜 H p).comp
          (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm.toLinearMap).ball 0 r := by
      ext x
      simp only [Seminorm.mem_ball_zero]
      have hsup : (s.sup fun p ↦ Seminorm.restrictScalars ℝ
            ((sotStarSeminorm 𝕜 H p).comp
              (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm.toLinearMap)) x =
          (s.sup fun p ↦ (sotStarSeminorm 𝕜 H p).comp
            (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm.toLinearMap) x :=
        le_antisymm
          (Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun p hp ↦
            Seminorm.le_finset_sup_apply (p := fun p ↦ (sotStarSeminorm 𝕜 H p).comp
              (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm.toLinearMap) hp)
          (Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun p hp ↦
            Seminorm.le_finset_sup_apply (p := fun p ↦ Seminorm.restrictScalars ℝ
              ((sotStarSeminorm 𝕜 H p).comp
                (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm.toLinearMap)) hp)
      rw [hsup]
    rw [h1 U, hws_k.mem_nhds_iff]
    simp_rw [hball]
  exact WithSeminorms.mk htop_eq

private lemma sotStar_le_sot : sotStarTop 𝕜 H ≤ (sotSaks 𝕜 H H).coarseTopology := by
  rw [sotSaks_coarseTopology, sot_induced_eq_pi 𝕜 H H]
  refine (@continuous_id_iff_le (H →L[𝕜] H) (sotStarTop 𝕜 H)
    (TopologicalSpace.induced (fun T : H →L[𝕜] H ↦ (T : H → H)) inferInstance)).mp ?_
  rw [continuous_induced_rng]
  let _ : TopologicalSpace (H →L[𝕜] H) := sotStarTop 𝕜 H
  exact continuous_pi fun x ↦
    (continuous_apply (false, x)).comp (@continuous_induced_dom _ _ (sotStarMap 𝕜 H) _)

private lemma norm_le_sotStar :
    (UniformSpace.toTopologicalSpace : TopologicalSpace (H →L[𝕜] H)) ≤ sotStarTop 𝕜 H := by
  refine (@continuous_id_iff_le (H →L[𝕜] H) UniformSpace.toTopologicalSpace (sotStarTop 𝕜 H)).mp ?_
  rw [continuous_induced_rng]
  refine continuous_pi fun p ↦ ?_
  have heq : (fun a : H →L[𝕜] H ↦ (sotStarMap 𝕜 H ∘ id) a p) =
      if p.1 then fun R ↦ ContinuousLinearMap.adjoint R p.2 else fun R ↦ R p.2 := by
    ext R; cases hb : p.1 <;> simp [sotStarMap, hb]
  rw [heq]
  cases p.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (ContinuousLinearMap.apply 𝕜 H p.2).continuous
  · simp only [↓reduceIte]
    exact (ContinuousLinearMap.apply 𝕜 H p.2).continuous.comp ContinuousLinearMap.adjoint.continuous

/-- The symmetric strong operator topology Saks space `(ℒ(H), ‖·‖, τ_{sot*})` on bounded
endomorphisms of a Hilbert space `H`. -/
def sotStarSaks : SaksSpace 𝕜 (H →L[𝕜] H) where
  coarseTopology := sotStarTop 𝕜 H
  isHausdorffLCS_coarse :=
    ⟨(withSeminorms_sotStar 𝕜 H).isTopologicalAddGroup,
      (withSeminorms_sotStar 𝕜 H).continuousSMul,
      (withSeminorms_sotStar 𝕜 H).toPolynormableSpace,
      t2Space_antitone (sotStar_le_sot 𝕜 H) (sotSaks 𝕜 H H).isHausdorffLCS_coarse.toT2Space⟩
  norm_le_coarse := norm_le_sotStar 𝕜 H
  exists_normingSystem := by
    let _ : IsHausdorffLCS 𝕜 (sotStarTop 𝕜 H) :=
      ⟨(withSeminorms_sotStar 𝕜 H).isTopologicalAddGroup,
        (withSeminorms_sotStar 𝕜 H).continuousSMul,
        (withSeminorms_sotStar 𝕜 H).toPolynormableSpace,
        t2Space_antitone (sotStar_le_sot 𝕜 H) (sotSaks 𝕜 H H).isHausdorffLCS_coarse.toT2Space⟩
    exact (exists_isNormingSeminormSystem_iff_isClosed_closedBall (norm_le_sotStar 𝕜 H)).mpr <|
      (@isOpen_compl_iff (H →L[𝕜] H) _ (sotStarTop 𝕜 H)).mp <| sotStar_le_sot 𝕜 H _ <|
        (@isOpen_compl_iff (H →L[𝕜] H) _ (sotSaks 𝕜 H H).coarseTopology).mpr <|
          (sotSaks 𝕜 H H).isClosed_closedBall_coarse 1

@[simp]
theorem sotStarSaks_coarseTopology :
    (sotStarSaks 𝕜 H).coarseTopology = TopologicalSpace.induced
      (fun R : H →L[𝕜] H ↦ fun p : Bool × H ↦
        if p.1 then ContinuousLinearMap.adjoint R p.2 else R p.2) inferInstance := by rfl

/-- The mixed symmetric strong operator space `(sotStarSaks 𝕜 H).Mixed` is complete. -/
theorem completeSpace_sotStarSaks_mixed : CompleteSpace (sotStarSaks 𝕜 H).Mixed := by
  refine (sotStarSaks 𝕜 H).completeSpace_mixed_iff_isComplete_closedBall.mpr ?_
  intro ℱ hℱ_cauchy hℱ_le
  have _ : ℱ.NeBot := hℱ_cauchy.1
  have hℱ_B₁ : toWithLinTop 𝕜 (sotStarSaks 𝕜 H).coarseTopology ''
      Metric.closedBall (0 : H →L[𝕜] H) 1 ∈ ℱ := Filter.le_principal_iff.mp hℱ_le
  have hind : @Topology.IsInducing (sotStarSaks 𝕜 H).Coarse (Bool × H → H) inferInstance
      inferInstance (fun R ↦ sotStarMap 𝕜 H ((toWithLinTop 𝕜 _).symm R)) := ⟨rfl⟩
  let ev (p : Bool × H) : (sotStarSaks 𝕜 H).Coarse →+ H :=
    { toFun := fun R ↦ sotStarMap 𝕜 H ((toWithLinTop 𝕜 _).symm R) p
      map_zero' := by rcases p with ⟨_ | _, x⟩ <;> simp [sotStarMap]
      map_add' := fun R₁ R₂ ↦ by rcases p with ⟨_ | _, x⟩ <;> simp [sotStarMap] }
  have hev_uc (p : Bool × H) : UniformContinuous (ev p) :=
    AddMonoidHom.uniformContinuous_of_continuousAt_zero (ev p)
      (((continuous_apply p).comp hind.continuous).continuousAt)
  have hex (p : Bool × H) : ∃ y : H, Tendsto (ev p) ℱ (𝓝 y) :=
    cauchy_iff_exists_le_nhds.mp (hℱ_cauchy.map (hev_uc p))
  choose L hL using hex
  let T₀ : H →L[𝕜] H := LinearMap.mkContinuous
    { toFun := fun x ↦ L (false, x)
      map_add' := fun x₁ x₂ ↦ tendsto_nhds_unique (hL (false, x₁ + x₂))
        (((hL (false, x₁)).add (hL (false, x₂))).congr fun R ↦ by
          change ((toWithLinTop 𝕜 _).symm R) x₁ + ((toWithLinTop 𝕜 _).symm R) x₂ = _
          exact (map_add _ x₁ x₂).symm)
      map_smul' := fun c x ↦ tendsto_nhds_unique (hL (false, c • x))
        (((hL (false, x)).const_smul c).congr fun R ↦ by
          change c • ((toWithLinTop 𝕜 _).symm R) x = _
          exact (map_smul _ c x).symm) }
    1 fun x ↦ by
      rw [one_mul]
      have hm := (Metric.isClosed_closedBall (x := (0 : H)) (ε := ‖x‖)).mem_of_tendsto
        (hL (false, x)) (Filter.eventually_map.mpr (Filter.mem_of_superset hℱ_B₁ <| by
          rintro _ ⟨R, hR, rfl⟩
          change ev (false, x) (toWithLinTop 𝕜 _ R) ∈ Metric.closedBall (0 : H) ‖x‖
          rw [Metric.mem_closedBall, dist_zero_right] at hR ⊢
          exact (R.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hR (norm_nonneg x)).trans_eq
            (one_mul _))))
      simpa [Metric.mem_closedBall, dist_zero_right] using hm
  have hAdj_eq (y : H) : ContinuousLinearMap.adjoint T₀ y = L (true, y) := by
    refine ext_inner_right 𝕜 fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 : Tendsto (fun R : (sotStarSaks 𝕜 H).Coarse ↦ ⟪y, ev (false, x) R⟫_𝕜) ℱ
        (𝓝 ⟪y, T₀ x⟫_𝕜) := ((continuous_const.inner continuous_id).tendsto _).comp (hL (false, x))
    have h2 : Tendsto (fun R : (sotStarSaks 𝕜 H).Coarse ↦ ⟪ev (true, y) R, x⟫_𝕜) ℱ
        (𝓝 ⟪L (true, y), x⟫_𝕜) :=
      ((continuous_id.inner continuous_const).tendsto _).comp (hL (true, y))
    exact tendsto_nhds_unique h1 (h2.congr fun R ↦
      ContinuousLinearMap.adjoint_inner_left ((toWithLinTop 𝕜 _).symm R) x y)
  have hT₀_mem : T₀ ∈ Metric.closedBall (0 : H →L[𝕜] H) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine ⟨toWithLinTop 𝕜 (sotStarSaks 𝕜 H).coarseTopology T₀, ⟨T₀, hT₀_mem, rfl⟩, ?_⟩
  rw [← Filter.tendsto_id', hind.tendsto_nhds_iff, tendsto_pi_nhds]
  rintro ⟨_ | _, x⟩
  · exact hL (false, x)
  · have h := hL (true, x)
    rwa [← hAdj_eq x] at h

/-- When `H` is separable, `(sotStarSaks 𝕜 H).Mixed` is C-sequential. -/
theorem isCSequential_sotStarSaks_mixed [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    [TopologicalSpace.SeparableSpace H] : IsCSequential (sotStarSaks 𝕜 H).Mixed := by
  classical
  refine (sotStarSaks 𝕜 H).isCSequential_mixed_of_isCountablyGenerated_nhds_zero_closedBall ?_
  let B₁ : Set (H →L[𝕜] H) := Metric.closedBall (0 : H →L[𝕜] H) 1
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq H
  let U : ℕ × ℕ → Set B₁ := fun nm ↦
    {R : B₁ | ∀ k < nm.1, ‖R.val (u k)‖ < (nm.2 + 1 : ℝ)⁻¹ ∧
      ‖ContinuousLinearMap.adjoint R.val (u k)‖ < (nm.2 + 1 : ℝ)⁻¹}
  have hws := withSeminorms_sotStar 𝕜 H
  have hbasis : (@nhds B₁ (TopologicalSpace.induced Subtype.val (sotStarSaks 𝕜 H).coarseTopology)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩).HasBasis (fun _ : ℕ × ℕ ↦ True) U := by
    rw [@nhds_induced (H →L[𝕜] H) B₁ (sotStarSaks 𝕜 H).coarseTopology Subtype.val
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩]
    refine Filter.hasBasis_iff.mpr fun V ↦ ⟨fun hV ↦ ?_, fun ⟨⟨n, m⟩, _, hnm⟩ ↦ ?_⟩
    · obtain ⟨W, hW_nhds, hWV⟩ := Filter.mem_comap.mp hV
      obtain ⟨t, ε, hε, htW⟩ := (hws.mem_nhds_iff 0 W).mp hW_nhds
      have happrox (p : t) : ∃ k : ℕ, ‖p.val.2 - u k‖ < ε / 2 := by
        obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
          Metric.mem_closure_iff.mp (hu p.val.2) (ε / 2) (half_pos hε)
        exact ⟨k, by simpa [dist_eq_norm] using hk⟩
      choose k_of hk_of using happrox
      let n : ℕ := 1 + t.attach.sup k_of
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
      refine ⟨(n, m), trivial, fun R hRU ↦
        hWV (htW (a := toWithLinTop 𝕜 (sotStarTop 𝕜 H) R.val) ?_)⟩
      rw [Seminorm.mem_ball_zero]
      refine Seminorm.finset_sup_apply_lt hε fun p hp ↦ ?_
      change ‖sotStarMap 𝕜 H R.val p‖ < ε
      have hk_lt : k_of ⟨p, hp⟩ < n :=
        Nat.lt_one_add_iff.mpr (Finset.le_sup (f := k_of) (Finset.mem_attach t ⟨p, hp⟩))
      have hR_norm : ‖R.val‖ ≤ 1 := by
        have h := R.property; rwa [Metric.mem_closedBall, dist_zero_right] at h
      have hm_lt : (m + 1 : ℝ)⁻¹ < ε / 2 := by
        rw [inv_lt_comm₀ (by positivity) (half_pos hε), inv_div]; linarith
      have hbound (A : H →L[𝕜] H) (hA : ‖A‖ ≤ 1) (hAu : ‖A (u (k_of ⟨p, hp⟩))‖ < (m + 1 : ℝ)⁻¹) :
          ‖A p.2‖ < ε := by
        have hdiff : ‖A (p.2 - u (k_of ⟨p, hp⟩))‖ < ε / 2 :=
          ((A.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans_eq
            (one_mul _))).trans_lt (hk_of ⟨p, hp⟩)
        have htri : ‖A p.2‖ ≤ ‖A (u (k_of ⟨p, hp⟩))‖ + ‖A (p.2 - u (k_of ⟨p, hp⟩))‖ :=
          (show A p.2 = A (u (k_of ⟨p, hp⟩)) + A (p.2 - u (k_of ⟨p, hp⟩)) by
            rw [← map_add, add_sub_cancel]) ▸ norm_add_le _ _
        linarith
      cases hb : p.1
      · simpa [sotStarMap, hb] using hbound R.val hR_norm (hRU _ hk_lt).1
      · simpa [sotStarMap, hb] using hbound (ContinuousLinearMap.adjoint R.val)
          (by rw [LinearIsometryEquiv.norm_map]; exact hR_norm) (hRU _ hk_lt).2
    · refine Filter.mem_comap.mpr ⟨{R : H →L[𝕜] H | ∀ k < n, ‖R (u k)‖ < (m + 1 : ℝ)⁻¹ ∧
        ‖ContinuousLinearMap.adjoint R (u k)‖ < (m + 1 : ℝ)⁻¹}, ?_, hnm⟩
      let t : Finset (Bool × H) := (Finset.range n).image (fun k ↦ (false, u k)) ∪
        (Finset.range n).image (fun k ↦ (true, u k))
      refine (hws.mem_nhds_iff 0 _).mpr ⟨t, (m + 1 : ℝ)⁻¹, by positivity, fun R hR k hk ↦ ?_⟩
      rw [Seminorm.mem_ball_zero] at hR
      have h1 := (Seminorm.le_finset_sup_apply (x := toWithLinTop 𝕜 (sotStarTop 𝕜 H) R)
        (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)))).trans_lt hR
      have h2 := (Seminorm.le_finset_sup_apply (x := toWithLinTop 𝕜 (sotStarTop 𝕜 H) R)
        (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)))).trans_lt hR
      exact ⟨h1, h2⟩
  exact hbasis.isCountablyGenerated

private lemma clm_of_bounded_sesquilinear (b : H → H → 𝕜) (C : ℝ) (hC : 0 ≤ C)
    (hadd₁ : ∀ y₁ y₂ x, b (y₁ + y₂) x = b y₁ x + b y₂ x)
    (hsmul₁ : ∀ c y x, b (c • y) x = star c * b y x)
    (hadd₂ : ∀ y x₁ x₂, b y (x₁ + x₂) = b y x₁ + b y x₂)
    (hsmul₂ : ∀ c y x, b y (c • x) = c * b y x)
    (hbd : ∀ y x, ‖b y x‖ ≤ C * ‖y‖ * ‖x‖) :
    ∃ R : H →L[𝕜] H, ‖R‖ ≤ C ∧ ∀ y x, ⟪y, R x⟫_𝕜 = b y x := by
  let f (x : H) : StrongDual 𝕜 H := LinearMap.mkContinuous
    { toFun := fun y ↦ star (b y x)
      map_add' := fun y₁ y₂ ↦ by rw [hadd₁, star_add]
      map_smul' := fun c y ↦ by rw [hsmul₁, star_mul', star_star, RingHom.id_apply, smul_eq_mul] }
    (C * ‖x‖) fun y ↦ by change ‖star (b y x)‖ ≤ _; rw [norm_star]; linarith [hbd y x]
  let g (x : H) : H := (InnerProductSpace.toDual 𝕜 H).symm (f x)
  have hinner (y x : H) : ⟪y, g x⟫_𝕜 = b y x := by
    rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
    change star (star (b y x)) = b y x; exact star_star _
  let R : H →L[𝕜] H := LinearMap.mkContinuous
    { toFun := g
      map_add' := fun x₁ x₂ ↦ ext_inner_left 𝕜 fun y ↦ by
        rw [hinner, inner_add_right, hinner, hinner, hadd₂]
      map_smul' := fun c x ↦ ext_inner_left 𝕜 fun y ↦ by
        rw [hinner, inner_smul_right, hinner, hsmul₂, RingHom.id_apply] }
    C fun x ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, (InnerProductSpace.toDual 𝕜 H).symm.norm_map]
      exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  exact ⟨R, LinearMap.mkContinuous_norm_le _ hC _, hinner⟩

private lemma traceClass_exists_svd
    (T : ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).Carrier) :
    ∃ (ι : Type v) (e f : ι → H) (σ : ι → ℝ),
      Orthonormal 𝕜 e ∧ Orthonormal 𝕜 f ∧ (∀ i, 0 < σ i) ∧
      HasSum (fun i ↦ RCLike.ofReal (K := 𝕜) (σ i) • InnerProductSpace.rankOne 𝕜 (f i) (e i))
        T.toContinuousLinearMap ∧
      Summable σ ∧ ∑' i, σ i ≤ ‖T‖ := by
  have hsing : Summable (ContinuousLinearMap.singularValue T.toContinuousLinearMap) :=
    (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff
      T.toContinuousLinearMap).mp T.mem_finiteSubmodule
  have hsing_tend : Tendsto (ContinuousLinearMap.singularValue T.toContinuousLinearMap)
      atTop (𝓝 0) :=
    NNReal.tendsto_coe.mp (NNReal.summable_coe.mpr hsing).tendsto_atTop_zero
  have hcompact : IsCompactOperator T.toContinuousLinearMap :=
    ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue hsing_tend
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_tend, hsum, hsing_eq⟩ :=
    hcompact.exists_orthonormal_hasSum_rankOne
  have hfin : {i : ι | 1 ≤ σ i}.Finite := by
    have hev := hσ_tend.eventually (Iio_mem_nhds zero_lt_one)
    exact (Filter.mem_cofinite.mp hev).subset fun i hi ↦ not_lt.mpr hi
  have hbdd : BddAbove (Set.range σ) := by
    obtain ⟨M, hM⟩ := (hfin.image σ).bddAbove
    refine ⟨max 1 M, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : 1 ≤ σ i
    · exact le_max_of_le_right (hM ⟨i, hi, rfl⟩)
    · exact le_max_of_le_left (le_of_not_ge hi)
  have hnorm_eq : ‖T‖ =
      ∑' n, (ContinuousLinearMap.singularValue T.toContinuousLinearMap n : ℝ) := by
    rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, ContinuousLinearMap.nuclearENorm_def,
      ← ENNReal.coe_tsum hsing, ENNReal.coe_toReal, NNReal.coe_tsum]
  have hfin_le (s : Finset ι) : ∑ i ∈ s, σ i ≤ ‖T‖ := by
    calc ∑ i ∈ s, σ i
        ≤ ∑ k ∈ Finset.range s.card, TauCeti.decreasingRearrangement σ k :=
          TauCeti.sum_le_sum_decreasingRearrangement hbdd s
      _ = ∑ k ∈ Finset.range s.card,
            (ContinuousLinearMap.singularValue T.toContinuousLinearMap k : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ (hsing_eq k).symm
      _ ≤ ∑' n, (ContinuousLinearMap.singularValue T.toContinuousLinearMap n : ℝ) :=
          (NNReal.summable_coe.mpr hsing).sum_le_tsum (Finset.range s.card)
            (fun _ _ ↦ NNReal.coe_nonneg _)
      _ = ‖T‖ := hnorm_eq.symm
  have hσ_summ : Summable σ := summable_of_sum_le (fun i ↦ (hσ_pos i).le) hfin_le
  have hσ_tsum_le : ∑' i, σ i ≤ ‖T‖ :=
    isClosed_Iic.mem_of_tendsto hσ_summ.hasSum (Eventually.of_forall hfin_le)
  exact ⟨ι, e, f, σ, he, hf, hσ_pos, hsum, hσ_summ, hσ_tsum_le⟩

private lemma traceClass_hasSum_diag_of_svd
    {ι κ : Type*} (b : HilbertBasis κ 𝕜 H) (R T : H →L[𝕜] H)
    {e f : ι → H} {σ : ι → ℝ} (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f)
    (hσ_pos : ∀ i, 0 < σ i) (hσ_summ : Summable σ)
    (hsum : HasSum
      (fun i ↦ RCLike.ofReal (K := 𝕜) (σ i) • InnerProductSpace.rankOne 𝕜 (f i) (e i)) T) :
    HasSum (fun k ↦ ⟪b k, R (T (b k))⟫_𝕜)
      (∑' i, RCLike.ofReal (K := 𝕜) (σ i) * ⟪e i, R (f i)⟫_𝕜) ∧
    ‖∑' k, ⟪b k, R (T (b k))⟫_𝕜‖ ≤ ‖R‖ * ∑' i, σ i := by
  let G : ι × κ → 𝕜 := fun p ↦
    RCLike.ofReal (K := 𝕜) (σ p.1) * (⟪e p.1, b p.2⟫_𝕜 * ⟪b p.2, R (f p.1)⟫_𝕜)
  have hG_norm_eq (p : ι × κ) :
      ‖G p‖ = σ p.1 * ‖⟪e p.1, b p.2⟫_𝕜 * ⟪b p.2, R (f p.1)⟫_𝕜‖ := by
    simp only [G, norm_mul, RCLike.norm_ofReal, abs_of_pos (hσ_pos p.1)]
  have hG_row_norm (i : ι) : Summable (fun k ↦ ‖G (i, k)‖) := by
    simp_rw [hG_norm_eq]
    exact (b.summable_norm_inner_mul_inner (e i) (R (f i))).mul_left (σ i)
  have hG_row_le (i : ι) : ∑' k, ‖G (i, k)‖ ≤ σ i * ‖R‖ := by
    simp_rw [hG_norm_eq, tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (hσ_pos i).le
    calc ∑' k, ‖⟪e i, b k⟫_𝕜 * ⟪b k, R (f i)⟫_𝕜‖
        ≤ ‖e i‖ * ‖R (f i)‖ := b.tsum_norm_inner_mul_inner_le (e i) (R (f i))
      _ = ‖R (f i)‖ := by rw [he.left i, one_mul]
      _ ≤ ‖R‖ * ‖f i‖ := R.le_opNorm (f i)
      _ = ‖R‖ := by rw [hf.left i, mul_one]
  have hG_outer_norm : Summable (fun i ↦ ∑' k, ‖G (i, k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hG_row_le
      (hσ_summ.mul_right ‖R‖)
  have hG_norm : Summable (fun p : ι × κ ↦ ‖G p‖) :=
    (summable_prod_of_nonneg (fun p ↦ norm_nonneg (G p))).mpr ⟨hG_row_norm, hG_outer_norm⟩
  have hG : Summable G := hG_norm.of_norm
  have hG_row_sum (i : ι) :
      HasSum (fun k ↦ G (i, k)) (RCLike.ofReal (K := 𝕜) (σ i) * ⟪e i, R (f i)⟫_𝕜) :=
    (b.hasSum_inner_mul_inner (e i) (R (f i))).mul_left (RCLike.ofReal (K := 𝕜) (σ i))
  have hG_col_sum (k : κ) : HasSum (fun i ↦ G (i, k)) ⟪b k, R (T (b k))⟫_𝕜 := by
    let Lk : (H →L[𝕜] H) →L[𝕜] 𝕜 :=
      (InnerProductSpace.toDual 𝕜 H (b k)).comp (R.comp (ContinuousLinearMap.apply 𝕜 H (b k)))
    have h := Lk.hasSum hsum
    have hterm (i : ι) :
        Lk (RCLike.ofReal (K := 𝕜) (σ i) • InnerProductSpace.rankOne 𝕜 (f i) (e i)) = G (i, k) := by
      simp only [Lk, G, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        InnerProductSpace.toDual_apply_apply, InnerProductSpace.rankOne_apply, map_smul,
        smul_eq_mul]
    have hval : Lk T = ⟪b k, R (T (b k))⟫_𝕜 := by
      simp only [Lk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        InnerProductSpace.toDual_apply_apply]
    simpa [hterm, hval] using h
  have hrow_tot : HasSum (fun i ↦ RCLike.ofReal (K := 𝕜) (σ i) * ⟪e i, R (f i)⟫_𝕜) (∑' p, G p) :=
    hG.hasSum.prod_fiberwise hG_row_sum
  have hG_swap : HasSum (fun p : κ × ι ↦ G (p.2, p.1)) (∑' p, G p) :=
    (Equiv.prodComm κ ι).hasSum_iff.mpr hG.hasSum
  have hcol_tot : HasSum (fun k ↦ ⟪b k, R (T (b k))⟫_𝕜) (∑' p, G p) :=
    hG_swap.prod_fiberwise hG_col_sum
  refine ⟨hrow_tot.tsum_eq.symm ▸ hcol_tot, ?_⟩
  rw [hcol_tot.tsum_eq]
  have hnorm_split : ∑' p, ‖G p‖ = ∑' i, ∑' k, ‖G (i, k)‖ :=
    (hG_norm.hasSum.prod_fiberwise fun i ↦ (hG_row_norm i).hasSum).tsum_eq.symm
  calc ‖∑' p, G p‖
      ≤ ∑' p, ‖G p‖ := norm_tsum_le_tsum_norm hG_norm
    _ = ∑' i, ∑' k, ‖G (i, k)‖ := hnorm_split
    _ ≤ ∑' i, σ i * ‖R‖ := hG_outer_norm.tsum_le_tsum hG_row_le (hσ_summ.mul_right ‖R‖)
    _ = ‖R‖ * ∑' i, σ i := by rw [tsum_mul_right, mul_comm]

private def tracePairing (R : H →L[𝕜] H)
    (T : ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).Carrier) : 𝕜 :=
  let b := Classical.choose (Classical.choose_spec (exists_hilbertBasis 𝕜 H))
  ∑' k, ⟪b k, R (T.toContinuousLinearMap (b k))⟫_𝕜

private lemma tracePairing_eq_tsum {κ : Type*} (b : HilbertBasis κ 𝕜 H) (R : H →L[𝕜] H)
    (T : ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).Carrier) :
    tracePairing 𝕜 H R T = ∑' k, ⟪b k, R (T.toContinuousLinearMap (b k))⟫_𝕜 := by
  let b₀ := Classical.choose (Classical.choose_spec (exists_hilbertBasis 𝕜 H))
  obtain ⟨ι, e, f, σ, he, hf, hσ_pos, hsum, hσ_summ, -⟩ := traceClass_exists_svd 𝕜 H T
  have h₀ := (traceClass_hasSum_diag_of_svd 𝕜 H b₀ R T.toContinuousLinearMap he hf hσ_pos
    hσ_summ hsum).1
  have h₁ := (traceClass_hasSum_diag_of_svd 𝕜 H b R T.toContinuousLinearMap he hf hσ_pos
    hσ_summ hsum).1
  exact h₀.tsum_eq.trans h₁.tsum_eq.symm

private lemma tracePairing_summable {κ : Type*} (b : HilbertBasis κ 𝕜 H) (R : H →L[𝕜] H)
    (T : ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).Carrier) :
    Summable (fun k ↦ ⟪b k, R (T.toContinuousLinearMap (b k))⟫_𝕜) := by
  obtain ⟨ι, e, f, σ, he, hf, hσ_pos, hsum, hσ_summ, -⟩ := traceClass_exists_svd 𝕜 H T
  exact (traceClass_hasSum_diag_of_svd 𝕜 H b R T.toContinuousLinearMap he hf hσ_pos
    hσ_summ hsum).1.summable

private lemma norm_tracePairing_le (R : H →L[𝕜] H)
    (T : ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).Carrier) :
    ‖tracePairing 𝕜 H R T‖ ≤ ‖R‖ * ‖T‖ := by
  let b₀ := Classical.choose (Classical.choose_spec (exists_hilbertBasis 𝕜 H))
  obtain ⟨ι, e, f, σ, he, hf, hσ_pos, hsum, hσ_summ, hσ_le⟩ := traceClass_exists_svd 𝕜 H T
  have hbd := (traceClass_hasSum_diag_of_svd 𝕜 H b₀ R T.toContinuousLinearMap he hf hσ_pos
    hσ_summ hsum).2
  exact hbd.trans (mul_le_mul_of_nonneg_left hσ_le (norm_nonneg R))

private lemma rankOne_mem_traceClass (x y : H) :
    InnerProductSpace.rankOne 𝕜 x y ∈
      ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).finiteSubmodule := by
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top,
    ContinuousLinearMap.nuclearENorm_rankOne]
  exact ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top

private lemma tracePairing_rankOne (R : H →L[𝕜] H) (x y : H) :
    tracePairing 𝕜 H R ⟨InnerProductSpace.rankOne 𝕜 x y, rankOne_mem_traceClass 𝕜 H x y⟩ =
      ⟪y, R x⟫_𝕜 := by
  let b₀ := Classical.choose (Classical.choose_spec (exists_hilbertBasis 𝕜 H))
  have hterm (k : ↑(Classical.choose (exists_hilbertBasis 𝕜 H))) :
      ⟪b₀ k, R (InnerProductSpace.rankOne 𝕜 x y (b₀ k))⟫_𝕜 = ⟪y, b₀ k⟫_𝕜 * ⟪b₀ k, R x⟫_𝕜 := by
    simp only [InnerProductSpace.rankOne_apply, map_smul, inner_smul_right]
  change ∑' k, ⟪b₀ k, R (InnerProductSpace.rankOne 𝕜 x y (b₀ k))⟫_𝕜 = ⟪y, R x⟫_𝕜
  simp_rw [hterm]
  exact (b₀.hasSum_inner_mul_inner y (R x)).tsum_eq

/-- **Trace-Class Predual Isometry**: bounded endomorphisms `H →L[𝕜] H` are linearly isometrically
isomorphic to `StrongDual 𝕜 S₁(H)` via the basis-independent trace pairing
`R ↦ (T ↦ ∑' i, ⟪b i, R (T (b i))⟫_𝕜)`. -/
def traceClassDualEquiv :
    (H →L[𝕜] H) ≃ₗᵢ[𝕜]
      StrongDual 𝕜
        ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).Carrier := by
  let S₁ := ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).Carrier
  let b₀ := Classical.choose (Classical.choose_spec (exists_hilbertBasis 𝕜 H))
  let Φ (R : H →L[𝕜] H) : StrongDual 𝕜 S₁ := LinearMap.mkContinuous
    { toFun := tracePairing 𝕜 H R
      map_add' := fun T₁ T₂ ↦ by
        have h1 := (tracePairing_summable 𝕜 H b₀ R T₁).hasSum
        have h2 := (tracePairing_summable 𝕜 H b₀ R T₂).hasSum
        have hadd : HasSum (fun k ↦ ⟪b₀ k, R ((T₁ + T₂).toContinuousLinearMap (b₀ k))⟫_𝕜)
            (tracePairing 𝕜 H R T₁ + tracePairing 𝕜 H R T₂) := by
          refine (h1.add h2).congr_fun fun k ↦ ?_
          rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply, map_add,
            inner_add_right]
        exact hadd.tsum_eq
      map_smul' := fun c T ↦ by
        have h := (tracePairing_summable 𝕜 H b₀ R T).hasSum
        have hsmul : HasSum (fun k ↦ ⟪b₀ k, R ((c • T).toContinuousLinearMap (b₀ k))⟫_𝕜)
            (c • tracePairing 𝕜 H R T) := by
          refine (h.const_smul c).congr_fun fun k ↦ ?_
          rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply, map_smul,
            inner_smul_right, smul_eq_mul]
        exact hsmul.tsum_eq }
    ‖R‖ (norm_tracePairing_le 𝕜 H R)
  let Φ_lin : (H →L[𝕜] H) →ₗ[𝕜] StrongDual 𝕜 S₁ :=
    { toFun := Φ
      map_add' := fun R₁ R₂ ↦ by
        ext T
        have h1 := (tracePairing_summable 𝕜 H b₀ R₁ T).hasSum
        have h2 := (tracePairing_summable 𝕜 H b₀ R₂ T).hasSum
        have hadd : HasSum (fun k ↦ ⟪b₀ k, (R₁ + R₂) (T.toContinuousLinearMap (b₀ k))⟫_𝕜)
            (tracePairing 𝕜 H R₁ T + tracePairing 𝕜 H R₂ T) := by
          refine (h1.add h2).congr_fun fun k ↦ ?_
          rw [add_apply, inner_add_right]
        exact hadd.tsum_eq
      map_smul' := fun c R ↦ by
        ext T
        have h := (tracePairing_summable 𝕜 H b₀ R T).hasSum
        have hsmul : HasSum (fun k ↦ ⟪b₀ k, (c • R) (T.toContinuousLinearMap (b₀ k))⟫_𝕜)
            (c • tracePairing 𝕜 H R T) := by
          refine (h.const_smul c).congr_fun fun k ↦ ?_
          rw [smul_apply, inner_smul_right, smul_eq_mul]
        exact hsmul.tsum_eq }
  let rk (x y : H) : S₁ :=
    ⟨InnerProductSpace.rankOne 𝕜 x y, rankOne_mem_traceClass 𝕜 H x y⟩
  have hnorm_eq (R : H →L[𝕜] H) : ‖Φ_lin R‖ = ‖R‖ := by
    refine le_antisymm
      (LinearMap.mkContinuous_norm_le _ (norm_nonneg R) (norm_tracePairing_le 𝕜 H R)) ?_
    refine ContinuousLinearMap.opNorm_le_bound R (norm_nonneg (Φ_lin R)) fun x ↦ ?_
    by_cases hRx : R x = 0
    · simp [hRx, mul_nonneg (norm_nonneg (Φ_lin R)) (norm_nonneg x)]
    · have hRx_pos : 0 < ‖R x‖ := norm_pos_iff.mpr hRx
      let u : H := RCLike.ofReal (K := 𝕜) (‖R x‖⁻¹) • R x
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hRx_pos),
          inv_mul_cancel₀ hRx_pos.ne']
      have hP_norm : ‖rk x u‖ = ‖x‖ := by
        rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
          TauCeti.OperatorIdealFamily.gauge_traceClass]
        change (InnerProductSpace.rankOne 𝕜 x u).nuclearENorm.toReal = ‖x‖
        rw [ContinuousLinearMap.nuclearENorm_rankOne, ENNReal.toReal_mul,
          toReal_eNorm, toReal_eNorm, hu_norm, mul_one]
      have hval : ‖Φ_lin R (rk x u)‖ = ‖R x‖ := by
        change ‖tracePairing 𝕜 H R (rk x u)‖ = ‖R x‖
        rw [tracePairing_rankOne, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
          norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hRx_pos), norm_pow,
          RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), sq, ← mul_assoc,
          inv_mul_cancel₀ hRx_pos.ne', one_mul]
      simpa [hval, hP_norm] using (Φ_lin R).le_opNorm (rk x u)
  have hsurj : Surjective Φ_lin := fun ψ ↦ by
    let b (y x : H) : 𝕜 := ψ (rk x y)
    have hrk_add₁ (y₁ y₂ x : H) : rk x (y₁ + y₂) = rk x y₁ + rk x y₂ :=
      TauCeti.OperatorGauge.Carrier.ext <| by
        ext v; change InnerProductSpace.rankOne 𝕜 x (y₁ + y₂) v =
          InnerProductSpace.rankOne 𝕜 x y₁ v + InnerProductSpace.rankOne 𝕜 x y₂ v
        simp [InnerProductSpace.rankOne_apply]
    have hrk_smul₁ (c : 𝕜) (y x : H) : rk x (c • y) = star c • rk x y :=
      TauCeti.OperatorGauge.Carrier.ext <| by
        ext v; change InnerProductSpace.rankOne 𝕜 x (c • y) v =
          star c • InnerProductSpace.rankOne 𝕜 x y v
        simp [InnerProductSpace.rankOne_apply, smul_smul]
    have hrk_add₂ (y x₁ x₂ : H) : rk (x₁ + x₂) y = rk x₁ y + rk x₂ y :=
      TauCeti.OperatorGauge.Carrier.ext <| by
        ext v; change InnerProductSpace.rankOne 𝕜 (x₁ + x₂) y v =
          InnerProductSpace.rankOne 𝕜 x₁ y v + InnerProductSpace.rankOne 𝕜 x₂ y v
        simp [InnerProductSpace.rankOne_apply]
    have hrk_smul₂ (c : 𝕜) (y x : H) : rk (c • x) y = c • rk x y :=
      TauCeti.OperatorGauge.Carrier.ext <| by
        ext v; change InnerProductSpace.rankOne 𝕜 (c • x) y v =
          c • InnerProductSpace.rankOne 𝕜 x y v
        rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, smul_comm]
    obtain ⟨R, -, hR_inner⟩ := clm_of_bounded_sesquilinear 𝕜 H b ‖ψ‖ (norm_nonneg ψ)
      (fun y₁ y₂ x ↦ by dsimp only [b]; rw [hrk_add₁, map_add])
      (fun c y x ↦ by dsimp only [b]; rw [hrk_smul₁, map_smul, smul_eq_mul])
      (fun y x₁ x₂ ↦ by dsimp only [b]; rw [hrk_add₂, map_add])
      (fun c y x ↦ by dsimp only [b]; rw [hrk_smul₂, map_smul, smul_eq_mul])
      (fun y x ↦ by
        have hbd := ψ.le_opNorm (rk x y)
        rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
          TauCeti.OperatorIdealFamily.gauge_traceClass] at hbd
        change ‖b y x‖ ≤ _
        simpa [rk, ContinuousLinearMap.nuclearENorm_rankOne, ENNReal.toReal_mul,
          mul_assoc, mul_comm ‖x‖ ‖y‖] using hbd)
    refine ⟨R, ?_⟩
    ext T
    obtain ⟨ι, e, f, σ, he, hf, hσ_pos, hsum, hσ_summ, -⟩ := traceClass_exists_svd 𝕜 H T
    let term (i : ι) : S₁ := RCLike.ofReal (K := 𝕜) (σ i) • rk (f i) (e i)
    have hterm_coe (i : ι) : (term i).toContinuousLinearMap =
        RCLike.ofReal (K := 𝕜) (σ i) • InnerProductSpace.rankOne 𝕜 (f i) (e i) := by
      dsimp only [term, rk]
      exact TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul _ _
    have hagree (i : ι) : Φ_lin R (term i) = ψ (term i) := by
      simp only [term, map_smul, smul_eq_mul]
      congr 1
      change tracePairing 𝕜 H R (rk (f i) (e i)) = b (e i) (f i)
      rw [tracePairing_rankOne, hR_inner]
    have hsum_coe (s : Finset ι) : (∑ i ∈ s, term i).toContinuousLinearMap =
        ∑ i ∈ s, (term i).toContinuousLinearMap := by
      classical
      refine Finset.induction_on s ?_ fun a s ha ih ↦ ?_
      · simp only [Finset.sum_empty]
        exact TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero
      · rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        exact TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add _ _
    have hS₁_hasSum : HasSum term T := by
      classical
      rw [HasSum, Metric.tendsto_nhds]
      intro ε hε
      have htail : Tendsto (fun s : Finset ι ↦ (∑' i, σ i) - ∑ i ∈ s, σ i) atTop (𝓝 0) := by
        have hsub := (tendsto_const_nhds (x := ∑' i, σ i)).sub hσ_summ.hasSum
        rwa [sub_self] at hsub
      filter_upwards [Metric.tendsto_nhds.mp htail ε hε] with s hs
      rw [dist_eq_norm, TauCeti.OperatorGauge.Carrier.norm_def,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
      let g : ι → (H →L[𝕜] H) := fun i ↦ (term i).toContinuousLinearMap
      have hfin_sum : HasSum (fun i ↦ if i ∈ s then g i else 0) (∑ i ∈ s, g i) := by
        have h : HasSum (fun i ↦ if i ∈ s then g i else 0)
            (∑ i ∈ s, if i ∈ s then g i else 0) :=
          hasSum_sum_of_ne_finset_zero (fun i hi ↦ by simp [hi])
        simpa using h
      have hrem_sum : HasSum (fun i ↦ if i ∈ s then (0 : H →L[𝕜] H) else g i)
          (T.toContinuousLinearMap - ∑ i ∈ s, g i) := by
        refine (hsum.sub hfin_sum).congr_fun fun i ↦ ?_
        by_cases hi : i ∈ s <;> simp [g, hterm_coe, hi]
      have hle_e : (T.toContinuousLinearMap - ∑ i ∈ s, g i).nuclearENorm ≤
          ∑' i, ENNReal.ofReal (if i ∈ s then 0 else σ i) := by
        refine (ContinuousLinearMap.nuclearENorm_le_tsum_of_hasSum hrem_sum).trans_eq ?_
        refine tsum_congr fun i ↦ ?_
        by_cases hi : i ∈ s
        · simp [hi, ContinuousLinearMap.nuclearENorm_zero]
        · simp only [hi, ↓reduceIte, g, hterm_coe, ContinuousLinearMap.nuclearENorm_smul,
            ContinuousLinearMap.nuclearENorm_rankOne, ← ofReal_norm, RCLike.norm_ofReal,
            abs_of_pos (hσ_pos i), hf.left i, he.left i, ENNReal.ofReal_one, mul_one]
      have hfin_σ : HasSum (fun i ↦ if i ∈ s then σ i else 0) (∑ i ∈ s, σ i) := by
        have h : HasSum (fun i ↦ if i ∈ s then σ i else 0)
            (∑ i ∈ s, if i ∈ s then σ i else 0) :=
          hasSum_sum_of_ne_finset_zero (fun i hi ↦ by simp [hi])
        simpa using h
      have hrem_σ : HasSum (fun i ↦ if i ∈ s then 0 else σ i) ((∑' i, σ i) - ∑ i ∈ s, σ i) := by
        refine (hσ_summ.hasSum.sub hfin_σ).congr_fun fun i ↦ ?_
        by_cases hi : i ∈ s <;> simp [hi]
      have htsum_eq : ∑' i, ENNReal.ofReal (if i ∈ s then 0 else σ i) =
          ENNReal.ofReal ((∑' i, σ i) - ∑ i ∈ s, σ i) := by
        rw [← hrem_σ.tsum_eq]
        exact (ENNReal.ofReal_tsum_of_nonneg
          (fun i ↦ by by_cases hi : i ∈ s <;> simp [hi, (hσ_pos i).le]) hrem_σ.summable).symm
      have hneg_eq : ((∑ i ∈ s, term i) - T).toContinuousLinearMap =
          -(T.toContinuousLinearMap - ∑ i ∈ s, g i) := by
        rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub, hsum_coe s, neg_sub]
      rw [hneg_eq, ContinuousLinearMap.nuclearENorm_neg]
      have hle_r := ENNReal.toReal_mono (htsum_eq ▸ ENNReal.ofReal_ne_top) hle_e
      have hnonneg : 0 ≤ (∑' i, σ i) - ∑ i ∈ s, σ i :=
        sub_nonneg.mpr (hσ_summ.sum_le_tsum s fun i _ ↦ (hσ_pos i).le)
      rw [htsum_eq, ENNReal.toReal_ofReal hnonneg] at hle_r
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hs
      exact hle_r.trans_lt hs
    have hΦ_sum : HasSum (fun i ↦ Φ_lin R (term i)) (Φ_lin R T) := (Φ_lin R).hasSum hS₁_hasSum
    have hψ_sum : HasSum (fun i ↦ ψ (term i)) (ψ T) := ψ.hasSum hS₁_hasSum
    exact hΦ_sum.unique (hψ_sum.congr_fun hagree)
  exact LinearIsometryEquiv.ofSurjective { Φ_lin with norm_map' := hnorm_eq } hsurj

/-- Evaluation of `traceClassDualEquiv` in any Hilbert basis `b` of `H`. -/
theorem traceClassDualEquiv_apply {ι : Type*} (b : HilbertBasis ι 𝕜 H) (R : H →L[𝕜] H)
    (T : ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).Carrier) :
    traceClassDualEquiv 𝕜 H R T = ∑' i, ⟪b i, R (T.toContinuousLinearMap (b i))⟫_𝕜 :=
  tracePairing_eq_tsum 𝕜 H b R T

private lemma continuous_re_sotStar_on_wot (φ : (sotStarSaks 𝕜 H).Coarse →L[𝕜] 𝕜) :
    Continuous (fun R : H →WOT[𝕜] H ↦
      RCLike.re (φ (toWithLinTop 𝕜 (sotStarSaks 𝕜 H).coarseTopology
        (ContinuousLinearMapWOT.toCLM R)))) := by
  classical
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  let φ₀ : (H →L[𝕜] H) →ₗ[𝕜] 𝕜 :=
    φ.toLinearMap.comp (toWithLinTop 𝕜 (sotStarSaks 𝕜 H).coarseTopology).toLinearMap
  obtain ⟨t, C, _, hC_bd⟩ := Seminorm.bound_of_continuous (withSeminorms_sotStar 𝕜 H)
    ((normSeminorm 𝕜 𝕜).comp φ.toLinearMap) φ.continuous.norm
  let ι : (H →L[𝕜] H) →ₗ[ℝ] (t → H) :=
    { toFun := fun R p ↦ sotStarMap 𝕜 H R p.val
      map_add' := fun R₁ R₂ ↦ funext fun p ↦ by
        simp only [Pi.add_apply, sotStarMap]
        cases hb : p.val.1 with
        | false => simp
        | true => simp [map_add]
      map_smul' := fun r R ↦ funext fun p ↦ by
        have hr : r • R = (r : 𝕜) • R :=
          ContinuousLinearMap.ext fun x ↦ RCLike.real_smul_eq_coe_smul r (R x)
        simp only [Pi.smul_apply, RingHom.id_apply, sotStarMap]
        cases hb : p.val.1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hr, smul_apply]
          exact (RCLike.real_smul_eq_coe_smul r (R p.val.2)).symm
        | true =>
          simp only [↓reduceIte]
          rw [hr, map_smulₛₗ, smul_apply, RCLike.conj_ofReal]
          exact (RCLike.real_smul_eq_coe_smul r _).symm }
  have hbd_re (R : H →L[𝕜] H) : |RCLike.re (φ₀ R)| ≤ (C : ℝ) * ‖ι R‖ := by
    have h1 : ‖φ₀ R‖ ≤ (C : ℝ) * (t.sup fun p : Bool × H ↦ sotStarSeminorm 𝕜 H p) R := by
      have hraw := hC_bd (toWithLinTop 𝕜 (sotStarTop 𝕜 H) R)
      change ‖φ₀ R‖ ≤
        (C : ℝ) * ((t.sup fun p : Bool × H ↦
          (sotStarSeminorm 𝕜 H p).comp (toWithLinTop 𝕜 (sotStarTop 𝕜 H)).symm.toLinearMap)
          (toWithLinTop 𝕜 (sotStarTop 𝕜 H) R)) at hraw
      refine hraw.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
      exact Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun p hp ↦
        Seminorm.le_finset_sup_apply hp
    have hsup_le : (t.sup fun p : Bool × H ↦ sotStarSeminorm 𝕜 H p) R ≤ ‖ι R‖ :=
      Seminorm.finset_sup_apply_le (norm_nonneg _) fun p hp ↦ norm_le_pi_norm (ι R) ⟨p, hp⟩
    exact (RCLike.abs_re_le_norm _).trans
      (h1.trans (mul_le_mul_of_nonneg_left hsup_le C.coe_nonneg))
  have hker_le (R : H →L[𝕜] H) (h0 : ι R = 0) : RCLike.re (φ₀ R) = 0 := by
    have h := hbd_re R
    rw [h0, norm_zero, mul_zero] at h
    exact abs_nonpos_iff.mp h
  have hφ_real (r : ℝ) (R : H →L[𝕜] H) :
      RCLike.re (φ₀ (r • R)) = r * RCLike.re (φ₀ R) := by
    have hr : r • R = (r : 𝕜) • R :=
      ContinuousLinearMap.ext fun x ↦ RCLike.real_smul_eq_coe_smul r (R x)
    rw [hr, φ₀.map_smul, smul_eq_mul, RCLike.re_ofReal_mul]
  let ψ_range : LinearMap.range ι →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ RCLike.re (φ₀ (Classical.choose z.property))
      map_add' := fun z₁ z₂ ↦ by
        have hd : ι (Classical.choose (z₁ + z₂).property -
            (Classical.choose z₁.property + Classical.choose z₂.property)) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec (z₁ + z₂).property,
            Classical.choose_spec z₁.property, Classical.choose_spec z₂.property,
            Submodule.coe_add, sub_self]
        have h0 := hker_le _ hd
        rw [φ₀.map_sub, φ₀.map_add, map_sub, map_add] at h0
        linarith
      map_smul' := fun r z ↦ by
        have hd : ι (Classical.choose (r • z).property - r • Classical.choose z.property) = 0 := by
          rw [map_sub, map_smul, Classical.choose_spec (r • z).property,
            Classical.choose_spec z.property, Submodule.coe_smul, sub_self]
        have h0 := hker_le _ hd
        rw [φ₀.map_sub, map_sub, hφ_real] at h0
        change _ = r * RCLike.re (φ₀ (Classical.choose z.property))
        linarith }
  let ψ_clm : StrongDual ℝ (LinearMap.range ι) :=
    LinearMap.mkContinuous ψ_range (C : ℝ) fun z ↦ by
      simpa [ψ_range, Real.norm_eq_abs, Classical.choose_spec z.property] using
        hbd_re (Classical.choose z.property)
  obtain ⟨Λ, hΛ_eq, -⟩ := exists_extension_norm_eq (LinearMap.range ι) ψ_clm
  have hre_eq (R : H →L[𝕜] H) : RCLike.re (φ₀ R) = Λ (ι R) := by
    have h1 := hΛ_eq ⟨ι R, mem_range_self R⟩
    have hd : ι (Classical.choose (mem_range_self (f := ι) R) - R) = 0 := by
      rw [map_sub, Classical.choose_spec (mem_range_self (f := ι) R), sub_self]
    have h0 := hker_le _ hd
    rw [φ₀.map_sub, map_sub] at h0
    change RCLike.re (φ₀ R) = Λ (ι R)
    rw [h1]
    change RCLike.re (φ₀ R) = RCLike.re (φ₀ (Classical.choose (mem_range_self (f := ι) R)))
    linarith
  have hΛ_cont : Continuous (fun R : H →WOT[𝕜] H ↦ Λ (ι (ContinuousLinearMapWOT.toCLM R))) := by
    let u (p : t) : H := (InnerProductSpace.toDual ℝ H).symm
      (Λ.comp (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : t ↦ H) p))
    have hdecomp (R : H →L[𝕜] H) : Λ (ι R) =
        ∑ p : t, if p.val.1 then RCLike.re ⟪p.val.2, R (u p)⟫_𝕜
          else RCLike.re ⟪u p, R p.val.2⟫_𝕜 := by
      have hsum : ι R = ∑ p : t, ContinuousLinearMap.single (R := ℝ) (φ := fun _ : t ↦ H) p
          (sotStarMap 𝕜 H R p.val) := by
        ext q; simp [ι, Pi.single_apply]
      rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hval : Λ (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : t ↦ H) p
          (sotStarMap 𝕜 H R p.val)) = RCLike.re ⟪u p, sotStarMap 𝕜 H R p.val⟫_𝕜 := by
        change _ = @inner ℝ H _ (u p) (sotStarMap 𝕜 H R p.val)
        rw [InnerProductSpace.toDual_symm_apply]; rfl
      rw [hval]
      cases hb : p.val.1
      · simp [sotStarMap, hb]
      · simp only [sotStarMap, hb, ↓reduceIte]
        rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.conj_re]
    simp_rw [hdecomp]
    have hterm : ∀ p : t, Continuous (fun R : H →WOT[𝕜] H ↦
        if p.val.1 then RCLike.re ⟪p.val.2, ContinuousLinearMapWOT.toCLM R (u p)⟫_𝕜
        else RCLike.re ⟪u p, ContinuousLinearMapWOT.toCLM R p.val.2⟫_𝕜) := fun p ↦ by
      cases p.val.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact RCLike.continuous_re.comp
          (ContinuousLinearMapWOT.continuous_iff.mp continuous_id p.val.2 (u p))
      · simp only [↓reduceIte]
        exact RCLike.continuous_re.comp
          (ContinuousLinearMapWOT.continuous_iff.mp continuous_id (u p) p.val.2)
    induction (Finset.univ : Finset t) using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      exact (hterm a).add ih
  exact (funext fun R ↦ hre_eq (ContinuousLinearMapWOT.toCLM R)) ▸ hΛ_cont

/-- For every Hilbert space `H`, `(sotStarSaks 𝕜 H).Mixed` is semi-reflexive. -/
theorem isSemiReflexive_sotStarSaks_mixed : IsSemiReflexive 𝕜 (sotStarSaks 𝕜 H).Mixed := by
  refine (sotStarSaks 𝕜 H).isSemiReflexive_mixed_iff_weakCoarse_compact_closedBall.mpr ?_
  let B₁ : Set (H →L[𝕜] H) := Metric.closedBall (0 : H →L[𝕜] H) 1
  let W₁ : Set (H →WOT[𝕜] H) := ContinuousLinearMapWOT.ofCLM '' B₁
  have hW₁_cpt : IsCompact W₁ :=
    ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall (0 : H →L[𝕜] H) 1
  let f : (H →WOT[𝕜] H) → WeakSpace 𝕜 (sotStarSaks 𝕜 H).Coarse :=
    fun R ↦ toWeakSpace 𝕜 (sotStarSaks 𝕜 H).Coarse
      (toWithLinTop 𝕜 (sotStarSaks 𝕜 H).coarseTopology (ContinuousLinearMapWOT.toCLM R))
  have hf_cont : Continuous f := by
    refine WeakBilin.continuous_of_continuous_eval _ fun φ ↦ ?_
    have hre_cont := continuous_re_sotStar_on_wot 𝕜 H φ
    have him_cont : Continuous (fun R : H →WOT[𝕜] H ↦
        RCLike.im (φ (toWithLinTop 𝕜 (sotStarSaks 𝕜 H).coarseTopology
          (ContinuousLinearMapWOT.toCLM R)))) := by
      have heq : (fun R : H →WOT[𝕜] H ↦
          RCLike.im (φ (toWithLinTop 𝕜 _ (ContinuousLinearMapWOT.toCLM R)))) =
          fun R ↦ -RCLike.re (φ (toWithLinTop 𝕜 _
            (ContinuousLinearMapWOT.toCLM ((RCLike.I : 𝕜) • R)))) := funext fun R ↦ by
        change RCLike.im (φ (toWithLinTop 𝕜 _ R.toCLM)) =
          -RCLike.re (φ (toWithLinTop 𝕜 _ ((RCLike.I : 𝕜) • R.toCLM)))
        rw [(toWithLinTop 𝕜 _).map_smul, map_smul, smul_eq_mul, RCLike.mul_re, RCLike.I_re,
          zero_mul, zero_sub, neg_neg, RCLike.I_im']
      rw [heq]; exact (hre_cont.comp (continuous_const_smul (RCLike.I : 𝕜))).neg
    have hφ_eq : (fun R : H →WOT[𝕜] H ↦
          (topDualPairing 𝕜 (sotStarSaks 𝕜 H).Coarse).flip (f R) φ) =
        fun R ↦ (RCLike.re (φ (toWithLinTop 𝕜 _ R.toCLM)) : 𝕜) +
          (RCLike.im (φ (toWithLinTop 𝕜 _ R.toCLM)) : 𝕜) * RCLike.I :=
      funext fun R ↦ (RCLike.re_add_im _).symm
    exact hφ_eq ▸ (RCLike.continuous_ofReal.comp hre_cont).add
      ((RCLike.continuous_ofReal.comp him_cont).mul continuous_const)
  have himg : f '' W₁ = toWeakSpace 𝕜 (sotStarSaks 𝕜 H).Coarse ''
      (toWithLinTop 𝕜 (sotStarSaks 𝕜 H).coarseTopology '' B₁) := by
    ext z; simp only [mem_image, W₁, f]
    exact ⟨fun ⟨_, ⟨R, hR, rfl⟩, h⟩ ↦ ⟨_, ⟨R, hR, rfl⟩, h⟩,
      fun ⟨_, ⟨R, hR, rfl⟩, h⟩ ↦ ⟨ContinuousLinearMapWOT.ofCLM R, ⟨R, hR, rfl⟩, h⟩⟩
  exact himg ▸ hW₁_cpt.image hf_cont

end SOTStarSaks

/-! ### 3. Compact Radon Signed Measure Saks Space `(RadonSignedMeasure K, ‖·‖, σ(M_t(K), C(K)))` -/

section RadonMeasureSaks

variable (K : Type u) [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private lemma radonMeasure_norm_le :
    (UniformSpace.toTopologicalSpace : TopologicalSpace (MeasureTheory.RadonSignedMeasure K)) ≤
      TopologicalSpace.induced
        (StrongDual.toWeakDual ∘ (MeasureTheory.signedRieszMarkovEquiv (K := K)).symm)
        inferInstance := by
  let e := MeasureTheory.signedRieszMarkovEquiv (K := K)
  refine (@continuous_id_iff_le (MeasureTheory.RadonSignedMeasure K)
    UniformSpace.toTopologicalSpace _).mp ?_
  rw [continuous_induced_rng]
  have h1 : Continuous (StrongDual.toWeakDual : StrongDual ℝ C(K, ℝ) → WeakDual ℝ C(K, ℝ)) := by
    have hle := (weakStarSaks ℝ C(K, ℝ)).norm_le_coarse
    rw [weakStarSaks_coarseTopology] at hle
    exact continuous_induced_rng.mp
      ((@continuous_id_iff_le (StrongDual ℝ C(K, ℝ)) UniformSpace.toTopologicalSpace _).mpr hle)
  exact h1.comp e.symm.continuous

private lemma radonMeasure_isHausdorffLCS :
    IsHausdorffLCS ℝ
      (TopologicalSpace.induced
        (StrongDual.toWeakDual ∘ (MeasureTheory.signedRieszMarkovEquiv (K := K)).symm)
        inferInstance) := by
  let e := MeasureTheory.signedRieszMarkovEquiv (K := K)
  let τ : TopologicalSpace (MeasureTheory.RadonSignedMeasure K) :=
    TopologicalSpace.induced (StrongDual.toWeakDual ∘ e.symm) inferInstance
  let eLin : WithLinTop τ →ₗ[ℝ] WeakDual ℝ C(K, ℝ) :=
    { toFun := fun μ ↦ StrongDual.toWeakDual (e.symm ((toWithLinTop ℝ τ).symm μ))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hws := LinearMap.withSeminorms_induced (WeakDual.withSeminorms ℝ C(K, ℝ)) eLin
  have hind : @Topology.IsInducing (MeasureTheory.RadonSignedMeasure K) (WeakDual ℝ C(K, ℝ))
      τ inferInstance (StrongDual.toWeakDual ∘ e.symm) := ⟨rfl⟩
  have hinj : Injective (StrongDual.toWeakDual ∘ e.symm) :=
    Function.Injective.comp
      (fun _ _ h ↦ ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x) e.symm.injective
  have hemb : @Topology.IsEmbedding (MeasureTheory.RadonSignedMeasure K) (WeakDual ℝ C(K, ℝ))
      τ inferInstance (StrongDual.toWeakDual ∘ e.symm) := ⟨hind, hinj⟩
  exact ⟨hws.isTopologicalAddGroup, hws.continuousSMul, hws.toPolynormableSpace, hemb.t2Space⟩

/-- The compact Radon signed-measure Saks space `(RadonSignedMeasure K, ‖·‖, σ(M_t(K), C(K)))`. -/
def radonMeasureSaks : SaksSpace ℝ (MeasureTheory.RadonSignedMeasure K) where
  coarseTopology := TopologicalSpace.induced
    (StrongDual.toWeakDual ∘ (MeasureTheory.signedRieszMarkovEquiv (K := K)).symm) inferInstance
  isHausdorffLCS_coarse := radonMeasure_isHausdorffLCS K
  norm_le_coarse := radonMeasure_norm_le K
  exists_normingSystem := by
    let e := MeasureTheory.signedRieszMarkovEquiv (K := K)
    let _ : IsHausdorffLCS ℝ (TopologicalSpace.induced (StrongDual.toWeakDual ∘ e.symm)
      inferInstance) := radonMeasure_isHausdorffLCS K
    refine (exists_isNormingSeminormSystem_iff_isClosed_closedBall (radonMeasure_norm_le K)).mpr ?_
    have hpre : Metric.closedBall (0 : MeasureTheory.RadonSignedMeasure K) 1 =
        e.symm ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) 1 := by
      ext μ; simp [Metric.mem_closedBall, dist_zero_right]
    rw [hpre]
    have hcont : @Continuous (MeasureTheory.RadonSignedMeasure K) (StrongDual ℝ C(K, ℝ))
        (TopologicalSpace.induced (StrongDual.toWeakDual ∘ e.symm) inferInstance)
        (weakStarSaks ℝ C(K, ℝ)).coarseTopology e.symm := by
      rw [weakStarSaks_coarseTopology, continuous_induced_rng]; exact continuous_induced_dom
    exact @IsClosed.preimage (MeasureTheory.RadonSignedMeasure K) (StrongDual ℝ C(K, ℝ))
      (TopologicalSpace.induced (StrongDual.toWeakDual ∘ e.symm) inferInstance)
      (weakStarSaks ℝ C(K, ℝ)).coarseTopology e.symm hcont
      (Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) 1)
      ((weakStarSaks ℝ C(K, ℝ)).isClosed_closedBall_coarse 1)

@[simp]
theorem radonMeasureSaks_coarseTopology :
    (radonMeasureSaks K).coarseTopology = TopologicalSpace.induced
      (StrongDual.toWeakDual ∘ (MeasureTheory.signedRieszMarkovEquiv (K := K)).symm)
      inferInstance := by rfl

/-- The closed unit ball of `RadonSignedMeasure K` is `σ(M_t(K), C(K))`-compact. -/
theorem isCompact_closedBall_radonMeasureSaks :
    @IsCompact (MeasureTheory.RadonSignedMeasure K) (radonMeasureSaks K).coarseTopology
      (Metric.closedBall (0 : MeasureTheory.RadonSignedMeasure K) 1) := by
  let e := MeasureTheory.signedRieszMarkovEquiv (K := K)
  let _ : TopologicalSpace (MeasureTheory.RadonSignedMeasure K) :=
    (radonMeasureSaks K).coarseTopology
  let _ : TopologicalSpace (StrongDual ℝ C(K, ℝ)) := (weakStarSaks ℝ C(K, ℝ)).coarseTopology
  have hind : Topology.IsInducing
      (e.symm : MeasureTheory.RadonSignedMeasure K → StrongDual ℝ C(K, ℝ)) :=
    ⟨by
      change (radonMeasureSaks K).coarseTopology =
        TopologicalSpace.induced e.symm (weakStarSaks ℝ C(K, ℝ)).coarseTopology
      rw [radonMeasureSaks_coarseTopology, weakStarSaks_coarseTopology, induced_compose]⟩
  rw [hind.isCompact_iff]
  have himg : e.symm '' Metric.closedBall (0 : MeasureTheory.RadonSignedMeasure K) 1 =
      Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) 1 := by
    ext φ; simp only [mem_image, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨μ, hμ, h⟩ ↦ h ▸ (e.symm.norm_map μ).symm ▸ hμ,
      fun hφ ↦ ⟨e φ, by simpa [e.norm_map] using hφ, e.symm_apply_apply φ⟩⟩
  rw [himg]; exact isCompact_closedBall_weakStarSaks ℝ C(K, ℝ)

/-- `(radonMeasureSaks K).Mixed` is complete. -/
theorem completeSpace_radonMeasureSaks_mixed : CompleteSpace (radonMeasureSaks K).Mixed :=
  (radonMeasureSaks K).completeSpace_mixed_of_isCompact_closedBall_coarse
    (isCompact_closedBall_radonMeasureSaks K)

/-- `(radonMeasureSaks K).Mixed` is semi-reflexive. -/
theorem isSemiReflexive_radonMeasureSaks_mixed : IsSemiReflexive ℝ (radonMeasureSaks K).Mixed :=
  (radonMeasureSaks K).isSemiReflexive_mixed_of_isCompact_closedBall_coarse
    (isCompact_closedBall_radonMeasureSaks K)

/-- On `radonMeasureSaks K`, the canonical submixed topology equals the mixed topology. -/
theorem submixedTopology_eq_mixedTopology_radonMeasureSaks :
    (radonMeasureSaks K).submixedTopology = (radonMeasureSaks K).mixedTopology :=
  (radonMeasureSaks K).submixedTopology_eq_mixedTopology_of_isCompact_closedBall
    (isCompact_closedBall_radonMeasureSaks K)

/-- The mixed topology on `radonMeasureSaks K` is induced by `compactConvergenceTopology ℝ C(K, ℝ)`
via `signedRieszMarkovEquiv.symm`. -/
theorem mixedTopology_radonMeasureSaks_eq_compactConvergence :
    (radonMeasureSaks K).mixedTopology = TopologicalSpace.induced
      (MeasureTheory.signedRieszMarkovEquiv (K := K)).symm
      (compactConvergenceTopology ℝ C(K, ℝ)) := by
  let e := MeasureTheory.signedRieszMarkovEquiv (K := K)
  rw [← mixedTopology_weakStarSaks_eq_compactConvergence ℝ C(K, ℝ)]
  have hws_l :=
    (isSeminormSystem_mixedSeminorms ℝ (radonMeasureSaks K).coarseTopology).withSeminorms
  have hws_r := LinearMap.withSeminorms_induced
    (isSeminormSystem_mixedSeminorms ℝ (weakStarSaks ℝ C(K, ℝ)).coarseTopology).withSeminorms
    ((toWithLinTop ℝ (weakStarSaks ℝ C(K, ℝ)).mixedTopology).toLinearMap.comp e.symm.toLinearMap)
  have hmem_iff (q : Seminorm ℝ (MeasureTheory.RadonSignedMeasure K)) :
      q ∈ mixedSeminorms ℝ (radonMeasureSaks K).coarseTopology ↔
        q.comp e.toLinearMap ∈ mixedSeminorms ℝ (weakStarSaks ℝ C(K, ℝ)).coarseTopology := by
    simp only [mem_mixedSeminorms_iff]
    constructor
    · intro hq ε hε
      obtain ⟨p, hp_cont, hp_le⟩ := hq ε hε
      refine ⟨p.comp e.toLinearMap, ?_, fun φ ↦ by
        change q (e φ) ≤ p (e φ) + ε * ‖φ‖; rw [← e.norm_map φ]; exact hp_le (e φ)⟩
      have he_cont : @Continuous (StrongDual ℝ C(K, ℝ)) (MeasureTheory.RadonSignedMeasure K)
          (weakStarSaks ℝ C(K, ℝ)).coarseTopology (radonMeasureSaks K).coarseTopology e := by
        rw [radonMeasureSaks_coarseTopology, continuous_induced_rng]
        have heq : (StrongDual.toWeakDual ∘ e.symm) ∘ e = StrongDual.toWeakDual := by
          ext φ; exact e.symm_apply_apply φ
        rw [heq, weakStarSaks_coarseTopology]; exact continuous_induced_dom
      exact @Continuous.comp _ _ _ (weakStarSaks ℝ C(K, ℝ)).coarseTopology
        (radonMeasureSaks K).coarseTopology _ _ _ hp_cont he_cont
    · intro hq ε hε
      obtain ⟨p, hp_cont, hp_le⟩ := hq ε hε
      refine ⟨p.comp e.symm.toLinearMap, ?_, fun μ ↦ by
        change q μ ≤ p (e.symm μ) + ε * ‖μ‖
        have h1 := hp_le (e.symm μ)
        simp only [Seminorm.comp_apply, LinearEquiv.coe_toLinearMap, e.symm.norm_map] at h1
        change q (e (e.symm μ)) ≤ _ at h1
        rwa [e.apply_symm_apply] at h1⟩
      have he_cont : @Continuous (MeasureTheory.RadonSignedMeasure K) (StrongDual ℝ C(K, ℝ))
          (radonMeasureSaks K).coarseTopology (weakStarSaks ℝ C(K, ℝ)).coarseTopology e.symm := by
        rw [weakStarSaks_coarseTopology, continuous_induced_rng]; exact continuous_induced_dom
      exact @Continuous.comp _ _ _ (radonMeasureSaks K).coarseTopology
        (weakStarSaks ℝ C(K, ℝ)).coarseTopology _ _ _ hp_cont he_cont
  refine le_antisymm ?_ ?_
  · refine (@continuous_id_iff_le (MeasureTheory.RadonSignedMeasure K)
      (radonMeasureSaks K).mixedTopology
      (TopologicalSpace.induced e.symm (weakStarSaks ℝ C(K, ℝ)).mixedTopology)).mp <|
      hws_l.continuous_of_isBounded hws_r
        (toWithLinTop ℝ (radonMeasureSaks K).mixedTopology).symm.toLinearMap fun q ↦ ?_
    have hq' :
        q.val.comp e.symm.toLinearMap ∈ mixedSeminorms ℝ (radonMeasureSaks K).coarseTopology :=
      (hmem_iff _).mpr (by
        convert q.property using 1; ext φ; exact congrArg q.val (e.symm_apply_apply φ))
    exact ⟨{⟨q.val.comp e.symm.toLinearMap, hq'⟩}, 1, fun μ ↦ by
      simp only [Finset.sup_singleton, one_smul, SeminormFamily.comp_apply, Seminorm.comp_apply,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; exact le_rfl⟩
  · refine (@continuous_id_iff_le (MeasureTheory.RadonSignedMeasure K)
      (TopologicalSpace.induced e.symm (weakStarSaks ℝ C(K, ℝ)).mixedTopology)
      (radonMeasureSaks K).mixedTopology).mp <|
      hws_r.continuous_of_isBounded hws_l
        (toWithLinTop ℝ (radonMeasureSaks K).mixedTopology).toLinearMap fun q ↦
          ⟨{⟨q.val.comp e.toLinearMap, (hmem_iff q.val).mp q.property⟩}, 1, fun μ ↦ by
            simp only [Finset.sup_singleton, one_smul, SeminormFamily.comp_apply,
              Seminorm.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            change q.val μ ≤ q.val (e (e.symm μ)); rw [e.apply_symm_apply]⟩

/-- For any compact metric space `K`, `(radonMeasureSaks K).Mixed` is C-sequential. -/
theorem isCSequential_radonMeasureSaks_mixed : IsCSequential (radonMeasureSaks K).Mixed := by
  have _ : TopologicalSpace.SeparableSpace C(K, ℝ) := separableSpace_continuousMap_of_compactMetric
  let e := MeasureTheory.signedRieszMarkovEquiv (K := K)
  refine (radonMeasureSaks K).isCSequential_mixed_of_isCountablyGenerated_nhds_zero_closedBall ?_
  let B₁ : Set (MeasureTheory.RadonSignedMeasure K) := Metric.closedBall 0 1
  let W₁ : Set (WeakDual ℝ C(K, ℝ)) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have hfc_W₁ : FirstCountableTopology W₁ := firstCountable_weakDual_closedBall ℝ C(K, ℝ)
  let f : B₁ → W₁ := fun μ ↦ ⟨StrongDual.toWeakDual (e.symm μ.val), by
    change e.symm μ.val ∈ Metric.closedBall (0 : StrongDual ℝ C(K, ℝ)) 1
    have hμ : ‖μ.val‖ ≤ 1 := by
      have h := μ.property
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    rw [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map]
    exact hμ⟩
  let _ : TopologicalSpace B₁ :=
    TopologicalSpace.induced Subtype.val (radonMeasureSaks K).coarseTopology
  have hind : Topology.IsInducing f :=
    ⟨by
      change TopologicalSpace.induced Subtype.val (radonMeasureSaks K).coarseTopology =
        TopologicalSpace.induced f (TopologicalSpace.induced Subtype.val inferInstance)
      rw [radonMeasureSaks_coarseTopology, induced_compose, induced_compose]; rfl⟩
  rw [hind.nhds_eq_comap]
  have _ : (𝓝 (f ⟨0, Metric.mem_closedBall_self zero_le_one⟩)).IsCountablyGenerated :=
    hfc_W₁.nhds_generated_countable _
  exact Filter.comap.isCountablyGenerated _ _

end RadonMeasureSaks

end LocallyConvex
