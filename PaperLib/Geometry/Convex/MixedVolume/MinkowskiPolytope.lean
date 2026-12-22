module

public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel
public import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
public import PaperLib.Geometry.Convex.MixedVolume.Positivity
public import PaperLib.Geometry.Convex.MixedVolume.SurfaceAreaMeasure
public import Mathlib.MeasureTheory.Measure.Support

import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section

/-!
# Minkowski's Uniqueness Theorem and Polytope Existence Theorem

This module bridges the top-degree area measure `ConvexBody.areaMeasure (n - 1) K` with
`Convex.mixedSurfaceAreaMeasure`, establishes centroid balance, weak continuity, and
non-concentration characterizations for `ConvexBody.areaMeasure`, proves Minkowski's uniqueness
theorem for convex bodies with nonempty interior ($2 \le n$), and proves Minkowski's polytope
existence theorem ($2 \le n$) via variational minimization over halfspace height vectors.

## Main declarations

- `ConvexBody.areaMeasure_eq_mixedSurfaceAreaMeasure`,
  `ConvexBody.areaMeasure_pred_eq_mixedSurfaceAreaMeasure`: bridge equating
  `ConvexBody.areaMeasure (n - 1) K` with `Convex.mixedSurfaceAreaMeasure`.
- `ConvexBody.integral_inner_areaMeasure_eq_zero`,
  `ConvexBody.integral_coe_areaMeasure_eq_zero`,
  `ConvexBody.continuous_integral_areaMeasure`: centroid balance and weak Hausdorff continuity of
  `ConvexBody.areaMeasure`.
- `ConvexBody.isTranslateSet_of_areaMeasure_eq`,
  `ConvexBody.exists_vadd_eq_of_areaMeasure_eq`: **Minkowski's Uniqueness Theorem** for convex
  bodies with nonempty interior ($2 \le n$).
- `ConvexBody.measure_inner_ne_zero_ne_zero_iff_not_support_subset`,
  `ConvexBody.forall_measure_inner_ne_zero_iff_not_exists_greatSubsphere`,
  `ConvexBody.forall_measure_inner_ne_zero_fin_three_iff`,
  `ConvexBody.areaMeasure_inner_ne_zero_ne_zero_of_nonempty_interior`: support and great-subsphere
  (great-circle for $n = 3$) characterizations of Minkowski's non-concentration condition and its
  necessity for convex bodies with nonempty interior.
- `ConvexBody.exists_polytope_areaMeasure_eq`: **Polytope Minkowski Existence Theorem** ($2 \le n$).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Bridge to `Convex.mixedSurfaceAreaMeasure`, Uniqueness, and Support Helpers -/

section BridgeAndUniqueness

/-- Direct equality on `EuclideanSpace ℝ (Fin (m + 1))` equating the top-degree area measure
`ConvexBody.areaMeasure m K` with `Convex.mixedSurfaceAreaMeasure (fun _ : Fin m ↦ K)`. -/
theorem areaMeasure_eq_mixedSurfaceAreaMeasure {m : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin (m + 1)))) :
    areaMeasure m K = Convex.mixedSurfaceAreaMeasure (fun _ : Fin m ↦ K) := by
  refine Convex.mixedSurfaceAreaMeasure_unique (fun _ : Fin m ↦ K) (areaMeasure m K) fun L ↦ ?_
  have htuple : (fun i : Fin (m + 1 - 1) ↦
      if i.val < m then K else closedUnitBall (EuclideanSpace ℝ (Fin (m + 1)))) =
      fun _ : Fin m ↦ K := funext fun i ↦ ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
  have hint := mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (Nat.le_add_left 1 m) L
    (fun _ : Fin m ↦ K)
  rw [consBody_eq_finCons, mixedVolume_eq_convex_mixedVolume, Nat.cast_add, Nat.cast_one] at hint
  rw [areaMeasure_def, htuple, ← hint]
  congr 1; funext j; exact Fin.cases rfl (fun _ ↦ rfl) j

/-- **Bridge between `ConvexBody.areaMeasure (n - 1)` and `Convex.mixedSurfaceAreaMeasure`**:
for `1 ≤ n` and any convex body `K` in `EuclideanSpace ℝ (Fin n)`, `areaMeasure (n - 1) K` is the
pushforward along `LinearIsometryEquiv.piLpCongrLeft` of `Convex.mixedSurfaceAreaMeasure` applied to
`(n - 1)` copies of `K` transported to `EuclideanSpace ℝ (Fin (n - 1 + 1))`. -/
theorem areaMeasure_pred_eq_mixedSurfaceAreaMeasure {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    let e : EuclideanSpace ℝ (Fin (n - 1 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega : n - 1 + 1 = n))
    areaMeasure (n - 1) K =
      Measure.map (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1 + 1))) 1 ↦
        (⟨e u.val, by rw [mem_sphere_zero_iff_norm, e.norm_map, mem_sphere_zero_iff_norm.mp
            u.property]⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
        (Convex.mixedSurfaceAreaMeasure (fun _ : Fin (n - 1) ↦
          K.map e.symm.toLinearIsometry.toContinuousLinearMap)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  dsimp only [Nat.add_sub_cancel]
  have he : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr rfl) x = x := fun x ↦ by
    ext i; rfl
  have he_symm : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr rfl)).symm x = x := fun x ↦ by
    rw [LinearIsometryEquiv.piLpCongrLeft_symm]; ext i; rfl
  have hK : K.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr rfl)).symm.toLinearIsometry.toContinuousLinearMap = K := by
    apply SetLike.coe_injective; ext x
    rw [coe_map, Set.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ((he_symm y).symm.trans hyx) ▸ hy, fun hx ↦ ⟨x, hx, he_symm x⟩⟩
  have hf : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
      (⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr rfl) u.val,
        by rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
          mem_sphere_zero_iff_norm.mp u.property]⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) = id := by
    funext u; exact Subtype.ext (he u.val)
  rw [hK, hf, Measure.map_id, areaMeasure_eq_mixedSurfaceAreaMeasure]

/-- Scalar centroid identity for `ConvexBody.areaMeasure`: the spherical integral of `⟪v, u⟫`
against any `k`-th area measure vanishes. -/
@[simp]
theorem integral_inner_areaMeasure_eq_zero {n : ℕ} (k : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪v, u.val⟫ ∂areaMeasure k K = 0 := by
  rw [areaMeasure_def]
  exact integral_inner_mixedAreaMeasure_eq_zero _ v

/-- Vector centroid identity for `ConvexBody.areaMeasure`: every `k`-th area measure on $S^{n-1}$
has centroid at the origin. -/
@[simp]
theorem integral_coe_areaMeasure_eq_zero {n : ℕ} (k : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (u : EuclideanSpace ℝ (Fin n)) ∂areaMeasure k K = 0 := by
  rw [areaMeasure_def]
  exact integral_coe_mixedAreaMeasure_eq_zero _

/-- Weak continuity of `ConvexBody.areaMeasure k` against any continuous function on $S^{n-1}$ with
respect to the Hausdorff metric on `ConvexBody (EuclideanSpace ℝ (Fin n))`. -/
theorem continuous_integral_areaMeasure {n : ℕ} (k : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    Continuous (fun K : ConvexBody (EuclideanSpace ℝ (Fin n)) ↦
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f u ∂areaMeasure k K) := by
  simp_rw [areaMeasure_def]
  exact (continuous_integral_mixedAreaMeasure f).comp
    (continuous_pi fun i ↦ by split_ifs; exacts [continuous_id, continuous_const])

/-- **Minkowski's Uniqueness Theorem**: in dimension `2 ≤ n`, if two convex bodies `K, L` in
`EuclideanSpace ℝ (Fin n)` have nonempty interiors and equal surface area measures
`areaMeasure (n - 1) K = areaMeasure (n - 1) L`, then `K` and `L` are translates of each other. -/
theorem isTranslateSet_of_areaMeasure_eq {n : ℕ} (hn : 2 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hS : areaMeasure (n - 1) K = areaMeasure (n - 1) L) :
    PaperLib.Convex.IsTranslateSet (K : Set (EuclideanSpace ℝ (Fin n)))
      (L : Set (EuclideanSpace ℝ (Fin n))) := by
  have hn1 : 1 ≤ n := by omega
  have hWKL : mixedQuermassintegral 0 K L = quermassintegralMixed 0 L := by
    have h1 := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (i := n) hn1 le_rfl K L
    have h2 := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (i := n) hn1 le_rfl L L
    rw [Nat.sub_self] at h1 h2
    rw [h1, hS, ← h2, mixedQuermassintegral_self]
  have hWLK : mixedQuermassintegral 0 L K = quermassintegralMixed 0 K := by
    have h1 := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (i := n) hn1 le_rfl L K
    have h2 := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (i := n) hn1 le_rfl K K
    rw [Nat.sub_self] at h1 h2
    rw [h1, ← hS, ← h2, mixedQuermassintegral_self]
  have hWK_pos : 0 < quermassintegralMixed 0 K :=
    quermassintegralMixed_pos_of_nonempty_interior 0 hK
  have hWL_pos : 0 < quermassintegralMixed 0 L :=
    quermassintegralMixed_pos_of_nonempty_interior 0 hL
  have hineq1 := quermassintegralMixed_genMinkowski (i := n) hn le_rfl K L
  have hineq2 := quermassintegralMixed_genMinkowski (i := n) hn le_rfl L K
  rw [Nat.sub_self, hWKL] at hineq1
  rw [Nat.sub_self, hWLK] at hineq2
  have hpow_split : ∀ x : ℝ, x ^ n = x ^ (n - 1) * x := fun x ↦ by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  have hle1 : quermassintegralMixed 0 K ^ (n - 1) ≤ quermassintegralMixed 0 L ^ (n - 1) :=
    le_of_mul_le_mul_right (hineq1.trans_eq (hpow_split _)) hWL_pos
  have hle2 : quermassintegralMixed 0 L ^ (n - 1) ≤ quermassintegralMixed 0 K ^ (n - 1) :=
    le_of_mul_le_mul_right (hineq2.trans_eq (hpow_split _)) hWK_pos
  have hW_eq : quermassintegralMixed 0 K = quermassintegralMixed 0 L :=
    (pow_left_inj₀ hWK_pos.le hWL_pos.le (by omega : n - 1 ≠ 0)).mp (le_antisymm hle1 hle2)
  have hgen_eq : mixedQuermassintegral (n - n) K L ^ n =
      quermassintegralMixed (n - n) K ^ (n - 1) * quermassintegralMixed (n - n) L := by
    rw [Nat.sub_self, hWKL, hW_eq, hpow_split]
  have hhom := (quermassintegralMixed_genMinkowski_eq_iff (i := n) hn le_rfl hK hL).mp hgen_eq
  exact isTranslateSet_of_isHomotheticSet_of_quermassintegralMixed_eq (i := n) hn1 le_rfl hL hhom
    (by simpa only [Nat.sub_self] using hW_eq)

/-- Vector-translation form of Minkowski's uniqueness theorem (`∃ v, v +ᵥ K = L`). -/
theorem exists_vadd_eq_of_areaMeasure_eq {n : ℕ} (hn : 2 ≤ n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hS : areaMeasure (n - 1) K = areaMeasure (n - 1) L) :
    ∃ v : EuclideanSpace ℝ (Fin n), v +ᵥ K = L := by
  obtain ⟨v, hv⟩ := isTranslateSet_coe_iff.mp (isTranslateSet_of_areaMeasure_eq hn hK hL hS).symm
  exact ⟨v, hv.symm⟩

/-- On the unit sphere `S^{n-1}`, a Borel measure `μ` assigns positive mass to `{u | ⟪u, v⟫ ≠ 0}`
if and only if the topological support `μ.support` is not contained in the great subsphere
`{u | ⟪u, v⟫ = 0}`. -/
theorem measure_inner_ne_zero_ne_zero_iff_not_support_subset {n : ℕ}
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    μ {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ⟪u.val, v.val⟫ ≠ 0} ≠ 0 ↔
      ¬ (μ.support : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
        {u | ⟪u.val, v.val⟫ = 0} := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let H : Set S := {u : S | ⟪u.val, v.val⟫ = 0}
  have hHc : Hᶜ = {u : S | ⟪u.val, v.val⟫ ≠ 0} := by ext u; simp [H]
  have hH_closed : IsClosed H :=
    isClosed_eq (continuous_subtypeVal.inner continuous_const) continuous_const
  rw [← hHc]
  refine not_congr ⟨fun h0 ↦ ?_, fun hsub ↦ ?_⟩
  · exact Measure.support_subset_of_isClosed hH_closed (mem_ae_iff.mpr h0)
  · exact measure_mono_null (Set.compl_subset_compl.mpr hsub)
      (Measure.measure_compl_support (μ := μ))

/-- Minkowski's non-concentration condition holds for all `v ∈ S^{n-1}` if and only if the support
of `μ` is not contained in any great subsphere `{u | ⟪u, v⟫ = 0}`. -/
theorem forall_measure_inner_ne_zero_iff_not_exists_greatSubsphere {n : ℕ}
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    (∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        μ {u | ⟪u.val, v.val⟫ ≠ 0} ≠ 0) ↔
      ¬ ∃ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (μ.support : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
          {u | ⟪u.val, v.val⟫ = 0} := by
  simp_rw [measure_inner_ne_zero_ne_zero_iff_not_support_subset, not_exists]

/-- Great-circle characterization on $S^2 \subset \mathbb{R}^3$: a Borel measure `μ` on $S^2$
assigns positive mass outside every equatorial great circle `{u | ⟪u, v⟫ = 0}` if and only if
`μ.support` is not contained in any 2-dimensional linear subspace `W` of `ℝ³`. -/
theorem forall_measure_inner_ne_zero_fin_three_iff
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        μ {u | ⟪u.val, v.val⟫ ≠ 0} ≠ 0) ↔
      ¬ ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
        Module.finrank ℝ W = 2 ∧ ∀ u ∈ μ.support, u.val ∈ W := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  rw [forall_measure_inner_ne_zero_iff_not_exists_greatSubsphere]
  refine not_congr ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨W, hW_dim, hW_sub⟩ ↦ ?_⟩
  · refine ⟨(ℝ ∙ v.val)ᗮ, ?_, fun u hu ↦ ?_⟩
    · have hv_ne : v.val ≠ 0 := fun h0 ↦ by simpa [h0] using norm_eq_of_mem_sphere v
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v.val)
      rw [finrank_euclideanSpace_fin, finrank_span_singleton hv_ne] at h1; omega
    · rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact hv hu
  · have hW_orth_dim : Module.finrank ℝ Wᗮ = 1 := by
      have h := W.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin, hW_dim] at h; omega
    have hW_orth_nontriv : Nontrivial Wᗮ :=
      Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ Wᗮ)
    obtain ⟨⟨w, hw⟩, hw_ne⟩ := exists_ne (0 : Wᗮ)
    have hw0 : w ≠ 0 := fun h0 ↦ hw_ne (Subtype.ext h0)
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let v : Metric.sphere (0 : E3) 1 :=
      ⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        hnorm.le), inv_mul_cancel₀ hnorm.ne']⟩
    refine ⟨v, fun u hu ↦ ?_⟩
    change ⟪u.val, ‖w‖⁻¹ • w⟫ = 0
    rw [real_inner_smul_right, (W.mem_orthogonal w).mp hw u.val (hW_sub u hu), mul_zero]

/-- **Necessity of non-concentration**: if `K` is a convex body in `EuclideanSpace ℝ (Fin n)`
(`1 ≤ n`) with nonempty interior, then `areaMeasure (n - 1) K` assigns strictly positive measure to
`{u | ⟪u, v⟫ ≠ 0}` for every unit vector `v`. -/
theorem areaMeasure_inner_ne_zero_ne_zero_of_nonempty_interior {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    areaMeasure (n - 1) K {u | ⟪u.val, v.val⟫ ≠ 0} ≠ 0 := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let seg : ConvexBody (EuclideanSpace ℝ (Fin n)) := symmSegment v.val
  let tup : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ if i.val + 0 + 1 < n then K
      else if i.val + 0 + 1 = n then seg else closedUnitBall (EuclideanSpace ℝ (Fin n))
  have htup_eq : ∀ i : Fin n, tup i = if i.val + 1 < n then K else seg := fun i ↦ by
    dsimp only [tup, Nat.add_zero]
    by_cases hlt : i.val + 1 < n
    · simp [hlt]
    · have heq : i.val + 1 = n := by have := i.isLt; omega
      simp [heq]
  let tupS : Fin n → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ (tup i : Set _)
  have hmv_pos : 0 < mixedQuermassintegral 0 K seg := by
    rw [mixedQuermassintegral_def, show (fun r : Fin n ↦
        if r.val + 0 + 1 < n then K
        else if r.val + 0 + 1 = n then seg else closedUnitBall (EuclideanSpace ℝ (Fin n))) =
            tup from rfl,
      mixedVolume_eq_convex_mixedVolume, show (fun i ↦ (tup i : Set _)) = tupS from rfl,
      Convex.mixedVolume_pos_iff tupS (fun i ↦ (tup i).nonempty)
        (fun i ↦ (tup i).isCompact) (fun i ↦ (tup i).convex)]
    intro I
    by_cases hI : I.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hI
      by_cases hexK : ∃ i ∈ I, i.val + 1 < n
      · obtain ⟨i₁, hi₁, hlt⟩ := hexK
        have hK_top : vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
          have haff := K.convex.interior_nonempty_iff_affineSpan_eq_top.mp hK
          rw [← direction_affineSpan, haff, AffineSubspace.direction_top]
        have hle_top : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤
            vectorSpan ℝ (∑ i ∈ I, tupS i) := by
          rw [Convex.vectorSpan_finset_sum_eq_iSup I tupS (fun i _ ↦ (tup i).nonempty)]
          exact le_iSup₂_of_le i₁ hi₁
            (by dsimp only [tupS]; rw [htup_eq, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hK_top])
        rw [eq_top_iff.mpr hle_top, finrank_top, finrank_euclideanSpace_fin]
        exact I.card_le_univ.trans_eq (Fintype.card_fin n)
      · push Not at hexK
        have hcard1 : I.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext ?_
          have ha' := hexK a ha; have hb' := hexK b hb; have := a.isLt; have := b.isLt; omega
        refine hcard1.trans ?_
        rw [Convex.vectorSpan_finset_sum_eq_iSup I tupS (fun i _ ↦ (tup i).nonempty)]
        have hi₀_eq : ¬ (i₀.val + 1 < n) := Nat.not_lt.mpr (hexK i₀ hi₀)
        have hv_ne : (2 : ℝ) • v.val ≠ 0 := smul_ne_zero two_ne_zero
          (fun h0 ↦ by simpa [h0] using norm_eq_of_mem_sphere v)
        have hmem_span :
            (2 : ℝ) • v.val ∈ vectorSpan ℝ (seg : Set (EuclideanSpace ℝ (Fin n))) := by
          have h1 : v.val ∈ (seg : Set (EuclideanSpace ℝ (Fin n))) := by
            dsimp only [seg]; rw [coe_symmSegment]
            exact ⟨1, ⟨by norm_num, le_rfl⟩, one_smul ℝ v.val⟩
          have h2 : -v.val ∈ (seg : Set (EuclideanSpace ℝ (Fin n))) := by
            dsimp only [seg]; rw [coe_symmSegment]
            exact ⟨-1, ⟨le_rfl, by norm_num⟩, neg_one_smul ℝ v.val⟩
          have h := vsub_mem_vectorSpan ℝ h1 h2
          rwa [vsub_eq_sub, sub_neg_eq_add, ← two_smul ℝ v.val] at h
        have hspan_le : (ℝ ∙ ((2 : ℝ) • v.val)) ≤ ⨆ i ∈ I, vectorSpan ℝ (tupS i) :=
          (Submodule.span_singleton_le_iff_mem _ _).mpr
            (Submodule.mem_iSup_of_mem i₀ (Submodule.mem_iSup_of_mem hi₀
              (by dsimp only [tupS]
                  rw [htup_eq i₀, ite_eq_right_iff.mpr fun h ↦ absurd h hi₀_eq]
                  exact hmem_span)))
        exact (finrank_span_singleton hv_ne).symm.trans_le (Submodule.finrank_mono hspan_le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.card_empty]; exact Nat.zero_le _
  have hint := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (i := n) hn le_rfl K seg
  rw [Nat.sub_self] at hint
  have hint_pos : 0 < ∫ u : S, |⟪u.val, v.val⟫| ∂areaMeasure (n - 1) K := by
    have h1 : 0 < (n : ℝ)⁻¹ * ∫ u : S, seg.innerSupportFun u.val ∂areaMeasure (n - 1) K :=
      hint ▸ hmv_pos
    have heq : ∀ u : S, seg.innerSupportFun u.val = |⟪u.val, v.val⟫| := fun u ↦ by
      dsimp only [seg]; rw [innerSupportFun_symmSegment, real_inner_comm]
    simp_rw [heq] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have hcont : Continuous (fun u : S ↦ |⟪u.val, v.val⟫|) :=
    (continuous_subtypeVal.inner continuous_const).abs
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hint_int : Integrable (fun u : S ↦ |⟪u.val, v.val⟫|) (areaMeasure (n - 1) K) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsupp_pos := (integral_pos_iff_support_of_nonneg (fun _ ↦ abs_nonneg _) hint_int).mp hint_pos
  have hsupp_eq : Function.support (fun u : S ↦ |⟪u.val, v.val⟫|) =
      {u : S | ⟪u.val, v.val⟫ ≠ 0} := by
    ext u; simp [Function.mem_support]
  rw [hsupp_eq] at hsupp_pos
  exact hsupp_pos.ne'

end BridgeAndUniqueness

/-! ### Section 2: Polytope Minkowski Existence Theorem -/

section PolytopeExistence

private lemma halfspacePolytope_isBounded_of_balanced {n m : ℕ} (hn : 1 ≤ n)
    {u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hcent : ∑ i, a i • (u i).val = 0)
    (hspan : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → ∃ i, ⟪(u i).val, v⟫ ≠ 0) :
    0 < m ∧ ∃ c₀ > 0, ∀ (h : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ Convex.halfspacePolytope (fun i ↦ (u i).val) h →
      ∀ hm : 0 < m, c₀ * ‖x‖ ≤ max 0 (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ h) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  have ve0_ne : EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) ≠ 0 := by
    intro h0
    have := norm_eq_zero.mpr h0
    rw [PiLp.norm_single, norm_one] at this; exact one_ne_zero this
  obtain ⟨i₀, _⟩ := hspan _ ve0_ne
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; exact Fin.elim0 i₀
  have hpos_dir : ∀ v : S, ∃ i : Fin m, 0 < ⟪(u i).val, v.val⟫ := fun v ↦ by
    have hv_ne : v.val ≠ 0 := fun h0 ↦ by simpa [h0] using norm_eq_of_mem_sphere v
    obtain ⟨j, hj⟩ := hspan v.val hv_ne
    by_contra hall; push Not at hall
    have hsum0 : ∑ i : Fin m, a i * ⟪(u i).val, v.val⟫ = 0 := by
      calc ∑ i : Fin m, a i * ⟪(u i).val, v.val⟫
          = ∑ i : Fin m, ⟪a i • (u i).val, v.val⟫ :=
            Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
        _ = ⟪∑ i : Fin m, a i • (u i).val, v.val⟫ := (sum_inner _ _ _).symm
        _ = 0 := by rw [hcent, inner_zero_left]
    have hneg : ∑ i : Fin m, a i * ⟪(u i).val, v.val⟫ < 0 := by
      simpa using Finset.sum_lt_sum (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (ha i).le (hall i))
        ⟨j, Finset.mem_univ j,
          mul_neg_of_pos_of_neg (ha j) (lt_of_le_of_ne (hall j) hj)⟩
    exact hneg.ne hsum0
  let f : S → ℝ := fun v ↦
    Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun i : Fin m ↦ ⟪(u i).val, v.val⟫)
  have hf_cont : Continuous f := by
    dsimp only [f]
    have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    exact Continuous.finset_sup'_apply huniv_ne fun i _ ↦
      Continuous.inner (𝕜 := ℝ) continuous_const
        (continuous_subtypeVal : Continuous (Subtype.val : S → E))
  have hf_pos : ∀ v : S, 0 < f v := fun v ↦ by
    obtain ⟨i, hi⟩ := hpos_dir v
    exact hi.trans_le (Finset.le_sup' (fun j : Fin m ↦ ⟪(u j).val, v.val⟫) (Finset.mem_univ i))
  have hS_ne : (Set.univ : Set S).Nonempty :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1,
        by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩,
      Set.mem_univ _⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨v_min, _, hv_min⟩ := isCompact_univ.exists_isMinOn hS_ne hf_cont.continuousOn
  refine ⟨hm_pos, f v_min, hf_pos v_min, fun h x hx hm' ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; rw [norm_zero, mul_zero]; exact le_max_left 0 _
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let vx : S := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
        inv_mul_cancel₀ hnorm.ne']⟩
    have hc_le : f v_min ≤ f vx := hv_min (Set.mem_univ vx)
    obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
      (fun j : Fin m ↦ ⟪(u j).val, vx.val⟫)
    have hxi : ⟪(u i).val, vx.val⟫ = ‖x‖⁻¹ * ⟪x, (u i).val⟫ := by
      change ⟪(u i).val, ‖x‖⁻¹ • x⟫ = _
      rw [real_inner_smul_right, real_inner_comm]
    calc f v_min * ‖x‖ ≤ f vx * ‖x‖ := mul_le_mul_of_nonneg_right hc_le hnorm.le
      _ = ⟪x, (u i).val⟫ := by dsimp only [f]; rw [hi_eq, hxi]; field_simp [hnorm.ne']
      _ ≤ h i := hx i
      _ ≤ Finset.univ.sup' ⟨⟨0, hm'⟩, Finset.mem_univ _⟩ h := Finset.le_sup' h (Finset.mem_univ i)
      _ ≤ max 0 (Finset.univ.sup' ⟨⟨0, hm'⟩, Finset.mem_univ _⟩ h) := le_max_right _ _

private lemma halfspacePolytope_isPolytope_of_bounded {n m : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin n)) (h : Fin m → ℝ)
    (hbdd : Bornology.IsBounded (Convex.halfspacePolytope u h))
    (hne : (Convex.halfspacePolytope u h).Nonempty) :
    Convex.IsPolytope (Convex.halfspacePolytope u h) := by
  refine (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (Convex.isCompactPolyhedron_iff_exists_halfspace.mpr
      ⟨hne, Metric.isCompact_of_isClosed_isBounded (Convex.isClosed_halfspacePolytope u h) hbdd,
        m, fun i ↦ innerSL ℝ (u i), h, ?_⟩)).2
  ext x
  simp only [Convex.mem_halfspacePolytope_iff, Set.mem_iInter,
    ContinuousLinearMap.mem_supportingHalfspace_iff, innerSL_apply_apply, real_inner_comm]

private lemma isClosed_volumeReal_halfspacePolytope_ge_one {n m : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin n))
    (hbdd : ∀ h : Fin m → ℝ, Bornology.IsBounded (Convex.halfspacePolytope u h)) :
    IsClosed {h : Fin m → ℝ | 1 ≤ volume.real (Convex.halfspacePolytope u h)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro hseq hlim hge htend
  let P : (Fin m → ℝ) → Set (EuclideanSpace ℝ (Fin n)) := Convex.halfspacePolytope u
  have hP_cpt : ∀ h, IsCompact (P h) := fun h ↦
    Metric.isCompact_of_isClosed_isBounded (Convex.isClosed_halfspacePolytope u h) (hbdd h)
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun r ↦ P (fun i ↦ hlim i + ((r : ℝ) + 1)⁻¹)
  have hB_anti : Antitone B := fun r₁ r₂ hr x hx i ↦
    (hx i).trans (by dsimp only; gcongr)
  have hiInter : (⋂ r : ℕ, B r) = P hlim := by
    ext x; simp only [Set.mem_iInter, B, P, Convex.mem_halfspacePolytope_iff]
    refine ⟨fun hx i ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
      fun hx r i ↦ (hx i).trans (le_add_of_nonneg_right (by positivity))⟩
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
    rw [one_div] at hr
    exact (hx r i).trans (by gcongr)
  have hB_ge : ∀ r : ℕ, 1 ≤ volume.real (B r) := fun r ↦ by
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htend (((r : ℝ) + 1)⁻¹) (by positivity))
    have hsub : P (hseq k) ⊆ B r := fun x hx i ↦ by
      have hi : dist (hseq k i) (hlim i) < ((r : ℝ) + 1)⁻¹ :=
        (dist_le_pi_dist (hseq k) hlim i).trans_lt (hk k le_rfl)
      rw [Real.dist_eq, abs_lt] at hi
      exact (hx i).trans (by linarith [hi.2])
    exact (hge k).trans (ENNReal.toReal_mono (hP_cpt _).measure_lt_top.ne (measure_mono hsub))
  have htend_vol : Tendsto (fun r ↦ volume.real (B r)) atTop (𝓝 (volume.real (P hlim))) := by
    have ht := tendsto_measure_iInter_atTop (μ := volume)
      (fun r ↦ (hP_cpt _).measurableSet.nullMeasurableSet) hB_anti
      ⟨0, (hP_cpt _).measure_lt_top.ne⟩
    rw [hiInter] at ht
    exact (ENNReal.continuousAt_toReal (hP_cpt hlim).measure_lt_top.ne).tendsto.comp ht
  exact ge_of_tendsto' htend_vol hB_ge

private lemma volumeReal_smul_set {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    volume.real (c • s) = c ^ n * volume.real s := by
  rw [Measure.real, Measure.real, Measure.addHaar_smul_of_nonneg volume hc,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc n)]

private lemma exists_variational_minimizer {n m : ℕ} (hn : 1 ≤ n)
    {u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hcent : ∑ i, a i • (u i).val = 0)
    (hspan : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → ∃ i, ⟪(u i).val, v⟫ ≠ 0) :
    ∃ h : Fin m → ℝ, (∀ i, 0 < h i) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        interior (Convex.halfspacePolytope (fun i ↦ (u i).val) h) ∧
      volume.real (Convex.halfspacePolytope (fun i ↦ (u i).val) h) = 1 ∧
      0 < ∑ i, a i * h i ∧
      ∀ h' : Fin m → ℝ, (∀ i, 0 ≤ h' i) →
        1 ≤ volume.real (Convex.halfspacePolytope (fun i ↦ (u i).val) h') →
        ∑ i, a i * h i ≤ ∑ i, a i * h' i := by
  let E := EuclideanSpace ℝ (Fin n)
  let u' : Fin m → E := fun i ↦ (u i).val
  let P : (Fin m → ℝ) → Set E := Convex.halfspacePolytope u'
  let Φ : (Fin m → ℝ) → ℝ := fun h ↦ ∑ i, a i * h i
  obtain ⟨hm_pos, c₀, hc₀_pos, hnorm_le⟩ :=
    halfspacePolytope_isBounded_of_balanced hn ha hcent hspan
  have hbdd : ∀ h : Fin m → ℝ, Bornology.IsBounded (P h) := fun h ↦
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr
      ⟨(max 0 (Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ h)) / c₀, fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc₀_pos, mul_comm]
        exact hnorm_le h x hx hm_pos⟩
  have hP_cpt : ∀ h, IsCompact (P h) := fun h ↦
    Metric.isCompact_of_isClosed_isBounded (Convex.isClosed_halfspacePolytope u' h) (hbdd h)
  let r₀ : ℝ := max 1 ((unitBallVol n)⁻¹)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let h₀ : Fin m → ℝ := fun _ ↦ r₀
  have hball_sub : (r₀ • (closedUnitBall E : Set E)) ⊆ P h₀ := by
    rintro _ ⟨x, hx, rfl⟩ i
    have hx1 : ‖x‖ ≤ 1 := mem_closedUnitBall.mp hx
    calc ⟪r₀ • x, u' i⟫ = r₀ * ⟪x, u' i⟫ := real_inner_smul_left _ _ _
      _ ≤ r₀ * (‖x‖ * ‖u' i‖) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) hr₀_pos.le
      _ ≤ r₀ * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul hx1 (norm_eq_of_mem_sphere (u i)).le (by positivity) zero_le_one) hr₀_pos.le
      _ = h₀ i := by simp [h₀]
  have hvol_h₀ : 1 ≤ volume.real (P h₀) := by
    have h1 : 1 ≤ r₀ ^ n * unitBallVol n := by
      have hr1 : 1 ≤ r₀ := le_max_left _ _
      have hr2 : (unitBallVol n)⁻¹ ≤ r₀ := le_max_right _ _
      have hpow : r₀ ≤ r₀ ^ n := by
        conv_lhs => rw [← pow_one r₀]
        exact pow_le_pow_right₀ hr1 hn
      calc (1 : ℝ) = (unitBallVol n)⁻¹ * unitBallVol n :=
            (inv_mul_cancel₀ (unitBallVol_pos n).ne').symm
        _ ≤ r₀ * unitBallVol n := mul_le_mul_of_nonneg_right hr2 (unitBallVol_pos n).le
        _ ≤ r₀ ^ n * unitBallVol n := mul_le_mul_of_nonneg_right hpow (unitBallVol_pos n).le
    have hvol_ball : volume.real (r₀ • (closedUnitBall E : Set E)) = r₀ ^ n * unitBallVol n := by
      rw [volumeReal_smul_set hr₀_pos.le, volume_real_closedUnitBall_eq]
    exact h1.trans ((hvol_ball.symm).trans_le
      (ENNReal.toReal_mono (hP_cpt h₀).measure_lt_top.ne (measure_mono hball_sub)))
  let Ω : Set (Fin m → ℝ) :=
    {h | (∀ i, 0 ≤ h i) ∧ Φ h ≤ Φ h₀ ∧ 1 ≤ volume.real (P h)}
  have hΦ_cont : Continuous Φ := by
    have hsum : ∀ s : Finset (Fin m), Continuous (fun h : Fin m → ℝ ↦ ∑ i ∈ s, a i * h i) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert j t hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact (continuous_const.mul (continuous_apply j)).add ih
    exact hsum Finset.univ
  have hΩ_cl : IsClosed Ω := by
    have hΩ_eq : Ω = (⋂ i : Fin m, {h : Fin m → ℝ | 0 ≤ h i}) ∩
        ({h : Fin m → ℝ | Φ h ≤ Φ h₀} ∩ {h : Fin m → ℝ | 1 ≤ volume.real (P h)}) := by
      ext h; simp [Ω]
    rw [hΩ_eq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_le hΦ_cont continuous_const).inter
        (isClosed_volumeReal_halfspacePolytope_ge_one u' hbdd))
  have hΩ_bdd : Bornology.IsBounded Ω := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    let M : ℝ := Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun i ↦ Φ h₀ / a i
    refine ⟨M, fun h ⟨hh_nn, hh_Φ, _⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
      ((le_div_iff₀ (ha ⟨0, hm_pos⟩)).mpr (by
        rw [zero_mul]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i).le hr₀_pos.le) |>.trans
        (Finset.le_sup' (fun i ↦ Φ h₀ / a i) (Finset.mem_univ ⟨0, hm_pos⟩)))]
    intro i
    rw [Real.norm_of_nonneg (hh_nn i)]
    refine (le_div_iff₀ (ha i)).mpr (by
      rw [mul_comm]
      exact (Finset.single_le_sum (fun j _ ↦ mul_nonneg (ha j).le (hh_nn j))
        (Finset.mem_univ i)).trans hh_Φ) |>.trans
      (Finset.le_sup' (fun j ↦ Φ h₀ / a j) (Finset.mem_univ i))
  have hΩ_ne : Ω.Nonempty := ⟨h₀, fun _ ↦ hr₀_pos.le, le_rfl, hvol_h₀⟩
  obtain ⟨h₁, hh₁_mem, hh₁_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hΩ_cl hΩ_bdd).exists_isMinOn hΩ_ne hΦ_cont.continuousOn
  have hh₁_global : ∀ h' : Fin m → ℝ, (∀ i, 0 ≤ h' i) → 1 ≤ volume.real (P h') →
      Φ h₁ ≤ Φ h' := fun h' hh'_nn hh'_vol ↦ by
    rcases le_total (Φ h') (Φ h₀) with hle | hge
    · exact hh₁_min ⟨hh'_nn, hle, hh'_vol⟩
    · exact hh₁_mem.2.1.trans hge
  have hΦ_pos : 0 < Φ h₁ := by
    by_contra hnot; push Not at hnot
    have hh₁_zero : ∀ i, h₁ i = 0 := fun i ↦ by
      have hterm : a i * h₁ i ≤ 0 :=
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (ha j).le (hh₁_mem.1 j))
          (Finset.mem_univ i)).trans hnot
      exact le_antisymm (nonpos_of_mul_nonpos_right hterm (ha i)) (hh₁_mem.1 i)
    have hsub0 : P h₁ ⊆ (0 : ℝ) • (closedUnitBall E : Set E) := fun x hx ↦ by
      have hle := hnorm_le h₁ x hx hm_pos
      have hsup0 : Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ h₁ = 0 :=
        le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hh₁_zero i).le)
          (by simpa [hh₁_zero] using Finset.le_sup' h₁ (Finset.mem_univ ⟨0, hm_pos⟩))
      rw [hsup0, max_self] at hle
      have hx0 : x = 0 := norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hc₀_pos)
      exact ⟨0, mem_closedUnitBall.mpr (by rw [norm_zero]; exact zero_le_one),
        (zero_smul ℝ (0 : E)).trans hx0.symm⟩
    have hvol_smul0 : volume.real ((0 : ℝ) • (closedUnitBall E : Set E)) = 0 := by
      rw [volumeReal_smul_set le_rfl, zero_pow (by omega : n ≠ 0), zero_mul]
    have hfin0 : volume ((0 : ℝ) • (closedUnitBall E : Set E)) ≠ ⊤ := by
      rw [zero_smul_set (closedUnitBall E).nonempty]
      exact isCompact_singleton.measure_lt_top.ne
    have hvol0 : volume.real (P h₁) ≤ 0 :=
      (ENNReal.toReal_mono hfin0 (measure_mono hsub0)).trans_eq hvol_smul0
    linarith [hh₁_mem.2.2]
  have hvol_eq_one : volume.real (P h₁) = 1 := by
    refine le_antisymm ?_ hh₁_mem.2.2
    by_contra hgt; push Not at hgt
    set V := volume.real (P h₁)
    have hV_pos : 0 < V := zero_lt_one.trans hgt
    let c : ℝ := V ^ (-(1 / (n : ℝ)))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hV_pos _
    have hc_lt : c < 1 := Real.rpow_lt_one_of_one_lt_of_neg hgt (neg_neg_of_pos (by positivity))
    have hvol_c : volume.real (P (c • h₁)) = 1 := by
      dsimp only [P]
      rw [Convex.halfspacePolytope_smul u' h₁ hc_pos, volumeReal_smul_set hc_pos.le,
        ← Real.rpow_natCast c n, ← Real.rpow_mul hV_pos.le,
        neg_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one,
        inv_mul_cancel₀ hV_pos.ne']
    have hΦ_c : Φ (c • h₁) = c * Φ h₁ := by
      dsimp only [Φ, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hmin_c := hh₁_global (c • h₁) (fun i ↦ mul_nonneg hc_pos.le (hh₁_mem.1 i)) hvol_c.ge
    rw [hΦ_c] at hmin_c
    nlinarith [mul_lt_mul_of_pos_right hc_lt hΦ_pos]
  have hint_ne : (interior (P h₁)).Nonempty := by
    refine ((Convex.convex_halfspacePolytope u' h₁).addHaar_pos_iff_interior_nonempty
      (μ := volume)).mp (pos_iff_ne_zero.mpr fun h0 ↦ ?_)
    have : volume.real (P h₁) = 0 := by
      dsimp only [P]; simp [Measure.real, h0]
    linarith
  obtain ⟨x₀, hx₀⟩ := hint_ne
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hx₀_lt : ∀ i : Fin m, ⟪x₀, u' i⟫ < h₁ i := fun i ↦ by
    let y : E := x₀ + (ε₀ / 2) • u' i
    have hy_ball : y ∈ Metric.ball x₀ ε₀ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hε₀).le, norm_eq_of_mem_sphere (u i), mul_one]
      linarith
    have hy_P := hball₀ hy_ball i
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (u i), one_pow, mul_one] at hy_P
    linarith
  let h₂ : Fin m → ℝ := fun i ↦ h₁ i - ⟪x₀, u' i⟫
  have hh₂_eq_tr : h₂ = h₁ + Convex.translationVecLM u' (-x₀) := by
    ext i; simp [h₂, sub_eq_add_neg]
  have hP_tr : P h₂ = (-x₀) +ᵥ P h₁ := by
    dsimp only [P]; rw [hh₂_eq_tr, Convex.halfspacePolytope_add_translationVecLM]
  have h0_int : (0 : E) ∈ interior (P h₂) := by
    rw [hP_tr]
    exact mem_interior.mpr ⟨Metric.ball 0 ε₀, fun z hz ↦ ⟨z + x₀,
      hball₀ (by simpa [Metric.mem_ball, dist_eq_norm] using hz),
      by change -x₀ + (z + x₀) = z; abel⟩, Metric.isOpen_ball, Metric.mem_ball_self hε₀⟩
  have hvol_h₂ : volume.real (P h₂) = 1 := by
    rw [hP_tr, Measure.real, measure_vadd, ← Measure.real, hvol_eq_one]
  have hΦ_eq : Φ h₂ = Φ h₁ := by
    have hsum0 : ∑ i : Fin m, a i * ⟪x₀, u' i⟫ = 0 := by
      calc ∑ i : Fin m, a i * ⟪x₀, u' i⟫
          = ∑ i : Fin m, ⟪x₀, a i • u' i⟫ :=
            Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
        _ = ⟪x₀, ∑ i : Fin m, a i • u' i⟫ := (inner_sum _ _ _).symm
        _ = 0 := by dsimp [u']; rw [hcent, inner_zero_right]
    calc Φ h₂ = ∑ i : Fin m, (a i * h₁ i - a i * ⟪x₀, u' i⟫) :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [h₂]; ring
      _ = Φ h₁ - ∑ i : Fin m, a i * ⟪x₀, u' i⟫ := Finset.sum_sub_distrib _ _
      _ = Φ h₁ := by rw [hsum0, sub_zero]
  refine ⟨h₂, fun i ↦ sub_pos.mpr (hx₀_lt i), h0_int, hvol_h₂, ?_, fun h' hh' hvol' ↦ ?_⟩
  · dsimp only [Φ] at hΦ_eq hΦ_pos; linarith
  · have hglob := hh₁_global h' hh' hvol'
    dsimp only [Φ] at hΦ_eq hglob; linarith

private lemma innerSupportFun_eq_at_minimizer {n m : ℕ}
    {u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} {a h : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hh_pos : ∀ i, 0 < h i)
    (h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (Convex.halfspacePolytope (fun i ↦ (u i).val) h))
    (hvol1 : volume.real (Convex.halfspacePolytope (fun i ↦ (u i).val) h) = 1)
    (hmin : ∀ h' : Fin m → ℝ, (∀ i, 0 ≤ h' i) →
      1 ≤ volume.real (Convex.halfspacePolytope (fun i ↦ (u i).val) h') →
      ∑ i, a i * h i ≤ ∑ i, a i * h' i)
    (Q : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hQ : (Q : Set (EuclideanSpace ℝ (Fin n))) =
      Convex.halfspacePolytope (fun i ↦ (u i).val) h) (i : Fin m) :
    Q.innerSupportFun (u i).val = h i := by
  classical
  let P : (Fin m → ℝ) → Set (EuclideanSpace ℝ (Fin n)) :=
    Convex.halfspacePolytope (fun j ↦ (u j).val)
  have hle : Q.innerSupportFun (u i).val ≤ h i :=
    Q.innerSupportFun_le_iff.mpr fun x hx ↦
      (hQ ▸ hx : x ∈ Convex.halfspacePolytope (fun j ↦ (u j).val) h) i
  refine le_antisymm hle ?_
  by_contra hlt; push Not at hlt
  let c : ℝ := (Q.innerSupportFun (u i).val + h i) / 2
  let h' : Fin m → ℝ := Function.update h i c
  have h0Q : 0 ≤ Q.innerSupportFun (u i).val := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Q :=
      SetLike.mem_coe.mp (hQ.symm ▸ interior_subset h0_int)
    have h0 := Q.inner_le_innerSupportFun (u i).val h0_mem
    rwa [inner_zero_left] at h0
  have hh'_nn : ∀ j, 0 ≤ h' j := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [h', Function.update_self, c]; linarith [hh_pos j]
    · simp only [h', Function.update_of_ne hj]; exact (hh_pos j).le
  have hP_eq : P h' = P h := by
    ext x; dsimp only [P]
    simp only [Convex.mem_halfspacePolytope_iff]
    refine ⟨fun hx j ↦ ?_, fun hx j ↦ ?_⟩
    · by_cases hj : j = i
      · subst hj; exact (hx j).trans (by simp only [h', Function.update_self, c]; linarith)
      · simpa [h', Function.update_of_ne hj] using hx j
    · by_cases hj : j = i
      · subst hj; simp only [h', Function.update_self]
        have hxQ : x ∈ Q := SetLike.mem_coe.mp (hQ.symm ▸ hx)
        exact (Q.inner_le_innerSupportFun (u j).val hxQ).trans (by dsimp [c]; linarith)
      · simpa [h', Function.update_of_ne hj] using hx j
  have hmin' := hmin h' hh'_nn (by change 1 ≤ volume.real (P h'); rw [hP_eq]; exact hvol1.ge)
  have hΦ_lt : (∑ j, a j * h' j) < ∑ j, a j * h j := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : j = i
      · subst hj; simp only [h', Function.update_self]
        exact mul_le_mul_of_nonneg_left (by dsimp [c]; linarith) (ha j).le
      · simp [h', Function.update_of_ne hj]
    · simp only [h', Function.update_self]
      exact mul_lt_mul_of_pos_left (by dsimp [c]; linarith) (ha i)
  linarith

private lemma facetShadow_pos_at_minimizer {n m : ℕ} (hn : 2 ≤ n)
    {u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} {a h : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hh_pos : ∀ i, 0 < h i)
    (hvol1 : volume.real (Convex.halfspacePolytope (fun i ↦ (u i).val) h) = 1)
    (hΦ_pos : 0 < ∑ i, a i * h i)
    (hmin : ∀ h' : Fin m → ℝ, (∀ i, 0 ≤ h' i) →
      1 ≤ volume.real (Convex.halfspacePolytope (fun i ↦ (u i).val) h') →
      ∑ i, a i * h i ≤ ∑ i, a i * h' i)
    (Q : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hQ : (Q : Set (EuclideanSpace ℝ (Fin n))) =
      Convex.halfspacePolytope (fun i ↦ (u i).val) h)
    (hsupp_eq : ∀ i : Fin m, Q.innerSupportFun (u i).val = h i) (i : Fin m) :
    0 < volume.real (Convex.facetShadow (u i).val (Q : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let u' : Fin m → E := fun j ↦ (u j).val
  let P : (Fin m → ℝ) → Set E := Convex.halfspacePolytope u'
  let Φ : (Fin m → ℝ) → ℝ := fun h' ↦ ∑ j, a j * h' j
  have hui : ‖u' i‖ = 1 := norm_eq_of_mem_sphere (u i)
  set αi : ℝ := volume.real (Convex.facetShadow (u' i) (Q : Set E))
  refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ ?_
  have hαi_zero : αi = 0 := h0.symm
  let proj : E → (ℝ ∙ u' i)ᗮ := fun x ↦
    ⟨(ℝ ∙ u' i)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩
  have hproj_cont : Continuous proj :=
    Continuous.subtype_mk (ContinuousLinearMap.continuous _) _
  have hproj_add : ∀ (y : (ℝ ∙ u' i)ᗮ) (s : ℝ), proj ((y : E) + s • u' i) = y := fun y s ↦
    Subtype.ext <| by
      change (ℝ ∙ u' i)ᗮ.starProjection ((y : E) + s • u' i) = (y : E)
      rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.property,
        Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
  let B : ℕ → Set (ℝ ∙ u' i)ᗮ := fun r ↦
    proj '' ((Q : Set E) ∩ {x : E | h i - ((r : ℝ) + 1)⁻¹ ≤ ⟪u' i, x⟫})
  have hB_cpt : ∀ r, IsCompact (B r) := fun r ↦
    (Q.isCompact.inter_right (isClosed_le continuous_const
      (continuous_const.inner continuous_id))).image hproj_cont
  have hB_anti : Antitone B := fun r₁ r₂ hr ↦ Set.image_mono fun x ⟨hxQ, hxu⟩ ↦
    ⟨hxQ, (by gcongr : h i - ((r₁ : ℝ) + 1)⁻¹ ≤ h i - ((r₂ : ℝ) + 1)⁻¹).trans hxu⟩
  have hiInter : (⋂ r : ℕ, B r) = Convex.facetShadow (u' i) (Q : Set E) := by
    ext y; simp only [Set.mem_iInter, B, Set.mem_image, Convex.mem_facetShadow_convexBody_iff hui]
    have hsi : Q.innerSupportFun (u' i) = h i := hsupp_eq i
    rw [hsi]
    refine ⟨fun hy ↦ ?_, fun hy r ↦ ⟨(y : E) + h i • (u i).val, ⟨hy, ?_⟩, hproj_add y (h i)⟩⟩
    · have hseq : ∀ r : ℕ, ∃ s : ℝ, h i - ((r : ℝ) + 1)⁻¹ ≤ s ∧ s ≤ h i ∧
          (y : E) + s • u' i ∈ (Q : Set E) := fun r ↦ by
        obtain ⟨x, ⟨hxQ, hxu⟩, hpx⟩ := hy r
        have hsub := (ℝ ∙ u' i)ᗮ.sub_starProjection_mem_orthogonal x
        rw [Submodule.orthogonal_orthogonal] at hsub
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hsub
        have hx_decomp : (y : E) + s • u' i = x := by
          rw [← hpx]; change (ℝ ∙ u' i)ᗮ.starProjection x + s • u' i = x; rw [hs]; abel
        have hs_eq : s = ⟪u' i, x⟫ := by
          have hy0 : ⟪u' i, (y : E)⟫ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
          rw [← hx_decomp, inner_add_right, hy0, zero_add, real_inner_smul_right,
            real_inner_self_eq_norm_sq, hui, one_pow, mul_one]
        exact ⟨s, hs_eq ▸ hxu, hs_eq ▸ (by rw [real_inner_comm]; exact (hQ ▸ hxQ : x ∈
          Convex.halfspacePolytope (fun j ↦ (u j).val) h) i), hx_decomp ▸ hxQ⟩
      choose s hs_lo hs_hi hs_mem using hseq
      have hlo_tend : Tendsto (fun r : ℕ ↦ h i - ((r : ℝ) + 1)⁻¹) atTop (𝓝 (h i)) := by
        simpa only [sub_zero, Function.comp_def] using (tendsto_const_nhds (x := h i)).sub
          (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      have hs_tend : Tendsto s atTop (𝓝 (h i)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tend tendsto_const_nhds hs_lo hs_hi
      exact Q.isCompact.isClosed.mem_of_tendsto
        (tendsto_const_nhds.add (hs_tend.smul tendsto_const_nhds)) (Eventually.of_forall hs_mem)
    · change h i - ((r : ℝ) + 1)⁻¹ ≤ ⟪u' i, (y : E) + h i • u' i⟫
      have hy0 : ⟪u' i, (y : E)⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
      rw [inner_add_right, hy0, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hui, one_pow, mul_one]
      linarith [show (0 : ℝ) ≤ ((r : ℝ) + 1)⁻¹ by positivity]
  have htend_B : Tendsto (fun r ↦ volume.real (B r)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := volume)
      (fun r ↦ (hB_cpt r).measurableSet.nullMeasurableSet) hB_anti
      ⟨0, (hB_cpt 0).measure_lt_top.ne⟩
    rw [hiInter] at ht
    have htr := (ENNReal.continuousAt_toReal
      (Convex.facetShadow_convexBody_isCompact Q hui).measure_lt_top.ne).tendsto.comp ht
    have h0_toReal : (volume (Convex.facetShadow (u' i) (Q : Set E))).toReal = 0 := hαi_zero
    simpa only [Function.comp_def, Measure.real, h0_toReal] using htr
  let ε : ℝ := (n : ℝ) * a i / (4 * Φ h)
  have hε_pos : 0 < ε :=
    div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (ha i)) (mul_pos (by norm_num) hΦ_pos)
  obtain ⟨r, hr_B⟩ := Metric.tendsto_atTop.mp htend_B ε hε_pos
  have hBr_lt : volume.real (B r) < ε := by
    have h1 := hr_B r le_rfl; rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  let δ : ℝ := min (h i / 2) (min (((r : ℝ) + 1)⁻¹ / 2) ((2 * ε)⁻¹ / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos (hh_pos i)) (lt_min (by positivity) (by positivity))
  have hδ_hi : δ ≤ h i / 2 := min_le_left _ _
  have hδ_r : δ < ((r : ℝ) + 1)⁻¹ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self (by positivity)))
  have hδ_ε : δ * ε ≤ 1 / 4 := by
    have h1 : δ ≤ (2 * ε)⁻¹ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (2 * ε)⁻¹ / 2 * ε = 1 / 4 := by field_simp [hε_pos.ne']; ring
    exact (mul_le_mul_of_nonneg_right h1 hε_pos.le).trans_eq h2
  let h_pert : Fin m → ℝ := h - δ • Pi.single (M := fun _ ↦ ℝ) i 1
  have hh_pert_nn : ∀ j, 0 ≤ h_pert j := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [h_pert, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one]; linarith [hh_pos j]
    · simp only [h_pert, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_eq_mul,
        mul_zero, sub_zero]; exact (hh_pos j).le
  have hdiff_eq : P h \ P h_pert = {x ∈ P h | h i - δ < ⟪u' i, x⟫} := by
    ext x; dsimp only [P]
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hgt⟩ ↦ ⟨hx, fun hx' ↦ ?_⟩⟩
    · by_contra hle; push Not at hle
      exact hnot fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp only [h_pert, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
            smul_eq_mul, mul_one]; rwa [real_inner_comm]
        · simpa [h_pert, hj] using hx j
    · have hxi := hx' i
      simp only [h_pert, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one] at hxi
      rw [real_inner_comm] at hgt; linarith
  have hsub_pert : P h_pert ⊆ P h := fun x hx j ↦ by
    by_cases hj : j = i
    · subst hj; have := hx j
      simp only [h_pert, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one] at this; linarith
    · simpa [h_pert, hj] using hx j
  have hmeas_diff : NullMeasurableSet {x ∈ P h | h i - δ < ⟪u' i, x⟫} volume := by
    have hset : {x ∈ P h | h i - δ < ⟪u' i, x⟫} =
        Convex.halfspacePolytope u' h ∩ {x : E | h i - δ < ⟪u' i, x⟫} := rfl
    rw [hset]
    exact ((Convex.isClosed_halfspacePolytope u' h).measurableSet.inter
      (isOpen_lt continuous_const (continuous_const.inner continuous_id')).measurableSet
        ).nullMeasurableSet
  have hvol_diff_le : volume {x ∈ P h | h i - δ < ⟪u' i, x⟫} ≤ ENNReal.ofReal δ * volume (B r) := by
    rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection (u' i) hui hmeas_diff]
    calc ∫⁻ s, volume {y : (ℝ ∙ u' i)ᗮ | (y : E) + s • u' i ∈
            {x ∈ P h | h i - δ < ⟪u' i, x⟫}}
        ≤ ∫⁻ s, (Ioc (h i - δ) (h i)).indicator (fun _ ↦ volume (B r)) s :=
          lintegral_mono fun s ↦ by
            by_cases hs : s ∈ Ioc (h i - δ) (h i)
            · rw [Set.indicator_of_mem hs]
              exact measure_mono fun y ⟨hyP, _⟩ ↦ ⟨(y : E) + s • u' i, ⟨hQ.symm ▸ hyP, by
                change h i - ((r : ℝ) + 1)⁻¹ ≤ ⟪u' i, (y : E) + s • u' i⟫
                have hy0 : ⟪u' i, (y : E)⟫ = 0 :=
                  Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
                rw [inner_add_right, hy0, zero_add, real_inner_smul_right,
                  real_inner_self_eq_norm_sq, hui, one_pow, mul_one]
                linarith [hs.1]⟩, hproj_add y s⟩
            · rw [Set.indicator_of_notMem hs, show {y : (ℝ ∙ u' i)ᗮ | (y : E) + s • u' i ∈
                  {x ∈ P h | h i - δ < ⟪u' i, x⟫}} = ∅ by
                ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                rintro ⟨hyP, hgt⟩
                have hy0 : ⟪u' i, (y : E)⟫ = 0 :=
                  Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
                rw [inner_add_right, hy0, zero_add, real_inner_smul_right,
                  real_inner_self_eq_norm_sq, hui, one_pow, mul_one] at hgt
                have hle := hyP i
                rw [inner_add_left, real_inner_comm (u' i) (y : E), hy0, zero_add,
                  real_inner_smul_left, real_inner_self_eq_norm_sq, hui, one_pow, mul_one] at hle
                exact hs ⟨hgt, hle⟩, measure_empty]
      _ = ENNReal.ofReal δ * volume (B r) := by
          rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
            sub_sub_cancel, mul_comm]
  have hdiff_real : volume.real (P h \ P h_pert) ≤ δ * ε := by
    rw [hdiff_eq]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hB_cpt r).measure_lt_top.ne) hvol_diff_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le, ← Measure.real, ← Measure.real] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hBr_lt.le hδ_pos.le)
  have hP_fin : volume (P h) ≠ ⊤ := (hQ ▸ Q.isCompact.measure_lt_top).ne
  have hV_pert_ge : 1 - δ * ε ≤ volume.real (P h_pert) := by
    have hsplit : volume.real (P h) = volume.real (P h_pert) + volume.real (P h \ P h_pert) := by
      have hmeas_sdiff : MeasurableSet (P h \ P h_pert) :=
        MeasurableSet.diff (Convex.isClosed_halfspacePolytope u' h).measurableSet
          (Convex.isClosed_halfspacePolytope u' h_pert).measurableSet
      have hvol_add : volume (P h_pert ∪ (P h \ P h_pert)) =
          volume (P h_pert) + volume (P h \ P h_pert) :=
        measure_union disjoint_sdiff_self_right hmeas_sdiff
      rw [Set.union_sdiff_cancel hsub_pert] at hvol_add
      simp only [Measure.real, hvol_add,
        ENNReal.toReal_add ((measure_mono hsub_pert).trans_lt hP_fin.lt_top).ne
          ((measure_mono Set.sdiff_subset).trans_lt hP_fin.lt_top).ne]
    linarith [hvol1]
  set Vp : ℝ := volume.real (P h_pert)
  have hVp_pos : 0 < Vp := by linarith
  let lam : ℝ := Vp ^ (-(1 / (n : ℝ)))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hVp_pos _
  have hvol_lam : volume.real (P (lam • h_pert)) = 1 := by
    dsimp only [P]
    rw [Convex.halfspacePolytope_smul u' h_pert hlam_pos, volumeReal_smul_set hlam_pos.le,
      ← Real.rpow_natCast lam n, ← Real.rpow_mul hVp_pos.le,
      neg_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one,
      inv_mul_cancel₀ hVp_pos.ne']
  have hlam_le : lam ≤ 1 + 2 * δ * ε / (n : ℝ) := by
    set t : ℝ := 1 + 2 * δ * ε / (n : ℝ)
    have ht_pos : 0 < t := by positivity
    have ht_pow : 1 ≤ Vp * t ^ n := by
      have hbern : 1 + (n : ℝ) * (2 * δ * ε / (n : ℝ)) ≤ t ^ n :=
        one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 2 * δ * ε / (n : ℝ) by positivity]) n
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))] at hbern
      have hprod : 1 ≤ (1 - δ * ε) * (1 + 2 * δ * ε) := by
        have : 0 ≤ δ * ε * (1 - 2 * (δ * ε)) := mul_nonneg (by positivity) (by linarith [hδ_ε])
        nlinarith
      exact hprod.trans (mul_le_mul hV_pert_ge hbern (by positivity) hVp_pos.le)
    have hlam_pow : lam ^ n = Vp⁻¹ := by
      rw [← Real.rpow_natCast lam n, ← Real.rpow_mul hVp_pos.le,
        neg_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one]
    exact le_of_pow_le_pow_left₀ (by omega : n ≠ 0) ht_pos.le
      (hlam_pow ▸ (inv_le_iff_one_le_mul₀' hVp_pos).mpr ht_pow)
  have hΦ_pert : Φ h_pert = Φ h - δ * a i := by
    dsimp only [Φ, h_pert]
    have hterm : ∀ j : Fin m,
        a j * (h j - (δ • Pi.single (M := fun _ ↦ ℝ) i 1) j) =
          a j * h j - (if j = i then δ * a i else 0) := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ite_true]
        ring
      · simp only [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero, sub_zero, hj,
          ite_false]
    simp_rw [Pi.sub_apply, hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  have hΦ_pert_nn : 0 ≤ Φ h_pert :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j).le (hh_pert_nn j)
  have hΦ_lam : Φ (lam • h_pert) < Φ h := by
    have h1 : Φ (lam • h_pert) = lam * Φ h_pert := by
      dsimp only [Φ, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]
    calc lam * Φ h_pert
        ≤ (1 + 2 * δ * ε / (n : ℝ)) * (Φ h - δ * a i) := by
          rw [← hΦ_pert]; exact mul_le_mul_of_nonneg_right hlam_le hΦ_pert_nn
      _ = Φ h - δ * a i + (2 * δ * ε / (n : ℝ)) * (Φ h - δ * a i) := by ring
      _ ≤ Φ h - δ * a i + (2 * δ * ε / (n : ℝ)) * Φ h := by
          gcongr; linarith [mul_pos hδ_pos (ha i)]
      _ = Φ h - δ * a i / 2 := by
          dsimp only [ε]
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hΦ0 : Φ h ≠ 0 := hΦ_pos.ne'
          field_simp [hn0, hΦ0]; ring
      _ < Φ h := by linarith [mul_pos hδ_pos (ha i)]
  exact (not_le_of_gt hΦ_lam)
    (hmin (lam • h_pert) (fun j ↦ mul_nonneg hlam_pos.le (hh_pert_nn j)) hvol_lam.ge)

private lemma exists_strict_slice_above_minimizer {n m : ℕ}
    {u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hu_inj : Function.Injective u) {h : Fin m → ℝ} (hh_pos : ∀ j, 0 < h j)
    (Q : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hQ : (Q : Set (EuclideanSpace ℝ (Fin n))) =
      Convex.halfspacePolytope (fun j ↦ (u j).val) h)
    (hsupp_eq : ∀ j : Fin m, Q.innerSupportFun (u j).val = h j) (i : Fin m)
    (hαi_pos : 0 < volume.real (Convex.facetShadow (u i).val (Q : Set (EuclideanSpace ℝ
        (Fin n))))) :
    ∃ x ∈ Convex.halfspacePolytope (fun j ↦ (u j).val) (h + Pi.single i 1),
      h i < ⟪(u i).val, x⟫ := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let u' : Fin m → E := fun j ↦ (u j).val
  have hui : ‖u' i‖ = 1 := norm_eq_of_mem_sphere (u i)
  let s : Set E := Convex.halfspacePolytope u' (h + Pi.single i 1)
  by_contra hno; push Not at hno
  let H : {j : Fin m // j ≠ i} → Set (ℝ ∙ u' i)ᗮ := fun j ↦
    {y : (ℝ ∙ u' i)ᗮ | ⟪(y : E) + h i • u' i, u' j.val⟫ = h j.val}
  have hcov : Convex.facetShadow (u' i) (Q : Set E) ⊆ ⋃ j : {j : Fin m // j ≠ i}, H j := by
    intro y hy
    have hsi : Q.innerSupportFun (u' i) = h i := hsupp_eq i
    rw [Convex.mem_facetShadow_convexBody_iff hui, hsi] at hy
    by_contra hnot_mem
    simp only [Set.mem_iUnion, H, Set.mem_ofPred_eq, not_exists] at hnot_mem
    have hQ_mem : (y : E) + h i • u' i ∈ Convex.halfspacePolytope u' h := hQ ▸ hy
    have hlt_j : ∀ j : Fin m, j ≠ i → ⟪(y : E) + h i • u' i, u' j⟫ < h j := fun j hj ↦
      lt_of_le_of_ne (hQ_mem j) (hnot_mem ⟨j, hj⟩)
    let gaps : Finset ℝ := insert (1 / 2)
      ((Finset.univ.filter fun j : Fin m ↦ j ≠ i).image fun j ↦
        (h j - ⟪(y : E) + h i • u' i, u' j⟫) / 2)
    let η : ℝ := gaps.min' (Finset.insert_nonempty _ _)
    have hη_pos : 0 < η := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · norm_num
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr'
        linarith [hlt_j j (Finset.mem_filter.mp hj).2]
    have hη_half : η ≤ 1 / 2 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    let x' : E := ((y : E) + h i • u' i) + η • u' i
    have hx'_s : x' ∈ s := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.single_eq_same]
        have hy0 : ⟪(y : E), u' j⟫ = 0 := by
          rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
              y.property
        dsimp only [x']
        rw [inner_add_left, inner_add_left, hy0, zero_add, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hui, one_pow, mul_one, mul_one]
        linarith
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
        have hη_le : η ≤ (h j - ⟪(y : E) + h i • u' i, u' j⟫) / 2 :=
          Finset.min'_le _ _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))
        have hcs : ⟪u' i, u' j⟫ ≤ 1 := by
          calc ⟪u' i, u' j⟫ ≤ |⟪u' i, u' j⟫| := le_abs_self _
            _ ≤ ‖u' i‖ * ‖u' j‖ := abs_real_inner_le_norm _ _
            _ = 1 := by rw [hui, norm_eq_of_mem_sphere (u j), mul_one]
        dsimp only [x']
        rw [inner_add_left, real_inner_smul_left]
        linarith [mul_le_mul_of_nonneg_left hcs hη_pos.le]
    have hx'_gt : h i < ⟪u' i, x'⟫ := by
      have hy0 : ⟪u' i, (y : E)⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
      dsimp only [x']
      rw [inner_add_right, inner_add_right, hy0, zero_add, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hui, one_pow, mul_one, mul_one]
      linarith
    exact not_lt_of_ge (hno x' hx'_s) hx'_gt
  have hH_zero : ∀ j : {j : Fin m // j ≠ i}, volume (H j) = 0 := fun j ↦ by
    let w : (ℝ ∙ u' i)ᗮ :=
      ⟨(ℝ ∙ u' i)ᗮ.starProjection (u' j.val), Submodule.starProjection_apply_mem _ _⟩
    have hinner_w : ∀ y : (ℝ ∙ u' i)ᗮ, ⟪(y : E), u' j.val⟫ = ⟪y, w⟫ := fun y ↦ by
      have hsub := (ℝ ∙ u' i)ᗮ.sub_starProjection_mem_orthogonal (u' j.val)
      have h0 : ⟪(y : E), u' j.val - (w : E)⟫ = 0 :=
        ((ℝ ∙ u' i)ᗮ.mem_orthogonal _).mp hsub y y.property
      have hs := inner_sub_right (𝕜 := ℝ) (y : E) (u' j.val) (w : E)
      rw [h0] at hs
      exact (sub_eq_zero.mp hs.symm).trans ((Submodule.coe_inner _ y w).symm)
    by_cases hw : w = 0
    · have hproj0 : (ℝ ∙ u' i)ᗮ.starProjection (u' j.val) = 0 := congrArg Subtype.val hw
      have hmem_span : u' j.val ∈ ℝ ∙ u' i := by
        rw [← Submodule.orthogonal_orthogonal (ℝ ∙ u' i)]
        simpa [hproj0] using (ℝ ∙ u' i)ᗮ.sub_starProjection_mem_orthogonal (u' j.val)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
      have hc_abs : |c| = 1 := by
        have hn1 := norm_eq_of_mem_sphere (u j.val)
        change ‖u' j.val‖ = 1 at hn1
        rw [← hc, norm_smul, Real.norm_eq_abs, hui, mul_one] at hn1
        exact hn1
      rcases eq_or_eq_neg_of_abs_eq hc_abs with rfl | rfl
      · rw [one_smul] at hc
        exact absurd (hu_inj (Subtype.ext hc.symm)) j.property
      · have hH_empty : H j = ∅ := by
          ext y; simp only [H, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro heq
          have hy0 : ⟪(y : E), u' i⟫ = 0 := by
            rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
                y.property
          rw [← hc, neg_one_smul, inner_neg_right, inner_add_left, hy0, zero_add,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hui, one_pow, mul_one] at heq
          linarith [hh_pos i, hh_pos j.val]
        rw [hH_empty, measure_empty]
    · set rhs : ℝ := h j.val - h i * ⟪u' i, u' j.val⟫
      let A : AffineSubspace ℝ (ℝ ∙ u' i)ᗮ :=
        AffineSubspace.mk' (((‖w‖ ^ 2)⁻¹ * rhs) • w) (ℝ ∙ w)ᗮ
      have hH_sub : H j ⊆ (A : Set (ℝ ∙ u' i)ᗮ) := fun y hy ↦ by
        change ⟪(y : E) + h i • u' i, u' j.val⟫ = h j.val at hy
        rw [inner_add_left, hinner_w y, real_inner_smul_left] at hy
        have hyw : ⟪y, w⟫ = rhs := by dsimp only [rhs]; linarith
        dsimp only [A]
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
          Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, hyw,
          real_inner_smul_left, real_inner_self_eq_norm_sq, mul_assoc, mul_comm rhs, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)), one_mul, sub_self]
      have hA_ne_top : A ≠ ⊤ := fun htop ↦ by
        have hdir := congrArg AffineSubspace.direction htop
        rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at hdir
        have hw_orth : w ∈ (ℝ ∙ w)ᗮ := hdir.symm ▸ Submodule.mem_top
        exact hw (inner_self_eq_zero.mp
          (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw_orth))
      exact measure_mono_null hH_sub (Measure.addHaar_affineSubspace volume A hA_ne_top)
  have hvol0 : volume (Convex.facetShadow (u' i) (Q : Set E)) = 0 :=
    measure_mono_null hcov (measure_iUnion_null hH_zero)
  have : volume.real (Convex.facetShadow (u i).val (Q : Set E)) = 0 := by
    change volume.real (Convex.facetShadow (u' i) (Q : Set E)) = 0
    simp [Measure.real, hvol0]
  linarith

private lemma facetShadow_eq_at_minimizer {n m : ℕ} (hn : 2 ≤ n)
    {u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hu_inj : Function.Injective u) {a h : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hh_pos : ∀ i, 0 < h i)
    (h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (Convex.halfspacePolytope (fun i ↦ (u i).val) h))
    (hvol1 : volume.real (Convex.halfspacePolytope (fun i ↦ (u i).val) h) = 1)
    (hΦ_pos : 0 < ∑ i, a i * h i)
    (hmin : ∀ h' : Fin m → ℝ, (∀ i, 0 ≤ h' i) →
      1 ≤ volume.real (Convex.halfspacePolytope (fun i ↦ (u i).val) h') →
      ∑ i, a i * h i ≤ ∑ i, a i * h' i)
    (hbdd : ∀ h' : Fin m → ℝ,
      Bornology.IsBounded (Convex.halfspacePolytope (fun i ↦ (u i).val) h')) :
    let E := EuclideanSpace ℝ (Fin n)
    let Q : ConvexBody E :=
      ⟨Convex.halfspacePolytope (fun i ↦ (u i).val) h,
        Convex.convex_halfspacePolytope _ h,
        Metric.isCompact_of_isClosed_isBounded (Convex.isClosed_halfspacePolytope _ h) (hbdd h),
        ⟨0, interior_subset h0_int⟩⟩
    (∀ i : Fin m, Q.innerSupportFun (u i).val = h i) ∧
    (∀ i : Fin m,
      volume.real (Convex.facetShadow (u i).val (Q : Set E)) =
        ((n : ℝ) / (∑ j, a j * h j)) * a i) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let u' : Fin m → E := fun j ↦ (u j).val
  let P : (Fin m → ℝ) → Set E := Convex.halfspacePolytope u'
  let Φ : (Fin m → ℝ) → ℝ := fun h' ↦ ∑ j, a j * h' j
  let Q : ConvexBody E :=
    ⟨P h, Convex.convex_halfspacePolytope u' h,
      Metric.isCompact_of_isClosed_isBounded (Convex.isClosed_halfspacePolytope u' h) (hbdd h),
      ⟨0, interior_subset h0_int⟩⟩
  have hsupp_eq : ∀ i : Fin m, Q.innerSupportFun (u i).val = h i :=
    innerSupportFun_eq_at_minimizer ha hh_pos h0_int hvol1 hmin Q rfl
  refine ⟨hsupp_eq, fun i ↦ ?_⟩
  have hui : ‖u' i‖ = 1 := norm_eq_of_mem_sphere (u i)
  set αi : ℝ := volume.real (Convex.facetShadow (u' i) (Q : Set E))
  have hαi_pos : 0 < αi :=
    facetShadow_pos_at_minimizer hn ha hh_pos hvol1 hΦ_pos hmin Q rfl hsupp_eq i
  obtain ⟨x_hi, hx_hi_s, hx_hi_gt⟩ :=
    exists_strict_slice_above_minimizer hu_inj hh_pos Q rfl hsupp_eq i hαi_pos
  let s : Set E := P (h + Pi.single (M := fun _ ↦ ℝ) i 1)
  have hs_conv : Convex ℝ s := Convex.convex_halfspacePolytope u' _
  have h0_s : (0 : E) ∈ s := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [Pi.add_apply, Pi.single_eq_same, inner_zero_left]; linarith [hh_pos j]
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, inner_zero_left]
      exact (hh_pos j).le
  have hhi_int : h i ∈ interior ((fun x ↦ ⟪u' i, x⟫) '' s) := by
    have hconv_img : Convex ℝ ((fun x ↦ ⟪u' i, x⟫) '' s) :=
      hs_conv.linear_image (innerSL ℝ (u' i)).toLinearMap
    exact mem_interior.mpr ⟨Ioo 0 ⟪u' i, x_hi⟫,
      Ioo_subset_Icc_self.trans (Icc_subset_segment.trans
        (hconv_img.segment_subset ⟨0, h0_s, inner_zero_right _⟩ ⟨x_hi, hx_hi_s, rfl⟩)),
      isOpen_Ioo, ⟨hh_pos i, hx_hi_gt⟩⟩
  have hderiv_sep := hs_conv.hasDerivAt_volume_real_sep_inner_le (hbdd _)
    (Convex.isClosed_halfspacePolytope u' _).measurableSet hui hhi_int
  have hsec_eq : {y : (ℝ ∙ u' i)ᗮ | (y : E) + h i • u' i ∈ s} =
      Convex.facetShadow (u' i) (Q : Set E) := by
    ext y
    have hsi : Q.innerSupportFun (u' i) = h i := hsupp_eq i
    rw [Convex.mem_facetShadow_convexBody_iff hui, hsi]
    dsimp only [Set.mem_ofPred_eq, s, P, Q]
    refine ⟨fun hy j ↦ ?_, fun hy j ↦ ?_⟩
    · by_cases hj : j = i
      · subst hj
        have hy0 : ⟪(y : E), u' j⟫ = 0 := by
          rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
              y.property
        rw [inner_add_left, hy0, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hui, one_pow, mul_one]
      · simpa [hj] using hy j
    · by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply, Pi.single_eq_same]; linarith [hy j]
      · simpa [hj] using hy j
  rw [hsec_eq] at hderiv_sep
  let V_i : ℝ → ℝ := fun t ↦ volume.real (P (h + t • Pi.single (M := fun _ ↦ ℝ) i 1))
  have hVi_eq_near : V_i =ᶠ[𝓝 0] (fun t ↦ volume.real {x ∈ s | ⟪u' i, x⟫ ≤ h i + t}) := by
    filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t (ht : t < 1)
    dsimp only [V_i]; congr 1; ext x
    simp only [Set.mem_sep_iff, s, P]
    refine ⟨fun hx ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨hxs, hxi⟩ j ↦ ?_⟩
    · by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply, Pi.single_eq_same]
        have := hx j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
        linarith
      · simpa [hj] using hx j
    · have := hx i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
      rwa [real_inner_comm]
    · by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        rwa [real_inner_comm]
      · simpa [hj] using hxs j
  have hVi_deriv : HasDerivAt V_i αi 0 := by
    have h1 : HasDerivAt (fun r ↦ volume.real {x ∈ s | ⟪u' i, x⟫ ≤ r}) αi (h i + 0) := by
      simpa only [add_zero] using hderiv_sep
    have hcomp := h1.comp 0 ((hasDerivAt_const (0 : ℝ) (h i)).add (hasDerivAt_id 0))
    simp only [zero_add, mul_one] at hcomp
    exact hcomp.congr_of_eventuallyEq hVi_eq_near
  have hVi0 : V_i 0 = 1 := by simpa [V_i] using hvol1
  let γ : ℝ → Fin m → ℝ := fun t ↦
    (V_i t) ^ (-(1 / (n : ℝ))) • (h + t • Pi.single (M := fun _ ↦ ℝ) i 1)
  have hloc_min : IsLocalMin (fun t ↦ Φ (γ t)) 0 := by
    have hVi_pos_near : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < V_i t :=
      hVi_deriv.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by rw [hVi0]; exact zero_lt_one))
    have hh_pos_near : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < h i + t :=
      (continuousAt_const.add continuousAt_id).preimage_mem_nhds
        (Ioi_mem_nhds (by simp [hh_pos i]))
    filter_upwards [hVi_pos_near, hh_pos_near] with t htV hth
    change Φ (γ 0) ≤ Φ (γ t)
    have hγ0 : γ 0 = h := by simp [γ, hVi0]
    rw [hγ0]
    have hc_pos : 0 < (V_i t) ^ (-(1 / (n : ℝ))) := Real.rpow_pos_of_pos htV _
    have hγ_nn : ∀ j, 0 ≤ γ t j := fun j ↦ by
      simp only [γ, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      refine mul_nonneg hc_pos.le ?_
      by_cases hj : j = i
      · subst hj; simpa using hth.le
      · simp [Pi.single_eq_of_ne hj, (hh_pos j).le]
    have hγ_vol : volume.real (P (γ t)) = 1 := by
      dsimp only [γ, P]
      rw [Convex.halfspacePolytope_smul u' _ hc_pos, volumeReal_smul_set hc_pos.le,
        ← Real.rpow_natCast _ n, ← Real.rpow_mul htV.le,
        neg_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one,
        inv_mul_cancel₀ htV.ne']
    exact hmin (γ t) hγ_nn hγ_vol.ge
  have hΦγ_eq : (fun t ↦ Φ (γ t)) = fun t ↦ (V_i t) ^ (-(1 / (n : ℝ))) * (Φ h + t * a i) := by
    funext t
    dsimp only [γ, Φ, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    set c : ℝ := (V_i t) ^ (-(1 / (n : ℝ)))
    calc ∑ j : Fin m, a j * (c * (h j + t * (Pi.single (M := fun _ ↦ ℝ) i 1) j))
        = c * ∑ j : Fin m, (a j * h j + if j = i then t * a i else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = i
          · subst hj; simp only [Pi.single_eq_same, mul_one, ite_true]; ring
          · simp only [Pi.single_eq_of_ne hj, mul_zero, add_zero, hj, ite_false]; ring
      _ = c * (Φ h + t * a i) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [Φ]
  have hrpow_deriv :
      HasDerivAt (fun t ↦ (V_i t) ^ (-(1 / (n : ℝ)))) (-(1 / (n : ℝ)) * αi) 0 := by
    have hr := hVi_deriv.rpow_const (p := -(1 / (n : ℝ)))
      (Or.inl (by rw [hVi0]; exact one_ne_zero))
    rw [hVi0, Real.one_rpow] at hr
    convert hr using 1; ring
  have hlin_deriv : HasDerivAt (fun t ↦ Φ h + t * a i) (a i) 0 := by
    simpa only [one_mul, id_eq] using ((hasDerivAt_id (0 : ℝ)).mul_const (a i)).const_add (Φ h)
  have hprod_deriv : HasDerivAt (fun t ↦ Φ (γ t)) (-(Φ h / (n : ℝ)) * αi + a i) 0 := by
    rw [hΦγ_eq]
    have hp := hrpow_deriv.mul hlin_deriv
    simp only [hVi0, Real.one_rpow, zero_mul, add_zero, one_mul] at hp
    convert hp using 1; ring
  have hzero := hloc_min.hasDerivAt_eq_zero hprod_deriv
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hΦ0 : Φ h ≠ 0 := hΦ_pos.ne'
  have hmul : (Φ h / (n : ℝ)) * αi = a i := by linarith
  calc αi = ((n : ℝ) / Φ h) * ((Φ h / (n : ℝ)) * αi) := by field_simp [hn0, hΦ0]
    _ = ((n : ℝ) / Φ h) * a i := by rw [hmul]

/-- **Minkowski's Polytope Existence Theorem**: in dimension `2 ≤ n`, given `m` pairwise distinct
unit vectors `u : Fin m → S^{n-1}` and strictly positive weights `a : Fin m → ℝ` whose weighted
centroid vanishes (`∑ i, a i • (u i).1 = 0`) and whose normals span `ℝⁿ`
(`∀ v ≠ 0, ∃ i, ⟪(u i).1, v⟫ ≠ 0`), there exists a convex polytope `K` in
`EuclideanSpace ℝ (Fin n)` with nonempty interior whose surface area measure is
`∑ i, ENNReal.ofReal (a i) • Measure.dirac (u i)`. -/
theorem exists_polytope_areaMeasure_eq {n m : ℕ} (hn : 2 ≤ n)
    {u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hu_inj : Function.Injective u) {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i)
    (hcent : ∑ i, a i • (u i).val = 0)
    (hspan : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → ∃ i, ⟪(u i).val, v⟫ ≠ 0) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
      Convex.IsPolytope (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      areaMeasure (n - 1) K = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (u i) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  let E := EuclideanSpace ℝ (Fin (d + 2))
  let S := Metric.sphere (0 : E) 1
  have hn1 : 1 ≤ d + 2 := by omega
  obtain ⟨hm_pos, c₀, hc₀_pos, hnorm_le⟩ :=
    halfspacePolytope_isBounded_of_balanced hn1 ha hcent hspan
  have hbdd : ∀ h' : Fin m → ℝ,
      Bornology.IsBounded (Convex.halfspacePolytope (fun i ↦ (u i).val) h') := fun h' ↦
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr
      ⟨(max 0 (Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ h')) / c₀, fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc₀_pos, mul_comm]
        exact hnorm_le h' x hx hm_pos⟩
  obtain ⟨h, hh_pos, h0_int, hvol1, hΦ_pos, hmin⟩ :=
    exists_variational_minimizer hn1 ha hcent hspan
  obtain ⟨hsupp_eq, hfacet_eq⟩ := facetShadow_eq_at_minimizer
    (by omega : 2 ≤ d + 2) hu_inj ha hh_pos h0_int hvol1 hΦ_pos hmin hbdd
  let Q : ConvexBody E :=
    ⟨Convex.halfspacePolytope (fun i ↦ (u i).val) h,
      Convex.convex_halfspacePolytope _ h,
      Metric.isCompact_of_isClosed_isBounded (Convex.isClosed_halfspacePolytope _ h) (hbdd h),
      ⟨0, interior_subset h0_int⟩⟩
  have hQ_poly : Convex.IsPolytope (Q : Set E) :=
    halfspacePolytope_isPolytope_of_bounded _ h (hbdd h) ⟨0, interior_subset h0_int⟩
  set Φh : ℝ := ∑ j, a j * h j
  let lam : ℝ := (Φh / ((d + 2 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((d + 1 : ℕ) : ℝ))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (div_pos hΦ_pos (by positivity)) _
  have hlam_pow : lam ^ (d + 1) = Φh / ((d + 2 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast lam (d + 1),
      ← Real.rpow_mul (div_pos hΦ_pos (by positivity)).le,
      one_div_mul_cancel (by positivity : ((d + 1 : ℕ) : ℝ) ≠ 0), Real.rpow_one]
  let K : ConvexBody E := lam • Q
  have h0_int_K : (0 : E) ∈ interior (K : Set E) :=
    Convex.zero_mem_interior_smul_convexBody h0_int hlam_pos
  have hK_poly : Convex.IsPolytope (K : Set E) := by
    rw [coe_smul]; exact Convex.isPolytope_smul hQ_poly lam
  refine ⟨K, ⟨0, h0_int_K⟩, hK_poly, ?_⟩
  change areaMeasure (d + 1) K = _
  rw [areaMeasure_eq_mixedSurfaceAreaMeasure K]
  let M : Fin (d + 1) → ConvexBody E := fun _ ↦ K
  have hM_int : (interior ((∑ r : Fin (d + 1), M r : ConvexBody E) : Set E)).Nonempty :=
    ⟨0, Convex.zero_mem_interior_finset_sum_convexBody Finset.univ_nonempty M
      fun _ _ ↦ h0_int_K⟩
  let U : Finset S := Finset.univ.image u
  have hsum_M_eq : (∑ r : Fin (d + 1), M r : ConvexBody E) = (((d + 1 : ℕ) : ℝ) * lam) • Q := by
    apply eq_iff_forall_innerSupportFun_sphere_eq.mpr; intro w
    have hsum_sf : ∀ s : Finset (Fin (d + 1)),
        (∑ r ∈ s, M r).innerSupportFun w.val = ∑ r ∈ s, (M r).innerSupportFun w.val := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [innerSupportFun_eq_supportFun_toDual]
      | insert b t hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, innerSupportFun_add, ih]
    rw [hsum_sf Finset.univ]
    simp only [M, K, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      innerSupportFun_smul hlam_pos.le,
      innerSupportFun_smul (mul_nonneg (Nat.cast_nonneg _) hlam_pos.le), mul_assoc]
  have hU_rep : ((∑ r : Fin (d + 1), M r : ConvexBody E) : Set E) =
      {x : E | ∀ w ∈ U, ⟪x, w.val⟫ ≤ (∑ r : Fin (d + 1), M r).innerSupportFun w.val} := by
    set c : ℝ := ((d + 1 : ℕ) : ℝ) * lam
    have hc_pos : 0 < c := mul_pos (by positivity) hlam_pos
    rw [hsum_M_eq]
    ext x
    simp only [coe_smul, Set.mem_smul_set_iff_inv_smul_mem₀ hc_pos.ne', Set.mem_ofPred_eq,
      innerSupportFun_smul hc_pos.le, U, Finset.mem_image, Finset.mem_univ, true_and]
    change (∀ i : Fin m, ⟪c⁻¹ • x, (u i).val⟫ ≤ h i) ↔
      ∀ w : S, (∃ i : Fin m, u i = w) → ⟪x, w.val⟫ ≤ c * Q.innerSupportFun w.val
    refine ⟨fun hx w ⟨i, hiw⟩ ↦ ?_, fun hx i ↦ ?_⟩
    · subst hiw
      have hxi := hx i
      rw [real_inner_smul_left, inv_mul_le_iff₀ hc_pos, ← hsupp_eq i] at hxi
      exact hxi
    · have hxi := hx (u i) ⟨i, rfl⟩
      rw [hsupp_eq i] at hxi
      rwa [real_inner_smul_left, inv_mul_le_iff₀ hc_pos]
  rw [Convex.mixedSurfaceAreaMeasure_polytope_eq_sum_dirac M (fun _ ↦ hK_poly) hM_int U hU_rep,
    Finset.sum_image (fun _ _ _ _ hab ↦ hu_inj hab)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  have hui : ‖(u i).val‖ = 1 := mem_sphere_zero_iff_norm.mp (u i).property
  change Convex.mixedVolume (fun _ : Fin (d + 1) ↦
    ((Convex.facetBody hui K : ConvexBody (EuclideanSpace ℝ (Fin (d + 1)))) : Set _)) = a i
  rw [Convex.mixedVolume_const, ← Convex.volumeReal_facetShadow_eq_facetBody hui K]
  change volume.real (Convex.facetShadow (u i).val ((lam • Q : ConvexBody E) : Set E)) = a i
  rw [Convex.facetShadow_convexBody_smul hlam_pos.le Q hui]
  have hvol_smul : volume.real (lam • Convex.facetShadow (u i).val (Q : Set E)) =
      lam ^ (d + 1) * volume.real (Convex.facetShadow (u i).val (Q : Set E)) := by
    have hdim : Module.finrank ℝ (ℝ ∙ (u i).val)ᗮ = d + 1 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u i).val)
      have hne : (u i).val ≠ 0 := fun h0 ↦ by simp [h0] at hui
      rw [finrank_euclideanSpace_fin, finrank_span_singleton hne] at h1; omega
    rw [Measure.real, Measure.real, Measure.addHaar_smul_of_nonneg volume hlam_pos.le, hdim,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hlam_pos.le _)]
  rw [hvol_smul, hlam_pow, hfacet_eq i]
  have hn0 : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hΦ0 : Φh ≠ 0 := hΦ_pos.ne'
  field_simp [hn0, hΦ0]

end PolytopeExistence

end ConvexBody

end
