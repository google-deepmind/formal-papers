module

public import PaperLib.Analysis.InnerProductSpace.ScalableFrame.Duality

/-!
# Scalable Frames: Convex Scaling Polytopes, Canonical Parseval Comparison, and Witnesses

Geometric and variational properties of the scaling-weight polytope `scalingWeightSet` and the
nonnegative scaling set `scalingSet`: convexity, closedness, compactness under nonvanishing frame
vectors, attainment of minimal `frameDist` to `Φ`, comparison with the canonical Parseval frame
`canonicalParseval 𝕜 Φ` (Casazza--Kutyniok), eigenvector characterization of
`canonicalParseval 𝕜 Φ = fun i ↦ (c i : 𝕜) • Φ i`, canonical dual cone equivalence, and
concrete non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℂ (Fin 2)`.

## Main declarations & source correspondence

* `thm:scalable-frame-canonical-polytope`:
  `FiniteFrame.scalingWeightSet`, `FiniteFrame.scalingWeightSet_def`,
  `FiniteFrame.mem_scalingWeightSet_iff`, `FiniteFrame.scalingSet`, `FiniteFrame.scalingSet_def`,
  `FiniteFrame.mem_scalingSet_iff`, `FiniteFrame.convex_scalingWeightSet`,
  `FiniteFrame.isClosed_scalingWeightSet`, `FiniteFrame.isClosed_scalingSet`,
  `FiniteFrame.isCompact_scalingWeightSet`, `FiniteFrame.isCompact_scalingSet`,
  `FiniteFrame.IsScalable.exists_isMinOn_frameDist`.
* `thm:scalable-frame-canonical-comparison`:
  `FiniteFrame.frameDist_real_smul_sq`,
  `FiniteFrame.IsFrame.frameDist_canonicalParseval_le_scaling`,
  `FiniteFrame.IsFrame.frameDist_scaling_eq_canonicalParseval_iff`,
  `FiniteFrame.IsFrame.canonicalParseval_eq_smul_iff`,
  `FiniteFrame.IsFrame.isScalable_iff_canonicalDual_cone`.
* `prop:scalable-frame-canonical-witnesses`:
  `FiniteFrame.isStrictlyScalable_anisotropicFrameFinTwo`,
  `FiniteFrame.isMinimalScalable_anisotropicFrameFinTwo`,
  `FiniteFrame.isMinimalScalable_mercedesBenzParsevalFrameFinTwo`,
  `FiniteFrame.augmentedAxisFrameFinTwo`, `FiniteFrame.isScalable_augmentedAxisFrameFinTwo`,
  `FiniteFrame.not_isStrictlyScalable_augmentedAxisFrameFinTwo`,
  `FiniteFrame.not_isMinimalScalable_augmentedAxisFrameFinTwo`,
  `FiniteFrame.augmentedUnitAxisFinTwo`,
  `FiniteFrame.isStrictlyScalable_augmentedUnitAxisFinTwo`,
  `FiniteFrame.not_isMinimalScalable_augmentedUnitAxisFinTwo`,
  `FiniteFrame.quadrantDualWitnessFinTwo`, `FiniteFrame.isScalable_quadrantDualWitnessFinTwo`,
  `FiniteFrame.not_isScalable_canonicalDual_quadrantDualWitnessFinTwo`,
  `FiniteFrame.nonOrthoPairFinTwo`, `FiniteFrame.isFrame_nonOrthoPairFinTwo`,
  `FiniteFrame.not_isScalable_nonOrthoPairFinTwo`,
  `FiniteFrame.exists_pos_gramSq_nonOrthoPairFinTwo`,
  `FiniteFrame.acuteTripleFinTwo`, `FiniteFrame.isFrame_acuteTripleFinTwo`,
  `FiniteFrame.not_isScalable_acuteTripleFinTwo`,
  `FiniteFrame.complexMaximalMinimalFinTwo`,
  `FiniteFrame.isMinimalScalable_complexMaximalMinimalFinTwo`.

## References

* Peter G. Casazza, Laura De Carli, Tin T. Tran, *Piecewise scalable frames*, arXiv:2203.12678
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace InnerProduct ComplexConjugate

namespace FiniteFrame

/-! ### Scaling Polytope, Compactness, and Closest-Scaling Attainment -/

section ScalingPolytope

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- The convex set of nonnegative scaling weights `w : ι → ℝ` satisfying
`∑ i, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 1`. -/
def scalingWeightSet (Φ : ι → E) : Set (ι → ℝ) :=
  { w | (∀ i, 0 ≤ w i) ∧ ∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 1 }

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.scalingWeightSet`. -/
theorem scalingWeightSet_def (Φ : ι → E) :
    scalingWeightSet 𝕜 Φ =
      { w | (∀ i, 0 ≤ w i) ∧
        ∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 1 } := rfl

/-- Membership characterization for `FiniteFrame.scalingWeightSet`. -/
@[simp, grind =]
theorem mem_scalingWeightSet_iff {Φ : ι → E} {w : ι → ℝ} :
    w ∈ scalingWeightSet 𝕜 Φ ↔
      (∀ i, 0 ≤ w i) ∧ ∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 1 :=
  Iff.rfl

variable (𝕜) in
/-- The set of nonnegative scaling vectors `c : ι → ℝ` such that `fun i ↦ (c i : 𝕜) • Φ i` is a
Parseval frame. -/
def scalingSet (Φ : ι → E) : Set (ι → ℝ) :=
  { c | (∀ i, 0 ≤ c i) ∧ IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) }

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.scalingSet`. -/
theorem scalingSet_def (Φ : ι → E) :
    scalingSet 𝕜 Φ = { c | (∀ i, 0 ≤ c i) ∧ IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) } := rfl

/-- Membership characterization for `FiniteFrame.scalingSet`. -/
@[simp, grind =]
theorem mem_scalingSet_iff {Φ : ι → E} {c : ι → ℝ} :
    c ∈ scalingSet 𝕜 Φ ↔ (∀ i, 0 ≤ c i) ∧ IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) :=
  Iff.rfl

/-- The set `scalingWeightSet 𝕜 Φ` of nonnegative scaling weights is convex. -/
theorem convex_scalingWeightSet (Φ : ι → E) : Convex ℝ (scalingWeightSet 𝕜 Φ) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_⟩
  have hlin : ∑ i : ι, (((a • w₁ + b • w₂) i : ℝ) : 𝕜) •
      InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) =
      (a : 𝕜) • ∑ i : ι, (w₁ i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) +
      (b : 𝕜) • ∑ i : ι, (w₂ i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_add, RCLike.ofReal_mul,
      add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  rw [hlin, hw₁.2, hw₂.2, ← add_smul, ← RCLike.ofReal_add, hab, RCLike.ofReal_one, one_smul]

/-- The set `scalingWeightSet 𝕜 Φ` is closed in `ι → ℝ`. -/
theorem isClosed_scalingWeightSet (Φ : ι → E) : IsClosed (scalingWeightSet 𝕜 Φ) := by
  have heq : scalingWeightSet 𝕜 Φ =
      (⋂ i : ι, { w : ι → ℝ | 0 ≤ w i }) ∩
        ⋂ x : E, { w : ι → ℝ | ∑ i : ι, w i * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 } := by
    ext w
    simp [mem_scalingWeightSet_iff, sum_rankOne_eq_one_iff_sum_norm_inner_sq]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
    (isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const)

/-- The set `scalingSet 𝕜 Φ` is closed in `ι → ℝ`. -/
theorem isClosed_scalingSet (Φ : ι → E) : IsClosed (scalingSet 𝕜 Φ) := by
  have heq : scalingSet 𝕜 Φ =
      (⋂ i : ι, { c : ι → ℝ | 0 ≤ c i }) ∩
        ⋂ x : E, { c : ι → ℝ | ∑ i : ι, c i ^ 2 * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 } := by
    ext c
    refine ⟨fun ⟨hc, hp⟩ ↦ ?_, fun ⟨hc, hsum⟩ ↦ ?_⟩
    · refine ⟨Set.mem_iInter.mpr hc, Set.mem_iInter.mpr fun x ↦ ?_⟩
      rw [← isParseval_iff.mp hp x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
    · refine ⟨Set.mem_iInter.mp hc, fun x ↦ ?_⟩
      rw [← Set.mem_iInter.mp hsum x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
    (isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const)

/-- If every vector of `Φ` is nonzero, then `scalingSet 𝕜 Φ` is compact in `ι → ℝ`. -/
theorem isCompact_scalingSet {Φ : ι → E} (hΦ : ∀ i, Φ i ≠ 0) :
    IsCompact (scalingSet 𝕜 Φ) := by
  let K : Set (ι → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (0 : ℝ) (‖Φ i‖⁻¹)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : scalingSet 𝕜 Φ ⊆ K := fun c ⟨hc, hp⟩ i _ ↦
    ⟨hc i, hp.scaling_le_inv_norm hc (hΦ i)⟩
  exact hK.of_isClosed_subset (isClosed_scalingSet Φ) hsub

/-- If every vector of `Φ` is nonzero, then `scalingWeightSet 𝕜 Φ` is compact in `ι → ℝ`. -/
theorem isCompact_scalingWeightSet {Φ : ι → E} (hΦ : ∀ i, Φ i ≠ 0) :
    IsCompact (scalingWeightSet 𝕜 Φ) := by
  let K : Set (ι → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (0 : ℝ) ((‖Φ i‖⁻¹) ^ 2)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : scalingWeightSet 𝕜 Φ ⊆ K := fun w ⟨hw, hsum⟩ i _ ↦ by
    refine ⟨hw i, ?_⟩
    let c : ι → ℝ := fun j ↦ Real.sqrt (w j)
    have hc : ∀ j, 0 ≤ c j := fun j ↦ Real.sqrt_nonneg _
    have hp : IsParseval 𝕜 (fun j ↦ (c j : 𝕜) • Φ j) := fun x ↦ by
      have hquad := (sum_rankOne_eq_one_iff_sum_norm_inner_sq w Φ).mp hsum x
      rw [← hquad]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs,
        Real.sq_sqrt (hw j)]
    have hle := hp.scaling_le_inv_norm hc (hΦ i)
    have hsq := pow_le_pow_left₀ (hc i) hle 2
    rwa [Real.sq_sqrt (hw i)] at hsq
  exact hK.of_isClosed_subset (isClosed_scalingWeightSet Φ) hsub

/-- Every scalable nowhere-zero family `Φ` admits a nonnegative scaling `c ∈ scalingSet 𝕜 Φ`
minimizing `frameDist Φ (fun i ↦ (c i : 𝕜) • Φ i)`. -/
theorem IsScalable.exists_isMinOn_frameDist {Φ : ι → E} (h : IsScalable 𝕜 Φ)
    (hΦ : ∀ i, Φ i ≠ 0) :
    ∃ c ∈ scalingSet 𝕜 Φ,
      IsMinOn (fun d : ι → ℝ ↦ frameDist Φ (fun i ↦ (d i : 𝕜) • Φ i)) (scalingSet 𝕜 Φ) c := by
  obtain ⟨c₀, hc₀, hp₀⟩ := h
  have hne : (scalingSet 𝕜 Φ).Nonempty := ⟨c₀, hc₀, hp₀⟩
  have hcont : Continuous (fun d : ι → ℝ ↦ frameDist Φ (fun i ↦ (d i : 𝕜) • Φ i)) := by
    simp_rw [frameDist_def]
    fun_prop
  exact (isCompact_scalingSet hΦ).exists_isMinOn hne hcont.continuousOn

end ScalingPolytope

/-! ### Comparison with the Canonical Parseval Frame -/

section CanonicalComparison

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Squared frame distance between `Φ` and a real scaling `fun i ↦ (c i : 𝕜) • Φ i` equals
`∑ i, (1 - c i) ^ 2 * ‖Φ i‖ ^ 2`. -/
theorem frameDist_real_smul_sq (Φ : ι → E) (c : ι → ℝ) :
    frameDist Φ (fun i ↦ (c i : 𝕜) • Φ i) ^ 2 = ∑ i : ι, (1 - c i) ^ 2 * ‖Φ i‖ ^ 2 := by
  rw [frameDist_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiff : Φ i - (c i : 𝕜) • Φ i = ((1 - c i : ℝ) : 𝕜) • Φ i := by
    rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
  rw [hdiff, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]

section CompleteSpace

variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- For any finite frame `Φ` and any real scaling `c` making `fun i ↦ (c i : 𝕜) • Φ i` Parseval,
`frameDist Φ (canonicalParseval 𝕜 Φ) ≤ frameDist Φ (fun i ↦ (c i : 𝕜) • Φ i)`. -/
theorem IsFrame.frameDist_canonicalParseval_le_scaling [FiniteDimensional 𝕜 E]
    {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) {c : ι → ℝ} (hp : IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)) :
    frameDist Φ (canonicalParseval 𝕜 Φ) ≤ frameDist Φ (fun i ↦ (c i : 𝕜) • Φ i) :=
  hΦ.frameDist_canonicalParseval_le hp

/-- A real scaling `fun i ↦ (c i : 𝕜) • Φ i` achieves the minimum `frameDist` to `Φ` among all
Parseval frames if and only if `canonicalParseval 𝕜 Φ = fun i ↦ (c i : 𝕜) • Φ i`. -/
theorem IsFrame.frameDist_scaling_eq_canonicalParseval_iff [FiniteDimensional 𝕜 E]
    {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) {c : ι → ℝ} (hp : IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)) :
    frameDist Φ (fun i ↦ (c i : 𝕜) • Φ i) = frameDist Φ (canonicalParseval 𝕜 Φ) ↔
      canonicalParseval 𝕜 Φ = fun i ↦ (c i : 𝕜) • Φ i := by
  rw [hΦ.frameDist_eq_canonicalParseval_iff hp, eq_comm]

/-- **Casazza--Kutyniok eigenvector characterization.** For a finite frame `Φ` on a Hilbert space
`E` and strictly positive scalars `c : ι → ℝ` (`0 < c i`), the canonical Parseval frame
`canonicalParseval 𝕜 Φ` equals `fun i ↦ (c i : 𝕜) • Φ i` if and only if
`fun i ↦ (c i : 𝕜) • Φ i` is a Parseval frame and each `Φ i` is an eigenvector of `frameOp 𝕜 Φ`
with eigenvalue `(c i ^ 2)⁻¹`. -/
theorem IsFrame.canonicalParseval_eq_smul_iff {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    canonicalParseval 𝕜 Φ = (fun i ↦ (c i : 𝕜) • Φ i) ↔
      IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) ∧
        ∀ i, frameOp 𝕜 Φ (Φ i) = (((c i ^ 2)⁻¹ : ℝ) : 𝕜) • Φ i := by
  set S := frameOp 𝕜 Φ
  have hS : IsStrictlyPositive S := isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  have hinv_comp : S ∘L S.invSqrt ∘L S.invSqrt = 1 :=
    ContinuousLinearMap.self_comp_invSqrt_comp_invSqrt hS
  have hcomp_inv : S.invSqrt ∘L S.invSqrt ∘L S = 1 :=
    ContinuousLinearMap.invSqrt_comp_invSqrt_comp_self hS
  constructor
  · intro heq
    have hp : IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) := by
      rw [← heq]
      exact hΦ.isParseval_canonicalParseval
    refine ⟨hp, fun i ↦ ?_⟩
    have hi : S.invSqrt (Φ i) = (c i : 𝕜) • Φ i := by
      simpa [canonicalParseval_apply] using congrFun heq i
    have h2 : S.invSqrt (S.invSqrt (Φ i)) = ((c i ^ 2 : ℝ) : 𝕜) • Φ i := by
      rw [hi, map_smul, hi, smul_smul, ← RCLike.ofReal_mul, ← pow_two]
    have hS2 : S ((S.invSqrt ∘L S.invSqrt) (Φ i)) = Φ i := by
      have h := DFunLike.congr_fun hinv_comp (Φ i)
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using h
    rw [ContinuousLinearMap.comp_apply, h2, map_smul] at hS2
    have hne0 : ((c i ^ 2 : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (pow_ne_zero 2 (hc i).ne')
    calc S (Φ i)
        = (((c i ^ 2 : ℝ)⁻¹ : ℝ) : 𝕜) • (((c i ^ 2 : ℝ) : 𝕜) • S (Φ i)) := by
          rw [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 (hc i).ne'),
            RCLike.ofReal_one, one_smul]
      _ = (((c i ^ 2)⁻¹ : ℝ) : 𝕜) • Φ i := by rw [hS2]
  · rintro ⟨_, heig⟩
    funext i
    change S.invSqrt (Φ i) = (c i : 𝕜) • Φ i
    have hinv_S : (S.invSqrt ∘L S.invSqrt) (S (Φ i)) = Φ i := by
      have h := DFunLike.congr_fun hcomp_inv (Φ i)
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using h
    rw [heig i, map_smul, ContinuousLinearMap.comp_apply] at hinv_S
    have hinv2 : S.invSqrt (S.invSqrt (Φ i)) = ((c i ^ 2 : ℝ) : 𝕜) • Φ i := by
      have hinv_eq := congrArg (fun v : E ↦ ((c i ^ 2 : ℝ) : 𝕜) • v) hinv_S
      simpa only [smul_smul, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ (pow_ne_zero 2 (hc i).ne'), RCLike.ofReal_one, one_smul] using hinv_eq
    let y : E := S.invSqrt (Φ i) - (c i : 𝕜) • Φ i
    have hTy : S.invSqrt y + (c i : 𝕜) • y = 0 := by
      dsimp only [y]
      rw [map_sub, map_smul, hinv2, smul_sub, smul_smul, ← RCLike.ofReal_mul, ← pow_two]
      abel
    have hnonneg : 0 ≤ RCLike.re ⟪S.invSqrt y, y⟫_𝕜 := by
      have hpos := ContinuousLinearMap.invSqrt_nonneg S
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def'] at hpos
      simpa only [ContinuousLinearMap.reApplyInnerSelf_apply] using hpos.2 y
    have hinner : RCLike.re ⟪S.invSqrt y + (c i : 𝕜) • y, y⟫_𝕜 = 0 := by
      rw [hTy, inner_zero_left, map_zero]
    rw [inner_add_left, inner_smul_left, RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul,
      inner_self_eq_norm_sq] at hinner
    have hy0 : ‖y‖ = 0 := by
      have hle : c i * ‖y‖ ^ 2 ≤ 0 := by linarith
      have hsq0 : ‖y‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hle (hc i)) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp (norm_eq_zero.mp hy0)

/-- **Canonical dual cone equivalence.** On a Hilbert space `E`, a finite frame `Φ` is scalable
if and only if `R := (frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt` lies in the nonnegative cone
generated by `InnerProductSpace.rankOne 𝕜 (Φ i) (canonicalDual 𝕜 Φ i)`. -/
theorem IsFrame.isScalable_iff_canonicalDual_cone {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    IsScalable 𝕜 Φ ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
        ∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (canonicalDual 𝕜 Φ i) =
          (frameOp 𝕜 Φ).invSqrt ∘L (frameOp 𝕜 Φ).invSqrt := by
  set S := frameOp 𝕜 Φ
  set R := S.invSqrt ∘L S.invSqrt
  have hS : IsStrictlyPositive S := isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  have hRS : R ∘L S = 1 := ContinuousLinearMap.invSqrt_comp_invSqrt_comp_self hS
  have hSR : S ∘L R = 1 := ContinuousLinearMap.self_comp_invSqrt_comp_invSqrt hS
  have hRsa : IsSelfAdjoint R := by
    have hsa : IsSelfAdjoint S.invSqrt := ContinuousLinearMap.isSelfAdjoint_invSqrt S
    change star (S.invSqrt * S.invSqrt) = S.invSqrt * S.invSqrt
    rw [star_mul, hsa.star_eq]
  have hcd : ∀ i, canonicalDual 𝕜 Φ i = R (Φ i) := fun _ ↦ rfl
  have hrank : ∀ w : ι → ℝ,
      ∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (canonicalDual 𝕜 Φ i) =
        (∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)) ∘L R := fun w ↦ by
    ext x
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.rankOne_apply, hcd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ⟪R (Φ i), x⟫_𝕜 = ⟪Φ i, R x⟫_𝕜 from
      by simpa only [ContinuousLinearMap.coe_coe] using hRsa.isSymmetric (Φ i) x]
  rw [isScalable_iff_exists_nonneg_sum_smul_rankOne]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  rw [hrank w]
  constructor
  · intro h
    change (∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)) * R = R
    rw [h, one_mul]
  · intro h
    have hcomp := congrArg (fun T : E →L[𝕜] E ↦ T * S) h
    change ((∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)) * R) * S = R * S
      at hcomp
    rwa [mul_assoc, show R * S = 1 from hRS, mul_one] at hcomp

end CompleteSpace

end CanonicalComparison

/-! ### Non-Vacuity, Hierarchy Separation, and Sharpness Witnesses -/

section Witnesses

private lemma norm_sq_finTwo {𝕜 : Type*} [RCLike 𝕜] (x : EuclideanSpace 𝕜 (Fin 2)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- `anisotropicFrameFinTwo` is strictly scalable with explicit scaling `(1, 1 / 2)`. -/
theorem isStrictlyScalable_anisotropicFrameFinTwo :
    IsStrictlyScalable ℝ anisotropicFrameFinTwo := by
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2⁻¹
  refine ⟨c, fun i ↦ by fin_cases i <;> norm_num [c], fun x ↦ ?_⟩
  have h0 : anisotropicFrameFinTwo 0 = WithLp.toLp 2 ![1, 0] := rfl
  have h1 : anisotropicFrameFinTwo 1 = WithLp.toLp 2 ![0, 2] := rfl
  rw [Fin.sum_univ_two, norm_sq_finTwo]
  dsimp only [c]
  rw [h0, h1]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Real.norm_eq_abs,
    sq_abs]
  norm_num

/-- `anisotropicFrameFinTwo` is minimally scalable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMinimalScalable_anisotropicFrameFinTwo :
    IsMinimalScalable ℝ anisotropicFrameFinTwo :=
  (isScalable_iff_isMinimalScalable_of_card_eq_finrank (by simp)).mp
    isStrictlyScalable_anisotropicFrameFinTwo.isScalable

/-- The 3-vector Mercedes--Benz Parseval frame `mercedesBenzParsevalFrameFinTwo` is minimally
scalable (`card = 3 = 2 * (2 + 1) / 2`, attaining the sharp real Carathéodory bound). -/
theorem isMinimalScalable_mercedesBenzParsevalFrameFinTwo :
    IsMinimalScalable ℝ mercedesBenzParsevalFrameFinTwo := by
  rw [isMinimalScalable_iff_isStrictlyScalable_and_linearIndependent_rankOne]
  refine ⟨isEqualNormParseval_mercedesBenzParsevalFrameFinTwo.isParseval.isStrictlyScalable,
    fun α hsum ↦ ?_⟩
  have hm0 : mercedesBenzParsevalFrameFinTwo 0 =
      Real.sqrt (2 / 3) • WithLp.toLp 2 ![1, 0] := rfl
  have hm1 : mercedesBenzParsevalFrameFinTwo 1 =
      Real.sqrt (2 / 3) • WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2] := rfl
  have hm2 : mercedesBenzParsevalFrameFinTwo 2 =
      Real.sqrt (2 / 3) • WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2] := rfl
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h00 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    ⟪e0, T e0⟫_ℝ) hsum
  have h11 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    ⟪e1, T e1⟫_ℝ) hsum
  have h01 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    ⟪e0, T e1⟫_ℝ) hsum
  simp only [zero_apply, inner_zero_right] at h00 h11 h01
  rw [sum_apply, Fin.sum_univ_three] at h00 h11 h01
  simp only [smul_apply, InnerProductSpace.rankOne_apply, inner_add_right, inner_smul_right,
    RCLike.ofReal_real_eq_id, id_eq] at h00 h11 h01
  rw [hm0, hm1, hm2] at h00 h11 h01
  simp only [e0, e1, inner_smul_left, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    starRingEnd_apply] at h00 h11 h01
  have hsq23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ring_nf at h00 h11 h01
  rw [hsq23] at h00 h11 h01
  rw [hsq3] at h11
  have hlin1 : α 1 = α 2 := by
    have h01' : (α 1 - α 2) * (Real.sqrt 3 / 3) = 0 := by linarith
    have hnz : Real.sqrt 3 / 3 ≠ 0 := div_ne_zero hne3 (by norm_num)
    linarith [(mul_eq_zero.mp h01').resolve_right hnz]
  have hα0 : α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 := by
    rw [hlin1] at h00 h11
    refine ⟨by linarith, by linarith, by linarith⟩
  ext i
  fin_cases i <;> simp [hα0]

/-- Three-vector family `(e₀, e₁, (1, 1))` on `EuclideanSpace ℝ (Fin 2)`: scalable, yet neither
strictly scalable nor minimally scalable. -/
def augmentedAxisFrameFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1, 1]

/-- `augmentedAxisFrameFinTwo` is scalable with scaling `(1, 1, 0)`. -/
theorem isScalable_augmentedAxisFrameFinTwo : IsScalable ℝ augmentedAxisFrameFinTwo := by
  let c : Fin 3 → ℝ := fun i ↦ if i = 2 then 0 else 1
  refine ⟨c, fun i ↦ by fin_cases i <;> norm_num [c], fun x ↦ ?_⟩
  rw [Fin.sum_univ_three, norm_sq_finTwo]
  dsimp only [c]
  simp only [augmentedAxisFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, Real.norm_eq_abs, sq_abs]
  norm_num

/-- `augmentedAxisFrameFinTwo` is not strictly scalable (`c 2 > 0` forces nonzero off-diagonal). -/
theorem not_isStrictlyScalable_augmentedAxisFrameFinTwo :
    ¬ IsStrictlyScalable ℝ augmentedAxisFrameFinTwo := by
  rintro ⟨c, hc, hp⟩
  have hdiff := isParseval_iff.mp hp (WithLp.toLp 2 ![1, 1])
  have h0 := isParseval_iff.mp hp (WithLp.toLp 2 ![1, 0])
  have h1 := isParseval_iff.mp hp (WithLp.toLp 2 ![0, 1])
  rw [Fin.sum_univ_three, norm_sq_finTwo] at hdiff h0 h1
  simp only [augmentedAxisFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, PiLp.smul_apply, RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs] at hdiff h0 h1
  nlinarith [hc 2]

/-- `augmentedAxisFrameFinTwo` is not minimally scalable. -/
theorem not_isMinimalScalable_augmentedAxisFrameFinTwo :
    ¬ IsMinimalScalable ℝ augmentedAxisFrameFinTwo :=
  fun h ↦ not_isStrictlyScalable_augmentedAxisFrameFinTwo h.isStrictlyScalable

/-- Three-vector family `(e₀, e₁, e₁)` on `EuclideanSpace ℝ (Fin 2)`: strictly scalable, yet not
minimally scalable. -/
def augmentedUnitAxisFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![0, 1]

/-- `augmentedUnitAxisFinTwo` is strictly scalable via `(1, 1 / √2, 1 / √2)`. -/
theorem isStrictlyScalable_augmentedUnitAxisFinTwo :
    IsStrictlyScalable ℝ augmentedUnitAxisFinTwo := by
  let c : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else (Real.sqrt 2)⁻¹
  refine ⟨c, fun i ↦ by
    fin_cases i
    · norm_num [c]
    · exact inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
    · exact inv_pos.mpr (Real.sqrt_pos.mpr two_pos), fun x ↦ ?_⟩
  rw [Fin.sum_univ_three, norm_sq_finTwo]
  dsimp only [c]
  simp only [augmentedUnitAxisFinTwo, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt two_pos.le, one_div]
  norm_num
  nlinarith

/-- `augmentedUnitAxisFinTwo` is not minimally scalable (`{0, 1}` is a proper scalable subfamily).
-/
theorem not_isMinimalScalable_augmentedUnitAxisFinTwo :
    ¬ IsMinimalScalable ℝ augmentedUnitAxisFinTwo := by
  intro h
  let s : Finset (Fin 3) := {0, 1}
  have hs : IsScalable ℝ (fun i : s ↦ augmentedUnitAxisFinTwo i.val) := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun x ↦ ?_⟩
    simp_rw [RCLike.ofReal_one]
    have hsum : ∑ i : s, ‖⟪(1 : ℝ) • augmentedUnitAxisFinTwo i.val, x⟫_ℝ‖ ^ 2 =
        ‖⟪augmentedUnitAxisFinTwo 0, x⟫_ℝ‖ ^ 2 + ‖⟪augmentedUnitAxisFinTwo 1, x⟫_ℝ‖ ^ 2 := by
      rw [Finset.sum_coe_sort s fun i ↦ ‖⟪(1 : ℝ) • augmentedUnitAxisFinTwo i, x⟫_ℝ‖ ^ 2,
        Finset.sum_pair (by decide)]
      simp
    rw [hsum, norm_sq_finTwo]
    simp only [augmentedUnitAxisFinTwo, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have heq := h.2 s hs
  have h2 : (2 : Fin 3) ∈ Finset.univ := Finset.mem_univ 2
  rw [← heq] at h2
  simp [s] at h2

/-- Canonical-dual separation family `((2, 0), (0, 1), (1, 1))` on `EuclideanSpace ℝ (Fin 2)`:
scalable, yet its canonical dual frame is not scalable. -/
def quadrantDualWitnessFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![2, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1, 1]

/-- `quadrantDualWitnessFinTwo` is scalable with scaling `(1 / 2, 1, 0)`. -/
theorem isScalable_quadrantDualWitnessFinTwo : IsScalable ℝ quadrantDualWitnessFinTwo := by
  let c : Fin 3 → ℝ := fun i ↦ if i = 0 then 2⁻¹ else if i = 1 then 1 else 0
  refine ⟨c, fun i ↦ by fin_cases i <;> norm_num [c], fun x ↦ ?_⟩
  rw [Fin.sum_univ_three, norm_sq_finTwo]
  dsimp only [c]
  simp only [quadrantDualWitnessFinTwo, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_two, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, Real.norm_eq_abs, sq_abs]
  norm_num

/-- The canonical dual frame of `quadrantDualWitnessFinTwo` is not scalable (its vectors all lie
in the open double-cone around `(-1, 2)` with orthogonal axis `(-2, -1)`). -/
theorem not_isScalable_canonicalDual_quadrantDualWitnessFinTwo :
    ¬ IsScalable ℝ (canonicalDual ℝ quadrantDualWitnessFinTwo) := by
  let S := frameOp ℝ quadrantDualWitnessFinTwo
  have hS_mat : ∀ v : EuclideanSpace ℝ (Fin 2),
      S v = WithLp.toLp 2 ![5 * v 0 + v 1, v 0 + 2 * v 1] := fun v ↦ by
    ext j
    simp only [S, frameOp_apply, Fin.sum_univ_three, quadrantDualWitnessFinTwo,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    fin_cases j <;> simp <;> ring
  have hFrame : IsFrame ℝ quadrantDualWitnessFinTwo :=
    isScalable_quadrantDualWitnessFinTwo.isFrame
  have hS_pos : IsStrictlyPositive S := isFrame_iff_isStrictlyPositive_frameOp.mp hFrame
  have hR_val : ∀ v w : EuclideanSpace ℝ (Fin 2),
      S w = v → (S.invSqrt ∘L S.invSqrt) v = w := fun v w hSw ↦ by
    have hcomp := ContinuousLinearMap.invSqrt_comp_invSqrt_comp_self hS_pos
    have h1 := DFunLike.congr_fun hcomp w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hSw, one_apply_eq_self]
      at h1
    exact h1
  have hcd0 : canonicalDual ℝ quadrantDualWitnessFinTwo 0 =
      WithLp.toLp 2 ![(4 : ℝ) / 9, -2 / 9] := by
    apply hR_val
    rw [hS_mat]; ext j; fin_cases j <;> simp [quadrantDualWitnessFinTwo] <;> norm_num
  have hcd1 : canonicalDual ℝ quadrantDualWitnessFinTwo 1 =
      WithLp.toLp 2 ![-(1 : ℝ) / 9, 5 / 9] := by
    apply hR_val
    rw [hS_mat]; ext j; fin_cases j <;> simp [quadrantDualWitnessFinTwo] <;> norm_num
  have hcd2 : canonicalDual ℝ quadrantDualWitnessFinTwo 2 =
      WithLp.toLp 2 ![(1 : ℝ) / 9, 4 / 9] := by
    apply hR_val
    rw [hS_mat]; ext j; fin_cases j <;> simp [quadrantDualWitnessFinTwo] <;> norm_num
  have hne : ∀ i, canonicalDual ℝ quadrantDualWitnessFinTwo i ≠ 0 := fun i hi ↦ by
    fin_cases i
    · change canonicalDual ℝ quadrantDualWitnessFinTwo 0 = 0 at hi
      rw [hcd0] at hi
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
      norm_num at this
    · change canonicalDual ℝ quadrantDualWitnessFinTwo 1 = 0 at hi
      rw [hcd1] at hi
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
      norm_num at this
    · change canonicalDual ℝ quadrantDualWitnessFinTwo 2 = 0 at hi
      rw [hcd2] at hi
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
      norm_num at this
  rw [isScalable_iff_not_exists_unit_orthogonal_abs_inner_lt
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hne]
  push Not
  let r : ℝ := (Real.sqrt 5)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hr2 : r ^ 2 = 1 / 5 := by rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  let u : EuclideanSpace ℝ (Fin 2) := r • WithLp.toLp 2 ![-1, 2]
  let v : EuclideanSpace ℝ (Fin 2) := r • WithLp.toLp 2 ![-2, -1]
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mul_pow, hr2, norm_sq_finTwo]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).mp hsq
  have hv : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mul_pow, hr2, norm_sq_finTwo]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).mp hsq
  have huv : ⟪u, v⟫_ℝ = 0 := by
    simp [u, v, inner_smul_left, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
  refine ⟨u, v, hu, hv, huv, fun i ↦ ?_⟩
  have hscale : ∀ a b : ℝ,
      |⟪WithLp.toLp 2 ![a, b], v⟫_ℝ| < |⟪WithLp.toLp 2 ![a, b], u⟫_ℝ| ↔
        |-2 * a - b| < |-a + 2 * b| := fun a b ↦ by
    simp only [u, v, inner_smul_right, abs_mul, abs_of_pos hr_pos,
      mul_lt_mul_iff_right₀ hr_pos, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  fin_cases i
  · change |⟪canonicalDual ℝ quadrantDualWitnessFinTwo 0, v⟫_ℝ| <
      |⟪canonicalDual ℝ quadrantDualWitnessFinTwo 0, u⟫_ℝ|
    rw [hcd0, hscale]; norm_num
  · change |⟪canonicalDual ℝ quadrantDualWitnessFinTwo 1, v⟫_ℝ| <
      |⟪canonicalDual ℝ quadrantDualWitnessFinTwo 1, u⟫_ℝ|
    rw [hcd1, hscale]; norm_num
  · change |⟪canonicalDual ℝ quadrantDualWitnessFinTwo 2, v⟫_ℝ| <
      |⟪canonicalDual ℝ quadrantDualWitnessFinTwo 2, u⟫_ℝ|
    rw [hcd2, hscale]; norm_num

/-- Non-orthogonal basis `((1, 0), (1, 1))` on `EuclideanSpace ℝ (Fin 2)`: a frame that is not
scalable yet admits a strictly positive solution `(2 / 3, 1 / 3)` to the Gram-squared system. -/
def nonOrthoPairFinTwo : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1, 1]

/-- `nonOrthoPairFinTwo` is a finite frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_nonOrthoPairFinTwo : IsFrame ℝ nonOrthoPairFinTwo := by
  refine ⟨(1 : ℝ) / 4, 4, by norm_num, by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_two, norm_sq_finTwo]
  simp only [nonOrthoPairFinTwo, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  constructor <;> nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0 - x 1), sq_nonneg (x 0),
    sq_nonneg (x 1)]

/-- `nonOrthoPairFinTwo` is not scalable (`Fintype.card (Fin 2) = 2` forces orthogonality). -/
theorem not_isScalable_nonOrthoPairFinTwo : ¬ IsScalable ℝ nonOrthoPairFinTwo := by
  rw [isScalable_iff_orthogonal_basis (by simp)]
  intro ⟨_, horth⟩
  have h01 := horth (by decide : (0 : Fin 2) ≠ 1)
  simp [nonOrthoPairFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two] at h01

/-- Sharpness witness for `isScalable_iff_exists_nonneg_gramSq_of_id_mem_span_rankOne`:
`nonOrthoPairFinTwo` admits strictly positive weights `(2 / 3, 1 / 3)` solving the Gram-squared
system even though it is not scalable. -/
theorem exists_pos_gramSq_nonOrthoPairFinTwo :
    ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧
      ∀ j : Fin 2, ∑ i : Fin 2, w i * ‖⟪nonOrthoPairFinTwo i, nonOrthoPairFinTwo j⟫_ℝ‖ ^ 2 =
        ‖nonOrthoPairFinTwo j‖ ^ 2 := by
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 / 3 else 1 / 3
  refine ⟨w, fun i ↦ by fin_cases i <;> norm_num [w], fun j ↦ ?_⟩
  rw [Fin.sum_univ_two]
  dsimp only [w]
  fin_cases j <;>
    simp [nonOrthoPairFinTwo, norm_sq_finTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two] <;>
    norm_num

/-- Non-scalable 3-vector frame `((1, 0), (2, 1), (2, -1))` on `EuclideanSpace ℝ (Fin 2)`
lying strictly inside the open double-cone `{ |y| < |x| }`. -/
def acuteTripleFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![2, 1]
  | 2 => WithLp.toLp 2 ![2, -1]

/-- `acuteTripleFinTwo` is a finite frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_acuteTripleFinTwo : IsFrame ℝ acuteTripleFinTwo := by
  refine ⟨1, 9, by norm_num, by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_three, norm_sq_finTwo]
  simp only [acuteTripleFinTwo, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `acuteTripleFinTwo` is not scalable by the 2D double-cone obstruction. -/
theorem not_isScalable_acuteTripleFinTwo : ¬ IsScalable ℝ acuteTripleFinTwo := by
  have hne : ∀ i, acuteTripleFinTwo i ≠ 0 := fun i hi ↦ by
    fin_cases i
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
      norm_num [acuteTripleFinTwo] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
      norm_num [acuteTripleFinTwo] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
      norm_num [acuteTripleFinTwo] at this
  rw [isScalable_iff_not_exists_orthonormalBasis_abs_inner_lt
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hne]
  push Not
  refine ⟨EuclideanSpace.basisFun (Fin 2) ℝ, fun i ↦ ?_⟩
  rw [EuclideanSpace.inner_basisFun_real, EuclideanSpace.inner_basisFun_real]
  fin_cases i <;> simp [acuteTripleFinTwo]

/-- Sharp complex Carathéodory witness: a 4-vector minimally scalable frame on
`EuclideanSpace ℂ (Fin 2)` attaining `Fintype.card (Fin 4) = 4 = finrank ℂ E ^ 2`. -/
def complexMaximalMinimalFinTwo : Fin 4 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1, 2]
  | 2 => WithLp.toLp 2 ![1, -1 + Complex.I]
  | 3 => WithLp.toLp 2 ![1, -1 - Complex.I]

/-- `complexMaximalMinimalFinTwo` is minimally scalable on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isMinimalScalable_complexMaximalMinimalFinTwo :
    IsMinimalScalable ℂ complexMaximalMinimalFinTwo := by
  rw [isMinimalScalable_iff_isStrictlyScalable_and_linearIndependent_rankOne]
  refine ⟨?_, ?_⟩
  · let c : Fin 4 → ℝ := ![Real.sqrt (5 / 8), Real.sqrt (1 / 8), Real.sqrt (1 / 8),
      Real.sqrt (1 / 8)]
    have hc0 : c 0 = Real.sqrt (5 / 8) := rfl
    have hc1 : c 1 = Real.sqrt (1 / 8) := rfl
    have hc2 : c 2 = Real.sqrt (1 / 8) := rfl
    have hc3 : c 3 = Real.sqrt (1 / 8) := rfl
    refine ⟨c, fun i ↦ by fin_cases i <;> exact Real.sqrt_pos.mpr (by norm_num), fun x ↦ ?_⟩
    rw [Fin.sum_univ_four, norm_sq_finTwo]
    dsimp only
    rw [hc0, hc1, hc2, hc3]
    have hsm : ∀ (r : ℝ) (_ : 0 ≤ r) (v : EuclideanSpace ℂ (Fin 2)),
        ‖⟪(Real.sqrt r : ℂ) • v, x⟫_ℂ‖ ^ 2 = r * ‖⟪v, x⟫_ℂ‖ ^ 2 := fun r hr v ↦ by
      rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg r), mul_pow, Real.sq_sqrt hr]
    change ‖⟪(Real.sqrt (5 / 8) : ℂ) • complexMaximalMinimalFinTwo 0, x⟫_ℂ‖ ^ 2 +
        ‖⟪(Real.sqrt (1 / 8) : ℂ) • complexMaximalMinimalFinTwo 1, x⟫_ℂ‖ ^ 2 +
        ‖⟪(Real.sqrt (1 / 8) : ℂ) • complexMaximalMinimalFinTwo 2, x⟫_ℂ‖ ^ 2 +
        ‖⟪(Real.sqrt (1 / 8) : ℂ) • complexMaximalMinimalFinTwo 3, x⟫_ℂ‖ ^ 2 =
      ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2
    rw [hsm (5 / 8) (by norm_num), hsm (1 / 8) (by norm_num),
      hsm (1 / 8) (by norm_num), hsm (1 / 8) (by norm_num)]
    simp [complexMaximalMinimalFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  · intro α hsum
    let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h00 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      ⟪e0, T e0⟫_ℂ) hsum
    have h11 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      ⟪e1, T e1⟫_ℂ) hsum
    have h01 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      ⟪e0, T e1⟫_ℂ) hsum
    simp only [zero_apply, inner_zero_right] at h00 h11 h01
    rw [sum_apply, Fin.sum_univ_four] at h00 h11 h01
    simp only [smul_apply, InnerProductSpace.rankOne_apply, inner_add_right, inner_smul_right,
      complexMaximalMinimalFinTwo, e0, e1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11 h01
    have h00_re := congrArg Complex.re h00
    have h11_re := congrArg Complex.re h11
    have h01_re := congrArg Complex.re h01
    have h01_im := congrArg Complex.im h01
    simp at h00_re h11_re h01_re h01_im
    ext i
    fin_cases i <;> simp <;> linarith

end Witnesses

end FiniteFrame
