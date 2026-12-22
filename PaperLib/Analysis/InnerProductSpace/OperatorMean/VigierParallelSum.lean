module

public import PaperLib.Analysis.InnerProductSpace.BlockPositivity
public import PaperLib.Analysis.InnerProductSpace.ParallelSum
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit

import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.RankOneNet

/-!
# Vigier's Monotone Convergence Theorem, Block Positivity, and the SOT Parallel Sum

This module develops operator-order quadratic bounds, strong-operator convergence, block-positivity
criteria, and the full-cone Anderson–Duffin parallel sum over an arbitrary `RCLike 𝕜` (`ℝ` or `ℂ`)
under standard Lean axioms, building on `PaperLib.Analysis.InnerProductSpace.ParallelSum` (and
`PowerOrder`):

* **Part A (Quadratic bounds)**:
  positive-operator Cauchy–Schwarz `sq_re_inner_le_re_inner_mul_of_nonneg`, quadratic norm control
  `norm_apply_sq_le_mul_re_inner_of_le_smul_one`, `opNorm_le_of_nonneg_of_re_inner_le`,
  `le_of_isSelfAdjoint_of_re_inner_le`, and `eq_of_isSelfAdjoint_of_re_inner_eq`.
* **Part B (Vigier's SOT convergence theorems)**:
  positivity and `2 × 2` block-positivity stability under pointwise strong limits
  (`nonneg_of_tendsto_pointwise`, `blockOp_nonneg_of_tendsto_pointwise`, alongside
  `isSelfAdjoint_of_tendsto_pointwise` and `le_of_tendsto_pointwise` from
  `PaperLib.Analysis.OperatorDilation.MonotoneLimit`), and unique Vigier SOT limits for
  monotone, antitone, and `𝓝[>] 0` nets (`exists_tendsto_pointwise_of_monotone`,
  `exists_tendsto_pointwise_of_antitone`, `exists_tendsto_pointwise_nhdsGT_of_monotoneOn`).
* **Part C (Block swap, non-strict Schur complement, and two-sided Loewner sandwich)**:
  block transposition `blockOp_swap_nonneg_iff`, non-strict Schur complement criteria
  (`blockOp_nonneg_iff_comp_ringInverse_comp_le_of_isStrictlyPositive_right` and `_left`), and
  the two-sided Loewner sandwich `neg_le_and_le_iff_blockOp_nonneg`.
* **Part D (Full-cone Anderson–Duffin SOT parallel sum)**:
  `ContinuousLinearMap.sotParallelSum` defined on the full positive cone as the `𝓝[>] 0` SOT
  limit of `(A_ε⁻¹ + B_ε⁻¹)⁻¹`, agreeing with `ContinuousLinearMap.parallelSum` on strictly
  positive operators (`sotParallelSum_eq_parallelSum`), with complete algebraic, variational,
  monotonicity, downward SOT continuity, superadditivity, rectangular transformer, and
  `EuclideanSpace ℂ (Fin 2)` non-vacuity API.

## References

* Mohammad Sababheh, Hamid Reza Moradi, *New Orders Among Hilbert Space Operators*,
  arXiv:2212.06382 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

/-! ### Part A: Positive-Operator Quadratic Bounds -/

section PositiveQuadraticBounds

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Cauchy–Schwarz inequality for positive operators.** If `0 ≤ B`, then
`(re ⟪B x, y⟫_𝕜) ^ 2 ≤ re ⟪B x, x⟫_𝕜 * re ⟪B y, y⟫_𝕜` for all `x, y : E`. -/
theorem sq_re_inner_le_re_inner_mul_of_nonneg {B : E →L[𝕜] E} (hB : 0 ≤ B) (x y : E) :
    (RCLike.re ⟪B x, y⟫_𝕜) ^ 2 ≤ RCLike.re ⟪B x, x⟫_𝕜 * RCLike.re ⟪B y, y⟫_𝕜 :=
  (nonneg_iff_isPositive.mp hB).re_inner_sq_le_mul x y

/-- If `0 ≤ B` and `re ⟪B y, y⟫_𝕜 ≤ C * ‖y‖ ^ 2` for all `y : E`, then
`‖B x‖ ^ 2 ≤ C * re ⟪B x, x⟫_𝕜` for every `x : E`. -/
theorem norm_apply_sq_le_mul_re_inner_of_le_smul_one {B : E →L[𝕜] E} (hB : 0 ≤ B) {C : ℝ}
    (hC : ∀ y : E, RCLike.re ⟪B y, y⟫_𝕜 ≤ C * ‖y‖ ^ 2) (x : E) :
    ‖B x‖ ^ 2 ≤ C * RCLike.re ⟪B x, x⟫_𝕜 :=
  (nonneg_iff_isPositive.mp hB).norm_apply_sq_le_mul_re_inner hC x

/-- If `0 ≤ B`, `0 ≤ C`, and `re ⟪B y, y⟫_𝕜 ≤ C * ‖y‖ ^ 2` for all `y : E`, then `‖B‖ ≤ C`. -/
theorem opNorm_le_of_nonneg_of_re_inner_le {B : E →L[𝕜] E} (hB : 0 ≤ B) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y : E, RCLike.re ⟪B y, y⟫_𝕜 ≤ C * ‖y‖ ^ 2) : ‖B‖ ≤ C :=
  (nonneg_iff_isPositive.mp hB).opNorm_le_of_re_inner_le hC0 hC

/-- If `S, T : E →L[𝕜] E` are self-adjoint and `re ⟪S x, x⟫_𝕜 ≤ re ⟪T x, x⟫_𝕜` for all `x`,
then `S ≤ T`. -/
theorem le_of_isSelfAdjoint_of_re_inner_le [CompleteSpace E] {S T : E →L[𝕜] E}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hle : ∀ x : E, RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜) : S ≤ T := by
  rw [le_def, isPositive_def']
  refine ⟨hT.sub hS, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub, sub_nonneg]
  exact hle x

/-- Two self-adjoint bounded operators with identical real quadratic forms are equal. -/
theorem eq_of_isSelfAdjoint_of_re_inner_eq [CompleteSpace E] {S T : E →L[𝕜] E}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (heq : ∀ x : E, RCLike.re ⟪S x, x⟫_𝕜 = RCLike.re ⟪T x, x⟫_𝕜) : S = T := by
  have hdiff_nn : 0 ≤ S - T := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨hS.sub hT, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub, heq x, sub_self]
  have hnorm : ‖S - T‖ ≤ 0 := opNorm_le_of_nonneg_of_re_inner_le hdiff_nn le_rfl fun y ↦ by
    rw [sub_apply, inner_sub_left, map_sub, heq y, sub_self, zero_mul]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

end PositiveQuadraticBounds

/-! ### Part B: Vigier's Monotone / Antitone SOT Convergence Theorems -/

section VigierSOT

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Pointwise (SOT) limits preserve operator nonnegativity (`0 ≤ ·`). -/
theorem nonneg_of_tendsto_pointwise {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → E →L[𝕜] E} {L : E →L[𝕜] E} (hA : ∀ᶠ i in l, 0 ≤ A i)
    (hlim : ∀ x : E, Filter.Tendsto (fun i ↦ A i x) l (nhds (L x))) : 0 ≤ L :=
  nonneg_iff_isPositive.mpr
    (isPositive_of_tendsto_pointwise (hA.mono fun _ hi ↦ nonneg_iff_isPositive.mp hi) hlim)

/-- Pointwise (SOT) limits preserve `2 × 2` block positivity
`0 ≤ blockOp (A i) ((C i)†) (C i) (B i)` without requiring strong convergence of `(C i)†`. -/
theorem blockOp_nonneg_of_tendsto_pointwise {ι E₁ E₂ : Type*} {l : Filter ι} [l.NeBot]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    {A : ι → E₁ →L[𝕜] E₁} {B : ι → E₂ →L[𝕜] E₂} {C : ι → E₁ →L[𝕜] E₂}
    {A₀ : E₁ →L[𝕜] E₁} {B₀ : E₂ →L[𝕜] E₂} {C₀ : E₁ →L[𝕜] E₂}
    (hblk : ∀ᶠ i in l, 0 ≤ blockOp (A i) ((C i)†) (C i) (B i))
    (hA : ∀ x : E₁, Filter.Tendsto (fun i ↦ A i x) l (nhds (A₀ x)))
    (hB : ∀ y : E₂, Filter.Tendsto (fun i ↦ B i y) l (nhds (B₀ y)))
    (hC : ∀ x : E₁, Filter.Tendsto (fun i ↦ C i x) l (nhds (C₀ x))) :
    0 ≤ blockOp A₀ (C₀†) C₀ B₀ := by
  have hA₀ : 0 ≤ A₀ :=
    nonneg_of_tendsto_pointwise (hblk.mono fun _ hi ↦ nonneg_left_of_blockOp_nonneg hi) hA
  have hB₀ : 0 ≤ B₀ :=
    nonneg_of_tendsto_pointwise (hblk.mono fun _ hi ↦ nonneg_right_of_blockOp_nonneg hi) hB
  refine (blockOp_nonneg_iff_norm_inner_sq_le hA₀ hB₀ C₀).mpr fun x y ↦ ?_
  have hlhs : Filter.Tendsto (fun i ↦ ‖⟪C i x, y⟫_𝕜‖ ^ 2) l (nhds (‖⟪C₀ x, y⟫_𝕜‖ ^ 2)) :=
    (((hC x).inner tendsto_const_nhds).norm).pow 2
  have hrhs : Filter.Tendsto (fun i ↦ RCLike.re ⟪A i x, x⟫_𝕜 * RCLike.re ⟪B i y, y⟫_𝕜) l
      (nhds (RCLike.re ⟪A₀ x, x⟫_𝕜 * RCLike.re ⟪B₀ y, y⟫_𝕜)) :=
    ((RCLike.continuous_re.continuousAt.tendsto.comp ((hA x).inner tendsto_const_nhds)).mul
      (RCLike.continuous_re.continuousAt.tendsto.comp ((hB y).inner tendsto_const_nhds)))
  refine le_of_tendsto_of_tendsto hlhs hrhs (hblk.mono fun i hi ↦ ?_)
  exact (blockOp_nonneg_iff_norm_inner_sq_le (nonneg_left_of_blockOp_nonneg hi)
    (nonneg_right_of_blockOp_nonneg hi) (C i)).mp hi x y

/-- **Vigier's theorem (monotone bounded-above case, unique SOT limit).** -/
theorem exists_tendsto_pointwise_of_monotone {ι : Type*} [Nonempty ι] [Preorder ι]
    [IsDirected ι (· ≤ ·)] {A : ι → E →L[𝕜] E} {B : E →L[𝕜] E}
    (hA : Monotone A) (hB : IsSelfAdjoint B) (hAB : ∀ i, A i ≤ B) :
    ∃! L : E →L[𝕜] E,
      IsSelfAdjoint L ∧ (∀ x : E, Filter.Tendsto (fun i ↦ A i x) Filter.atTop (nhds (L x))) ∧
        (∀ i, A i ≤ L) ∧ L ≤ B := by
  obtain ⟨L, hLsa, hLlim, hAL, hLB⟩ :=
    exists_sotLimit_of_monotone_bddAbove hB hA hAB
  refine ⟨L, ⟨hLsa, hLlim, hAL, hLB⟩, fun L' ⟨_, hL'lim, _, _⟩ ↦ ?_⟩
  ext x
  exact tendsto_nhds_unique (hL'lim x) (hLlim x)

/-- **Vigier's theorem (antitone bounded-below case, unique SOT limit).** -/
theorem exists_tendsto_pointwise_of_antitone {ι : Type*} [Nonempty ι] [Preorder ι]
    [IsDirected ι (· ≤ ·)] {A : ι → E →L[𝕜] E} {B : E →L[𝕜] E}
    (hA : Antitone A) (hB : IsSelfAdjoint B) (hBA : ∀ i, B ≤ A i) :
    ∃! L : E →L[𝕜] E,
      IsSelfAdjoint L ∧ (∀ x : E, Filter.Tendsto (fun i ↦ A i x) Filter.atTop (nhds (L x))) ∧
        (∀ i, L ≤ A i) ∧ B ≤ L := by
  obtain ⟨L, hLsa, hLlim, hLA, hBL⟩ :=
    exists_sotLimit_of_antitone_bddBelow hB hA hBA
  refine ⟨L, ⟨hLsa, hLlim, hLA, hBL⟩, fun L' ⟨_, hL'lim, _, _⟩ ↦ ?_⟩
  ext x
  exact tendsto_nhds_unique (hL'lim x) (hLlim x)

/-- **Right-hand `𝓝[>] 0` Vigier convergence theorem** for a family `f : ℝ → E →L[𝕜] E`
monotone on `(0, ∞)` and bounded below by a self-adjoint operator `B`. -/
theorem exists_tendsto_pointwise_nhdsGT_of_monotoneOn {f : ℝ → E →L[𝕜] E} {B : E →L[𝕜] E}
    (hf : MonotoneOn f (Set.Ioi 0)) (hB : IsSelfAdjoint B) (hBf : ∀ ε > 0, B ≤ f ε) :
    ∃! L : E →L[𝕜] E,
      IsSelfAdjoint L ∧
        (∀ x : E, Filter.Tendsto (fun ε ↦ f ε x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L x))) ∧
        (∀ ε > 0, B ≤ L ∧ L ≤ f ε) := by
  let ι := OrderDual {ε : ℝ // 0 < ε}
  have instNonempty : Nonempty ι := ⟨OrderDual.toDual ⟨1, one_pos⟩⟩
  have instDirected : IsDirected ι (· ≤ ·) := ⟨fun a b ↦ by
    refine ⟨OrderDual.toDual ⟨min (OrderDual.ofDual a).val (OrderDual.ofDual b).val,
      lt_min (OrderDual.ofDual a).property (OrderDual.ofDual b).property⟩, ?_, ?_⟩
    · exact show min (OrderDual.ofDual a).val (OrderDual.ofDual b).val ≤ (OrderDual.ofDual a).val
        from min_le_left _ _
    · exact show min (OrderDual.ofDual a).val (OrderDual.ofDual b).val ≤ (OrderDual.ofDual b).val
        from min_le_right _ _⟩
  let A : ι → E →L[𝕜] E := fun ε ↦ f (OrderDual.ofDual ε).val
  have hAanti : Antitone A := fun a b hab ↦
    hf (Set.mem_Ioi.mpr (OrderDual.ofDual b).property) (Set.mem_Ioi.mpr
        (OrderDual.ofDual a).property) hab
  have hBA : ∀ ε : ι, B ≤ A ε := fun ε ↦ hBf _ (OrderDual.ofDual ε).property
  obtain ⟨L, ⟨hLsa, hLlim, hLA, hBL⟩, _⟩ :=
    exists_tendsto_pointwise_of_antitone hAanti hB hBA
  have hLlim_gt : ∀ x : E,
      Filter.Tendsto (fun ε : ℝ ↦ f ε x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L x)) := by
    intro x
    rw [Filter.tendsto_def]
    intro s hs
    obtain ⟨ε₀, hε₀⟩ := Filter.eventually_atTop.mp (hLlim x hs)
    refine Filter.mem_of_superset (Ioc_mem_nhdsGT (OrderDual.ofDual ε₀).property) fun ε hε ↦ ?_
    exact hε₀ (OrderDual.toDual ⟨ε, hε.1⟩) hε.2
  refine ⟨L, ⟨hLsa, hLlim_gt, fun ε hε ↦ ⟨hBL, hLA (OrderDual.toDual ⟨ε, hε⟩)⟩⟩, ?_⟩
  rintro L' ⟨_, hL'lim, _⟩
  ext x
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hL'lim x) (hLlim_gt x)

end VigierSOT

/-! ### Part C: Block Swap, Non-Strict Schur Complement, and Two-Sided Loewner Sandwich -/

section BlockSwapSchurSandwich

variable {𝕜 E E₁ E₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]

/-- Transposing a `2 × 2` block operator preserves positivity in the Loewner order:
`0 ≤ blockOp A C (C†) B ↔ 0 ≤ blockOp B (C†) C A`. -/
theorem blockOp_swap_nonneg_iff (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₂) (C : E₂ →L[𝕜] E₁) :
    0 ≤ blockOp A C (C†) B ↔ 0 ≤ blockOp B (C†) C A := by
  have hswap (x : WithLp 2 (E₂ × E₁)) :
      RCLike.re ⟪x, blockOp B (C†) C A x⟫_𝕜 =
        RCLike.re ⟪WithLp.toLp 2 (x.snd, x.fst),
          blockOp A C (C†) B (WithLp.toLp 2 (x.snd, x.fst))⟫_𝕜 := by
    simp only [inner_blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_add]
    ring
  have hswap_sa : IsSelfAdjoint (blockOp A C (C†) B) ↔ IsSelfAdjoint (blockOp B (C†) C A) := by
    rw [isSelfAdjoint_blockOp_iff, isSelfAdjoint_blockOp_iff, adjoint_adjoint]
    tauto
  rw [nonneg_iff_isPositive, nonneg_iff_isPositive, isPositive_def', isPositive_def']
  refine ⟨fun ⟨hsa, hpos⟩ ↦ ⟨hswap_sa.mp hsa, fun x ↦ ?_⟩,
      fun ⟨hsa, hpos⟩ ↦ ⟨hswap_sa.mpr hsa, fun x ↦ ?_⟩⟩
  · rw [reApplyInnerSelf_apply, inner_re_symm, hswap]
    have hx := hpos (WithLp.toLp 2 (x.snd, x.fst))
    rwa [reApplyInnerSelf_apply, inner_re_symm] at hx
  · rw [reApplyInnerSelf_apply, inner_re_symm]
    have hx := hpos (WithLp.toLp 2 (x.snd, x.fst))
    rw [reApplyInnerSelf_apply, inner_re_symm, hswap] at hx
    exact hx

/-- Transposing a `2 × 2` block operator with lower-left `C` preserves Loewner positivity:
`0 ≤ blockOp A (C†) C B ↔ 0 ≤ blockOp B C (C†) A`. -/
theorem blockOp_adjoint_swap_nonneg_iff (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₂) (C : E₁ →L[𝕜] E₂) :
    0 ≤ blockOp A (C†) C B ↔ 0 ≤ blockOp B C (C†) A := by
  simpa only [adjoint_adjoint] using blockOp_swap_nonneg_iff A B (C†)

/-- Upper-left positivity from `0 ≤ blockOp A C (C†) B`. -/
theorem nonneg_left_of_blockOp_adjoint_nonneg {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂}
    {C : E₂ →L[𝕜] E₁} (h : 0 ≤ blockOp A C (C†) B) : 0 ≤ A :=
  nonneg_right_of_blockOp_nonneg ((blockOp_swap_nonneg_iff A B C).mp h)

/-- Lower-right positivity from `0 ≤ blockOp A C (C†) B`. -/
theorem nonneg_right_of_blockOp_adjoint_nonneg {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂}
    {C : E₂ →L[𝕜] E₁} (h : 0 ≤ blockOp A C (C†) B) : 0 ≤ B :=
  nonneg_left_of_blockOp_nonneg ((blockOp_swap_nonneg_iff A B C).mp h)

/-- Pointwise (SOT) limits preserve `0 ≤ blockOp (A i) (C i) ((C i)†) (B i)` without requiring
strong convergence of `(C i)†`. -/
theorem blockOp_adjoint_nonneg_of_tendsto_pointwise {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → E₁ →L[𝕜] E₁} {B : ι → E₂ →L[𝕜] E₂} {C : ι → E₂ →L[𝕜] E₁}
    {A₀ : E₁ →L[𝕜] E₁} {B₀ : E₂ →L[𝕜] E₂} {C₀ : E₂ →L[𝕜] E₁}
    (hblk : ∀ᶠ i in l, 0 ≤ blockOp (A i) (C i) ((C i)†) (B i))
    (hA : ∀ x : E₁, Filter.Tendsto (fun i ↦ A i x) l (nhds (A₀ x)))
    (hB : ∀ y : E₂, Filter.Tendsto (fun i ↦ B i y) l (nhds (B₀ y)))
    (hC : ∀ y : E₂, Filter.Tendsto (fun i ↦ C i y) l (nhds (C₀ y))) :
    0 ≤ blockOp A₀ C₀ (C₀†) B₀ := by
  rw [blockOp_swap_nonneg_iff]
  exact blockOp_nonneg_of_tendsto_pointwise
    (hblk.mono fun _ hi ↦ (blockOp_swap_nonneg_iff _ _ _).mp hi) hB hA hC

/-- **Non-strict Schur complement criterion (left block strictly positive):** if
`IsStrictlyPositive A`, then
`0 ≤ blockOp A C (C†) B ↔ IsSelfAdjoint B ∧ C† ∘L Ring.inverse A ∘L C ≤ B`. -/
theorem blockOp_nonneg_iff_comp_ringInverse_comp_le_of_isStrictlyPositive_left
    {A : E₁ →L[𝕜] E₁} (hA : IsStrictlyPositive A) (B : E₂ →L[𝕜] E₂) (C : E₂ →L[𝕜] E₁) :
    0 ≤ blockOp A C (C†) B ↔ IsSelfAdjoint B ∧ C† ∘L Ring.inverse A ∘L C ≤ B := by
  have hAsa : IsSelfAdjoint A := (nonneg_iff_isPositive.mp hA.nonneg).isSelfAdjoint
  have hAAinv : A ∘L Ring.inverse A = 1 := Ring.mul_inverse_cancel A hA.isUnit
  have hAinv_sa : IsSelfAdjoint (Ring.inverse A) :=
    (nonneg_iff_isPositive.mp (IsStrictlyPositive.ringInverse hA).nonneg).isSelfAdjoint
  set S : E₂ →L[𝕜] E₂ := opSchurComplement11 (Ring.inverse A) C (C†) B
  have hS_eq : S = B - C† ∘L Ring.inverse A ∘L C := rfl
  constructor
  · intro hblk
    have hBsa : IsSelfAdjoint B :=
      (isSelfAdjoint_blockOp_iff.mp (nonneg_iff_isPositive.mp hblk).isSelfAdjoint).2.1
    refine ⟨hBsa, ?_⟩
    rw [le_def, ← nonneg_iff_isPositive, ← hS_eq, nonneg_iff_isPositive, isPositive_def']
    have hSsa : IsSelfAdjoint S := by
      rw [isSelfAdjoint_iff', adjoint_opSchurComplement11, adjoint_adjoint, hAinv_sa.adjoint_eq,
        hBsa.adjoint_eq]
    refine ⟨hSsa, fun y ↦ ?_⟩
    let x : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (-Ring.inverse A (C y), y)
    have hsq := re_inner_blockOp_self_eq_add_opSchurComplement11 C B hAsa hAAinv x
    simp only [x, WithLp.toLp_fst, WithLp.toLp_snd, neg_add_cancel, map_zero, inner_zero_right,
      zero_add] at hsq
    have hx_nn : 0 ≤ RCLike.re ⟪x, blockOp A C (C†) B x⟫_𝕜 :=
      (nonneg_iff_isPositive.mp hblk).re_inner_nonneg_right x
    rw [hsq] at hx_nn
    rwa [reApplyInnerSelf_apply, inner_re_symm]
  · rintro ⟨hBsa, hschur⟩
    have hS_nn : 0 ≤ S := nonneg_iff_isPositive.mpr (le_def.mp hschur)
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨isSelfAdjoint_blockOp_iff.mpr ⟨hAsa, hBsa, (adjoint_adjoint C).symm⟩, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, inner_re_symm,
      re_inner_blockOp_self_eq_add_opSchurComplement11 C B hAsa hAAinv x]
    have h1 : 0 ≤ RCLike.re ⟪x.fst + Ring.inverse A (C x.snd),
        A (x.fst + Ring.inverse A (C x.snd))⟫_𝕜 :=
      (nonneg_iff_isPositive.mp hA.nonneg).re_inner_nonneg_right _
    have h2 : 0 ≤ RCLike.re ⟪x.snd, S x.snd⟫_𝕜 :=
      (nonneg_iff_isPositive.mp hS_nn).re_inner_nonneg_right _
    exact add_nonneg h1 h2

/-- **Non-strict Schur complement criterion (right block strictly positive):** if
`IsStrictlyPositive B`, then
`0 ≤ blockOp A C (C†) B ↔ IsSelfAdjoint A ∧ C ∘L Ring.inverse B ∘L C† ≤ A`. -/
theorem blockOp_nonneg_iff_comp_ringInverse_comp_le_of_isStrictlyPositive_right
    (A : E₁ →L[𝕜] E₁) {B : E₂ →L[𝕜] E₂} (hB : IsStrictlyPositive B) (C : E₂ →L[𝕜] E₁) :
    0 ≤ blockOp A C (C†) B ↔ IsSelfAdjoint A ∧ C ∘L Ring.inverse B ∘L C† ≤ A := by
  rw [blockOp_swap_nonneg_iff]
  simpa only [adjoint_adjoint] using
    blockOp_nonneg_iff_comp_ringInverse_comp_le_of_isStrictlyPositive_left hB A (C†)

private lemma two_mul_re_inner_blockOp_eq_add_sub {A X : E →L[𝕜] E}
    (hA : IsSelfAdjoint A) (hX : IsSelfAdjoint X) (u v : E) :
    RCLike.re ⟪u + v, (A + X) (u + v)⟫_𝕜 + RCLike.re ⟪u - v, (A - X) (u - v)⟫_𝕜 =
      2 * RCLike.re ⟪WithLp.toLp 2 (u, v), blockOp A X X A (WithLp.toLp 2 (u, v))⟫_𝕜 := by
  have hAu : RCLike.re ⟪v, A u⟫_𝕜 = RCLike.re ⟪u, A v⟫_𝕜 := by
    rw [← adjoint_inner_left A v u, hA.adjoint_eq, inner_re_symm]
  have hXu : RCLike.re ⟪v, X u⟫_𝕜 = RCLike.re ⟪u, X v⟫_𝕜 := by
    rw [← adjoint_inner_left X v u, hX.adjoint_eq, inner_re_symm]
  rw [inner_blockOp_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_add, map_sub, add_apply, sub_apply,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hAu, hXu]
  ring

/-- **Two-sided Loewner sandwich characterization:** for self-adjoint operators `A, X`,
`-A ≤ X ∧ X ≤ A ↔ 0 ≤ blockOp A X X A`. -/
theorem neg_le_and_le_iff_blockOp_nonneg {A X : E →L[𝕜] E}
    (hA : IsSelfAdjoint A) (hX : IsSelfAdjoint X) :
    (-A ≤ X ∧ X ≤ A) ↔ 0 ≤ blockOp A X X A := by
  have hblk_sa : IsSelfAdjoint (blockOp A X X A) :=
    isSelfAdjoint_blockOp_iff.mpr ⟨hA, hA, hX.adjoint_eq.symm⟩
  constructor
  · rintro ⟨hneg, hpos⟩
    have hadd : 0 ≤ A + X := by
      rw [le_def] at hneg
      simpa only [sub_neg_eq_add, add_comm, ← nonneg_iff_isPositive] using hneg
    have hsub : 0 ≤ A - X := nonneg_iff_isPositive.mpr (le_def.mp hpos)
    rw [nonneg_iff_isPositive, isPositive_def', and_iff_right hblk_sa]
    intro w
    rw [reApplyInnerSelf_apply, inner_re_symm]
    have hid := two_mul_re_inner_blockOp_eq_add_sub hA hX w.fst w.snd
    have hw : WithLp.toLp 2 (w.fst, w.snd) = w := rfl
    rw [hw] at hid
    have h1 : 0 ≤ RCLike.re ⟪w.fst + w.snd, (A + X) (w.fst + w.snd)⟫_𝕜 :=
      (nonneg_iff_isPositive.mp hadd).re_inner_nonneg_right _
    have h2 : 0 ≤ RCLike.re ⟪w.fst - w.snd, (A - X) (w.fst - w.snd)⟫_𝕜 :=
      (nonneg_iff_isPositive.mp hsub).re_inner_nonneg_right _
    linarith
  · intro hblk
    have hpos := nonneg_iff_isPositive.mp hblk
    have hscale (T : E →L[𝕜] E) (x : E) :
        RCLike.re ⟪x + x, T (x + x)⟫_𝕜 = 4 * RCLike.re ⟪x, T x⟫_𝕜 := by
      rw [show x + x = (2 : 𝕜) • x by rw [two_smul], map_smul, inner_smul_left, inner_smul_right,
        map_ofNat (starRingEnd 𝕜) 2, ← RCLike.ofReal_ofNat (K := 𝕜) 2, ← mul_assoc,
        ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
      ring
    have hadd_nn : 0 ≤ A + X := by
      rw [nonneg_iff_isPositive, isPositive_def']
      refine ⟨hA.add hX, fun x ↦ ?_⟩
      have hid := two_mul_re_inner_blockOp_eq_add_sub hA hX x x
      simp only [sub_self, map_zero, inner_zero_left, add_zero] at hid
      have hx2 := hpos.re_inner_nonneg_right (WithLp.toLp 2 (x, x))
      rw [reApplyInnerSelf_apply, inner_re_symm]; linarith [hscale (A + X) x]
    have hsub_nn : 0 ≤ A - X := by
      rw [nonneg_iff_isPositive, isPositive_def']
      refine ⟨hA.sub hX, fun x ↦ ?_⟩
      have hid := two_mul_re_inner_blockOp_eq_add_sub hA hX x (-x)
      simp only [add_neg_cancel, map_zero, inner_zero_left, zero_add, sub_neg_eq_add] at hid
      have hx2 := hpos.re_inner_nonneg_right (WithLp.toLp 2 (x, -x))
      rw [reApplyInnerSelf_apply, inner_re_symm]; linarith [hscale (A - X) x]
    refine ⟨?_, ?_⟩
    · rw [le_def, sub_neg_eq_add, add_comm]
      exact nonneg_iff_isPositive.mp hadd_nn
    · rw [le_def]
      exact nonneg_iff_isPositive.mp hsub_nn

end BlockSwapSchurSandwich

/-! ### Part D: Anderson–Duffin Parallel Sum -/

section SotParallelSum

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma add_ofReal_smul_one_le_add_ofReal_smul_one (A : E →L[𝕜] E) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) :
    A + (ε₁ : 𝕜) • (1 : E →L[𝕜] E) ≤ A + (ε₂ : 𝕜) • (1 : E →L[𝕜] E) := by
  rw [le_def, show (A + (ε₂ : 𝕜) • 1) - (A + (ε₁ : 𝕜) • 1) =
      ((ε₂ - ε₁ : ℝ) : 𝕜) • (1 : E →L[𝕜] E) by rw [RCLike.ofReal_sub, sub_smul]; abel]
  exact isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hε))

private lemma re_inner_ofReal_smul_left (c : ℝ) (T : E →L[𝕜] E) (x : E) :
    RCLike.re ⟪((c : 𝕜) • T) x, x⟫_𝕜 = c * RCLike.re ⟪T x, x⟫_𝕜 := by
  rw [smul_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]

/-- **Anderson–Duffin parallel sum** of two bounded positive operators `A, B : E →L[𝕜] E`
over `RCLike 𝕜`, defined on `0 ≤ A ∧ 0 ≤ B` as the `𝓝[>] (0 : ℝ)` strong-operator limit of
`((A + (ε : 𝕜) • 1)⁻¹ + (B + (ε : 𝕜) • 1)⁻¹)⁻¹` (and `0` outside the positive cone). -/
def sotParallelSum (A B : E →L[𝕜] E) : E →L[𝕜] E :=
  @ite _ (0 ≤ A ∧ 0 ≤ B) (Classical.propDecidable _)
    (Classical.epsilon fun L : E →L[𝕜] E ↦
      ∀ x : E, Filter.Tendsto
        (fun ε : ℝ ↦ Ring.inverse (Ring.inverse (A + (ε : 𝕜) • 1) +
          Ring.inverse (B + (ε : 𝕜) • 1)) x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (L x)))
    0

/-- Definitional equation for `sotParallelSum`. -/
theorem sotParallelSum_def (A B : E →L[𝕜] E) :
    sotParallelSum A B =
      @ite _ (0 ≤ A ∧ 0 ≤ B) (Classical.propDecidable _)
        (Classical.epsilon fun L : E →L[𝕜] E ↦
          ∀ x : E, Filter.Tendsto
            (fun ε : ℝ ↦ Ring.inverse (Ring.inverse (A + (ε : 𝕜) • 1) +
              Ring.inverse (B + (ε : 𝕜) • 1)) x)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (L x)))
        0 := by
  rw [sotParallelSum]

variable [CompleteSpace E]

private lemma isStrictlyPositive_ofReal_smul_one {ε : ℝ} (hε : 0 < ε) :
    IsStrictlyPositive ((ε : 𝕜) • (1 : E →L[𝕜] E)) := by
  have hpos := isPositive_one (𝕜 := 𝕜) (E := E) |>.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hε.le)
  refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hpos.isSelfAdjoint, ε, hε, fun x ↦ ?_⟩
  rw [smul_apply, one_apply_eq_self, inner_smul_right, RCLike.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma isStrictlyPositive_add_ofReal_smul_one {A : E →L[𝕜] E} (hA : 0 ≤ A) {ε : ℝ}
    (hε : 0 < ε) : IsStrictlyPositive (A + (ε : 𝕜) • (1 : E →L[𝕜] E)) :=
  isStrictlyPositive_nonneg_add hA (isStrictlyPositive_ofReal_smul_one hε)

private lemma comp_ringInverse_add_comp_eq_sub {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    A ∘L Ring.inverse (A + B) ∘L B = A - A ∘L Ring.inverse (A + B) ∘L A := by
  have hinv := Ring.inverse_mul_cancel (A + B) (isStrictlyPositive_add hA hB).isUnit
  rw [← mul_def, ← mul_def, ← mul_def, ← mul_def]
  calc A * (Ring.inverse (A + B) * B)
      = A * (Ring.inverse (A + B) * ((A + B) - A)) := by rw [add_sub_cancel_left]
    _ = A * (1 - Ring.inverse (A + B) * A) := by rw [mul_sub, hinv]
    _ = A - A * (Ring.inverse (A + B) * A) := by rw [mul_sub, mul_one]

private lemma ringInverse_add_ringInverse_inverse_eq_comp {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    Ring.inverse (Ring.inverse A + Ring.inverse B) = A ∘L Ring.inverse (A + B) ∘L B := by
  have hAB := isStrictlyPositive_add hA hB
  have hsum := isStrictlyPositive_add (IsStrictlyPositive.ringInverse hA)
    (IsStrictlyPositive.ringInverse hB)
  set P : E →L[𝕜] E := A ∘L Ring.inverse (A + B) ∘L B
  have hmul : (Ring.inverse A + Ring.inverse B) * P = 1 := by
    calc (Ring.inverse A + Ring.inverse B) * P
        = (Ring.inverse A * A + Ring.inverse B * A) * (Ring.inverse (A + B) * B) := by
            change (Ring.inverse A + Ring.inverse B) * (A * (Ring.inverse (A + B) * B)) = _
            rw [add_mul, add_mul, mul_assoc, mul_assoc]
      _ = (Ring.inverse B * B + Ring.inverse B * A) * (Ring.inverse (A + B) * B) := by
            rw [Ring.inverse_mul_cancel A hA.isUnit, Ring.inverse_mul_cancel B hB.isUnit]
      _ = Ring.inverse B * ((B + A) * Ring.inverse (A + B)) * B := by
            rw [← mul_add]; simp only [mul_assoc]
      _ = 1 := by
            rw [add_comm B A, Ring.mul_inverse_cancel (A + B) hAB.isUnit, mul_one,
              Ring.inverse_mul_cancel B hB.isUnit]
  set Q : E →L[𝕜] E := Ring.inverse A + Ring.inverse B
  calc Ring.inverse Q
      = (Ring.inverse Q * Q) * P := by rw [mul_assoc, hmul, mul_one]
    _ = P := by rw [Ring.inverse_mul_cancel Q hsum.isUnit, one_mul]

private lemma ringInverse_add_ringInverse_inverse_mono {A₁ A₂ B₁ B₂ : E →L[𝕜] E}
    (hA₁ : IsStrictlyPositive A₁) (hB₁ : IsStrictlyPositive B₁)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    Ring.inverse (Ring.inverse A₁ + Ring.inverse B₁) ≤
      Ring.inverse (Ring.inverse A₂ + Ring.inverse B₂) :=
  ringInverse_le_ringInverse
    (isStrictlyPositive_add (IsStrictlyPositive.ringInverse (isStrictlyPositive_of_le hA₁ hA))
      (IsStrictlyPositive.ringInverse (isStrictlyPositive_of_le hB₁ hB)))
    (add_le_add (ringInverse_le_ringInverse hA₁ hA) (ringInverse_le_ringInverse hB₁ hB))

private lemma ringInverse_add_ringInverse_inverse_le_left {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    Ring.inverse (Ring.inverse A + Ring.inverse B) ≤ A := by
  have hAinv := IsStrictlyPositive.ringInverse hA
  have hinv_inv : Ring.inverse (Ring.inverse A) = A := by
    calc Ring.inverse (Ring.inverse A)
        = (Ring.inverse (Ring.inverse A) * Ring.inverse A) * A := by
            rw [mul_assoc, Ring.inverse_mul_cancel A hA.isUnit, mul_one]
      _ = A := by rw [Ring.inverse_mul_cancel _ hAinv.isUnit, one_mul]
  simpa only [hinv_inv] using ringInverse_le_ringInverse hAinv
    (le_add_of_nonneg_right (IsStrictlyPositive.ringInverse hB).nonneg)

private lemma re_inner_ringInverse_add_ringInverse_inverse_eq {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) (x y z : E) (hxyz : y + z = x) :
    let P := Ring.inverse (Ring.inverse A + Ring.inverse B)
    let y₀ := Ring.inverse (A + B) (B x)
    RCLike.re ⟪A y, y⟫_𝕜 + RCLike.re ⟪B z, z⟫_𝕜 =
      RCLike.re ⟪P x, x⟫_𝕜 +
        (RCLike.re ⟪A (y - y₀), y - y₀⟫_𝕜 + RCLike.re ⟪B (y - y₀), y - y₀⟫_𝕜) := by
  intro P y₀
  set z₀ : E := Ring.inverse (A + B) (A x)
  set u : E := y - y₀
  have hAB := isStrictlyPositive_add hA hB
  have hAsa := (nonneg_iff_isPositive.mp hA.nonneg).isSelfAdjoint
  have hBsa := (nonneg_iff_isPositive.mp hB.nonneg).isSelfAdjoint
  have hyz₀ : y₀ + z₀ = x := by
    calc y₀ + z₀
        = Ring.inverse (A + B) ((A + B) x) := by rw [← map_add, add_comm (B x), add_apply]
      _ = (Ring.inverse (A + B) * (A + B)) x := rfl
      _ = x := by rw [Ring.inverse_mul_cancel (A + B) hAB.isUnit, one_apply_eq_self]
  have hy_eq : y = y₀ + u := by simp [u]
  have hz_eq : z = z₀ - u := by
    calc z = (y₀ + z₀) - y := by rw [hyz₀]; exact eq_sub_of_add_eq' hxyz
      _ = z₀ - u := by simp only [u]; abel
  have hAy₀ : A y₀ = P x := by
    rw [show P = A ∘L Ring.inverse (A + B) ∘L B from
      ringInverse_add_ringInverse_inverse_eq_comp hA hB]
    rfl
  have hBz₀ : B z₀ = P x := by
    have hP₂ : P = B ∘L Ring.inverse (A + B) ∘L A := by
      rw [show P = Ring.inverse (Ring.inverse B + Ring.inverse A) by simp only [P, add_comm],
        ringInverse_add_ringInverse_inverse_eq_comp hB hA, add_comm B A]
    rw [hP₂]; rfl
  have hAy : RCLike.re ⟪A (y₀ + u), y₀ + u⟫_𝕜 =
      RCLike.re ⟪A y₀, y₀⟫_𝕜 + 2 * RCLike.re ⟪u, A y₀⟫_𝕜 + RCLike.re ⟪A u, u⟫_𝕜 := by
    have h1 : RCLike.re ⟪A u, y₀⟫_𝕜 = RCLike.re ⟪u, A y₀⟫_𝕜 := by
      rw [← adjoint_inner_right A u y₀, hAsa.adjoint_eq]
    simp only [map_add, inner_add_left, inner_add_right, h1, inner_re_symm (A y₀) u]
    ring
  have hBz : RCLike.re ⟪B (z₀ - u), z₀ - u⟫_𝕜 =
      RCLike.re ⟪B z₀, z₀⟫_𝕜 - 2 * RCLike.re ⟪u, B z₀⟫_𝕜 + RCLike.re ⟪B u, u⟫_𝕜 := by
    have h1 : RCLike.re ⟪B u, z₀⟫_𝕜 = RCLike.re ⟪u, B z₀⟫_𝕜 := by
      rw [← adjoint_inner_right B u z₀, hBsa.adjoint_eq]
    simp only [map_sub, inner_sub_left, inner_sub_right, h1, inner_re_symm (B z₀) u]
    ring
  have hPsum : RCLike.re ⟪P x, y₀⟫_𝕜 + RCLike.re ⟪P x, z₀⟫_𝕜 = RCLike.re ⟪P x, x⟫_𝕜 := by
    rw [← map_add, ← inner_add_right, hyz₀]
  rw [hy_eq, hz_eq, hAy, hBz, hAy₀, hBz₀]
  linarith [hPsum]

private lemma sotParallelSum_spec {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    IsSelfAdjoint (sotParallelSum A B) ∧
      (∀ x : E, Filter.Tendsto
        (fun ε : ℝ ↦ Ring.inverse (Ring.inverse (A + (ε : 𝕜) • 1) +
          Ring.inverse (B + (ε : 𝕜) • 1)) x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (sotParallelSum A B x))) ∧
      (∀ ε : ℝ, 0 < ε → 0 ≤ sotParallelSum A B ∧
        sotParallelSum A B ≤ Ring.inverse (Ring.inverse (A + (ε : 𝕜) • 1) +
          Ring.inverse (B + (ε : 𝕜) • 1))) := by
  have hmono : MonotoneOn
      (fun ε : ℝ ↦ Ring.inverse (Ring.inverse (A + (ε : 𝕜) • 1) +
        Ring.inverse (B + (ε : 𝕜) • 1))) (Set.Ioi 0) := fun _ hε₁ _ _ hε ↦
    ringInverse_add_ringInverse_inverse_mono (isStrictlyPositive_add_ofReal_smul_one hA hε₁)
      (isStrictlyPositive_add_ofReal_smul_one hB hε₁)
      (add_ofReal_smul_one_le_add_ofReal_smul_one A hε)
      (add_ofReal_smul_one_le_add_ofReal_smul_one B hε)
  have hnonneg : ∀ ε : ℝ, 0 < ε →
      (0 : E →L[𝕜] E) ≤ Ring.inverse (Ring.inverse (A + (ε : 𝕜) • 1) +
        Ring.inverse (B + (ε : 𝕜) • 1)) := fun ε hε ↦
    (IsStrictlyPositive.ringInverse (isStrictlyPositive_add
      (IsStrictlyPositive.ringInverse (isStrictlyPositive_add_ofReal_smul_one hA hε))
      (IsStrictlyPositive.ringInverse (isStrictlyPositive_add_ofReal_smul_one hB hε)))).nonneg
  obtain ⟨L, ⟨hLsa, hLlim, hLbounds⟩, _⟩ :=
    exists_tendsto_pointwise_nhdsGT_of_monotoneOn hmono (IsSelfAdjoint.zero _) hnonneg
  let Q : (E →L[𝕜] E) → Prop := fun M ↦
    ∀ x : E, Filter.Tendsto
      (fun ε : ℝ ↦ Ring.inverse (Ring.inverse (A + (ε : 𝕜) • 1) +
        Ring.inverse (B + (ε : 𝕜) • 1)) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (M x))
  have heps : Q (Classical.epsilon Q) := Classical.epsilon_spec ⟨L, hLlim⟩
  have hpar_eq : sotParallelSum A B = L := by
    rw [sotParallelSum_def]
    split_ifs with h
    · ext x
      have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact tendsto_nhds_unique (heps x) (hLlim x)
    · exact (h ⟨hA, hB⟩).elim
  rw [hpar_eq]
  exact ⟨hLsa, hLlim, hLbounds⟩

omit [CompleteSpace E] in
/-- Outside the left positive cone, `sotParallelSum` vanishes by definition. -/
theorem sotParallelSum_of_not_nonneg_left {A : E →L[𝕜] E} (hA : ¬ 0 ≤ A) (B : E →L[𝕜] E) :
    sotParallelSum A B = 0 := by
  rw [sotParallelSum_def]
  split_ifs with h
  · exact (hA h.1).elim
  · rfl

omit [CompleteSpace E] in
/-- Outside the right positive cone, `sotParallelSum` vanishes by definition. -/
theorem sotParallelSum_of_not_nonneg_right (A : E →L[𝕜] E) {B : E →L[𝕜] E} (hB : ¬ 0 ≤ B) :
    sotParallelSum A B = 0 := by
  rw [sotParallelSum_def]
  split_ifs with h
  · exact (hB h.2).elim
  · rfl

/-- `sotParallelSum` is unconditionally nonnegative. -/
@[simp]
theorem sotParallelSum_nonneg (A B : E →L[𝕜] E) : 0 ≤ sotParallelSum A B := by
  by_cases h : 0 ≤ A ∧ 0 ≤ B
  · exact ((sotParallelSum_spec h.1 h.2).2.2 1 one_pos).1
  · rw [sotParallelSum_def]
    split_ifs
    exact le_rfl

/-- `sotParallelSum` is unconditionally self-adjoint. -/
theorem isSelfAdjoint_sotParallelSum (A B : E →L[𝕜] E) : IsSelfAdjoint (sotParallelSum A B) :=
  (nonneg_iff_isPositive.mp (sotParallelSum_nonneg A B)).isSelfAdjoint

/-- For `0 ≤ A` and `0 ≤ B`, the regularized parallel sums converge pointwise (SOT) to
`sotParallelSum A B` as `ε → 0⁺`. -/
theorem tendsto_sotParallelSum_nhdsGT {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) (x : E) :
    Filter.Tendsto
      (fun ε : ℝ ↦ Ring.inverse (Ring.inverse (A + (ε : 𝕜) • 1) +
        Ring.inverse (B + (ε : 𝕜) • 1)) x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sotParallelSum A B x)) :=
  (sotParallelSum_spec hA hB).2.1 x

/-- Commutativity of the parallel sum (`A : B = B : A`). -/
theorem sotParallelSum_comm (A B : E →L[𝕜] E) : sotParallelSum A B = sotParallelSum B A := by
  by_cases h : 0 ≤ A ∧ 0 ≤ B
  · ext x
    have h1 := tendsto_sotParallelSum_nhdsGT h.1 h.2 x
    have h2 := tendsto_sotParallelSum_nhdsGT h.2 h.1 x
    have heq :
        (fun ε : ℝ ↦ Ring.inverse (Ring.inverse (A + (ε : 𝕜) • 1) +
          Ring.inverse (B + (ε : 𝕜) • 1)) x) =
          (fun ε : ℝ ↦ Ring.inverse (Ring.inverse (B + (ε : 𝕜) • 1) +
            Ring.inverse (A + (ε : 𝕜) • 1)) x) :=
      funext fun ε ↦ by rw [add_comm (Ring.inverse (A + (ε : 𝕜) • 1))]
    rw [heq] at h1
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique h1 h2
  · rw [sotParallelSum_def, sotParallelSum_def]
    split_ifs with h₂
    · exact (h ⟨h₂.2, h₂.1⟩).elim
    · rfl

/-- Upper bound by the left summand: `0 ≤ A → 0 ≤ B → sotParallelSum A B ≤ A`. -/
theorem sotParallelSum_le_left {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    sotParallelSum A B ≤ A := by
  have hle : ∀ ε : ℝ, 0 < ε → sotParallelSum A B ≤ A + (ε : 𝕜) • (1 : E →L[𝕜] E) := fun ε hε ↦
    ((sotParallelSum_spec hA hB).2.2 ε hε).2.trans
      (ringInverse_add_ringInverse_inverse_le_left
        (isStrictlyPositive_add_ofReal_smul_one hA hε)
        (isStrictlyPositive_add_ofReal_smul_one hB hε))
  refine le_of_isSelfAdjoint_of_re_inner_le (isSelfAdjoint_sotParallelSum A B)
    (nonneg_iff_isPositive.mp hA).isSelfAdjoint fun x ↦ ?_
  have hbound : ∀ ε : ℝ, 0 < ε →
      RCLike.re ⟪sotParallelSum A B x, x⟫_𝕜 ≤ RCLike.re ⟪A x, x⟫_𝕜 + ε * ‖x‖ ^ 2 := fun ε hε ↦ by
    simpa only [add_apply, inner_add_left, map_add, re_inner_ofReal_smul_left,
      one_apply_eq_self, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      RCLike.ofReal_re] using re_inner_le_of_le (hle ε hε) x
  by_contra! hlt
  set δ : ℝ := RCLike.re ⟪sotParallelSum A B x, x⟫_𝕜 - RCLike.re ⟪A x, x⟫_𝕜
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hb := hbound (δ / (2 * (‖x‖ ^ 2 + 1))) (by positivity)
  have hmul : (δ / (2 * (‖x‖ ^ 2 + 1))) * ‖x‖ ^ 2 ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- Upper bound by the right summand: `0 ≤ A → 0 ≤ B → sotParallelSum A B ≤ B`. -/
theorem sotParallelSum_le_right {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    sotParallelSum A B ≤ B :=
  sotParallelSum_comm A B ▸ sotParallelSum_le_left hB hA

/-- Left zero absorption: `sotParallelSum 0 B = 0`. -/
@[simp]
theorem sotParallelSum_zero_left (B : E →L[𝕜] E) : sotParallelSum (0 : E →L[𝕜] E) B = 0 := by
  by_cases hB : 0 ≤ B
  · exact le_antisymm (sotParallelSum_le_left le_rfl hB) (sotParallelSum_nonneg 0 B)
  · exact sotParallelSum_of_not_nonneg_right 0 hB

/-- Right zero absorption: `sotParallelSum A 0 = 0`. -/
@[simp]
theorem sotParallelSum_zero_right (A : E →L[𝕜] E) : sotParallelSum A (0 : E →L[𝕜] E) = 0 :=
  (sotParallelSum_comm A 0).trans (sotParallelSum_zero_left A)

/-- For strictly positive operators `A, B`, `sotParallelSum A B = (A⁻¹ + B⁻¹)⁻¹`. -/
theorem sotParallelSum_eq_ringInverse_add_of_isStrictlyPositive {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    sotParallelSum A B = Ring.inverse (Ring.inverse A + Ring.inverse B) := by
  have htend_smul :
      Filter.Tendsto (fun ε : ℝ ↦ (ε : 𝕜) • (1 : E →L[𝕜] E))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : E →L[𝕜] E)) := by
    have hcont : Continuous (fun ε : ℝ ↦ (ε : 𝕜) • (1 : E →L[𝕜] E)) := by fun_prop
    simpa only [ContinuousAt, RCLike.ofReal_zero, zero_smul] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have htend_inv (T : E →L[𝕜] E) (hT : IsStrictlyPositive T) :
      Filter.Tendsto (fun ε : ℝ ↦ Ring.inverse (T + (ε : 𝕜) • (1 : E →L[𝕜] E)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Ring.inverse T)) := by
    have hcont : ContinuousAt Ring.inverse T := by
      simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt hT.isUnit.unit
    exact hcont.tendsto.comp (by simpa only [add_zero] using tendsto_const_nhds.add htend_smul)
  have hsum := isStrictlyPositive_add (IsStrictlyPositive.ringInverse hA)
    (IsStrictlyPositive.ringInverse hB)
  have hcont_sum : ContinuousAt Ring.inverse (Ring.inverse A + Ring.inverse B) := by
    simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt hsum.isUnit.unit
  have htend := hcont_sum.tendsto.comp ((htend_inv A hA).add (htend_inv B hB))
  ext x
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (tendsto_sotParallelSum_nhdsGT hA.nonneg hB.nonneg x)
    (((ContinuousLinearMap.apply 𝕜 E x).continuous.continuousAt.tendsto).comp htend)

/-- For strictly positive operators `A, B`, `sotParallelSum A B = A ∘L (A + B)⁻¹ ∘L B`. -/
theorem sotParallelSum_eq_comp_ringInverse_add_of_isStrictlyPositive {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    sotParallelSum A B = A ∘L Ring.inverse (A + B) ∘L B :=
  (sotParallelSum_eq_ringInverse_add_of_isStrictlyPositive hA hB).trans
    (ringInverse_add_ringInverse_inverse_eq_comp hA hB)

/-- For strictly positive operators `A, B`, `sotParallelSum A B` coincides with
`ContinuousLinearMap.parallelSum A B`. -/
theorem sotParallelSum_eq_parallelSum {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A)
    (hB : IsStrictlyPositive B) : sotParallelSum A B = parallelSum A B :=
  (sotParallelSum_eq_comp_ringInverse_add_of_isStrictlyPositive hA hB).trans
    (parallelSum_def A B).symm

/-- For strictly positive operators `A, B`, `sotParallelSum A B = A - A ∘L (A + B)⁻¹ ∘L A`. -/
theorem sotParallelSum_eq_sub_comp_ringInverse_comp_of_isStrictlyPositive {A B : E →L[𝕜] E}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    sotParallelSum A B = A - A ∘L Ring.inverse (A + B) ∘L A :=
  (sotParallelSum_eq_comp_ringInverse_add_of_isStrictlyPositive hA hB).trans
    (comp_ringInverse_add_comp_eq_sub hA hB)

/-- The parallel sum of two strictly positive operators is strictly positive. -/
theorem isStrictlyPositive_sotParallelSum {A B : E →L[𝕜] E} (hA : IsStrictlyPositive A)
    (hB : IsStrictlyPositive B) : IsStrictlyPositive (sotParallelSum A B) := by
  rw [sotParallelSum_eq_ringInverse_add_of_isStrictlyPositive hA hB]
  exact IsStrictlyPositive.ringInverse
    (isStrictlyPositive_add (IsStrictlyPositive.ringInverse hA) (IsStrictlyPositive.ringInverse hB))

/-- **Variational upper bound:** for `0 ≤ A`, `0 ≤ B`, and `y + z = x`,
`re ⟪sotParallelSum A B x, x⟫_𝕜 ≤ re ⟪A y, y⟫_𝕜 + re ⟪B z, z⟫_𝕜`. -/
theorem re_inner_sotParallelSum_le_add {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (x y z : E) (hxyz : y + z = x) :
    RCLike.re ⟪sotParallelSum A B x, x⟫_𝕜 ≤ RCLike.re ⟪A y, y⟫_𝕜 + RCLike.re ⟪B z, z⟫_𝕜 := by
  have h1 :
      Filter.Tendsto
        (fun ε : ℝ ↦ RCLike.re ⟪Ring.inverse (Ring.inverse (A + (ε : 𝕜) • 1) +
          Ring.inverse (B + (ε : 𝕜) • 1)) x, x⟫_𝕜)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (RCLike.re ⟪sotParallelSum A B x, x⟫_𝕜)) :=
    (RCLike.continuous_re.continuousAt.tendsto).comp
      ((tendsto_sotParallelSum_nhdsGT hA hB x).inner tendsto_const_nhds)
  have h2 :
      Filter.Tendsto
        (fun ε : ℝ ↦ RCLike.re ⟪A y, y⟫_𝕜 + RCLike.re ⟪B z, z⟫_𝕜 + ε * (‖y‖ ^ 2 + ‖z‖ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (RCLike.re ⟪A y, y⟫_𝕜 + RCLike.re ⟪B z, z⟫_𝕜)) := by
    have hcont : Continuous (fun ε : ℝ ↦
        RCLike.re ⟪A y, y⟫_𝕜 + RCLike.re ⟪B z, z⟫_𝕜 + ε * (‖y‖ ^ 2 + ‖z‖ ^ 2)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    simpa only [ContinuousAt, zero_mul, add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hev :
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        RCLike.re ⟪Ring.inverse (Ring.inverse (A + (ε : 𝕜) • 1) +
          Ring.inverse (B + (ε : 𝕜) • 1)) x, x⟫_𝕜 ≤
          RCLike.re ⟪A y, y⟫_𝕜 + RCLike.re ⟪B z, z⟫_𝕜 + ε * (‖y‖ ^ 2 + ‖z‖ ^ 2) := by
    refine Filter.mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_
    have hAε := isStrictlyPositive_add_ofReal_smul_one hA hε
    have hBε := isStrictlyPositive_add_ofReal_smul_one hB hε
    have hid := re_inner_ringInverse_add_ringInverse_inverse_eq hAε hBε x y z hxyz
    dsimp only at hid
    let y₀ : E := Ring.inverse (A + (ε : 𝕜) • 1 + (B + (ε : 𝕜) • 1)) ((B + (ε : 𝕜) • 1) x)
    have huA : 0 ≤ RCLike.re ⟪(A + (ε : 𝕜) • 1) (y - y₀), y - y₀⟫_𝕜 := by
      rw [inner_re_symm]; exact (nonneg_iff_isPositive.mp hAε.nonneg).re_inner_nonneg_right _
    have huB : 0 ≤ RCLike.re ⟪(B + (ε : 𝕜) • 1) (y - y₀), y - y₀⟫_𝕜 := by
      rw [inner_re_symm]; exact (nonneg_iff_isPositive.mp hBε.nonneg).re_inner_nonneg_right _
    have hA_exp : RCLike.re ⟪(A + (ε : 𝕜) • 1) y, y⟫_𝕜 = RCLike.re ⟪A y, y⟫_𝕜 + ε * ‖y‖ ^ 2 := by
      simp only [add_apply, inner_add_left, map_add, re_inner_ofReal_smul_left,
        one_apply_eq_self, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hB_exp : RCLike.re ⟪(B + (ε : 𝕜) • 1) z, z⟫_𝕜 = RCLike.re ⟪B z, z⟫_𝕜 + ε * ‖z‖ ^ 2 := by
      simp only [add_apply, inner_add_left, map_add, re_inner_ofReal_smul_left,
        one_apply_eq_self, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    dsimp only [y₀] at huA huB
    change RCLike.re _ ≤ RCLike.re ⟪A y, y⟫_𝕜 + RCLike.re ⟪B z, z⟫_𝕜 + ε * (‖y‖ ^ 2 + ‖z‖ ^ 2)
    rw [mul_add]
    linarith [hid, huA, huB, hA_exp, hB_exp]
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact le_of_tendsto_of_tendsto h1 h2 hev

/-- **Variational infimum characterization of the parallel sum:**
`re ⟪sotParallelSum A B x, x⟫_𝕜 = sInf {re ⟪A y, y⟫_𝕜 + re ⟪B z, z⟫_𝕜 | y + z = x}`. -/
theorem re_inner_sotParallelSum_eq_sInf {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) (x : E) :
    RCLike.re ⟪sotParallelSum A B x, x⟫_𝕜 =
      sInf {r : ℝ | ∃ y z : E, y + z = x ∧ r = RCLike.re ⟪A y, y⟫_𝕜 + RCLike.re ⟪B z, z⟫_𝕜} := by
  set S : Set ℝ :=
    {r : ℝ | ∃ y z : E, y + z = x ∧ r = RCLike.re ⟪A y, y⟫_𝕜 + RCLike.re ⟪B z, z⟫_𝕜}
  have hS_ne : S.Nonempty := ⟨_, x, 0, add_zero x, rfl⟩
  have hS_bdd : BddBelow S :=
    ⟨RCLike.re ⟪sotParallelSum A B x, x⟫_𝕜, fun _ ⟨y, z, hxyz, hr⟩ ↦
      hr ▸ re_inner_sotParallelSum_le_add hA hB x y z hxyz⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf hS_ne fun _ ⟨y, z, hxyz, hr⟩ ↦
      hr ▸ re_inner_sotParallelSum_le_add hA hB x y z hxyz
  have h1 :
      Filter.Tendsto
        (fun ε : ℝ ↦ RCLike.re ⟪Ring.inverse (Ring.inverse (A + (ε : 𝕜) • 1) +
          Ring.inverse (B + (ε : 𝕜) • 1)) x, x⟫_𝕜)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (RCLike.re ⟪sotParallelSum A B x, x⟫_𝕜)) :=
    (RCLike.continuous_re.continuousAt.tendsto).comp
      ((tendsto_sotParallelSum_nhdsGT hA hB x).inner tendsto_const_nhds)
  refine ge_of_tendsto h1 (Filter.mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
  set Aε : E →L[𝕜] E := A + (ε : 𝕜) • 1
  set Bε : E →L[𝕜] E := B + (ε : 𝕜) • 1
  have hAε := isStrictlyPositive_add_ofReal_smul_one hA hε
  have hBε := isStrictlyPositive_add_ofReal_smul_one hB hε
  have hABε := isStrictlyPositive_add hAε hBε
  set yε : E := Ring.inverse (Aε + Bε) (Bε x)
  set zε : E := Ring.inverse (Aε + Bε) (Aε x)
  have hyz : yε + zε = x := by
    calc yε + zε
        = Ring.inverse (Aε + Bε) ((Aε + Bε) x) := by
            rw [← map_add, add_comm (Bε x) (Aε x), ← add_apply]
      _ = (Ring.inverse (Aε + Bε) * (Aε + Bε)) x := rfl
      _ = x := by rw [Ring.inverse_mul_cancel (Aε + Bε) hABε.isUnit, one_apply_eq_self]
  have hid := re_inner_ringInverse_add_ringInverse_inverse_eq hAε hBε x yε zε hyz
  dsimp only at hid
  rw [sub_self, map_zero, map_zero, inner_zero_left, map_zero, add_zero, add_zero] at hid
  have hε_nn := (isStrictlyPositive_ofReal_smul_one (𝕜 := 𝕜) (E := E) hε).nonneg
  have hle_A := re_inner_le_of_le (le_add_of_nonneg_right hε_nn) yε (S := A)
  have hle_B := re_inner_le_of_le (le_add_of_nonneg_right hε_nn) zε (S := B)
  exact (csInf_le hS_bdd ⟨yε, zε, hyz, rfl⟩).trans (by linarith [hid, hle_A, hle_B])

/-- **Joint Loewner monotonicity of the parallel sum:**
if `0 ≤ A₁`, `0 ≤ B₁`, `A₁ ≤ A₂`, and `B₁ ≤ B₂`, then
`sotParallelSum A₁ B₁ ≤ sotParallelSum A₂ B₂`. -/
@[gcongr]
theorem sotParallelSum_mono {A₁ A₂ B₁ B₂ : E →L[𝕜] E} (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) : sotParallelSum A₁ B₁ ≤ sotParallelSum A₂ B₂ := by
  refine le_of_isSelfAdjoint_of_re_inner_le
    (isSelfAdjoint_sotParallelSum A₁ B₁) (isSelfAdjoint_sotParallelSum A₂ B₂) fun x ↦ ?_
  rw [re_inner_sotParallelSum_eq_sInf (hA₁.trans hA) (hB₁.trans hB) x]
  refine le_csInf ⟨_, x, 0, add_zero x, rfl⟩ fun _ ⟨y, z, hxyz, hr⟩ ↦
    hr ▸ (re_inner_sotParallelSum_le_add hA₁ hB₁ x y z hxyz).trans
      (add_le_add (re_inner_le_of_le hA y) (re_inner_le_of_le hB z))

/-- Positive `RCLike`-cast homogeneity of the parallel sum: for `0 ≤ c` and `0 ≤ A, B`,
`sotParallelSum ((c : 𝕜) • A) ((c : 𝕜) • B) = (c : 𝕜) • sotParallelSum A B`. -/
theorem sotParallelSum_smul_ofReal {c : ℝ} (hc : 0 ≤ c) {A B : E →L[𝕜] E}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    sotParallelSum ((c : 𝕜) • A) ((c : 𝕜) • B) = (c : 𝕜) • sotParallelSum A B := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  have hcA : 0 ≤ (c : 𝕜) • A := nonneg_iff_isPositive.mpr
    ((nonneg_iff_isPositive.mp hA).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hc))
  have hcB : 0 ≤ (c : 𝕜) • B := nonneg_iff_isPositive.mpr
    ((nonneg_iff_isPositive.mp hB).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hc))
  have hcP : 0 ≤ (c : 𝕜) • sotParallelSum A B := nonneg_iff_isPositive.mpr
    ((nonneg_iff_isPositive.mp (sotParallelSum_nonneg A B)).smul_of_nonneg
      (RCLike.ofReal_nonneg.mpr hc))
  refine eq_of_isSelfAdjoint_of_re_inner_eq (isSelfAdjoint_sotParallelSum _ _)
    (nonneg_iff_isPositive.mp hcP).isSelfAdjoint fun x ↦ le_antisymm ?_ ?_
  · rw [re_inner_ofReal_smul_left, ← inv_mul_le_iff₀ hcpos, re_inner_sotParallelSum_eq_sInf hA hB x]
    refine le_csInf ⟨_, x, 0, add_zero x, rfl⟩ fun _ ⟨y, z, hxyz, hr⟩ ↦ ?_
    rw [hr, inv_mul_le_iff₀ hcpos]
    have hle := re_inner_sotParallelSum_le_add hcA hcB x y z hxyz
    rwa [re_inner_ofReal_smul_left c A y, re_inner_ofReal_smul_left c B z, ← mul_add] at hle
  · rw [re_inner_sotParallelSum_eq_sInf hcA hcB x]
    refine le_csInf ⟨_, x, 0, add_zero x, rfl⟩ fun _ ⟨y, z, hxyz, hr⟩ ↦ ?_
    rw [hr, re_inner_ofReal_smul_left c A y, re_inner_ofReal_smul_left c B z, ← mul_add,
      re_inner_ofReal_smul_left]
    exact mul_le_mul_of_nonneg_left (re_inner_sotParallelSum_le_add hA hB x y z hxyz) hc

/-- Self parallel sum identity (cast-free): `0 ≤ A → (2 : 𝕜) • sotParallelSum A A = A`. -/
theorem sotParallelSum_self_ofReal {A : E →L[𝕜] E} (hA : 0 ≤ A) :
    (2 : 𝕜) • sotParallelSum A A = A := by
  have hP2 : 0 ≤ (2 : 𝕜) • sotParallelSum A A := by
    rw [← RCLike.ofReal_ofNat (K := 𝕜) 2]
    exact nonneg_iff_isPositive.mpr
      ((nonneg_iff_isPositive.mp (sotParallelSum_nonneg A A)).smul_of_nonneg
        (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2)))
  have hAsa := (nonneg_iff_isPositive.mp hA).isSelfAdjoint
  refine eq_of_isSelfAdjoint_of_re_inner_eq (nonneg_iff_isPositive.mp hP2).isSelfAdjoint hAsa
    fun x ↦ ?_
  rw [← RCLike.ofReal_ofNat (K := 𝕜) 2, re_inner_ofReal_smul_left]
  refine le_antisymm ?_ ?_
  · set c : ℝ := 2⁻¹
    have hhalf : (c : 𝕜) • x + (c : 𝕜) • x = x := by
      rw [← add_smul, ← RCLike.ofReal_add, show c + c = 1 by norm_num [c], RCLike.ofReal_one,
        one_smul]
    have hle := re_inner_sotParallelSum_le_add hA hA x ((c : 𝕜) • x) ((c : 𝕜) • x) hhalf
    have hq : RCLike.re ⟪A ((c : 𝕜) • x), (c : 𝕜) • x⟫_𝕜 = (4⁻¹ : ℝ) * RCLike.re ⟪A x, x⟫_𝕜 := by
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
        ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
      norm_num [c]
    rw [hq] at hle
    linarith
  · rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2), re_inner_sotParallelSum_eq_sInf hA hA x]
    refine le_csInf ⟨_, x, 0, add_zero x, rfl⟩ fun _ ⟨y, z, hxyz, hr⟩ ↦ ?_
    rw [hr, div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
    have hAyz : RCLike.re ⟪A z, y⟫_𝕜 = RCLike.re ⟪A y, z⟫_𝕜 := by
      rw [← adjoint_inner_right A z y, hAsa.adjoint_eq, inner_re_symm]
    have hid : RCLike.re ⟪A (y + z), y + z⟫_𝕜 + RCLike.re ⟪A (y - z), y - z⟫_𝕜 =
        2 * (RCLike.re ⟪A y, y⟫_𝕜 + RCLike.re ⟪A z, z⟫_𝕜) := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, hAyz]
      ring
    have hnn : 0 ≤ RCLike.re ⟪A (y - z), y - z⟫_𝕜 := by
      rw [inner_re_symm]; exact (nonneg_iff_isPositive.mp hA).re_inner_nonneg_right _
    rw [hxyz] at hid
    linarith

/-- **Superadditivity of the parallel sum:** for `0 ≤ A₁, A₂, B₁, B₂`,
`sotParallelSum A₁ B₁ + sotParallelSum A₂ B₂ ≤ sotParallelSum (A₁ + A₂) (B₁ + B₂)`. -/
theorem sotParallelSum_add_sotParallelSum_le {A₁ A₂ B₁ B₂ : E →L[𝕜] E}
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    sotParallelSum A₁ B₁ + sotParallelSum A₂ B₂ ≤ sotParallelSum (A₁ + A₂) (B₁ + B₂) := by
  refine le_of_isSelfAdjoint_of_re_inner_le
    ((isSelfAdjoint_sotParallelSum A₁ B₁).add (isSelfAdjoint_sotParallelSum A₂ B₂))
    (isSelfAdjoint_sotParallelSum (A₁ + A₂) (B₁ + B₂)) fun x ↦ ?_
  rw [re_inner_sotParallelSum_eq_sInf (add_nonneg hA₁ hA₂) (add_nonneg hB₁ hB₂) x]
  refine le_csInf ⟨_, x, 0, add_zero x, rfl⟩ fun _ ⟨y, z, hxyz, hr⟩ ↦ ?_
  rw [hr]
  have h1 := re_inner_sotParallelSum_le_add hA₁ hB₁ x y z hxyz
  have h2 := re_inner_sotParallelSum_le_add hA₂ hB₂ x y z hxyz
  simp only [add_apply, inner_add_left, map_add] at h1 h2 ⊢
  linarith

/-- **Rectangular transformer inequality for the parallel sum:**
for any `C : E₁ →L[𝕜] E` and `0 ≤ A, B`,
`C† ∘L sotParallelSum A B ∘L C ≤ sotParallelSum (C† ∘L A ∘L C) (C† ∘L B ∘L C)`. -/
theorem comp_sotParallelSum_comp_le {E₁ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁] {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (C : E₁ →L[𝕜] E) :
    C† ∘L sotParallelSum A B ∘L C ≤ sotParallelSum (C† ∘L A ∘L C) (C† ∘L B ∘L C) := by
  have hCAC : 0 ≤ C† ∘L A ∘L C := by
    simpa only [comp_zero, zero_comp] using conj_le_conj_of_le hA C
  have hCBC : 0 ≤ C† ∘L B ∘L C := by
    simpa only [comp_zero, zero_comp] using conj_le_conj_of_le hB C
  have hCPC_sa : IsSelfAdjoint (C† ∘L sotParallelSum A B ∘L C) := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint,
      (isSelfAdjoint_sotParallelSum A B).adjoint_eq, comp_assoc]
  refine le_of_isSelfAdjoint_of_re_inner_le hCPC_sa (isSelfAdjoint_sotParallelSum _ _) fun x ↦ ?_
  rw [re_inner_sotParallelSum_eq_sInf hCAC hCBC x]
  refine le_csInf ⟨_, x, 0, add_zero x, rfl⟩ fun _ ⟨y, z, hxyz, hr⟩ ↦ ?_
  rw [hr]
  simpa only [comp_apply, adjoint_inner_left] using
    re_inner_sotParallelSum_le_add hA hB (C x) (C y) (C z) (by rw [← map_add, hxyz])

/-- **Downward SOT continuity of the parallel sum:** if `(A i)` and `(B i)` are antitone
nets in `≥ 0` converging pointwise strongly to `A₀` and `B₀` with `A₀ ≤ A i` and `B₀ ≤ B i`,
then `sotParallelSum (A i) (B i) → sotParallelSum A₀ B₀` pointwise strongly. -/
theorem sotParallelSum_tendsto_pointwise_of_antitone {ι : Type*} [Nonempty ι] [Preorder ι]
    [IsDirected ι (· ≤ ·)] {A B : ι → E →L[𝕜] E} {A₀ B₀ : E →L[𝕜] E}
    (hAanti : Antitone A) (hBanti : Antitone B) (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀)
    (hAA₀ : ∀ i, A₀ ≤ A i) (hBB₀ : ∀ i, B₀ ≤ B i)
    (hAlim : ∀ x : E, Filter.Tendsto (fun i ↦ A i x) Filter.atTop (nhds (A₀ x)))
    (hBlim : ∀ x : E, Filter.Tendsto (fun i ↦ B i x) Filter.atTop (nhds (B₀ x))) (x : E) :
    Filter.Tendsto (fun i ↦ sotParallelSum (A i) (B i) x) Filter.atTop
      (nhds (sotParallelSum A₀ B₀ x)) := by
  have hAi : ∀ i, 0 ≤ A i := fun i ↦ hA₀.trans (hAA₀ i)
  have hBi : ∀ i, 0 ≤ B i := fun i ↦ hB₀.trans (hBB₀ i)
  obtain ⟨L, ⟨hLsa, hLlim, hLi, hP₀L⟩, _⟩ :=
    exists_tendsto_pointwise_of_antitone
      (fun _ j hij ↦ sotParallelSum_mono (hAi j) (hBi j) (hAanti hij) (hBanti hij))
      (isSelfAdjoint_sotParallelSum A₀ B₀)
      (fun i ↦ sotParallelSum_mono hA₀ hB₀ (hAA₀ i) (hBB₀ i))
  have hLP₀ : L ≤ sotParallelSum A₀ B₀ := by
    refine le_of_isSelfAdjoint_of_re_inner_le hLsa (isSelfAdjoint_sotParallelSum A₀ B₀) fun v ↦ ?_
    rw [re_inner_sotParallelSum_eq_sInf hA₀ hB₀ v]
    refine le_csInf ⟨_, v, 0, add_zero v, rfl⟩ fun _ ⟨y, z, hyz, hr⟩ ↦ ?_
    rw [hr]
    have hlim_rhs :
        Filter.Tendsto (fun i ↦ RCLike.re ⟪A i y, y⟫_𝕜 + RCLike.re ⟪B i z, z⟫_𝕜)
          Filter.atTop (nhds (RCLike.re ⟪A₀ y, y⟫_𝕜 + RCLike.re ⟪B₀ z, z⟫_𝕜)) :=
      ((RCLike.continuous_re.continuousAt.tendsto).comp
          ((hAlim y).inner tendsto_const_nhds)).add
        ((RCLike.continuous_re.continuousAt.tendsto).comp
          ((hBlim z).inner tendsto_const_nhds))
    refine ge_of_tendsto hlim_rhs (Filter.Eventually.of_forall fun i ↦ ?_)
    exact (re_inner_le_of_le (hLi i) v).trans
      (re_inner_sotParallelSum_le_add (hAi i) (hBi i) v y z hyz)
  rw [← le_antisymm hLP₀ hP₀L]
  exact hLlim x

section SotParallelSumRealAlgebra

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- Positive real homogeneity of the parallel sum:
for `0 ≤ c` and `0 ≤ A, B`, `sotParallelSum (c • A) (c • B) = c • sotParallelSum A B`. -/
theorem sotParallelSum_smul {c : ℝ} (hc : 0 ≤ c) {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    sotParallelSum (c • A) (c • B) = c • sotParallelSum A B := by
  have hsmul (T : E →L[𝕜] E) : c • T = (c : 𝕜) • T := by
    rw [← IsScalarTower.algebraMap_smul 𝕜 c T, RCLike.algebraMap_eq_ofReal]
  rw [hsmul A, hsmul B, hsmul (sotParallelSum A B)]
  exact sotParallelSum_smul_ofReal hc hA hB

/-- Self parallel sum identity: `0 ≤ A → sotParallelSum A A = (2⁻¹ : ℝ) • A`. -/
theorem sotParallelSum_self {A : E →L[𝕜] E} (hA : 0 ≤ A) :
    sotParallelSum A A = (2⁻¹ : ℝ) • A := by
  have h := congr_arg (fun T : E →L[𝕜] E ↦ ((2⁻¹ : ℝ) : 𝕜) • T) (sotParallelSum_self_ofReal hA)
  rw [smul_smul, ← RCLike.ofReal_ofNat (K := 𝕜) 2, ← RCLike.ofReal_mul, inv_mul_cancel₀ two_ne_zero,
    RCLike.ofReal_one, one_smul] at h
  rwa [← IsScalarTower.algebraMap_smul 𝕜 (2⁻¹ : ℝ) A, RCLike.algebraMap_eq_ofReal]

end SotParallelSumRealAlgebra

end SotParallelSum

section SotParallelSumWitnesses

private lemma rankOne_single_add_finTwo :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    InnerProductSpace.rankOne ℂ e₀ e₀ + InnerProductSpace.rankOne ℂ e₁ e₁ = 1 := by
  intro e₀ e₁
  ext x i
  simp only [add_apply, InnerProductSpace.rankOne_apply, one_apply_eq_self, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, e₀, e₁, EuclideanSpace.inner_single_left, map_one, one_mul,
    EuclideanSpace.single, PiLp.single_apply]
  fin_cases i <;> simp

private lemma rankOne_not_isUnit_of_orth {u w : EuclideanSpace ℂ (Fin 2)}
    (huw : ⟪u, w⟫_ℂ = 0) (hw : w ≠ 0) : ¬ IsUnit (InnerProductSpace.rankOne ℂ u u) := by
  intro hunit
  have hker : InnerProductSpace.rankOne ℂ u u w = 0 := by
    rw [InnerProductSpace.rankOne_apply, huw, zero_smul]
  have hw0 : w = 0 := by
    have h := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hunit) w
    simpa only [mul_apply_eq_comp, comp_apply, hker, map_zero, one_apply_eq_self] using h.symm
  exact hw hw0

private lemma single_one_ne_zero_finTwo :
    (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) ≠ 0 := fun h0 ↦
  one_ne_zero (α := ℂ) (by
    simpa using congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 1) h0)

private lemma single_zero_sub_one_ne_zero_finTwo :
    (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) - EuclideanSpace.single (1 : Fin 2) (1 : ℂ) :
      EuclideanSpace ℂ (Fin 2)) ≠ 0 := fun h0 ↦
  one_ne_zero (α := ℂ) (by
    simpa using congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 0) h0)

/-- **Concrete invertible non-scalar witness on `EuclideanSpace ℂ (Fin 2)`:**
for `A = diag(1, 4)` and `B = diag(4, 1)`, one has `IsStrictlyPositive A`,
`IsStrictlyPositive B`, `(2 : ℝ) • sotParallelSum A B = (8 / 5 : ℝ) • 1`, and
`A ∘L Ring.inverse (A + B) ∘L B = (4 / 5 : ℝ) • 1`. -/
theorem witness_sotParallelSum_diag_finTwo :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧
        A ∘L B = B ∘L A ∧ A ≠ B ∧
        (2 : ℝ) • sotParallelSum A B = (8 / 5 : ℝ) • 1 ∧
        A ∘L Ring.inverse (A + B) ∘L B = (4 / 5 : ℝ) • 1 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let P₀ := InnerProductSpace.rankOne ℂ e₀ e₀
  let P₁ := InnerProductSpace.rankOne ℂ e₁ e₁
  let A := P₀ + (4 : ℂ) • P₁
  let B := (4 : ℂ) • P₀ + P₁
  have hP₀_pos : 0 ≤ P₀ := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hP₁_pos : 0 ≤ P₁ := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₁)
  have hsum : P₀ + P₁ = 1 := rankOne_single_add_finTwo
  have h1 : IsStrictlyPositive (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩
  have hsmul3 (Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (hQ : 0 ≤ Q) :
      0 ≤ (3 : ℂ) • Q := by
    rw [← RCLike.ofReal_ofNat (K := ℂ) 3]
    exact nonneg_iff_isPositive.mpr
      ((nonneg_iff_isPositive.mp hQ).smul_of_nonneg (RCLike.ofReal_nonneg.mpr (by norm_num)))
  have hA : IsStrictlyPositive A := by
    rw [show A = 1 + (3 : ℂ) • P₁ by rw [← hsum]; ext x i; simp [A]; ring]
    exact isStrictlyPositive_add_nonneg h1 (hsmul3 P₁ hP₁_pos)
  have hB : IsStrictlyPositive B := by
    rw [show B = 1 + (3 : ℂ) • P₀ by rw [← hsum]; ext x i; simp [B]; ring]
    exact isStrictlyPositive_add_nonneg h1 (hsmul3 P₀ hP₀_pos)
  have hAB_mul : A * B = (4 : ℂ) • 1 := by
    ext x i; simp only [mul_apply_eq_comp, A, B, add_apply, smul_apply, P₀, P₁, e₀, e₁,
      InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, one_apply_eq_self, EuclideanSpace.single, PiLp.single_apply]
    fin_cases i <;> simp
  have hBA_mul : B * A = (4 : ℂ) • 1 := by
    ext x i; simp only [mul_apply_eq_comp, A, B, add_apply, smul_apply, P₀, P₁, e₀, e₁,
      InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, one_apply_eq_self, EuclideanSpace.single, PiLp.single_apply]
    fin_cases i <;> simp
  have hAB_ne : A ≠ B := fun heq ↦ by
    have h := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) (DFunLike.congr_fun heq e₀)
    simp only [A, B, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      P₀, P₁, e₀, e₁, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left,
      map_one, one_mul, EuclideanSpace.single, PiLp.single_apply] at h
    norm_num at h
  have hAB_add : A + B = (5 : ℂ) • 1 := by
    rw [← hsum, smul_add]; ext x i; simp [A, B]; ring
  have hAB_inv : Ring.inverse (A + B) = (5⁻¹ : ℂ) • 1 := by
    have hmul : (A + B) * ((5⁻¹ : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _)) = 1 := by
      rw [hAB_add, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (by norm_num), one_smul]
    calc Ring.inverse (A + B)
        = (Ring.inverse (A + B) * (A + B)) * ((5⁻¹ : ℂ) • 1) := by rw [mul_assoc, hmul, mul_one]
      _ = (5⁻¹ : ℂ) • 1 := by
            rw [Ring.inverse_mul_cancel _ (isStrictlyPositive_add hA hB).isUnit, one_mul]
  have hcomp : A ∘L Ring.inverse (A + B) ∘L B = (4 / 5 : ℝ) • 1 := by
    have hc : A ∘L Ring.inverse (A + B) ∘L B = (4 / 5 : ℂ) • 1 := by
      rw [hAB_inv, ← mul_def, ← mul_def, smul_mul_assoc, mul_smul_comm, one_mul, hAB_mul,
        smul_smul]; norm_num
    rw [hc, ← IsScalarTower.algebraMap_smul ℂ (4 / 5 : ℝ) 1, RCLike.algebraMap_eq_ofReal]; norm_num
  refine ⟨A, B, hA, hB, by rw [← mul_def, ← mul_def, hAB_mul, hBA_mul], hAB_ne, ?_, hcomp⟩
  rw [sotParallelSum_eq_comp_ringInverse_add_of_isStrictlyPositive hA hB, hcomp, smul_smul]
  norm_num

/-- **Concrete singular non-commuting zero-parallel-sum witness on `EuclideanSpace ℂ (Fin 2)`:**
two rank-1 projections `S = e₀ ⊗ e₀*` and `T = (e₀ + e₁) ⊗ (e₀ + e₁)*` satisfy
`0 ≤ S, 0 ≤ T`, `¬ IsUnit S`, `¬ IsUnit T`, `S ∘L T ≠ T ∘L S`, and `sotParallelSum S T = 0`. -/
theorem witness_sotParallelSum_singular_zero_finTwo :
    ∃ S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ S ∧ ¬ IsUnit S ∧ S ≠ 0 ∧
      0 ≤ T ∧ ¬ IsUnit T ∧ T ≠ 0 ∧
      S ∘L T ≠ T ∘L S ∧
      sotParallelSum S T = 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let v := e₀ + e₁
  let S := InnerProductSpace.rankOne ℂ e₀ e₀
  let T := InnerProductSpace.rankOne ℂ v v
  have hS_pos : 0 ≤ S := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hT_pos : 0 ≤ T := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self v)
  have hS_nu : ¬ IsUnit S := rankOne_not_isUnit_of_orth
    (by simp [e₀, EuclideanSpace.inner_single_left]) single_one_ne_zero_finTwo
  have hT_nu : ¬ IsUnit T := rankOne_not_isUnit_of_orth
    (by simp [v, e₀, e₁, inner_add_left, inner_sub_right, EuclideanSpace.inner_single_left])
    single_zero_sub_one_ne_zero_finTwo
  have hS_ne : S ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 0) (DFunLike.congr_fun h0 e₀)
    simp [S, e₀, InnerProductSpace.rankOne_apply] at h
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 0) (DFunLike.congr_fun h0 e₀)
    simp [T, v, e₀, e₁, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left] at h
  have hST_ne : S ∘L T ≠ T ∘L S := fun hcomm ↦ by
    have h := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 1) (DFunLike.congr_fun hcomm e₀)
    simp [S, T, v, e₀, e₁, comp_apply, InnerProductSpace.rankOne_apply,
      EuclideanSpace.inner_single_left] at h
  have hpar0 : sotParallelSum S T = 0 := by
    refine le_antisymm (le_of_isSelfAdjoint_of_re_inner_le (isSelfAdjoint_sotParallelSum S T)
      (IsSelfAdjoint.zero _) fun x ↦ ?_) (sotParallelSum_nonneg S T)
    let y : EuclideanSpace ℂ (Fin 2) := (x.ofLp 0 + x.ofLp 1) • e₁
    let z : EuclideanSpace ℂ (Fin 2) := (x.ofLp 0) • (e₀ - e₁)
    have hyz : y + z = x := by ext i; fin_cases i <;> simp [y, z, e₀, e₁]
    have hSy : S y = 0 := by
      simp [S, y, e₀, e₁, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
    have hTz : T z = 0 := by
      have hvz : ⟪v, z⟫_ℂ = 0 := by
        simp [v, z, e₀, e₁, inner_add_left, EuclideanSpace.inner_single_left]
      simp [T, InnerProductSpace.rankOne_apply, hvz]
    simpa [hSy, hTz] using re_inner_sotParallelSum_le_add hS_pos hT_pos x y z hyz
  exact ⟨S, T, hS_pos, hS_nu, hS_ne, hT_pos, hT_nu, hT_ne, hST_ne, hpar0⟩

/-- **Concrete singular non-commuting nonzero-parallel-sum witness on `EuclideanSpace ℂ (Fin 2)`:**
for `S = e₀ ⊗ e₀*` (singular) and `T = S + (e₀ + e₁) ⊗ (e₀ + e₁)*` (invertible),
`S` and `T` do not commute and satisfy `sotParallelSum S T = (2⁻¹ : ℝ) • S ≠ 0`. -/
theorem witness_sotParallelSum_singular_nonzero_finTwo :
    ∃ S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ S ∧ ¬ IsUnit S ∧ S ≠ 0 ∧
      IsStrictlyPositive T ∧
      S ∘L T ≠ T ∘L S ∧
      sotParallelSum S T = (2⁻¹ : ℝ) • S ∧ sotParallelSum S T ≠ 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let v := e₀ + e₁
  let S := InnerProductSpace.rankOne ℂ e₀ e₀
  let R := InnerProductSpace.rankOne ℂ v v
  let T := S + R
  have hS_pos : 0 ≤ S := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hR_pos : 0 ≤ R := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self v)
  have hT_pos : 0 ≤ T := add_nonneg hS_pos hR_pos
  have hS_nu : ¬ IsUnit S := rankOne_not_isUnit_of_orth
    (by simp [e₀, EuclideanSpace.inner_single_left]) single_one_ne_zero_finTwo
  have hS_ne : S ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 0) (DFunLike.congr_fun h0 e₀)
    simp [S, e₀, InnerProductSpace.rankOne_apply] at h
  have hS_re (w : EuclideanSpace ℂ (Fin 2)) : RCLike.re ⟪S w, w⟫_ℂ = ‖w.ofLp 0‖ ^ 2 := by
    have hSw : ⟪S w, w⟫_ℂ = starRingEnd ℂ (w.ofLp 0) * w.ofLp 0 := by
      simp [S, e₀, InnerProductSpace.rankOne_apply, inner_smul_left,
        EuclideanSpace.inner_single_left]
    rw [hSw, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hT_strict : IsStrictlyPositive T := by
    refine isStrictlyPositive_iff_exists_coercive.mpr
      ⟨(nonneg_iff_isPositive.mp hT_pos).isSelfAdjoint, 3⁻¹, by norm_num, fun x ↦ ?_⟩
    have hnorm : ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hRx : RCLike.re ⟪R x, x⟫_ℂ = ‖x.ofLp 0 + x.ofLp 1‖ ^ 2 := by
      have hvx : ⟪v, x⟫_ℂ = x.ofLp 0 + x.ofLp 1 := by
        simp [v, e₀, e₁, inner_add_left, EuclideanSpace.inner_single_left]
      have hR : ⟪R x, x⟫_ℂ = starRingEnd ℂ (x.ofLp 0 + x.ofLp 1) * (x.ofLp 0 + x.ofLp 1) := by
        rw [InnerProductSpace.rankOne_apply, inner_smul_left, hvx]
      rw [hR, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hinner : RCLike.re ⟪x, T x⟫_ℂ = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 0 + x.ofLp 1‖ ^ 2 := by
      rw [inner_re_symm, add_apply, inner_add_left, map_add, hS_re x, hRx]
    have htri : ‖x.ofLp 1‖ ^ 2 ≤ 2 * ‖x.ofLp 0 + x.ofLp 1‖ ^ 2 + 2 * ‖x.ofLp 0‖ ^ 2 := by
      have h1 : ‖x.ofLp 1‖ ≤ ‖x.ofLp 0 + x.ofLp 1‖ + ‖x.ofLp 0‖ := by
        simpa using norm_sub_le (x.ofLp 0 + x.ofLp 1) (x.ofLp 0)
      nlinarith [sq_nonneg (‖x.ofLp 0 + x.ofLp 1‖ - ‖x.ofLp 0‖), norm_nonneg (x.ofLp 1)]
    rw [hnorm, hinner]; nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 0 + x.ofLp 1‖]
  have hST_ne : S ∘L T ≠ T ∘L S := fun hcomm ↦ by
    have h := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 1) (DFunLike.congr_fun hcomm e₀)
    simp [T, S, R, v, e₀, e₁, comp_apply, add_apply, InnerProductSpace.rankOne_apply,
      EuclideanSpace.inner_single_left] at h
  have hST_ge : (2⁻¹ : ℝ) • S ≤ sotParallelSum S T := by
    rw [← sotParallelSum_self hS_pos]
    exact sotParallelSum_mono hS_pos hS_pos le_rfl (le_add_of_nonneg_right hR_pos)
  have hST_le : sotParallelSum S T ≤ (2⁻¹ : ℝ) • S := by
    have hS2_sa : IsSelfAdjoint ((2⁻¹ : ℝ) • S) := by
      rw [← IsScalarTower.algebraMap_smul ℂ (2⁻¹ : ℝ) S, RCLike.algebraMap_eq_ofReal]
      exact ((nonneg_iff_isPositive.mp hS_pos).smul_of_nonneg
        (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))).isSelfAdjoint
    refine le_of_isSelfAdjoint_of_re_inner_le (isSelfAdjoint_sotParallelSum S T) hS2_sa fun x ↦ ?_
    let z : EuclideanSpace ℂ (Fin 2) := ((2⁻¹ : ℝ) : ℂ) • x.ofLp 0 • (e₀ - e₁)
    let y : EuclideanSpace ℂ (Fin 2) := x - z
    have hRz : R z = 0 := by
      have hvz : ⟪v, z⟫_ℂ = 0 := by
        simp [v, z, e₀, e₁, inner_add_left, EuclideanSpace.inner_single_left]
      simp [R, InnerProductSpace.rankOne_apply, hvz]
    have hy0 : y.ofLp 0 = ((2⁻¹ : ℝ) : ℂ) * x.ofLp 0 := by simp [y, z, e₀, e₁]; ring
    have hz0 : z.ofLp 0 = ((2⁻¹ : ℝ) : ℂ) * x.ofLp 0 := by simp [z, e₀, e₁]
    have hyS : RCLike.re ⟪S y, y⟫_ℂ = (4⁻¹ : ℝ) * ‖x.ofLp 0‖ ^ 2 := by
      rw [hS_re y, hy0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; ring
    have hzT : RCLike.re ⟪T z, z⟫_ℂ = (4⁻¹ : ℝ) * ‖x.ofLp 0‖ ^ 2 := by
      rw [show T z = S z by simp [T, hRz], hS_re z, hz0, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]; ring
    have hle := re_inner_sotParallelSum_le_add hS_pos hT_pos x y z (sub_add_cancel x z)
    have hrhs : RCLike.re ⟪((2⁻¹ : ℝ) • S) x, x⟫_ℂ = (2⁻¹ : ℝ) * ‖x.ofLp 0‖ ^ 2 := by
      rw [← IsScalarTower.algebraMap_smul ℂ (2⁻¹ : ℝ) S, RCLike.algebraMap_eq_ofReal,
        re_inner_ofReal_smul_left, hS_re x]
    linarith [hyS, hzT, hle, hrhs]
  have hpar_eq : sotParallelSum S T = (2⁻¹ : ℝ) • S := le_antisymm hST_le hST_ge
  refine ⟨S, T, hS_pos, hS_nu, hS_ne, hT_strict, hST_ne, hpar_eq, fun h0 ↦ hS_ne ?_⟩
  rw [hpar_eq] at h0
  simpa [smul_smul, smul_zero] using
    congr_arg (fun Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] _ ↦ (2 : ℝ) • Q) h0

end SotParallelSumWitnesses

end ContinuousLinearMap
