module

public import PaperLib.Analysis.InnerProductSpace.MaximalNumericalRange
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Stampfli Convexity, Scalar Center, and Constrained Orthogonal-Pair Distance

For a continuous linear operator `T : H →L[ℂ] H` on a complex normed inner product space `H`, this
module develops Stampfli's single-operator maximal numerical range `T.maximalNumericalRange`
($W_0(T) \subseteq \mathbb{C}$), proves its convexity without assuming completeness of `H`,
constructs Stampfli's unique scalar center `T.scalarCenter` minimizing `z ↦ ‖T - z • id‖` on any
nontrivial space, establishes Stampfli's Birkhoff–James zero-in-$W_0(T)$ characterization and the
Bhatia–Šemrl asymptotic sequence theorem, and proves the Apostol–Fialkow–Herrero–Voiculescu /
Li–Mehta–Rodman constrained orthogonal-pair formula for `‖T - T.scalarCenter • id‖` when
`1 < Module.rank ℂ H`, all proved under standard Lean axioms.

## Main declarations

- `ContinuousLinearMap.maximalNumericalRange`,
  `ContinuousLinearMap.mem_jointMaximalNumericalRange_unique_iff`,
  `ContinuousLinearMap.isCompact_maximalNumericalRange`,
  `ContinuousLinearMap.maximalNumericalRange_nonempty`,
  `ContinuousLinearMap.exists_maximalNumericalRange_sub_smul_id_ne`: single-operator maximal
  numerical range $W_0(T)$, singleton-index identification with `jointMaximalNumericalRange`,
  compactness, nonemptiness, and failure of naive shift covariance.
- `ContinuousLinearMap.convex_maximalNumericalRange`,
  `ContinuousLinearMap.convex_jointMaximalNumericalRange_of_subsingleton`,
  `ContinuousLinearMap.convex_normAttainingNumericalRange_of_subsingleton`: Stampfli's convexity
  theorem for $W_0(T)$ (without completeness) and subsingleton-index corollaries.
- `ContinuousLinearMap.two_mul_norm_sq_add_le_norm_add_smul_id_sq`,
  `ContinuousLinearMap.existsUnique_norm_sub_smul_id_le`,
  `ContinuousLinearMap.scalarCenter`, `ContinuousLinearMap.scalarCenter_spec`,
  `ContinuousLinearMap.eq_scalarCenter_of_forall_norm_le`,
  `ContinuousLinearMap.norm_sub_scalarCenter_eq_ciInf`: operator-norm uniform convexity along
  scalar shifts and Stampfli's unique scalar center.
- `ContinuousLinearMap.forall_norm_le_sub_smul_id_iff_zero_mem_maximalNumericalRange`,
  `ContinuousLinearMap.zero_mem_maximalNumericalRange_sub_scalarCenter`,
  `ContinuousLinearMap.exists_unit_seq_tendsto_scalarCenter`: Stampfli's Birkhoff–James criterion
  and Bhatia–Šemrl's centered norm-maximizing sequence.
- `ContinuousLinearMap.bddAbove_orthogPairNormSet`,
  `ContinuousLinearMap.orthogPairNormSet_nonempty_iff`,
  `ContinuousLinearMap.orthogPairNormSet_nonempty`,
  `ContinuousLinearMap.orthogPairNormSet_eq_empty_of_rank_le_one`,
  `ContinuousLinearMap.orthogPairNormSet_eq_empty_of_finrank_eq_one`,
  `ContinuousLinearMap.orthogPairNormSet_eq_empty_complex`,
  `ContinuousLinearMap.norm_sub_scalarCenter_eq_sSup_orthog`,
  `ContinuousLinearMap.ciInf_norm_sub_smul_id_eq_sSup_orthog`: constrained orthogonal-pair
  supremum formula for the distance to scalars and rank-one emptiness sharpness.

## References

* Priyanka Grover, Sushil Singla, *A distance formula for tuples of operators*, arXiv:2206.01503
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate Pointwise

namespace ContinuousLinearMap

/-! ### Single-Operator Maximal Numerical Range and Singleton-Tuple Identification -/

section BasicProperties

variable {ι H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private noncomputable def unitVec (x : H) : H := ((‖x‖ : ℂ)⁻¹) • x

private lemma norm_unitVec {x : H} (hx : x ≠ 0) : ‖unitVec x‖ = 1 := by
  dsimp only [unitVec]
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Stampfli's single-operator *maximal numerical range* `W₀(T) ⊆ ℂ` of `T : H →L[ℂ] H`, defined
as the set of limits `lim ⟪u n, T (u n)⟫_ℂ` along unit sequences `u : ℕ → H` satisfying
`‖T (u n)‖ → ‖T‖`. -/
def maximalNumericalRange (T : H →L[ℂ] H) : Set ℂ :=
  {z : ℂ | ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
    Tendsto (fun n ↦ ‖T (u n)‖) atTop (𝓝 ‖T‖) ∧
    Tendsto (fun n ↦ ⟪u n, T (u n)⟫_ℂ) atTop (𝓝 z)}

theorem maximalNumericalRange_def (T : H →L[ℂ] H) :
    T.maximalNumericalRange = {z : ℂ | ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
      Tendsto (fun n ↦ ‖T (u n)‖) atTop (𝓝 ‖T‖) ∧
      Tendsto (fun n ↦ ⟪u n, T (u n)⟫_ℂ) atTop (𝓝 z)} := by rfl

theorem mem_maximalNumericalRange_iff {T : H →L[ℂ] H} {z : ℂ} :
    z ∈ T.maximalNumericalRange ↔ ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
      Tendsto (fun n ↦ ‖T (u n)‖) atTop (𝓝 ‖T‖) ∧
      Tendsto (fun n ↦ ⟪u n, T (u n)⟫_ℂ) atTop (𝓝 z) := by rfl

/-- Over a `[Unique ι]` index type, `columnOp (fun _ : ι ↦ T)` has pointwise norm `‖T x‖`. -/
theorem norm_columnOp_unique_apply [Unique ι] (T : H →L[ℂ] H) (x : H) :
    ‖columnOp (fun _ : ι ↦ T) x‖ = ‖T x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_columnOp_apply_sq, Fintype.sum_unique]

/-- Over a `[Unique ι]` index type, `‖columnOp (fun _ : ι ↦ T)‖ = ‖T‖`. -/
theorem norm_columnOp_unique [Unique ι] (T : H →L[ℂ] H) :
    ‖columnOp (fun _ : ι ↦ T)‖ = ‖T‖ :=
  le_antisymm
    (opNorm_le_bound _ (norm_nonneg T) fun x ↦ by
      rw [norm_columnOp_unique_apply]; exact T.le_opNorm x)
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      simpa [norm_columnOp_unique_apply] using (columnOp (fun _ : ι ↦ T)).le_opNorm x)

/-- Over `[Unique ι]`, `w ∈ jointMaximalNumericalRange (fun _ : ι ↦ T)` iff
`w default ∈ T.maximalNumericalRange`. -/
theorem mem_jointMaximalNumericalRange_unique_iff [Unique ι] {T : H →L[ℂ] H}
    {w : EuclideanSpace ℂ ι} :
    w ∈ jointMaximalNumericalRange (fun _ : ι ↦ T) ↔ w default ∈ T.maximalNumericalRange := by
  simp only [mem_jointMaximalNumericalRange_iff, mem_maximalNumericalRange_iff,
    norm_columnOp_unique_apply, norm_columnOp_unique, Unique.forall_iff]

/-- Inclusion `T.maximalNumericalRange ⊆ closure T.numericalRange`. -/
theorem maximalNumericalRange_subset_closure_numericalRange (T : H →L[ℂ] H) :
    T.maximalNumericalRange ⊆ closure T.numericalRange := fun _ ⟨_, hu, _, hz⟩ ↦
  mem_closure_of_tendsto hz <|
    Filter.Eventually.of_forall fun n ↦ T.inner_apply_self_mem_numericalRange (hu n)

/-- Inclusion `T.maximalNumericalRange ⊆ Metric.closedBall 0 ‖T‖`. -/
theorem maximalNumericalRange_subset_closedBall (T : H →L[ℂ] H) :
    T.maximalNumericalRange ⊆ Metric.closedBall 0 ‖T‖ :=
  T.maximalNumericalRange_subset_closure_numericalRange.trans
    (closure_minimal T.numericalRange_subset_closedBall Metric.isClosed_closedBall)

/-- `T.maximalNumericalRange` is closed in `ℂ`. -/
theorem isClosed_maximalNumericalRange (T : H →L[ℂ] H) : IsClosed T.maximalNumericalRange := by
  let f : ℂ → EuclideanSpace ℂ Unit := fun z ↦
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Unit ↦ ℂ)).symm (fun _ ↦ z)
  have hf_cont : Continuous f :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Unit ↦ ℂ)).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_id)
  have hpre : T.maximalNumericalRange = f ⁻¹' jointMaximalNumericalRange (fun _ : Unit ↦ T) := by
    ext z; exact (mem_jointMaximalNumericalRange_unique_iff (ι := Unit) (T := T) (w := f z)).symm
  rw [hpre]
  exact (isClosed_jointMaximalNumericalRange (fun _ : Unit ↦ T)).preimage hf_cont

/-- `T.maximalNumericalRange` is metrically bounded. -/
theorem isBounded_maximalNumericalRange (T : H →L[ℂ] H) :
    Bornology.IsBounded T.maximalNumericalRange :=
  Metric.isBounded_closedBall.subset T.maximalNumericalRange_subset_closedBall

/-- `T.maximalNumericalRange` is compact in `ℂ`. -/
theorem isCompact_maximalNumericalRange (T : H →L[ℂ] H) : IsCompact T.maximalNumericalRange :=
  Metric.isCompact_of_isClosed_isBounded
    T.isClosed_maximalNumericalRange T.isBounded_maximalNumericalRange

/-- On a nontrivial space `H`, `T.maximalNumericalRange` is nonempty. -/
theorem maximalNumericalRange_nonempty [Nontrivial H] (T : H →L[ℂ] H) :
    T.maximalNumericalRange.Nonempty :=
  let ⟨w, hw⟩ := jointMaximalNumericalRange_nonempty (fun _ : Unit ↦ T)
  ⟨w (), (mem_jointMaximalNumericalRange_unique_iff (ι := Unit)).mp hw⟩

/-- On a subsingleton space `H`, `T.maximalNumericalRange = ∅`. -/
theorem maximalNumericalRange_eq_empty_of_subsingleton [Subsingleton H] (T : H →L[ℂ] H) :
    T.maximalNumericalRange = ∅ := by
  ext z
  simp only [mem_maximalNumericalRange_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  exact fun u hu ↦ absurd (hu 0) (by rw [Subsingleton.elim (u 0) 0, norm_zero]; exact zero_ne_one)

/-- Conjugating `T` by a linear isometric equivalence `U : K ≃ₗᵢ[ℂ] H` preserves
`maximalNumericalRange`. -/
theorem maximalNumericalRange_linearIsometryEquiv_conj (U : K ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    ((U.symm : H →L[ℂ] K) ∘L T ∘L (U : K →L[ℂ] H)).maximalNumericalRange =
      T.maximalNumericalRange := by
  ext z
  rw [← mem_jointMaximalNumericalRange_unique_iff (ι := Unit)
        (w := WithLp.toLp 2 (fun _ : Unit ↦ z)),
      jointMaximalNumericalRange_linearIsometryEquiv_conj U (fun _ : Unit ↦ T),
      mem_jointMaximalNumericalRange_unique_iff]

/-- Scaling `T` by `c : ℂ` scales `maximalNumericalRange` by `c`. -/
theorem maximalNumericalRange_smul (c : ℂ) (T : H →L[ℂ] H) :
    (c • T).maximalNumericalRange = (c * ·) '' T.maximalNumericalRange := by
  by_cases hH : Subsingleton H
  · rw [maximalNumericalRange_eq_empty_of_subsingleton,
      maximalNumericalRange_eq_empty_of_subsingleton, Set.image_empty]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    by_cases hc : c = 0
    · subst hc
      obtain ⟨w₀, hw₀⟩ := T.maximalNumericalRange_nonempty
      obtain ⟨u₀, hu₀, _, _⟩ := mem_maximalNumericalRange_iff.mp hw₀
      ext z
      simp only [zero_smul, Set.mem_image, zero_mul, exists_and_right]
      refine ⟨fun hz ↦ ?_, fun ⟨_, hz⟩ ↦ ?_⟩
      · obtain ⟨_, _, _, hz_lim⟩ := mem_maximalNumericalRange_iff.mp hz
        simp only [zero_apply, inner_zero_right] at hz_lim
        exact ⟨⟨w₀, hw₀⟩, (tendsto_nhds_unique hz_lim tendsto_const_nhds).symm⟩
      · subst hz
        exact ⟨u₀, hu₀, by simp, by simp⟩
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      ext z
      simp only [mem_maximalNumericalRange_iff, smul_apply, norm_smul, inner_smul_right,
        Set.mem_image]
      refine ⟨fun ⟨u, hu, hn, hz⟩ ↦ ⟨c⁻¹ * z, ⟨u, hu, ?_, ?_⟩, mul_inv_cancel_left₀ hc z⟩, ?_⟩
      · simpa [inv_mul_cancel_left₀ hc_pos.ne'] using hn.const_mul ‖c‖⁻¹
      · simpa [inv_mul_cancel_left₀ hc] using hz.const_mul c⁻¹
      · rintro ⟨w, ⟨u, hu, hn, hw⟩, rfl⟩
        exact ⟨u, hu, hn.const_mul ‖c‖, hw.const_mul c⟩

/-- Negating `T` negates `maximalNumericalRange`. -/
@[simp] theorem maximalNumericalRange_neg (T : H →L[ℂ] H) :
    (-T).maximalNumericalRange = -T.maximalNumericalRange := by
  rw [← neg_one_smul ℂ T, maximalNumericalRange_smul]
  ext z; simp

/-- Membership characterization for `(T - c • .id ℂ H).maximalNumericalRange`: unit sequences must
asymptotically attain `‖T - c • .id ℂ H‖` while `⟪u n, T (u n)⟫_ℂ → z + c`. -/
theorem mem_maximalNumericalRange_sub_smul_id_iff (T : H →L[ℂ] H) (c z : ℂ) :
    z ∈ (T - c • .id ℂ H).maximalNumericalRange ↔
      ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
        Tendsto (fun n ↦ ‖(T - c • .id ℂ H) (u n)‖) atTop (𝓝 ‖T - c • .id ℂ H‖) ∧
        Tendsto (fun n ↦ ⟪u n, T (u n)⟫_ℂ) atTop (𝓝 (z + c)) := by
  simp only [mem_maximalNumericalRange_iff]
  refine ⟨fun ⟨u, hu, hn, hz⟩ ↦ ⟨u, hu, hn, ?_⟩, fun ⟨u, hu, hn, hz⟩ ↦ ⟨u, hu, hn, ?_⟩⟩
  · refine (hz.add_const c).congr fun n ↦ ?_
    simp [sub_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu n]
  · have hz' := hz.sub_const c
    rw [add_sub_cancel_right] at hz'
    refine hz'.congr fun n ↦ ?_
    simp [sub_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu n]

/-- Unlike the ordinary numerical range, `maximalNumericalRange` is not translation-covariant in
general: on `EuclideanSpace ℂ (Fin 2)` with `T = diag(1, 0)` and `c = 2`,
`(T - c • id).maximalNumericalRange = {-2}` whereas `(· - c) '' T.maximalNumericalRange = {-1}`. -/
theorem exists_maximalNumericalRange_sub_smul_id_ne :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (c : ℂ),
      (T - c • .id ℂ (EuclideanSpace ℂ (Fin 2))).maximalNumericalRange ≠
        (· - c) '' T.maximalNumericalRange := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := horth.1 0
  have he₁ : ‖e₁‖ = 1 := horth.1 1
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  refine ⟨T, 2, fun h_eq ↦ ?_⟩
  have hS_norm : ‖T - (2 : ℂ) • .id ℂ (EuclideanSpace ℂ (Fin 2))‖ = 2 := by
    refine le_antisymm (opNorm_le_bound _ zero_le_two fun x ↦ ?_) ?_
    · have hdecomp : x = ⟪e₀, x⟫_ℂ • e₀ + ⟪e₁, x⟫_ℂ • e₁ := by
        ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.inner_single_left]
      have hx_sq : ‖x‖ ^ 2 = ‖⟪e₀, x⟫_ℂ‖ ^ 2 + ‖⟪e₁, x⟫_ℂ‖ ^ 2 := by
        conv_lhs => rw [hdecomp]
        rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right, he₀₁, mul_zero, mul_zero,
          map_zero, mul_zero, add_zero, norm_smul, norm_smul, he₀, he₁, mul_one, mul_one]
      have hSx : (T - (2 : ℂ) • .id ℂ _) x =
          (-⟪e₀, x⟫_ℂ) • e₀ + ((-2 : ℂ) * ⟪e₁, x⟫_ℂ) • e₁ := by
        conv_lhs => rw [sub_apply, smul_apply, id_apply, InnerProductSpace.rankOne_apply, hdecomp]
        simp only [smul_add, inner_add_right, inner_smul_right, he₀₁, mul_zero, add_zero]
        have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, he₀, RCLike.ofReal_one, one_pow]
        rw [he₀₀, mul_one]; module
      have hSx_sq : ‖(T - (2 : ℂ) • .id ℂ _) x‖ ^ 2 =
          ‖⟪e₀, x⟫_ℂ‖ ^ 2 + 4 * ‖⟪e₁, x⟫_ℂ‖ ^ 2 := by
        rw [hSx, @norm_add_sq ℂ, inner_smul_left, inner_smul_right, he₀₁, mul_zero, mul_zero,
          map_zero, mul_zero, add_zero, norm_smul, norm_smul, he₀, he₁, mul_one, mul_one,
          norm_neg, norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num, mul_pow]
        ring
      have hle_sq : ‖(T - (2 : ℂ) • .id ℂ _) x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
        nlinarith [sq_nonneg ‖⟪e₀, x⟫_ℂ‖]
      nlinarith [norm_nonneg ((T - (2 : ℂ) • .id ℂ _) x), norm_nonneg x]
    · have hSe₁ : (T - (2 : ℂ) • .id ℂ _) e₁ = (-2 : ℂ) • e₁ := by
        simp [T, InnerProductSpace.rankOne_apply, he₀₁]
      have hop := (T - (2 : ℂ) • .id ℂ _).le_opNorm e₁
      rw [hSe₁, norm_smul, he₁, mul_one] at hop
      simpa using hop
  have hneg2_mem : (-2 : ℂ) ∈ (T - (2 : ℂ) • .id ℂ _).maximalNumericalRange := by
    rw [mem_maximalNumericalRange_sub_smul_id_iff, neg_add_cancel]
    refine ⟨fun _ ↦ e₁, fun _ ↦ he₁, ?_, ?_⟩
    · have hTe₁ : T e₁ = 0 := by simp [T, InnerProductSpace.rankOne_apply, he₀₁]
      have hSe₁ : ‖(T - (2 : ℂ) • .id ℂ _) e₁‖ = 2 := by
        rw [sub_apply, smul_apply, id_apply, hTe₁, zero_sub, norm_neg, norm_smul, he₁, mul_one]
        norm_num
      rw [hS_norm]
      exact tendsto_const_nhds.congr fun _ ↦ hSe₁.symm
    · simp [T, InnerProductSpace.rankOne_apply, he₀₁]
  rw [h_eq] at hneg2_mem
  rcases hneg2_mem with ⟨z, hz, hzc⟩
  have hz0 : z = 0 := by linear_combination hzc
  subst hz0
  rcases mem_maximalNumericalRange_iff.mp hz with ⟨u, hu_unit, hu_norm, hu_inner⟩
  have hT_norm : ‖T‖ = 1 := by
    refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · rw [InnerProductSpace.rankOne_apply, norm_smul, he₀, mul_one]
      simpa [he₀] using norm_inner_le_norm e₀ x
    · have hTe₀ : T e₀ = e₀ := by
        rw [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he₀, RCLike.ofReal_one,
          one_pow, one_smul]
      simpa [hTe₀, he₀] using T.le_opNorm e₀
  have hTu_eq : ∀ n, ‖T (u n)‖ = ‖⟪e₀, u n⟫_ℂ‖ := fun n ↦ by
    rw [InnerProductSpace.rankOne_apply, norm_smul, he₀, mul_one]
  have hinner_eq : ∀ n, ⟪u n, T (u n)⟫_ℂ = ((‖T (u n)‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
    rw [hTu_eq n, InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm (u n) e₀,
      RCLike.mul_conj]; push_cast; rfl
  have hlim1 : Tendsto (fun n ↦ ⟪u n, T (u n)⟫_ℂ) atTop (𝓝 (1 : ℂ)) := by
    have hreal : Tendsto (fun n ↦ ((‖T (u n)‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 (((1 : ℝ) ^ 2 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).comp ((hT_norm ▸ hu_norm).pow 2)
    simpa [← hinner_eq] using hreal
  exact zero_ne_one (tendsto_nhds_unique hu_inner hlim1)

end BasicProperties

/-! ### Stampfli's Convexity Theorem (Without Completeness) -/

section StampfliConvexity

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Adjoint-free sesquilinear defect bound: for any unit vectors `u, z : H`,
`‖⟪T u, T z⟫_ℂ - ‖T‖² ⟪u, z⟫_ℂ‖² ≤ ‖T‖² (‖T‖² - ‖T u‖²)`. -/
private lemma norm_inner_apply_sub_norm_sq_mul_sq_le (T : H →L[ℂ] H) {u z : H}
    (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
    ‖⟪T u, T z⟫_ℂ - ((‖T‖ ^ 2 : ℝ) : ℂ) * ⟪u, z⟫_ℂ‖ ^ 2 ≤
      ‖T‖ ^ 2 * (‖T‖ ^ 2 - ‖T u‖ ^ 2) := by
  set M : ℝ := ‖T‖
  set ξ : ℂ := ⟪T u, T z⟫_ℂ - ((M ^ 2 : ℝ) : ℂ) * ⟪u, z⟫_ℂ
  rcases eq_or_lt_of_le (norm_nonneg T) with h0 | hM_pos
  · have hT0 : T = 0 := norm_eq_zero.mp h0.symm
    simp [ξ, M, hT0]
  · have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
    set w : ℂ := (((M ^ 2)⁻¹ : ℝ) : ℂ) * star ξ
    have hop : ‖T (u + w • z)‖ ^ 2 ≤ M ^ 2 * ‖u + w • z‖ ^ 2 := by
      have h1 := T.le_opNorm (u + w • z)
      nlinarith [norm_nonneg (T (u + w • z)), mul_nonneg hM_pos.le (norm_nonneg (u + w • z))]
    rw [map_add, map_smul] at hop
    have hadd1 := @norm_add_sq ℂ H _ _ _ (T u) (w • T z)
    have hadd2 := @norm_add_sq ℂ H _ _ _ u (w • z)
    rw [hu, one_pow, norm_smul, hz, mul_one] at hadd2
    have hre_diff : RCLike.re ⟪T u, w • T z⟫_ℂ - M ^ 2 * RCLike.re ⟪u, w • z⟫_ℂ =
        (M ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by
      have hsub : ⟪T u, w • T z⟫_ℂ - (M ^ 2 : ℝ) • ⟪u, w • z⟫_ℂ = w * ξ := by
        rw [Complex.real_smul, inner_smul_right, inner_smul_right]; dsimp only [ξ]; ring
      have hwξ : w * ξ = (((M ^ 2)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [w]
        rw [mul_assoc, RCLike.star_def, RCLike.conj_mul]; push_cast; rfl
      calc RCLike.re ⟪T u, w • T z⟫_ℂ - M ^ 2 * RCLike.re ⟪u, w • z⟫_ℂ
          = RCLike.re (⟪T u, w • T z⟫_ℂ - (M ^ 2 : ℝ) • ⟪u, w • z⟫_ℂ) := by
              rw [map_sub, RCLike.smul_re]
        _ = RCLike.re (((M ^ 2)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by rw [hsub, hwξ]
        _ = (M ^ 2)⁻¹ * ‖ξ‖ ^ 2 := Complex.ofReal_re _
    have hw_sq : M ^ 2 * ‖w‖ ^ 2 = (M ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM2_pos),
        norm_star, mul_pow]
      field_simp [hM2_pos.ne']
    have htz_nn : 0 ≤ ‖w • T z‖ ^ 2 := sq_nonneg _
    have hkey : (M ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ M ^ 2 - ‖T u‖ ^ 2 := by
      rw [hadd1, hadd2, mul_add, mul_add, mul_one] at hop
      linarith
    exact (inv_mul_le_iff₀ hM2_pos).mp hkey

/-- If unit sequences `u, v : ℕ → H` yield distinct limits `a ≠ b` of `⟪u n, T (u n)⟫_ℂ` and
`⟪v n, T (v n)⟫_ℂ` with `0 < ‖T‖`, then `‖⟪u n, v n⟫_ℂ‖` is eventually bounded strictly below
`1`. -/
private lemma eventually_norm_inner_le_one_sub {T : H →L[ℂ] H} (hT : 0 < ‖T‖)
    {u v : ℕ → H} (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {a b : ℂ} (hab : a ≠ b)
    (ha : Tendsto (fun n ↦ ⟪u n, T (u n)⟫_ℂ) atTop (𝓝 a))
    (hb : Tendsto (fun n ↦ ⟪v n, T (v n)⟫_ℂ) atTop (𝓝 b)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n in atTop, ‖⟪u n, v n⟫_ℂ‖ ≤ 1 - δ := by
  set ε : ℝ := ‖b - a‖ / 2
  have hε : 0 < ε := half_pos (norm_sub_pos_iff.mpr hab.symm)
  set δ : ℝ := min (1 / 2) (ε ^ 2 / (18 * ‖T‖ ^ 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  refine ⟨δ, hδ_pos, hδ_le1, ?_⟩
  have hlim : Tendsto (fun n ↦ ‖⟪v n, T (v n)⟫_ℂ - ⟪u n, T (u n)⟫_ℂ‖) atTop (𝓝 ‖b - a‖) :=
    (hb.sub ha).norm
  filter_upwards [hlim.eventually (lt_mem_nhds (half_lt_self (norm_sub_pos_iff.mpr hab.symm)))]
    with n hn
  set c : ℂ := ⟪u n, v n⟫_ℂ
  set d : H := v n - c • u n
  have hc_le1 : ‖c‖ ≤ 1 := by simpa [c, hu n, hv n] using norm_inner_le_norm (u n) (v n)
  have hd_sq : ‖d‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    have h1 := @norm_sub_sq ℂ H _ _ _ (v n) (c • u n)
    have hre : RCLike.re ⟪v n, c • u n⟫_ℂ = ‖c‖ ^ 2 := by
      have hvu : ⟪v n, c • u n⟫_ℂ = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_smul_right, show ⟪v n, u n⟫_ℂ = (starRingEnd ℂ) c by rw [inner_conj_symm],
          RCLike.mul_conj]; push_cast; rfl
      rw [hvu, RCLike.re_to_complex, Complex.ofReal_re]
    rw [hv n, one_pow, hre, norm_smul, hu n, mul_one] at h1
    linarith
  have hd_le1 : ‖d‖ ≤ 1 := by nlinarith [norm_nonneg d, sq_nonneg ‖c‖]
  have hdecomp : ⟪v n, T (v n)⟫_ℂ - ⟪u n, T (u n)⟫_ℂ =
      star c * ⟪u n, T d⟫_ℂ + ⟪d, T (v n)⟫_ℂ -
        ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * ⟪u n, T (u n)⟫_ℂ := by
    have hv_eq : c • u n + d = v n := by simp [d]
    have hstep1 : ⟪v n, T (v n)⟫_ℂ = star c * ⟪u n, T (v n)⟫_ℂ + ⟪d, T (v n)⟫_ℂ := by
      nth_rw 1 [← hv_eq]
      rw [inner_add_left, inner_smul_left, RCLike.star_def]
    have hstep2 : ⟪u n, T (v n)⟫_ℂ = c * ⟪u n, T (u n)⟫_ℂ + ⟪u n, T d⟫_ℂ := by
      rw [← hv_eq, map_add, map_smul, inner_add_right, inner_smul_right]
    have hcc : star c * c = (‖c‖ : ℂ) ^ 2 := by
      rw [RCLike.star_def, RCLike.conj_mul]; rfl
    rw [hstep1, hstep2]
    push_cast
    linear_combination ⟪u n, T (u n)⟫_ℂ * hcc
  have hbound : ‖⟪v n, T (v n)⟫_ℂ - ⟪u n, T (u n)⟫_ℂ‖ ≤ 3 * ‖T‖ * ‖d‖ := by
    rw [hdecomp]
    have h1 : ‖star c * ⟪u n, T d⟫_ℂ‖ ≤ ‖T‖ * ‖d‖ := by
      rw [norm_mul, norm_star]
      have hcs : ‖⟪u n, T d⟫_ℂ‖ ≤ ‖T‖ * ‖d‖ :=
        (norm_inner_le_norm (u n) (T d)).trans (by simpa [hu n] using T.le_opNorm d)
      nlinarith [norm_nonneg ⟪u n, T d⟫_ℂ]
    have h2 : ‖⟪d, T (v n)⟫_ℂ‖ ≤ ‖T‖ * ‖d‖ := by
      have hop : ‖T (v n)‖ ≤ ‖T‖ := by simpa [hv n] using T.le_opNorm (v n)
      exact ((norm_inner_le_norm d (T (v n))).trans
        (mul_le_mul_of_nonneg_left hop (norm_nonneg d))).trans_eq (mul_comm _ _)
    have h3 : ‖((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * ⟪u n, T (u n)⟫_ℂ‖ ≤ ‖T‖ * ‖d‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hd_sq, abs_of_nonneg (sq_nonneg _)]
      have hcs : ‖⟪u n, T (u n)⟫_ℂ‖ ≤ ‖T‖ :=
        (norm_inner_le_norm (u n) (T (u n))).trans (by simpa [hu n] using T.le_opNorm (u n))
      have hd_sq_le : ‖d‖ ^ 2 ≤ ‖d‖ := by nlinarith [norm_nonneg d, hd_le1]
      exact (mul_le_mul hd_sq_le hcs (norm_nonneg _) (norm_nonneg d)).trans_eq (mul_comm _ _)
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_add_le (star c * ⟪u n, T d⟫_ℂ) ⟪d, T (v n)⟫_ℂ]
  have hε_le : ε ≤ 3 * ‖T‖ * ‖d‖ := hn.le.trans hbound
  have hsq : ε ^ 2 ≤ 9 * ‖T‖ ^ 2 * (1 - ‖c‖ ^ 2) := by
    rw [← hd_sq]; nlinarith [norm_nonneg d]
  have h1c : ε ^ 2 ≤ 18 * ‖T‖ ^ 2 * (1 - ‖c‖) := by
    nlinarith [norm_nonneg c, hc_le1]
  have hδ_le_1c : δ ≤ 1 - ‖c‖ :=
    (min_le_right _ _).trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  linarith

/-- On `Submodule.span ℂ {u, v}`, Toeplitz–Hausdorff convexity of the compressed operator yields a
unit linear combination `α • u + β • v` realizing any convex combination of `⟪u, T u⟫_ℂ` and
`⟪v, T v⟫_ℂ`. -/
private lemma exists_span_pair_unit_inner_eq (T : H →L[ℂ] H) {u v : H} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    ∃ α β : ℂ, ‖α • u + β • v‖ = 1 ∧
      ⟪α • u + β • v, T (α • u + β • v)⟫_ℂ = t₁ • ⟪u, T u⟫_ℂ + t₂ • ⟪v, T v⟫_ℂ := by
  let M : Submodule ℂ H := Submodule.span ℂ {u, v}
  have : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.toFinite {u, v})
  let S : M →L[ℂ] M := M.orthogonalProjectionOnto ∘L T ∘L M.subtypeL
  let u' : M := ⟨u, Submodule.subset_span (by simp)⟩
  let v' : M := ⟨v, Submodule.subset_span (by simp)⟩
  have hu' : ‖u'‖ = 1 := hu
  have hv' : ‖v'‖ = 1 := hv
  have hSu : ⟪u', S u'⟫_ℂ = ⟪u, T u⟫_ℂ :=
    M.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  have hSv : ⟪v', S v'⟫_ℂ = ⟪v, T v⟫_ℂ :=
    M.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  have hmem := S.convex_numericalRange (hSu ▸ S.inner_apply_self_mem_numericalRange hu')
    (hSv ▸ S.inner_apply_self_mem_numericalRange hv') ht₁ ht₂ ht
  obtain ⟨w', hw'_norm, hw'_inner⟩ := mem_numericalRange_iff.mp hmem
  rw [comp_apply, comp_apply, Submodule.subtypeL_apply,
    M.inner_orthogonalProjectionOnto_eq_of_mem_left] at hw'_inner
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp w'.property
  exact ⟨α, β, hαβ.symm ▸ hw'_norm, hαβ.symm ▸ hw'_inner⟩

/-- **Stampfli's convexity theorem**: for every continuous linear operator `T : H →L[ℂ] H` on a
complex normed inner product space `H` (not assumed complete), `T.maximalNumericalRange` is convex
over `ℝ`. -/
theorem convex_maximalNumericalRange (T : H →L[ℂ] H) : Convex ℝ T.maximalNumericalRange := by
  intro a ha b hb t₁ t₂ ht₁ ht₂ ht
  by_cases hab : a = b
  · rw [hab, ← add_smul, ht, one_smul]; exact hb
  · obtain ⟨u, hu_unit, hu_norm, ha_lim⟩ := mem_maximalNumericalRange_iff.mp ha
    obtain ⟨v, hv_unit, hv_norm, hb_lim⟩ := mem_maximalNumericalRange_iff.mp hb
    rcases eq_or_lt_of_le (norm_nonneg T) with h0 | hT_pos
    · have hT0 : T = 0 := norm_eq_zero.mp h0.symm
      have ha0 : a = 0 := tendsto_nhds_unique ha_lim (by simp [hT0])
      have hb0 : b = 0 := tendsto_nhds_unique hb_lim (by simp [hT0])
      exact absurd (ha0.trans hb0.symm) hab
    · obtain ⟨δ, hδ_pos, hδ_le1, hδ_ev⟩ :=
        eventually_norm_inner_le_one_sub hT_pos hu_unit hv_unit hab ha_lim hb_lim
      rw [Filter.eventually_atTop] at hδ_ev
      obtain ⟨N, hN⟩ := hδ_ev
      choose α β hαβ_unit hαβ_inner using fun n ↦
        exists_span_pair_unit_inner_eq T (hu_unit n) (hv_unit n) ht₁ ht₂ ht
      let w : ℕ → H := fun n ↦ if n < N then u n else α n • u n + β n • v n
      have hw_unit : ∀ n, ‖w n‖ = 1 := fun n ↦ by
        dsimp only [w]
        split_ifs
        · exact hu_unit n
        · exact hαβ_unit n
      have hw_inner : Tendsto (fun n ↦ ⟪w n, T (w n)⟫_ℂ) atTop (𝓝 (t₁ • a + t₂ • b)) := by
        refine ((ha_lim.const_smul t₁).add (hb_lim.const_smul t₂)).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hwn : w n = α n • u n + β n • v n :=
          ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hn)
        rw [hwn, hαβ_inner n]
      have hcross_lim : Tendsto
          (fun n ↦ ‖⟪T (u n), T (v n)⟫_ℂ - ((‖T‖ ^ 2 : ℝ) : ℂ) * ⟪u n, v n⟫_ℂ‖)
          atTop (𝓝 0) := by
        have hsq_lim : Tendsto (fun n ↦ ‖T‖ ^ 2 * (‖T‖ ^ 2 - ‖T (u n)‖ ^ 2)) atTop (𝓝 0) := by
          have h0 : (‖T‖ ^ 2 * (‖T‖ ^ 2 - ‖T‖ ^ 2) : ℝ) = 0 := by ring
          rw [← h0]
          exact ((tendsto_const_nhds (x := ‖T‖ ^ 2)).sub (hu_norm.pow 2)).const_mul (‖T‖ ^ 2)
        have hsq : Tendsto
            (fun n ↦ ‖⟪T (u n), T (v n)⟫_ℂ - ((‖T‖ ^ 2 : ℝ) : ℂ) * ⟪u n, v n⟫_ℂ‖ ^ 2)
            atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_lim
            (fun _ ↦ sq_nonneg _) fun n ↦
              norm_inner_apply_sub_norm_sq_mul_sq_le T (hu_unit n) (hv_unit n)
        simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr fun n ↦
          Real.sqrt_sq (norm_nonneg _)
      have hw_norm_sq : Tendsto (fun n ↦ ‖T (w n)‖ ^ 2) atTop (𝓝 (‖T‖ ^ 2)) := by
        suffices hdiff : Tendsto (fun n ↦ ‖T‖ ^ 2 - ‖T (w n)‖ ^ 2) atTop (𝓝 0) by
          have hsub := (tendsto_const_nhds (x := ‖T‖ ^ 2)).sub hdiff
          rw [sub_zero] at hsub
          exact hsub.congr fun n ↦ sub_sub_cancel _ _
        set B : ℕ → ℝ := fun n ↦
          δ⁻¹ * (‖T‖ ^ 2 - ‖T (u n)‖ ^ 2) + δ⁻¹ * (‖T‖ ^ 2 - ‖T (v n)‖ ^ 2) +
            δ⁻¹ * ‖⟪T (u n), T (v n)⟫_ℂ - ((‖T‖ ^ 2 : ℝ) : ℂ) * ⟪u n, v n⟫_ℂ‖
        have hB_lim : Tendsto B atTop (𝓝 0) := by
          have hu_d : Tendsto (fun n ↦ ‖T‖ ^ 2 - ‖T (u n)‖ ^ 2) atTop (𝓝 0) := by
            rw [← sub_self (‖T‖ ^ 2)]
            exact (tendsto_const_nhds (x := ‖T‖ ^ 2)).sub (hu_norm.pow 2)
          have hv_d : Tendsto (fun n ↦ ‖T‖ ^ 2 - ‖T (v n)‖ ^ 2) atTop (𝓝 0) := by
            rw [← sub_self (‖T‖ ^ 2)]
            exact (tendsto_const_nhds (x := ‖T‖ ^ 2)).sub (hv_norm.pow 2)
          simpa [B] using ((hu_d.const_mul δ⁻¹).add (hv_d.const_mul δ⁻¹)).add
            (hcross_lim.const_mul δ⁻¹)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim
          (Filter.Eventually.of_forall fun n ↦ ?_) ?_
        · have hop : ‖T (w n)‖ ≤ ‖T‖ := by simpa [hw_unit n] using T.le_opNorm (w n)
          nlinarith [norm_nonneg (T (w n))]
        · filter_upwards [Filter.eventually_ge_atTop N] with n hn
          have hwn : w n = α n • u n + β n • v n :=
            ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hn)
          rw [hwn]
          have hcoeff_bd : ‖α n‖ ^ 2 + ‖β n‖ ^ 2 ≤ δ⁻¹ := by
            have h1 := @norm_add_sq ℂ H _ _ _ (α n • u n) (β n • v n)
            rw [hαβ_unit n, one_pow, norm_smul, norm_smul, hu_unit n, hv_unit n, mul_one,
              mul_one] at h1
            have hre_ge : -(‖α n‖ * ‖β n‖ * (1 - δ)) ≤
                RCLike.re ⟪α n • u n, β n • v n⟫_ℂ := by
              have habs : |RCLike.re ⟪α n • u n, β n • v n⟫_ℂ| ≤
                  ‖α n‖ * ‖β n‖ * (1 - δ) := by
                refine (RCLike.abs_re_le_norm _).trans ?_
                rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
                  ← mul_assoc]
                exact mul_le_mul_of_nonneg_left (hN n hn)
                  (mul_nonneg (norm_nonneg (α n)) (norm_nonneg (β n)))
              linarith [neg_abs_le (RCLike.re ⟪α n • u n, β n • v n⟫_ℂ)]
            have hδ_mul : (‖α n‖ ^ 2 + ‖β n‖ ^ 2) * δ ≤ 1 := by
              nlinarith [sq_nonneg (‖α n‖ - ‖β n‖), hδ_le1]
            rw [← one_div]
            exact (le_div_iff₀ hδ_pos).mpr hδ_mul
          have hexp1 := @norm_add_sq ℂ H _ _ _ (α n • T (u n)) (β n • T (v n))
          have hexp2 := @norm_add_sq ℂ H _ _ _ (α n • u n) (β n • v n)
          rw [hαβ_unit n, one_pow, norm_smul, norm_smul, hu_unit n, hv_unit n, mul_one,
            mul_one] at hexp2
          rw [map_add, map_smul, map_smul, hexp1, norm_smul, norm_smul, mul_pow, mul_pow]
          have hcross_eq : RCLike.re ⟪α n • T (u n), β n • T (v n)⟫_ℂ -
              ‖T‖ ^ 2 * RCLike.re ⟪α n • u n, β n • v n⟫_ℂ =
              RCLike.re (star (α n) * β n *
                (⟪T (u n), T (v n)⟫_ℂ - ((‖T‖ ^ 2 : ℝ) : ℂ) * ⟪u n, v n⟫_ℂ)) := by
            have hid : ⟪α n • T (u n), β n • T (v n)⟫_ℂ -
                (‖T‖ ^ 2 : ℝ) • ⟪α n • u n, β n • v n⟫_ℂ =
                star (α n) * β n *
                  (⟪T (u n), T (v n)⟫_ℂ - ((‖T‖ ^ 2 : ℝ) : ℂ) * ⟪u n, v n⟫_ℂ) := by
              rw [Complex.real_smul]
              simp only [inner_smul_left, inner_smul_right, ← RCLike.star_def]; ring
            calc RCLike.re ⟪α n • T (u n), β n • T (v n)⟫_ℂ -
                    ‖T‖ ^ 2 * RCLike.re ⟪α n • u n, β n • v n⟫_ℂ
                = RCLike.re (⟪α n • T (u n), β n • T (v n)⟫_ℂ -
                    (‖T‖ ^ 2 : ℝ) • ⟪α n • u n, β n • v n⟫_ℂ) := by
                    rw [map_sub, RCLike.smul_re]
              _ = _ := congrArg RCLike.re hid
          have hcross_bd : -2 * RCLike.re (star (α n) * β n *
                (⟪T (u n), T (v n)⟫_ℂ - ((‖T‖ ^ 2 : ℝ) : ℂ) * ⟪u n, v n⟫_ℂ)) ≤
              δ⁻¹ * ‖⟪T (u n), T (v n)⟫_ℂ - ((‖T‖ ^ 2 : ℝ) : ℂ) * ⟪u n, v n⟫_ℂ‖ := by
            set ξ := ⟪T (u n), T (v n)⟫_ℂ - ((‖T‖ ^ 2 : ℝ) : ℂ) * ⟪u n, v n⟫_ℂ
            have habs : |RCLike.re (star (α n) * β n * ξ)| ≤ ‖α n‖ * ‖β n‖ * ‖ξ‖ := by
              refine (RCLike.abs_re_le_norm _).trans_eq ?_
              rw [norm_mul, norm_mul, norm_star]
            have h2ab : 2 * (‖α n‖ * ‖β n‖) ≤ δ⁻¹ := by
              nlinarith [sq_nonneg (‖α n‖ - ‖β n‖)]
            have hmul := mul_le_mul_of_nonneg_right h2ab (norm_nonneg ξ)
            linarith [neg_abs_le (RCLike.re (star (α n) * β n * ξ))]
          have hu_le : ‖T (u n)‖ ^ 2 ≤ ‖T‖ ^ 2 := by
            have h := T.le_opNorm (u n); rw [hu_unit n, mul_one] at h
            nlinarith [norm_nonneg (T (u n))]
          have hv_le : ‖T (v n)‖ ^ 2 ≤ ‖T‖ ^ 2 := by
            have h := T.le_opNorm (v n); rw [hv_unit n, mul_one] at h
            nlinarith [norm_nonneg (T (v n))]
          have ha_bd : ‖α n‖ ^ 2 * (‖T‖ ^ 2 - ‖T (u n)‖ ^ 2) ≤
              δ⁻¹ * (‖T‖ ^ 2 - ‖T (u n)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖β n‖]) (by linarith)
          have hb_bd : ‖β n‖ ^ 2 * (‖T‖ ^ 2 - ‖T (v n)‖ ^ 2) ≤
              δ⁻¹ * (‖T‖ ^ 2 - ‖T (v n)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖α n‖]) (by linarith)
          dsimp only [B]
          linear_combination ‖T‖ ^ 2 * hexp2 - 2 * hcross_eq + ha_bd + hb_bd + hcross_bd
      have hw_norm : Tendsto (fun n ↦ ‖T (w n)‖) atTop (𝓝 ‖T‖) := by
        have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hw_norm_sq
        rw [Function.comp_def, Real.sqrt_sq (norm_nonneg T)] at hsqrt
        exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
      exact ⟨w, hw_unit, hw_norm, hw_inner⟩

/-- Over a subsingleton index type `ι`, `jointMaximalNumericalRange A` is convex over `ℝ`. -/
theorem convex_jointMaximalNumericalRange_of_subsingleton [Fintype ι] [Subsingleton ι]
    (A : ι → H →L[ℂ] H) : Convex ℝ (jointMaximalNumericalRange A) := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · intro x hx y _ a b _ _ hab
    rw [Subsingleton.elim y x, ← add_smul, hab, one_smul]; exact hx
  · obtain ⟨i₀⟩ := hne
    let uι : Unique ι := uniqueOfSubsingleton i₀
    have hA : (fun _ : ι ↦ A i₀) = A := funext fun j ↦ congrArg A (Subsingleton.elim _ _)
    let proj : EuclideanSpace ℂ ι →ₗ[ℝ] ℂ :=
      (LinearMap.proj (R := ℝ) i₀).comp (WithLp.linearEquiv 2 ℝ (ι → ℂ)).toLinearMap
    have hpre : jointMaximalNumericalRange A = proj ⁻¹' (A i₀).maximalNumericalRange := by
      ext w
      rw [← hA]
      have hfin : (‹Fintype ι› : Fintype ι) = @Unique.fintype ι uι := Subsingleton.elim _ _
      rw [hfin]
      exact @mem_jointMaximalNumericalRange_unique_iff ι H _ _ uι (A i₀) w
    rw [hpre]
    exact (A i₀).convex_maximalNumericalRange.linear_preimage proj

/-- Over a subsingleton index type `ι`, `jointNumericalRange A` is convex over `ℝ`. -/
theorem convex_jointNumericalRange_of_subsingleton [Subsingleton ι]
    (A : ι → H →L[ℂ] H) : Convex ℝ (jointNumericalRange A) := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · intro x hx y _ a b _ _ hab
    rw [Subsingleton.elim y x, ← add_smul, hab, one_smul]; exact hx
  · obtain ⟨i₀⟩ := hne
    let proj : EuclideanSpace ℂ ι →ₗ[ℝ] ℂ :=
      (LinearMap.proj (R := ℝ) i₀).comp (WithLp.linearEquiv 2 ℝ (ι → ℂ)).toLinearMap
    have hpre : jointNumericalRange A = proj ⁻¹' (A i₀).numericalRange := by
      ext w
      simp only [mem_jointNumericalRange_iff, Set.mem_preimage, mem_numericalRange_iff, proj,
        LinearMap.comp_apply, LinearMap.proj_apply]
      exact ⟨fun ⟨x, hx, hw⟩ ↦ ⟨x, hx, (hw i₀).symm⟩,
        fun ⟨x, hx, hw⟩ ↦ ⟨x, hx, fun j ↦ Subsingleton.elim j i₀ ▸ hw.symm⟩⟩
    rw [hpre]
    exact (A i₀).convex_numericalRange.linear_preimage proj

/-- Over a subsingleton index type `ι` on a complete Hilbert space `H`,
`normAttainingNumericalRange A` is convex over `ℝ`. -/
theorem convex_normAttainingNumericalRange_of_subsingleton [Fintype ι] [Subsingleton ι]
    [CompleteSpace H] (A : ι → H →L[ℂ] H) : Convex ℝ (normAttainingNumericalRange A) := by
  rw [normAttainingNumericalRange_eq_jointNumericalRange_compression]
  exact convex_jointNumericalRange_of_subsingleton _

end StampfliConvexity

/-! ### Stampfli's Scalar Center, Bhatia–Šemrl Criterion, and Orthogonal-Pair Formula -/

section ScalarCenter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Operator-norm parallelogram inequality along scalar shifts**: on a nontrivial complex normed
inner product space `H`, `2 * ‖T‖ ^ 2 + 2 * ‖w‖ ^ 2 ≤ ‖T + w • id‖ ^ 2 + ‖T - w • id‖ ^ 2`. -/
theorem two_mul_norm_sq_add_le_norm_add_smul_id_sq [Nontrivial H] (T : H →L[ℂ] H) (w : ℂ) :
    2 * ‖T‖ ^ 2 + 2 * ‖w‖ ^ 2 ≤
      ‖T + w • .id ℂ H‖ ^ 2 + ‖T - w • .id ℂ H‖ ^ 2 := by
  obtain ⟨_, u, hu_unit, hu_norm, -⟩ := T.maximalNumericalRange_nonempty
  have hlim : Tendsto (fun n ↦ 2 * ‖T (u n)‖ ^ 2 + 2 * ‖w‖ ^ 2) atTop
      (𝓝 (2 * ‖T‖ ^ 2 + 2 * ‖w‖ ^ 2)) :=
    ((hu_norm.pow 2).const_mul 2).add_const _
  refine le_of_tendsto hlim <| Filter.Eventually.of_forall fun n ↦ ?_
  have hpar := parallelogram_law_with_norm ℂ (T (u n)) (w • u n)
  rw [norm_smul, hu_unit n, mul_one] at hpar
  have h1 : ‖T (u n) + w • u n‖ ^ 2 ≤ ‖T + w • .id ℂ H‖ ^ 2 := by
    have hop : ‖(T + w • .id ℂ H) (u n)‖ ≤ ‖T + w • .id ℂ H‖ := by
      simpa [hu_unit n] using (T + w • .id ℂ H).le_opNorm (u n)
    rw [add_apply, smul_apply, id_apply] at hop
    nlinarith [norm_nonneg (T (u n) + w • u n)]
  have h2 : ‖T (u n) - w • u n‖ ^ 2 ≤ ‖T - w • .id ℂ H‖ ^ 2 := by
    have hop : ‖(T - w • .id ℂ H) (u n)‖ ≤ ‖T - w • .id ℂ H‖ := by
      simpa [hu_unit n] using (T - w • .id ℂ H).le_opNorm (u n)
    rw [sub_apply, smul_apply, id_apply] at hop
    nlinarith [norm_nonneg (T (u n) - w • u n)]
  linarith

/-- **Stampfli's unique scalar minimizer theorem**: on a nontrivial complex normed inner product
space `H`, there exists a unique scalar `c : ℂ` minimizing `z ↦ ‖T - z • .id ℂ H‖`. -/
theorem existsUnique_norm_sub_smul_id_le [Nontrivial H] (T : H →L[ℂ] H) :
    ∃! c : ℂ, ∀ z : ℂ, ‖T - c • .id ℂ H‖ ≤ ‖T - z • .id ℂ H‖ := by
  let f : ℂ → ℝ := fun z ↦ ‖T - z • .id ℂ H‖
  have hf_cont : Continuous f := by fun_prop
  let K : Set ℂ := Metric.closedBall 0 (2 * ‖T‖)
  have h0K : (0 : ℂ) ∈ K := by simp [K, norm_nonneg]
  obtain ⟨c, -, hc_min⟩ := (isCompact_closedBall (0 : ℂ) (2 * ‖T‖)).exists_isMinOn
    ⟨0, h0K⟩ hf_cont.continuousOn
  have hc_all : ∀ z : ℂ, f c ≤ f z := fun z ↦ by
    by_cases hzK : z ∈ K
    · exact hc_min hzK
    · have hz_gt : 2 * ‖T‖ < ‖z‖ := by simpa [K] using hzK
      have hf0 : f c ≤ ‖T‖ := (hc_min h0K).trans_eq (by simp [f])
      have htri : ‖z‖ ≤ ‖T‖ + f z := by
        have h1 : ‖z • (.id ℂ H : H →L[ℂ] H)‖ = ‖z‖ := by rw [norm_smul, norm_id, mul_one]
        have h2 := norm_sub_le T (T - z • .id ℂ H)
        rw [sub_sub_cancel, h1] at h2
        exact h2
      linarith
  refine ⟨c, hc_all, fun c' hc' ↦ ?_⟩
  have heq : f c' = f c := le_antisymm (hc' c) (hc_all c')
  set mid : ℂ := (c + c') / 2
  set w : ℂ := (c' - c) / 2
  have hadd : (T - mid • .id ℂ H) + w • .id ℂ H = T - c • .id ℂ H := by
    ext x; simp only [add_apply, sub_apply, smul_apply, id_apply, mid, w]; module
  have hsub : (T - mid • .id ℂ H) - w • .id ℂ H = T - c' • .id ℂ H := by
    ext x; simp only [sub_apply, smul_apply, id_apply, mid, w]; module
  have hpar := two_mul_norm_sq_add_le_norm_add_smul_id_sq (T - mid • .id ℂ H) w
  rw [hadd, hsub] at hpar
  have hmid : f c ≤ ‖T - mid • .id ℂ H‖ := hc_all mid
  have hw0 : ‖w‖ ^ 2 ≤ 0 := by
    dsimp only [f] at heq hmid
    nlinarith [norm_nonneg (T - c • .id ℂ H), norm_nonneg (T - mid • .id ℂ H)]
  have hw_eq0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hw0 (sq_nonneg _)))
  dsimp only [w] at hw_eq0
  linear_combination 2 * hw_eq0

/-- Stampfli's *scalar center* of `T : H →L[ℂ] H` on a nontrivial space `H`: the unique scalar
`c : ℂ` minimizing `z ↦ ‖T - z • .id ℂ H‖`. -/
noncomputable def scalarCenter [Nontrivial H] (T : H →L[ℂ] H) : ℂ :=
  T.existsUnique_norm_sub_smul_id_le.choose

theorem scalarCenter_def [Nontrivial H] (T : H →L[ℂ] H) :
    T.scalarCenter = T.existsUnique_norm_sub_smul_id_le.choose := by rfl

/-- Minimality specification for `T.scalarCenter`. -/
theorem scalarCenter_spec [Nontrivial H] (T : H →L[ℂ] H) (z : ℂ) :
    ‖T - T.scalarCenter • .id ℂ H‖ ≤ ‖T - z • .id ℂ H‖ :=
  T.existsUnique_norm_sub_smul_id_le.choose_spec.1 z

/-- Uniqueness characterization of `T.scalarCenter`. -/
theorem eq_scalarCenter_of_forall_norm_le [Nontrivial H] {T : H →L[ℂ] H} {c : ℂ}
    (hc : ∀ z : ℂ, ‖T - c • .id ℂ H‖ ≤ ‖T - z • .id ℂ H‖) :
    c = T.scalarCenter :=
  T.existsUnique_norm_sub_smul_id_le.choose_spec.2 c hc

/-- `‖T - T.scalarCenter • .id ℂ H‖` equals the infimum `⨅ z : ℂ, ‖T - z • .id ℂ H‖`. -/
theorem norm_sub_scalarCenter_eq_ciInf [Nontrivial H] (T : H →L[ℂ] H) :
    ‖T - T.scalarCenter • .id ℂ H‖ = ⨅ z : ℂ, ‖T - z • .id ℂ H‖ :=
  le_antisymm (le_ciInf T.scalarCenter_spec)
    (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ T.scalarCenter)

/-- **Stampfli's Birkhoff–James characterization**: on a nontrivial complex normed inner product
space `H`, `∀ z : ℂ, ‖T‖ ≤ ‖T - z • .id ℂ H‖` holds iff `(0 : ℂ) ∈ T.maximalNumericalRange`. -/
theorem forall_norm_le_sub_smul_id_iff_zero_mem_maximalNumericalRange [Nontrivial H]
    (T : H →L[ℂ] H) :
    (∀ z : ℂ, ‖T‖ ≤ ‖T - z • .id ℂ H‖) ↔ (0 : ℂ) ∈ T.maximalNumericalRange := by
  refine ⟨fun hmin ↦ ?_, fun h0 z ↦ ?_⟩
  · by_contra h0_not_mem
    rcases eq_or_lt_of_le (norm_nonneg T) with h0_norm | hT_pos
    · have hT0 : T = 0 := norm_eq_zero.mp h0_norm.symm
      obtain ⟨v, hv⟩ := exists_ne (0 : H)
      exact h0_not_mem ⟨fun _ ↦ unitVec v, fun _ ↦ norm_unitVec hv, by simp [hT0], by simp [hT0]⟩
    · obtain ⟨f, δ, hf0, hf_gt⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ)
        T.convex_maximalNumericalRange T.isClosed_maximalNumericalRange h0_not_mem
      rw [map_zero, RCLike.re_to_complex, Complex.zero_re] at hf0
      set α : ℂ := f 1
      have hf_eq : ∀ w : ℂ, f w = α * w := fun w ↦ by
        conv_lhs => rw [show w = w • (1 : ℂ) by simp, map_smul, smul_eq_mul, mul_comm]
      obtain ⟨w₀, hw₀⟩ := T.maximalNumericalRange_nonempty
      have hα_ne : α ≠ 0 := by
        intro hα0
        have hgt := hf_gt w₀ hw₀
        rw [hf_eq w₀, hα0, zero_mul, RCLike.re_to_complex, Complex.zero_re] at hgt
        linarith
      have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne
      set z₀ : ℂ := (((‖α‖)⁻¹ : ℝ) : ℂ) * star α
      have hz₀_norm : ‖z₀‖ = 1 := by
        dsimp only [z₀]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos),
          norm_star, inv_mul_cancel₀ hα_pos.ne']
      set η : ℝ := δ / ‖α‖
      have hη_pos : 0 < η := div_pos hf0 hα_pos
      have hsep : ∀ w ∈ T.maximalNumericalRange, η < RCLike.re (star z₀ * w) := fun w hw ↦ by
        have hsz : star z₀ * w = (((‖α‖)⁻¹ : ℝ) : ℂ) * (α * w) := by
          dsimp only [z₀]
          rw [star_mul', star_star, RCLike.star_def, Complex.conj_ofReal, mul_assoc]
        dsimp only [η]
        rw [hsz, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, div_eq_inv_mul]
        exact mul_lt_mul_of_pos_left (by simpa [hf_eq w, RCLike.re_to_complex] using hf_gt w hw)
          (inv_pos.mpr hα_pos)
      have hex_k : ∃ k : ℕ, ∀ x : H, ‖x‖ = 1 →
          ‖T x‖ ≤ ‖T‖ - 1 / ((k : ℝ) + 1) ∨ η / 2 ≤ RCLike.re (star z₀ * ⟪x, T x⟫_ℂ) := by
        by_contra hnot
        push Not at hnot
        choose u hu_unit hu_norm_gt hu_re_lt using hnot
        have hu_norm : Tendsto (fun k ↦ ‖T (u k)‖) atTop (𝓝 ‖T‖) := by
          have hlow : Tendsto (fun k : ℕ ↦ ‖T‖ - 1 / ((k : ℝ) + 1)) atTop (𝓝 ‖T‖) := by
            simpa using (tendsto_const_nhds (x := ‖T‖)).sub
              tendsto_one_div_add_atTop_nhds_zero_nat
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
            (fun k ↦ (hu_norm_gt k).le) fun k ↦ by simpa [hu_unit k] using T.le_opNorm (u k)
        obtain ⟨w, -, φ, hφ, hφ_lim⟩ :=
          (isCompact_closedBall (0 : ℂ) ‖T‖).tendsto_subseq (x := fun k ↦ ⟪u k, T (u k)⟫_ℂ)
            fun k ↦ T.numericalRange_subset_closedBall (T.inner_apply_self_mem_numericalRange
              (hu_unit k))
        have hw_mem : w ∈ T.maximalNumericalRange :=
          ⟨u ∘ φ, fun m ↦ hu_unit (φ m), hu_norm.comp hφ.tendsto_atTop, hφ_lim⟩
        have hre_lim : Tendsto (fun m ↦ RCLike.re (star z₀ * ⟪u (φ m), T (u (φ m))⟫_ℂ)) atTop
            (𝓝 (RCLike.re (star z₀ * w))) :=
          (Complex.continuous_re.continuousAt.tendsto).comp (hφ_lim.const_mul (star z₀))
        have hle_half : RCLike.re (star z₀ * w) ≤ η / 2 :=
          le_of_tendsto hre_lim (Filter.Eventually.of_forall fun m ↦ (hu_re_lt (φ m)).le)
        linarith [hsep w hw_mem]
      obtain ⟨k₀, hk₀⟩ := hex_k
      set ε₁ : ℝ := 1 / ((k₀ : ℝ) + 1)
      have hε₁_pos : 0 < ε₁ := by positivity
      set r : ℝ := min (min (ε₁ / 3) (η / 3)) (‖T‖ / 2)
      have hr_pos : 0 < r := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have hr_ε₁ : r ≤ ε₁ / 3 := (min_le_left _ _).trans (min_le_left _ _)
      have hr_η : r ≤ η / 3 := (min_le_left _ _).trans (min_le_right _ _)
      have hr_T : r ≤ ‖T‖ / 2 := min_le_right _ _
      set z : ℂ := (r : ℂ) * z₀
      have hz_norm : ‖z‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos, hz₀_norm, mul_one]
      set M₁ : ℝ := max 0 (‖T‖ - ε₁) + r
      have hM₁_lt : M₁ < ‖T‖ := by
        rcases le_or_gt (‖T‖ - ε₁) 0 with hle | hgt
        · rw [show M₁ = r by simp [M₁, max_eq_left hle]]; linarith
        · rw [show M₁ = ‖T‖ - ε₁ + r by simp [M₁, max_eq_right hgt.le]]; linarith
      have hrη_pos : 0 < r * (η - r) := mul_pos hr_pos (by linarith)
      set δ₂ : ℝ := min (‖T‖ / 2) (r * (η - r) / (2 * ‖T‖))
      have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (by positivity)
      have hδ₂_le : δ₂ ≤ ‖T‖ / 2 := min_le_left _ _
      set M₂ : ℝ := ‖T‖ - δ₂
      have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; linarith
      have hM₂_lt : M₂ < ‖T‖ := sub_lt_self ‖T‖ hδ₂_pos
      set M' : ℝ := max M₁ M₂
      have hM'_nn : 0 ≤ M' := le_max_of_le_right hM₂_nn
      have hM'_lt : M' < ‖T‖ := max_lt hM₁_lt hM₂_lt
      have hunit_bd : ∀ x : H, ‖x‖ = 1 → ‖(T - z • .id ℂ H) x‖ ≤ M' := fun x hx ↦ by
        rcases hk₀ x hx with hcase1 | hcase2
        · refine ((norm_sub_le (T x) (z • x)).trans ?_).trans (le_max_left M₁ M₂)
          rw [norm_smul, hx, mul_one, hz_norm]
          exact add_le_add (hcase1.trans (le_max_right 0 _)) le_rfl
        · suffices hsq : ‖(T - z • .id ℂ H) x‖ ^ 2 ≤ M₂ ^ 2 by
            have hle : ‖(T - z • .id ℂ H) x‖ ≤ M₂ := by
              nlinarith [norm_nonneg ((T - z • .id ℂ H) x)]
            exact hle.trans (le_max_right M₁ M₂)
          rw [sub_apply, smul_apply, id_apply]
          have hsub := @norm_sub_sq ℂ H _ _ _ (T x) (z • x)
          rw [norm_smul, hx, mul_one, hz_norm] at hsub
          have hre : RCLike.re ⟪T x, z • x⟫_ℂ = r * RCLike.re (star z₀ * ⟪x, T x⟫_ℂ) := by
            rw [inner_smul_right, ← RCLike.conj_re, map_mul, inner_conj_symm,
              show starRingEnd ℂ z = (r : ℂ) * star z₀ by
                dsimp only [z]; rw [map_mul, Complex.conj_ofReal, RCLike.star_def],
              mul_assoc, ← Complex.real_smul, RCLike.smul_re]
          have hop_x : ‖T x‖ ^ 2 ≤ ‖T‖ ^ 2 := by
            have h := T.le_opNorm x; rw [hx, mul_one] at h; nlinarith [norm_nonneg (T x)]
          have h2Tδ : 2 * ‖T‖ * δ₂ ≤ r * (η - r) := by
            have hle : δ₂ ≤ r * (η - r) / (2 * ‖T‖) := min_le_right _ _
            have hmul := (le_div_iff₀ (by positivity)).mp hle
            linarith
          dsimp only [M₂]
          nlinarith [sq_nonneg δ₂]
      have hop_lt : ‖T - z • .id ℂ H‖ ≤ M' :=
        opNorm_le_bound _ hM'_nn fun y ↦ by
          by_cases hy : y = 0
          · simp [hy]
          · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
            have hu := hunit_bd (unitVec y) (norm_unitVec hy)
            dsimp only [unitVec] at hu
            rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hy_pos] at hu
            exact ((inv_mul_le_iff₀ hy_pos).mp hu).trans_eq (mul_comm _ _)
      linarith [hmin z]
  · obtain ⟨u, hu_unit, hu_norm, hu_inner⟩ := mem_maximalNumericalRange_iff.mp h0
    have hlim : Tendsto
        (fun n ↦ ‖T (u n)‖ ^ 2 - 2 * RCLike.re (z * star ⟪u n, T (u n)⟫_ℂ) + ‖z‖ ^ 2)
        atTop (𝓝 (‖T‖ ^ 2 - 2 * RCLike.re (z * star (0 : ℂ)) + ‖z‖ ^ 2)) := by
      refine (((hu_norm.pow 2).sub ?_).add_const (‖z‖ ^ 2))
      exact (((Complex.continuous_re.continuousAt.tendsto).comp
        (((continuous_star.continuousAt.tendsto).comp hu_inner).const_mul z)).const_mul 2)
    simp only [star_zero, mul_zero, RCLike.re_to_complex, Complex.zero_re, sub_zero] at hlim
    have hsq_le : ‖T‖ ^ 2 + ‖z‖ ^ 2 ≤ ‖T - z • .id ℂ H‖ ^ 2 := by
      refine le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
      have hsub := @norm_sub_sq ℂ H _ _ _ (T (u n)) (z • u n)
      have hre : RCLike.re ⟪T (u n), z • u n⟫_ℂ = (z * star ⟪u n, T (u n)⟫_ℂ).re := by
        rw [inner_smul_right, RCLike.star_def, inner_conj_symm, RCLike.re_to_complex]
      rw [hre, norm_smul, hu_unit n, mul_one] at hsub
      have hop : ‖(T - z • .id ℂ H) (u n)‖ ≤ ‖T - z • .id ℂ H‖ := by
        simpa [hu_unit n] using (T - z • .id ℂ H).le_opNorm (u n)
      rw [sub_apply, smul_apply, id_apply] at hop
      nlinarith [norm_nonneg (T (u n) - z • u n)]
    nlinarith [sq_nonneg ‖z‖, norm_nonneg T, norm_nonneg (T - z • .id ℂ H)]

/-- **Bhatia–Šemrl zero-in-maximal-numerical-range theorem**: on a nontrivial complex normed inner
product space `H`, `(0 : ℂ) ∈ (T - T.scalarCenter • .id ℂ H).maximalNumericalRange`. -/
theorem zero_mem_maximalNumericalRange_sub_scalarCenter [Nontrivial H] (T : H →L[ℂ] H) :
    (0 : ℂ) ∈ (T - T.scalarCenter • .id ℂ H).maximalNumericalRange := by
  rw [← forall_norm_le_sub_smul_id_iff_zero_mem_maximalNumericalRange]
  intro z
  have hsub : T - T.scalarCenter • .id ℂ H - z • .id ℂ H =
      T - (T.scalarCenter + z) • .id ℂ H := by
    ext x; simp only [sub_apply, smul_apply, id_apply]; module
  rw [hsub]
  exact T.scalarCenter_spec (T.scalarCenter + z)

/-- Explicit unit-sequence form of Bhatia–Šemrl's criterion: there exists a unit sequence
`u : ℕ → H` satisfying `‖(T - T.scalarCenter • id) (u n)‖ → ‖T - T.scalarCenter • id‖` and
`⟪u n, T (u n)⟫_ℂ → T.scalarCenter`. -/
theorem exists_unit_seq_tendsto_scalarCenter [Nontrivial H] (T : H →L[ℂ] H) :
    ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
      Tendsto (fun n ↦ ‖(T - T.scalarCenter • .id ℂ H) (u n)‖) atTop
        (𝓝 ‖T - T.scalarCenter • .id ℂ H‖) ∧
      Tendsto (fun n ↦ ⟪u n, T (u n)⟫_ℂ) atTop (𝓝 T.scalarCenter) := by
  simpa [zero_add] using (mem_maximalNumericalRange_sub_smul_id_iff T T.scalarCenter 0).mp
    T.zero_mem_maximalNumericalRange_sub_scalarCenter

/-! ### Constrained Orthogonal-Pair Distance Formula and Rank-One Sharpness -/

/-- The set `{r : ℝ | ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ r = ‖⟪T x, y⟫_ℂ‖}` is bounded
above (by `‖T‖`, and in fact by `‖T - z • .id ℂ H‖` for every `z : ℂ`). -/
theorem bddAbove_orthogPairNormSet (T : H →L[ℂ] H) :
    BddAbove {r : ℝ | ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ r = ‖⟪T x, y⟫_ℂ‖} :=
  ⟨‖T‖, by
    rintro _ ⟨x, y, hx, hy, -, rfl⟩
    exact (norm_inner_le_norm (T x) y).trans (by simpa [hx, hy] using T.le_opNorm x)⟩

private lemma le_norm_sub_smul_id_of_mem_orthogPairNormSet (T : H →L[ℂ] H) (z : ℂ) {r : ℝ}
    (hr : r ∈ {r : ℝ | ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ r = ‖⟪T x, y⟫_ℂ‖}) :
    r ≤ ‖T - z • .id ℂ H‖ := by
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hr
  have hinner : ⟪T x, y⟫_ℂ = ⟪(T - z • .id ℂ H) x, y⟫_ℂ := by
    rw [sub_apply, smul_apply, id_apply, inner_sub_left, inner_smul_left, hxy, mul_zero, sub_zero]
  rw [hinner]
  exact (norm_inner_le_norm _ y).trans
    (by simpa [hx, hy] using (T - z • .id ℂ H).le_opNorm x)

/-- Under `1 < Module.rank ℂ H`, the orthogonal-pair norm set of `T` is nonempty. -/
theorem orthogPairNormSet_nonempty (hrank : 1 < Module.rank ℂ H) (T : H →L[ℂ] H) :
    {r : ℝ | ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ r = ‖⟪T x, y⟫_ℂ‖}.Nonempty := by
  have : Nontrivial H := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hrank)
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : H)
  set x : H := unitVec v₁
  have hx : ‖x‖ = 1 := norm_unitVec hv₁
  have hx_ne : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; exact zero_ne_one hx
  obtain ⟨v₂, hli⟩ := exists_linearIndependent_pair_of_one_lt_rank hrank hx_ne
  set w : H := v₂ - ⟪x, v₂⟫_ℂ • x
  have hxw : ⟪x, w⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one,
      one_pow, mul_one, sub_self]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv₂_eq : v₂ = ⟪x, v₂⟫_ℂ • x := sub_eq_zero.mp hw0
    have hrel : (-⟪x, v₂⟫_ℂ) • (![x, v₂] 0) + (1 : ℂ) • (![x, v₂] 1) = 0 := by
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [one_smul, neg_smul, ← hv₂_eq, neg_add_cancel]
    have hlin := Fintype.linearIndependent_iff.mp hli ![-⟪x, v₂⟫_ℂ, 1]
      (by simpa [Fin.sum_univ_two] using hrel) 1
    exact one_ne_zero hlin
  set y : H := unitVec w
  have hy : ‖y‖ = 1 := norm_unitVec hw_ne
  have hxy : ⟪x, y⟫_ℂ = 0 := by dsimp only [y, unitVec]; rw [inner_smul_right, hxw, mul_zero]
  exact ⟨‖⟪T x, y⟫_ℂ‖, x, y, hx, hy, hxy, rfl⟩

/-- Exact rank characterization: the orthogonal-pair norm set is nonempty if and only if
`1 < Module.rank ℂ H`. -/
theorem orthogPairNormSet_nonempty_iff (T : H →L[ℂ] H) :
    {r : ℝ | ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ r = ‖⟪T x, y⟫_ℂ‖}.Nonempty ↔
      1 < Module.rank ℂ H := by
  refine ⟨fun ⟨_, x, y, hx, hy, hxy, _⟩ ↦ ?_, fun hrank ↦ orthogPairNormSet_nonempty hrank T⟩
  have horth : Orthonormal ℂ ![x, y] := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [hx, hy]
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hxy
      · change ⟪y, x⟫_ℂ = 0; rw [← inner_conj_symm, hxy, map_zero]
      · exact absurd rfl hij
  have hle : (2 : Cardinal) ≤ Module.rank ℂ H := by
    simpa using horth.linearIndependent.cardinal_lift_le_rank
  exact (by norm_num : (1 : Cardinal) < 2).trans_le hle

/-- When `Module.rank ℂ H ≤ 1`, no orthogonal pair of unit vectors exists in `H`, so the
orthogonal-pair norm set is `∅`. -/
theorem orthogPairNormSet_eq_empty_of_rank_le_one (hrank : Module.rank ℂ H ≤ 1) (T : H →L[ℂ] H) :
    {r : ℝ | ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ r = ‖⟪T x, y⟫_ℂ‖} = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp fun hne ↦
    not_lt_of_ge hrank ((orthogPairNormSet_nonempty_iff T).mp hne)

/-- Sharpness check in dimension `1`: when `Module.finrank ℂ H = 1`, the orthogonal-pair norm set
is `∅`. -/
theorem orthogPairNormSet_eq_empty_of_finrank_eq_one (hfin : Module.finrank ℂ H = 1)
    (T : H →L[ℂ] H) :
    {r : ℝ | ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ r = ‖⟪T x, y⟫_ℂ‖} = ∅ := by
  have hfin_pos : 0 < Module.finrank ℂ H := by omega
  have : Module.Finite ℂ H := Module.finite_of_finrank_pos hfin_pos
  have hrank : Module.rank ℂ H ≤ 1 := by
    rw [← Module.finrank_eq_rank ℂ H, hfin, Nat.cast_one]
  exact orthogPairNormSet_eq_empty_of_rank_le_one hrank T

/-- Concrete sharpness instance on `H = ℂ`: the orthogonal-pair norm set is `∅` for every
`T : ℂ →L[ℂ] ℂ`. -/
theorem orthogPairNormSet_eq_empty_complex (T : ℂ →L[ℂ] ℂ) :
    {r : ℝ | ∃ x y : ℂ, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ r = ‖⟪T x, y⟫_ℂ‖} = ∅ :=
  orthogPairNormSet_eq_empty_of_finrank_eq_one (Module.finrank_self ℂ) T

/-- **Apostol–Fialkow–Herrero–Voiculescu / Li–Mehta–Rodman constrained orthogonal-pair formula**:
when `1 < Module.rank ℂ H`, the minimum operator distance from `T` to scalar multiples of the
identity equals `sSup {r : ℝ | ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ r = ‖⟪T x, y⟫_ℂ‖}`. -/
theorem norm_sub_scalarCenter_eq_sSup_orthog [Nontrivial H] (hrank : 1 < Module.rank ℂ H)
    (T : H →L[ℂ] H) :
    ‖T - T.scalarCenter • .id ℂ H‖ =
      sSup {r : ℝ | ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ r = ‖⟪T x, y⟫_ℂ‖} := by
  set S_set := {r : ℝ | ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ r = ‖⟪T x, y⟫_ℂ‖}
  have hne : S_set.Nonempty := orthogPairNormSet_nonempty hrank T
  have hbdd : BddAbove S_set := bddAbove_orthogPairNormSet T
  refine le_antisymm ?_ (csSup_le hne fun r hr ↦
    le_norm_sub_smul_id_of_mem_orthogPairNormSet T T.scalarCenter hr)
  set S : H →L[ℂ] H := T - T.scalarCenter • .id ℂ H
  rcases eq_or_lt_of_le (norm_nonneg S) with h0 | hS_pos
  · rw [← h0]
    obtain ⟨r₀, hr₀⟩ := hne
    have hr₀_nn : 0 ≤ r₀ := by rcases hr₀ with ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _
    exact hr₀_nn.trans (le_csSup hbdd hr₀)
  · obtain ⟨u, hu_unit, hu_norm, hu_inner⟩ :=
      mem_maximalNumericalRange_iff.mp T.zero_mem_maximalNumericalRange_sub_scalarCenter
    set w : ℕ → H := fun n ↦ S (u n) - ⟪u n, S (u n)⟫_ℂ • u n
    have huw_orth : ∀ n, ⟪u n, w n⟫_ℂ = 0 := fun n ↦ by
      dsimp only [w]
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_unit n,
        RCLike.ofReal_one, one_pow, mul_one, sub_self]
    have hw_sq : ∀ n, ‖w n‖ ^ 2 = ‖S (u n)‖ ^ 2 - ‖⟪u n, S (u n)⟫_ℂ‖ ^ 2 := fun n ↦ by
      have hdecomp : S (u n) = ⟪u n, S (u n)⟫_ℂ • u n + w n := by simp [w]
      have hpyth : ‖S (u n)‖ ^ 2 = ‖⟪u n, S (u n)⟫_ℂ • u n‖ ^ 2 + ‖w n‖ ^ 2 := by
        conv_lhs => rw [hdecomp]
        rw [@norm_add_sq ℂ, inner_smul_left, huw_orth n, mul_zero, map_zero, mul_zero, add_zero]
      rw [norm_smul, hu_unit n, mul_one] at hpyth
      linarith
    have hw_sq_lim : Tendsto (fun n ↦ ‖w n‖ ^ 2) atTop (𝓝 (‖S‖ ^ 2)) := by
      have h0 : (‖S‖ ^ 2 - ‖(0 : ℂ)‖ ^ 2 : ℝ) = ‖S‖ ^ 2 := by simp
      rw [← h0]
      exact ((hu_norm.pow 2).sub (hu_inner.norm.pow 2)).congr fun n ↦ (hw_sq n).symm
    have hw_lim : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 ‖S‖) := by
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hw_sq_lim
      rw [Function.comp_def, Real.sqrt_sq (norm_nonneg S)] at hsqrt
      exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    refine le_of_tendsto hw_lim ?_
    filter_upwards [hw_lim.eventually (lt_mem_nhds hS_pos)] with n hn_pos
    have hw_ne : w n ≠ 0 := norm_pos_iff.mp hn_pos
    set y : H := unitVec (w n)
    have hy_unit : ‖y‖ = 1 := norm_unitVec hw_ne
    have huy_orth : ⟪u n, y⟫_ℂ = 0 := by
      dsimp only [y, unitVec]; rw [inner_smul_right, huw_orth n, mul_zero]
    have hTy_eq : ‖⟪T (u n), y⟫_ℂ‖ = ‖w n‖ := by
      have hTS : ⟪T (u n), y⟫_ℂ = ⟪S (u n), y⟫_ℂ := by
        dsimp only [S]
        rw [sub_apply, smul_apply, id_apply, inner_sub_left, inner_smul_left, huy_orth, mul_zero,
          sub_zero]
      have hSy : ⟪S (u n), y⟫_ℂ = (‖w n‖ : ℂ) := by
        have hdecomp : S (u n) = ⟪u n, S (u n)⟫_ℂ • u n + w n := by simp [w]
        rw [hdecomp, inner_add_left, inner_smul_left, huy_orth, mul_zero, zero_add]
        dsimp only [y, unitVec]
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
        have hne_c : (‖w n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
        rw [sq, inv_mul_cancel_left₀ hne_c]
      rw [hTS, hSy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_pos]
    exact le_csSup hbdd ⟨u n, y, hu_unit n, hy_unit, huy_orth, hTy_eq.symm⟩

/-- Infimum form of the constrained orthogonal-pair formula (without an explicit `[Nontrivial H]`
typeclass binder): when `1 < Module.rank ℂ H`, `(⨅ z : ℂ, ‖T - z • .id ℂ H‖)` equals
`sSup {r | ∃ x y, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ r = ‖⟪T x, y⟫_ℂ‖}`. -/
theorem ciInf_norm_sub_smul_id_eq_sSup_orthog (hrank : 1 < Module.rank ℂ H) (T : H →L[ℂ] H) :
    (⨅ z : ℂ, ‖T - z • .id ℂ H‖) =
      sSup {r : ℝ | ∃ x y : H, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧ r = ‖⟪T x, y⟫_ℂ‖} := by
  have : Nontrivial H := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hrank)
  rw [← T.norm_sub_scalarCenter_eq_ciInf, norm_sub_scalarCenter_eq_sSup_orthog hrank T]

end ScalarCenter

end ContinuousLinearMap
