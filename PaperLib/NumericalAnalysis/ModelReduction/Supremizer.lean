module

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Supremizer Stabilization, Weighted Gram–Matrix POD, and Enriched Span Bounds

Reusable numerical analysis infrastructure for inf–sup stabilization of reduced-order
saddle-point models and weighted Gram–matrix Sirovich Proper Orthogonal Decomposition (POD):

1. **Riesz velocity supremizer and inf–sup preservation**: `supremizerMap` ($T_b = R_V^{-1} \circ
   b^{\mathsf{T}} : Q \to V$), variational inner-product identities, uniqueness, isometric
   dual-norm and operator-norm identities, quadratic realization $b(T_b q, q) = \|T_b q\|^2$,
   exact Ballarin–Manzoni–Quarteroni–Rozza reduced inf–sup preservation, and quantitative
   approximate supremizer inf–sup stability with constant $\beta - \delta$.
2. **Weighted Gram–matrix Sirovich POD**: `weightedCorrelationMatrix` ($C_{X, S} = S^{\mathsf{T}}
   X S$) with bridge to `PaperLib.ReducedOrder.snapshotCorrelationMatrix` at $X = I_N$, symmetry,
   Hermiticity, quadratic form $v^{\mathsf{T}} C_{X, S} v = \|S v\|_X^2$, positive
   semidefiniteness, `IsWeightedCorrelationEigenSystem`, unconditional spectral existence,
   `weightedPodMode`, `weightedPodBasis`, $X$-orthonormality ($W^{\mathsf{T}} X W = I_d$), and exact
   trace-energy identities $\mathrm{tr}(C_{X, S}) = \sum_m \|s_m\|_X^2 = \sum_j \lambda_j$.
3. **Block-zero-padded snapshot matrices**: `blockPadCols` and `blockPadVec` via `finProdFinEquiv`,
   block-diagonal structure and trace invariance of `weightedCorrelationMatrix`, strict dimension
   growth ($B M \neq M$ for $B \ge 2$, $M \ge 1$), eigenpair lifting preserving `weightedPodMode`
   identically in $\mathbb{R}^N$, and full sorted eigensystem lifting.
4. **Supremizer-enriched span dimension bounds and sharpness**: `enrichedModeFamily`, span-sup
   identity, unconditional bound $\dim \mathrm{span}(\Phi \oplus \Psi) \le n_1 + n_2$, linear
   independence equivalence, and sharp equality via subspace disjointness.

## Main declarations

- `PaperLib.ReducedOrder.supremizerMap`, `PaperLib.ReducedOrder.inner_supremizerMap_left`,
  `PaperLib.ReducedOrder.inner_supremizerMap_right`, `PaperLib.ReducedOrder.eq_supremizerMap_iff`,
  `PaperLib.ReducedOrder.norm_supremizerMap`, `PaperLib.ReducedOrder.b_supremizerMap_self`,
  `PaperLib.ReducedOrder.opNorm_supremizerMap_eq`,
  `PaperLib.ReducedOrder.norm_bilinearComp_flip_eq_of_supremizerMap_mem`,
  `PaperLib.ReducedOrder.satisfiesInfSupWith_bilinearComp_of_supremizerMap_mem`,
  `PaperLib.ReducedOrder.satisfiesInfSupWith_bilinearComp_of_approx_supremizerMap`.
- `PaperLib.ReducedOrder.weightedCorrelationMatrix`,
  `PaperLib.ReducedOrder.snapshotCorrelationMatrix_eq_smul_weightedCorrelationMatrix_one`,
  `PaperLib.ReducedOrder.isSymm_weightedCorrelationMatrix`,
  `PaperLib.ReducedOrder.isHermitian_weightedCorrelationMatrix`,
  `PaperLib.ReducedOrder.dotProduct_mulVec_weightedCorrelationMatrix`,
  `PaperLib.ReducedOrder.posSemidef_weightedCorrelationMatrix`,
  `PaperLib.ReducedOrder.IsWeightedCorrelationEigenSystem`,
  `PaperLib.ReducedOrder.exists_isWeightedCorrelationEigenSystem`,
  `PaperLib.ReducedOrder.weightedPodMode`,
  `PaperLib.ReducedOrder.weightedPodBasis`, `PaperLib.ReducedOrder.qInner_weightedPodMode`,
  `PaperLib.ReducedOrder.isQOrthonormal_weightedPodBasis`,
  `PaperLib.ReducedOrder.trace_weightedCorrelationMatrix_eq_sum_qNormSq`,
  `PaperLib.ReducedOrder.sum_qNormSq_snapshots_eq_sum_eigenvalues`.
- `PaperLib.ReducedOrder.blockPadCols`, `PaperLib.ReducedOrder.blockPadVec`,
  `PaperLib.ReducedOrder.weightedCorrelationMatrix_blockPadCols_apply`,
  `PaperLib.ReducedOrder.trace_weightedCorrelationMatrix_blockPadCols`,
  `PaperLib.ReducedOrder.blockPadCols_size_ne_and_exists_zero_block`,
  `PaperLib.ReducedOrder.weightedCorrelationMatrix_blockPadCols_eigenpair`,
  `PaperLib.ReducedOrder.weightedPodMode_blockPadCols_eq`,
  `PaperLib.ReducedOrder.exists_isWeightedCorrelationEigenSystem_blockPadCols`.
- `PaperLib.ReducedOrder.enrichedModeFamily`, `PaperLib.ReducedOrder.span_range_enrichedModeFamily`,
  `PaperLib.ReducedOrder.finrank_span_enrichedModeFamily_le`,
  `PaperLib.ReducedOrder.linearIndependent_enrichedModeFamily_iff`,
  `PaperLib.ReducedOrder.finrank_span_enrichedModeFamily_eq_add_iff_linearIndependent`,
  `PaperLib.ReducedOrder.finrank_span_enrichedModeFamily_eq_add_iff`.

## References

* Shiheng Zhang, Jingwei Hu, *A Reduced-Order Model for the High-Field
  Vlasov-Poisson-Fokker-Planck System Based on a Micro-Macro Decomposition*, arXiv:2610.25569
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace BigOperators Matrix

namespace PaperLib.ReducedOrder

/-! ### 1. Riesz Velocity Supremizer and Inf–Sup Stabilization -/

section InnerProjHelper

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma norm_sub_norm_sub_le_abs_inner_div_norm (s w : V) (hw : w ≠ 0) :
    ‖s‖ - ‖s - w‖ ≤ |⟪w, s⟫_ℝ| / ‖w‖ := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hw_sq_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hw_pos.ne'
  let c : ℝ := ⟪w, s⟫_ℝ / ‖w‖ ^ 2
  let w' : V := c • w
  have horth : ⟪w, s - w'⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp only [c]; field_simp [hw_sq_ne]; ring
  have hpyth : ‖s - w‖ ^ 2 = ‖s - w'‖ ^ 2 + ‖w' - w‖ ^ 2 := by
    have hsplit : s - w = (s - w') + (w' - w) := by abel
    have hcross : ⟪s - w', w' - w⟫_ℝ = 0 := by
      have hww : w' - w = (c - 1) • w := by simp [w', sub_smul]
      rw [hww, real_inner_smul_right, real_inner_comm, horth, mul_zero]
    rw [hsplit, norm_add_sq_real, hcross, mul_zero, add_zero]
  have hle_proj : ‖s - w'‖ ≤ ‖s - w‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖w' - w‖])
  have hw'_norm : ‖w'‖ = |⟪w, s⟫_ℝ| / ‖w‖ := by
    rw [show w' = c • w from rfl, norm_smul, Real.norm_eq_abs]; dsimp only [c]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hw_pos)]; field_simp [hw_pos.ne']
  have htri : ‖s‖ ≤ ‖w'‖ + ‖s - w'‖ := by simpa [add_sub_cancel] using norm_add_le w' (s - w')
  linarith

end InnerProjHelper

section Supremizer

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [SeminormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The Riesz velocity supremizer operator $T_b = R_V^{-1} \circ b^{\mathsf{T}} : Q \to V$
associated with a continuous bilinear constraint form `b : V →L[ℝ] Q →L[ℝ] ℝ`. For every `q : Q`,
`supremizerMap b q` is the unique Riesz representative of the functional `v ↦ b v q`. -/
noncomputable def supremizerMap (b : V →L[ℝ] Q →L[ℝ] ℝ) : Q →L[ℝ] V :=
  (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b.flip

/-- Definitional unfolding of `PaperLib.ReducedOrder.supremizerMap`. -/
theorem supremizerMap_def (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    supremizerMap b =
      (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        b.flip := by rfl

/-- Left variational identity: `⟪supremizerMap b q, v⟫_ℝ = b v q`. -/
@[simp, grind =]
theorem inner_supremizerMap_left (b : V →L[ℝ] Q →L[ℝ] ℝ) (q : Q) (v : V) :
    ⟪supremizerMap b q, v⟫_ℝ = b v q := by
  change ⟪(InnerProductSpace.toDual ℝ V).symm (b.flip q), v⟫_ℝ = b v q
  exact InnerProductSpace.toDual_symm_apply

/-- Right variational identity: `⟪v, supremizerMap b q⟫_ℝ = b v q`. -/
@[simp, grind =]
theorem inner_supremizerMap_right (b : V →L[ℝ] Q →L[ℝ] ℝ) (v : V) (q : Q) :
    ⟪v, supremizerMap b q⟫_ℝ = b v q := by rw [real_inner_comm, inner_supremizerMap_left]

/-- Uniqueness characterization of the Riesz velocity supremizer `supremizerMap b q`. -/
theorem eq_supremizerMap_iff (b : V →L[ℝ] Q →L[ℝ] ℝ) {s : V} {q : Q} :
    s = supremizerMap b q ↔ ∀ v : V, ⟪v, s⟫_ℝ = b v q :=
  ⟨fun h v ↦ h ▸ inner_supremizerMap_right b v q,
    fun h ↦ ext_inner_left ℝ fun v ↦ (h v).trans (inner_supremizerMap_right b v q).symm⟩

/-- Isometric dual-norm identity: `‖supremizerMap b q‖ = ‖b.flip q‖`. -/
@[simp, grind =]
theorem norm_supremizerMap (b : V →L[ℝ] Q →L[ℝ] ℝ) (q : Q) :
    ‖supremizerMap b q‖ = ‖b.flip q‖ :=
  (InnerProductSpace.toDual ℝ V).symm.norm_map (b.flip q)

/-- Quadratic realization identity: `b (supremizerMap b q) q = ‖supremizerMap b q‖ ^ 2`. -/
theorem b_supremizerMap_self (b : V →L[ℝ] Q →L[ℝ] ℝ) (q : Q) :
    b (supremizerMap b q) q = ‖supremizerMap b q‖ ^ 2 := by
  rw [← inner_supremizerMap_left, real_inner_self_eq_norm_sq]

/-- Operator-norm identity: `‖supremizerMap b‖ = ‖b.flip‖`. -/
theorem opNorm_supremizerMap_eq (b : V →L[ℝ] Q →L[ℝ] ℝ) : ‖supremizerMap b‖ = ‖b.flip‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b.flip) fun q ↦ ?_
    rw [norm_supremizerMap]; exact b.flip.le_opNorm q
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (supremizerMap b)) fun q ↦ ?_
    rw [← norm_supremizerMap]; exact (supremizerMap b).le_opNorm q

private lemma norm_supremizerMap_sub_le_norm_bilinearComp_flip (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (W : Submodule ℝ V) (Q_N : Submodule ℝ Q) (q : Q_N) {w : V} (hw : w ∈ W) :
    ‖supremizerMap b q.val‖ - ‖supremizerMap b q.val - w‖ ≤
      ‖(b.bilinearComp W.subtypeL Q_N.subtypeL).flip q‖ := by
  by_cases hw0 : w = 0
  · subst hw0; rw [sub_zero, sub_self]; exact norm_nonneg _
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    refine (norm_sub_norm_sub_le_abs_inner_div_norm (supremizerMap b q.val) w hw0).trans ?_
    rw [inner_supremizerMap_right, div_le_iff₀ hw_pos]
    have hbound := ((b.bilinearComp W.subtypeL Q_N.subtypeL).flip q).le_opNorm ⟨w, hw⟩
    have hval : ((b.bilinearComp W.subtypeL Q_N.subtypeL).flip q) ⟨w, hw⟩ = b w q.val := rfl
    have hnw : ‖(⟨w, hw⟩ : W)‖ = ‖w‖ := rfl
    rw [hval, Real.norm_eq_abs, hnw] at hbound
    exact hbound

/-- When `supremizerMap b q.1 ∈ W`, restricting `b.flip q.1` to `W` preserves its exact dual norm:
`‖(b.bilinearComp W.subtypeL Q_N.subtypeL).flip q‖ = ‖b.flip q.1‖`. -/
theorem norm_bilinearComp_flip_eq_of_supremizerMap_mem (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (W : Submodule ℝ V) (Q_N : Submodule ℝ Q) (q : Q_N) (hq : supremizerMap b q.val ∈ W) :
    ‖(b.bilinearComp W.subtypeL Q_N.subtypeL).flip q‖ = ‖b.flip q.val‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (b.flip q.val)) fun w ↦ ?_
    have hbound := (b.flip q.val).le_opNorm w.val
    have hval : ((b.bilinearComp W.subtypeL Q_N.subtypeL).flip q) w = (b.flip q.val) w.val := rfl
    have hnw : ‖w.val‖ = ‖w‖ := rfl
    rw [hval]; rwa [hnw] at hbound
  · have h := norm_supremizerMap_sub_le_norm_bilinearComp_flip b W Q_N q hq
    simpa only [sub_self, norm_zero, sub_zero, norm_supremizerMap] using h

/-- **Ballarin–Manzoni–Quarteroni–Rozza Exact Reduced Inf–Sup Preservation**: if `b.flip`
satisfies the inf–sup condition with constant `β > 0` and the reduced velocity space `W` contains
the Riesz supremizer `supremizerMap b q` for every `q ∈ Q_N`, then the restricted bilinear form
`b.bilinearComp W.subtypeL Q_N.subtypeL` satisfies the reduced inf–sup condition with the exact
same constant `β`. -/
theorem satisfiesInfSupWith_bilinearComp_of_supremizerMap_mem {b : V →L[ℝ] Q →L[ℝ] ℝ} {β : ℝ}
    (hβ : b.flip.SatisfiesInfSupWith β) (W : Submodule ℝ V) (Q_N : Submodule ℝ Q)
    (hW : ∀ q ∈ Q_N, supremizerMap b q ∈ W) :
    (b.bilinearComp W.subtypeL Q_N.subtypeL).flip.SatisfiesInfSupWith β := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hβ.pos, fun q ↦ ?_⟩
  rw [norm_bilinearComp_flip_eq_of_supremizerMap_mem b W Q_N q (hW q.val q.property)]
  exact hβ.mul_norm_le q.val

/-- **Approximate Supremizer Inf–Sup Stability**: if `b.flip` satisfies the inf–sup condition with
constant `β > 0`, every supremizer `supremizerMap b q` (`q ∈ Q_N`) is approximated in `W` to
relative accuracy `δ` (`‖supremizerMap b q - w‖ ≤ δ * ‖q‖`), and `0 < β - δ`, then the restricted
bilinear form satisfies the reduced inf–sup condition with constant `β - δ`. -/
theorem satisfiesInfSupWith_bilinearComp_of_approx_supremizerMap {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {β δ : ℝ} (hβ : b.flip.SatisfiesInfSupWith β) (W : Submodule ℝ V) (Q_N : Submodule ℝ Q)
    (happrox : ∀ q ∈ Q_N, ∃ w ∈ W, ‖supremizerMap b q - w‖ ≤ δ * ‖q‖) (hpos : 0 < β - δ) :
    (b.bilinearComp W.subtypeL Q_N.subtypeL).flip.SatisfiesInfSupWith (β - δ) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hpos, fun q ↦ ?_⟩
  obtain ⟨w, hwW, hw_err⟩ := happrox q.val q.property
  have hpt := norm_supremizerMap_sub_le_norm_bilinearComp_flip b W Q_N q hwW
  have hinf := hβ.mul_norm_le q.val
  rw [← norm_supremizerMap b q.val] at hinf
  have hnq : ‖q‖ = ‖q.val‖ := rfl
  rw [hnq]; linarith

end Supremizer

/-! ### 2. Weighted Gram–Matrix Sirovich POD -/

section WeightedPod

variable {N M : ℕ}

/-- The weighted snapshot correlation matrix $C_{X, S} = S^{\mathsf{T}} X S \in \mathbb{R}^{M \times
M}$ associated with a weight matrix `X : Matrix (Fin N) (Fin N) ℝ` and snapshot matrix
`S : Matrix (Fin N) (Fin M) ℝ`. -/
def weightedCorrelationMatrix (X : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ := Sᵀ * X * S

/-- Definitional unfolding of `PaperLib.ReducedOrder.weightedCorrelationMatrix`. -/
theorem weightedCorrelationMatrix_def (X : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) : weightedCorrelationMatrix X S = Sᵀ * X * S := by rfl

/-- Entrywise weighted inner-product formula for `weightedCorrelationMatrix`: the `(i, j)` entry is
the $X$-inner product of the `i`-th and `j`-th snapshot columns of `S`. -/
@[simp, grind =]
theorem weightedCorrelationMatrix_apply (X : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (i j : Fin M) :
    weightedCorrelationMatrix X S i j = (fun r ↦ S r i) ⬝ᵥ (X *ᵥ fun r ↦ S r j) := by
  rw [weightedCorrelationMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, dotProduct, Matrix.mulVec, Matrix.mul_apply]

/-- Bridge between `PaperLib.ReducedOrder.snapshotCorrelationMatrix` on `EuclideanSpace ℝ (Fin N)`
and `weightedCorrelationMatrix` with identity weight matrix `X = 1`. -/
theorem snapshotCorrelationMatrix_eq_smul_weightedCorrelationMatrix_one
    (S : Matrix (Fin N) (Fin M) ℝ) :
    snapshotCorrelationMatrix (fun j : Fin M ↦ WithLp.toLp 2 (fun r : Fin N ↦ S r j)) =
      (M : ℝ)⁻¹ • weightedCorrelationMatrix (1 : Matrix (Fin N) (Fin N) ℝ) S := by
  ext i j
  simp only [snapshotCorrelationMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    weightedCorrelationMatrix_apply, Matrix.one_mulVec, dotProduct, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Symmetry of `weightedCorrelationMatrix X S` whenever `X` is symmetric. -/
theorem isSymm_weightedCorrelationMatrix {X : Matrix (Fin N) (Fin N) ℝ} (hX : X.IsSymm)
    (S : Matrix (Fin N) (Fin M) ℝ) : (weightedCorrelationMatrix X S).IsSymm := by
  rw [weightedCorrelationMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hX.eq, Matrix.mul_assoc]

/-- Hermiticity of `weightedCorrelationMatrix X S` whenever `X` is symmetric. -/
theorem isHermitian_weightedCorrelationMatrix {X : Matrix (Fin N) (Fin N) ℝ} (hX : X.IsSymm)
    (S : Matrix (Fin N) (Fin M) ℝ) : (weightedCorrelationMatrix X S).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (isSymm_weightedCorrelationMatrix hX S).eq

/-- Quadratic-form identity:
`v ⬝ᵥ (weightedCorrelationMatrix X S *ᵥ v) = (S *ᵥ v) ⬝ᵥ (X *ᵥ (S *ᵥ v))`
for any weight matrix `X`, snapshot matrix `S`, and coefficient vector `v`. -/
theorem dotProduct_mulVec_weightedCorrelationMatrix (X : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (v : Fin M → ℝ) :
    v ⬝ᵥ (weightedCorrelationMatrix X S *ᵥ v) = (S *ᵥ v) ⬝ᵥ (X *ᵥ (S *ᵥ v)) := by
  rw [weightedCorrelationMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Positive semidefiniteness of `weightedCorrelationMatrix X S` whenever `X.PosSemidef`. -/
theorem posSemidef_weightedCorrelationMatrix {X : Matrix (Fin N) (Fin N) ℝ}
    (hX : X.PosSemidef) (S : Matrix (Fin N) (Fin M) ℝ) :
    (weightedCorrelationMatrix X S).PosSemidef := by
  have hXsymm : X.IsSymm := by
    change Xᵀ = X
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hX.1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_weightedCorrelationMatrix hXsymm S, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct_mulVec_weightedCorrelationMatrix]
  simpa only [star_trivial] using hX.dotProduct_mulVec_nonneg (S *ᵥ v)

/-- Predicate asserting that `(lam, v)` is a sorted orthonormal eigensystem of the weighted
correlation matrix `weightedCorrelationMatrix X S`:
1. `lam` is antitone (`lam 0 ≥ lam 1 ≥ …`) and nonnegative;
2. `v` is an orthonormal family in `ℝ^M` (`v i ⬝ᵥ v j = δ_{ij}`);
3. `weightedCorrelationMatrix X S *ᵥ v j = lam j • v j` for every `j : Fin M`. -/
def IsWeightedCorrelationEigenSystem (X : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (lam : Fin M → ℝ) (v : Fin M → Fin M → ℝ) : Prop :=
  Antitone lam ∧ (∀ j : Fin M, 0 ≤ lam j) ∧
    (∀ i j : Fin M, v i ⬝ᵥ v j = if i = j then 1 else 0) ∧
    (∀ j : Fin M, weightedCorrelationMatrix X S *ᵥ v j = lam j • v j)

/-- Definitional unfolding of `PaperLib.ReducedOrder.IsWeightedCorrelationEigenSystem`. -/
theorem isWeightedCorrelationEigenSystem_def (X : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (lam : Fin M → ℝ) (v : Fin M → Fin M → ℝ) :
    IsWeightedCorrelationEigenSystem X S lam v ↔
      Antitone lam ∧ (∀ j : Fin M, 0 ≤ lam j) ∧
        (∀ i j : Fin M, v i ⬝ᵥ v j = if i = j then 1 else 0) ∧
        (∀ j : Fin M, weightedCorrelationMatrix X S *ᵥ v j = lam j • v j) := Iff.rfl

/-- Equivalence characterization of `PaperLib.ReducedOrder.IsWeightedCorrelationEigenSystem`. -/
theorem isWeightedCorrelationEigenSystem_iff (X : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) (lam : Fin M → ℝ) (v : Fin M → Fin M → ℝ) :
    IsWeightedCorrelationEigenSystem X S lam v ↔
      Antitone lam ∧ (∀ j : Fin M, 0 ≤ lam j) ∧
        (∀ i j : Fin M, v i ⬝ᵥ v j = if i = j then 1 else 0) ∧
        (∀ j : Fin M, weightedCorrelationMatrix X S *ᵥ v j = lam j • v j) := Iff.rfl

/-- Unconditional spectral existence of a sorted orthonormal eigensystem for
`weightedCorrelationMatrix X S` whenever `X.PosSemidef`. -/
theorem exists_isWeightedCorrelationEigenSystem {X : Matrix (Fin N) (Fin N) ℝ}
    (hX : X.PosSemidef) (S : Matrix (Fin N) (Fin M) ℝ) :
    ∃ (lam : Fin M → ℝ) (v : Fin M → Fin M → ℝ),
      IsWeightedCorrelationEigenSystem X S lam v := by
  have hpsd : (weightedCorrelationMatrix X S).PosSemidef :=
    posSemidef_weightedCorrelationMatrix hX S
  have hH : (weightedCorrelationMatrix X S).IsHermitian := hpsd.isHermitian
  let p : Equiv.Perm (Fin M) := Tuple.sortDesc hH.eigenvalues
  refine ⟨hH.eigenvalues ∘ p, fun j ↦ (hH.eigenvectorBasis (p j) : Fin M → ℝ),
    Tuple.antitone_sortDesc hH.eigenvalues, fun j ↦ hpsd.eigenvalues_nonneg (p j), ?_,
    fun j ↦ by simpa using hH.mulVec_eigenvectorBasis (p j)⟩
  intro i j
  have horth := hH.eigenvectorBasis.orthonormal
  have hinner : ⟪hH.eigenvectorBasis (p i), hH.eigenvectorBasis (p j)⟫_ℝ =
      (hH.eigenvectorBasis (p i) : Fin M → ℝ) ⬝ᵥ (hH.eigenvectorBasis (p j) : Fin M → ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  rw [← hinner]
  by_cases hij : i = j
  · subst hij; simp [horth.1]
  · simp [hij, horth.2 (p.injective.ne hij)]

/-- The `j`-th weighted POD mode $\phi_j = \lambda_j^{-1/2} S v_j \in \mathbb{R}^N$. When
$\lambda_j \le 0$, this evaluates cleanly to $0$. -/
noncomputable def weightedPodMode (S : Matrix (Fin N) (Fin M) ℝ) (lam : Fin M → ℝ)
    (v : Fin M → Fin M → ℝ) (j : Fin M) : Fin N → ℝ :=
  (Real.sqrt (lam j))⁻¹ • (S *ᵥ v j)

/-- Definitional unfolding of `PaperLib.ReducedOrder.weightedPodMode`. -/
theorem weightedPodMode_def (S : Matrix (Fin N) (Fin M) ℝ) (lam : Fin M → ℝ)
    (v : Fin M → Fin M → ℝ) (j : Fin M) :
    weightedPodMode S lam v j = (Real.sqrt (lam j))⁻¹ • (S *ᵥ v j) := by rfl

/-- When `lam j = 0`, the corresponding weighted POD mode vanishes. -/
@[simp, grind =]
theorem weightedPodMode_eq_zero_of_eigenvalue_eq_zero (S : Matrix (Fin N) (Fin M) ℝ)
    (lam : Fin M → ℝ) (v : Fin M → Fin M → ℝ) {j : Fin M} (hlam : lam j = 0) :
    weightedPodMode S lam v j = 0 := by simp [weightedPodMode_def, hlam]

/-- The $N \times d$ weighted POD basis matrix whose columns are the leading `d` weighted POD modes
(`d ≤ M`). -/
noncomputable def weightedPodBasis (S : Matrix (Fin N) (Fin M) ℝ) (lam : Fin M → ℝ)
    (v : Fin M → Fin M → ℝ) (d : ℕ) (hd : d ≤ M) : Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun r i ↦ weightedPodMode S lam v (Fin.castLE hd i) r

/-- Definitional unfolding of `PaperLib.ReducedOrder.weightedPodBasis`. -/
theorem weightedPodBasis_def (S : Matrix (Fin N) (Fin M) ℝ) (lam : Fin M → ℝ)
    (v : Fin M → Fin M → ℝ) (d : ℕ) (hd : d ≤ M) :
    weightedPodBasis S lam v d hd =
      Matrix.of fun r i ↦ weightedPodMode S lam v (Fin.castLE hd i) r := by rfl

/-- Entrywise evaluation of `PaperLib.ReducedOrder.weightedPodBasis`. -/
@[simp, grind =]
theorem weightedPodBasis_apply (S : Matrix (Fin N) (Fin M) ℝ) (lam : Fin M → ℝ)
    (v : Fin M → Fin M → ℝ) (d : ℕ) (hd : d ≤ M) (r : Fin N) (i : Fin d) :
    weightedPodBasis S lam v d hd r i = weightedPodMode S lam v (Fin.castLE hd i) r := by rfl

/-- Exact $X$-inner product between weighted POD modes: modes with distinct indices are
$X$-orthogonal, and each mode with strictly positive eigenvalue `0 < lam j` has unit $X$-norm. -/
theorem qInner_weightedPodMode {X : Matrix (Fin N) (Fin N) ℝ} {S : Matrix (Fin N) (Fin M) ℝ}
    {lam : Fin M → ℝ} {v : Fin M → Fin M → ℝ}
    (heig : IsWeightedCorrelationEigenSystem X S lam v) (i j : Fin M) :
    weightedPodMode S lam v i ⬝ᵥ (X *ᵥ weightedPodMode S lam v j) =
      if i = j then (if 0 < lam j then 1 else 0) else 0 := by
  have hSv : (S *ᵥ v i) ⬝ᵥ (X *ᵥ (S *ᵥ v j)) = if i = j then lam j else 0 := by
    calc (S *ᵥ v i) ⬝ᵥ (X *ᵥ (S *ᵥ v j))
        = (v i ᵥ* Sᵀ) ⬝ᵥ ((X * S) *ᵥ v j) := by rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = v i ⬝ᵥ ((Sᵀ * (X * S)) *ᵥ v j) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      _ = v i ⬝ᵥ (weightedCorrelationMatrix X S *ᵥ v j) := by
          rw [weightedCorrelationMatrix_def, Matrix.mul_assoc]
      _ = if i = j then lam j else 0 := by
          rw [heig.2.2.2 j, dotProduct_smul, smul_eq_mul, heig.2.2.1 i j]; split_ifs <;> ring
  rw [weightedPodMode_def, weightedPodMode_def, smul_dotProduct, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, hSv]
  split_ifs with hij hpos
  · subst hij
    have hsq := Real.sq_sqrt hpos.le
    have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]; exact hsq.symm
  · subst hij; rw [le_antisymm (not_lt.mp hpos) (heig.2.1 i)]; simp
  · simp

/-- $X$-orthonormality (`Wᵀ * X * W = 1`) of the leading `d`-mode weighted POD basis
matrix whenever the leading `d` eigenvalues are strictly positive. -/
theorem isQOrthonormal_weightedPodBasis {X : Matrix (Fin N) (Fin N) ℝ}
    {S : Matrix (Fin N) (Fin M) ℝ} {lam : Fin M → ℝ} {v : Fin M → Fin M → ℝ}
    (heig : IsWeightedCorrelationEigenSystem X S lam v) {d : ℕ} (hd : d ≤ M)
    (hpos : ∀ i : Fin d, 0 < lam (Fin.castLE hd i)) :
    (weightedPodBasis S lam v d hd)ᵀ * X * weightedPodBasis S lam v d hd = 1 := by
  ext i j
  have hentry :
      ((weightedPodBasis S lam v d hd)ᵀ * X * weightedPodBasis S lam v d hd) i j =
        weightedPodMode S lam v (Fin.castLE hd i) ⬝ᵥ
          (X *ᵥ weightedPodMode S lam v (Fin.castLE hd j)) := by
    rw [← weightedCorrelationMatrix_def, weightedCorrelationMatrix_apply]
    simp only [weightedPodBasis_apply]
  rw [hentry, qInner_weightedPodMode heig, Matrix.one_apply]
  have hcast : Fin.castLE hd i = Fin.castLE hd j ↔ i = j := (Fin.castLE_injective hd).eq_iff
  simp [hcast, hpos j]

/-- Trace of the weighted correlation matrix equals the sum of squared $X$-norms of the snapshot
columns:
`trace (weightedCorrelationMatrix X S) = ∑ m, (fun r ↦ S r m) ⬝ᵥ (X *ᵥ fun r ↦ S r m)`. -/
theorem trace_weightedCorrelationMatrix_eq_sum_qNormSq (X : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) :
    (weightedCorrelationMatrix X S).trace =
      ∑ m : Fin M, (fun r ↦ S r m) ⬝ᵥ (X *ᵥ fun r ↦ S r m) := by
  simp only [Matrix.trace, Matrix.diag, weightedCorrelationMatrix_apply]

/-- Weighted trace-energy identity: for any weighted correlation eigensystem `(lam, v)`, the total
squared $X$-norm of all snapshots equals the sum of all eigenvalues `∑ j, lam j`. -/
theorem sum_qNormSq_snapshots_eq_sum_eigenvalues {X : Matrix (Fin N) (Fin N) ℝ}
    {S : Matrix (Fin N) (Fin M) ℝ} {lam : Fin M → ℝ} {v : Fin M → Fin M → ℝ}
    (heig : IsWeightedCorrelationEigenSystem X S lam v) :
    ∑ m : Fin M, (fun r ↦ S r m) ⬝ᵥ (X *ᵥ fun r ↦ S r m) = ∑ j : Fin M, lam j := by
  let Q : Matrix (Fin M) (Fin M) ℝ := Matrix.of v
  have hQQ : Q * Qᵀ = 1 := by
    ext i j; simpa [Q, Matrix.mul_apply, Matrix.one_apply, dotProduct] using heig.2.2.1 i j
  have hQ'Q : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQ
  have hdiag : (Q * weightedCorrelationMatrix X S * Qᵀ).trace = ∑ j : Fin M, lam j := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjj : (Q * weightedCorrelationMatrix X S * Qᵀ) j j =
        v j ⬝ᵥ (weightedCorrelationMatrix X S *ᵥ v j) := by
      rw [Matrix.mul_assoc]
      simp only [Q, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, dotProduct,
        Matrix.mulVec]
    have hvv : v j ⬝ᵥ v j = 1 := by simpa using heig.2.2.1 j j
    rw [Matrix.diag_apply, hjj, heig.2.2.2 j, dotProduct_smul, smul_eq_mul, hvv, mul_one]
  rw [← trace_weightedCorrelationMatrix_eq_sum_qNormSq, ← hdiag]
  calc (weightedCorrelationMatrix X S).trace
      = (1 * weightedCorrelationMatrix X S).trace := by rw [Matrix.one_mul]
    _ = (Qᵀ * Q * weightedCorrelationMatrix X S).trace := by rw [hQ'Q]
    _ = (Qᵀ * (Q * weightedCorrelationMatrix X S)).trace := by rw [Matrix.mul_assoc]
    _ = (Q * weightedCorrelationMatrix X S * Qᵀ).trace := Matrix.trace_mul_comm _ _

end WeightedPod

/-! ### 3. Block-Zero-Padded Snapshot Matrix Spectral Relationship -/

section BlockPaddedPod

variable {N B M : ℕ}

/-- Block-column zero-padding operator placing a snapshot matrix `S : Matrix (Fin N) (Fin M) ℝ`
into block `b : Fin B` of a `Fin N × Fin (B * M)` matrix indexed via `finProdFinEquiv`, with zeros
in all other blocks. -/
def blockPadCols (b : Fin B) (S : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin (B * M)) ℝ :=
  Matrix.of fun r k ↦ if (finProdFinEquiv.symm k).1 = b then S r (finProdFinEquiv.symm k).2 else 0

/-- Definitional unfolding of `PaperLib.ReducedOrder.blockPadCols`. -/
theorem blockPadCols_def (b : Fin B) (S : Matrix (Fin N) (Fin M) ℝ) :
    blockPadCols b S =
      Matrix.of fun r k ↦
        if (finProdFinEquiv.symm k).1 = b then S r (finProdFinEquiv.symm k).2 else 0 := by rfl

/-- Block-indexed entry evaluation of `PaperLib.ReducedOrder.blockPadCols`. -/
@[simp, grind =]
theorem blockPadCols_apply_finProdFinEquiv (b : Fin B) (S : Matrix (Fin N) (Fin M) ℝ)
    (r : Fin N) (b' : Fin B) (m : Fin M) :
    blockPadCols b S r (finProdFinEquiv (b', m)) = if b' = b then S r m else 0 := by
  rw [blockPadCols_def, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]

/-- Active-block evaluation of `PaperLib.ReducedOrder.blockPadCols`. -/
theorem blockPadCols_apply_self (b : Fin B) (S : Matrix (Fin N) (Fin M) ℝ)
    (r : Fin N) (m : Fin M) : blockPadCols b S r (finProdFinEquiv (b, m)) = S r m := by simp

/-- Off-block vanishing of `PaperLib.ReducedOrder.blockPadCols`. -/
theorem blockPadCols_apply_of_ne (b : Fin B) (S : Matrix (Fin N) (Fin M) ℝ)
    (r : Fin N) {b' : Fin B} (hb : b' ≠ b) (m : Fin M) :
    blockPadCols b S r (finProdFinEquiv (b', m)) = 0 := by simp [hb]

/-- Block-vector zero-padding operator embedding `u : Fin M → ℝ` into block `b : Fin B` of
`Fin (B * M) → ℝ` via `finProdFinEquiv`, with zeros outside block `b`. -/
def blockPadVec (b : Fin B) (u : Fin M → ℝ) : Fin (B * M) → ℝ :=
  fun k ↦ if (finProdFinEquiv.symm k).1 = b then u (finProdFinEquiv.symm k).2 else 0

/-- Definitional unfolding of `PaperLib.ReducedOrder.blockPadVec`. -/
theorem blockPadVec_def (b : Fin B) (u : Fin M → ℝ) :
    blockPadVec b u =
      fun k ↦ if (finProdFinEquiv.symm k).1 = b then u (finProdFinEquiv.symm k).2 else 0 := by rfl

/-- Block-indexed entry evaluation of `PaperLib.ReducedOrder.blockPadVec`. -/
@[simp, grind =]
theorem blockPadVec_apply_finProdFinEquiv (b : Fin B) (u : Fin M → ℝ) (b' : Fin B) (m : Fin M) :
    blockPadVec b u (finProdFinEquiv (b', m)) = if b' = b then u m else 0 := by
  rw [blockPadVec_def]; dsimp only; rw [finProdFinEquiv.symm_apply_apply]

/-- Active-block evaluation of `PaperLib.ReducedOrder.blockPadVec`. -/
theorem blockPadVec_apply_self (b : Fin B) (u : Fin M → ℝ) (m : Fin M) :
    blockPadVec b u (finProdFinEquiv (b, m)) = u m := by simp

/-- Off-block vanishing of `PaperLib.ReducedOrder.blockPadVec`. -/
theorem blockPadVec_apply_of_ne (b : Fin B) (u : Fin M → ℝ) {b' : Fin B} (hb : b' ≠ b)
    (m : Fin M) : blockPadVec b u (finProdFinEquiv (b', m)) = 0 := by simp [hb]

/-- Scalar-multiplication linearity of `PaperLib.ReducedOrder.blockPadVec`. -/
@[simp, grind =]
theorem blockPadVec_smul (b : Fin B) (c : ℝ) (u : Fin M → ℝ) :
    blockPadVec b (c • u) = c • blockPadVec b u := by
  ext k; simp only [blockPadVec_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- `blockPadVec b` preserves the Euclidean dot product on `ℝ^M`. -/
@[simp, grind =]
theorem dotProduct_blockPadVec (b : Fin B) (u w : Fin M → ℝ) :
    blockPadVec b u ⬝ᵥ blockPadVec b w = u ⬝ᵥ w := by
  rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [blockPadVec_apply_finProdFinEquiv]
  refine (Finset.sum_eq_single b ?_ ?_).trans ?_
  · intro b' _ hb'; simp [hb']
  · intro hb; exact absurd (Finset.mem_univ b) hb
  · simp [dotProduct]

/-- Multiplying the block-zero-padded snapshot matrix by a lifted vector recovers `S *ᵥ u`
identically in `Fin N → ℝ`. -/
@[simp, grind =]
theorem blockPadCols_mulVec_blockPadVec (b : Fin B) (S : Matrix (Fin N) (Fin M) ℝ)
    (u : Fin M → ℝ) : blockPadCols b S *ᵥ blockPadVec b u = S *ᵥ u := by
  ext r
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine (Finset.sum_eq_single b ?_ ?_).trans ?_
  · intro b' _ hb'; simp [hb']
  · intro hb; exact absurd (Finset.mem_univ b) hb
  · simp [Matrix.mulVec, dotProduct]

/-- Block-diagonal structure of `weightedCorrelationMatrix X (blockPadCols b S)`: it agrees with
`weightedCorrelationMatrix X S` on block `(b, b)` and vanishes identically outside block `(b, b)`.
-/
@[grind =]
theorem weightedCorrelationMatrix_blockPadCols_apply (X : Matrix (Fin N) (Fin N) ℝ)
    (b : Fin B) (S : Matrix (Fin N) (Fin M) ℝ) (b₁ b₂ : Fin B) (i j : Fin M) :
    weightedCorrelationMatrix X (blockPadCols b S) (finProdFinEquiv (b₁, i))
        (finProdFinEquiv (b₂, j)) =
      if b₁ = b ∧ b₂ = b then weightedCorrelationMatrix X S i j else 0 := by
  rw [weightedCorrelationMatrix_apply]
  by_cases h₁ : b₁ = b
  · by_cases h₂ : b₂ = b
    · simp only [h₁, h₂, and_self, ↓reduceIte, blockPadCols_apply_self,
        weightedCorrelationMatrix_apply]
    · have hcol : (fun r ↦ blockPadCols b S r (finProdFinEquiv (b₂, j))) = 0 := by
        ext r; exact blockPadCols_apply_of_ne b S r h₂ j
      simp only [h₂, and_false, ↓reduceIte, hcol, Matrix.mulVec_zero, dotProduct_zero]
  · have hcol : (fun r ↦ blockPadCols b S r (finProdFinEquiv (b₁, i))) = 0 := by
      ext r; exact blockPadCols_apply_of_ne b S r h₁ i
    simp only [h₁, false_and, ↓reduceIte, hcol, zero_dotProduct]

/-- Trace invariance under block-column zero-padding:
`trace (weightedCorrelationMatrix X (blockPadCols b S)) = trace (weightedCorrelationMatrix X S)`. -/
theorem trace_weightedCorrelationMatrix_blockPadCols (X : Matrix (Fin N) (Fin N) ℝ)
    (b : Fin B) (S : Matrix (Fin N) (Fin M) ℝ) :
    (weightedCorrelationMatrix X (blockPadCols b S)).trace =
      (weightedCorrelationMatrix X S).trace := by
  rw [Matrix.trace, Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine (Finset.sum_eq_single b ?_ ?_).trans ?_
  · intro b' _ hb'
    simp only [Matrix.diag_apply, weightedCorrelationMatrix_blockPadCols_apply, hb', false_and,
      ↓reduceIte, Finset.sum_const_zero]
  · intro hb; exact absurd (Finset.mem_univ b) hb
  · simp only [Matrix.diag_apply, weightedCorrelationMatrix_blockPadCols_apply, and_self,
      ↓reduceIte]

/-- When `2 ≤ B` and `1 ≤ M`, block-zero-padding strictly enlarges the correlation matrix size
(`B * M ≠ M`) and creates an entire off-block nullspace of zero-eigenvalue basis vectors. -/
theorem blockPadCols_size_ne_and_exists_zero_block (b : Fin B) (hB : 2 ≤ B) (hM : 1 ≤ M)
    (X : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ) :
    B * M ≠ M ∧
      (∃ b' : Fin B, b' ≠ b) ∧
      ∀ b' : Fin B, b' ≠ b → ∀ m : Fin M,
        weightedCorrelationMatrix X (blockPadCols b S) *ᵥ
          Pi.single (finProdFinEquiv (b', m)) (1 : ℝ) = 0 := by
  have hne : ∃ b' : Fin B, b' ≠ b := by
    by_cases hb0 : b.val = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩; have hval : (1 : ℕ) = b.val := congrArg Fin.val h; omega
    · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
      exact hb0 (congrArg Fin.val h).symm
  refine ⟨by nlinarith, hne, fun b' hb' m ↦ ?_⟩
  ext k; obtain ⟨⟨b₁, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [Matrix.mulVec_single, Pi.zero_apply, MulOpposite.op_one, one_smul]
  change weightedCorrelationMatrix X (blockPadCols b S) (finProdFinEquiv (b₁, i))
      (finProdFinEquiv (b', m)) = 0
  rw [weightedCorrelationMatrix_blockPadCols_apply]; simp [hb']

/-- Action of `weightedCorrelationMatrix X (blockPadCols b S)` on a block-padded vector: it equals
the block-padded action of `weightedCorrelationMatrix X S`. -/
theorem weightedCorrelationMatrix_blockPadCols_mulVec_blockPadVec
    (X : Matrix (Fin N) (Fin N) ℝ) (b : Fin B) (S : Matrix (Fin N) (Fin M) ℝ) (u : Fin M → ℝ) :
    weightedCorrelationMatrix X (blockPadCols b S) *ᵥ blockPadVec b u =
      blockPadVec b (weightedCorrelationMatrix X S *ᵥ u) := by
  ext k; obtain ⟨⟨b₁, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    blockPadVec_apply_finProdFinEquiv]
  refine (Finset.sum_eq_single b ?_ ?_).trans ?_
  · intro b₂ _ hb₂
    simp only [blockPadVec_apply_finProdFinEquiv, hb₂, ↓reduceIte, mul_zero,
      Finset.sum_const_zero]
  · intro hb; exact absurd (Finset.mem_univ b) hb
  · by_cases h₁ : b₁ = b
    · simp only [h₁, ↓reduceIte, weightedCorrelationMatrix_blockPadCols_apply, and_self,
        blockPadVec_apply_self, Matrix.mulVec, dotProduct]
    · simp only [weightedCorrelationMatrix_blockPadCols_apply, h₁, false_and, ↓reduceIte,
        zero_mul, Finset.sum_const_zero]

/-- Eigenpair lifting: every eigenpair `(μ, u)` of `weightedCorrelationMatrix X S` lifts to an
eigenpair `(μ, blockPadVec b u)` of `weightedCorrelationMatrix X (blockPadCols b S)`. -/
theorem weightedCorrelationMatrix_blockPadCols_eigenpair {X : Matrix (Fin N) (Fin N) ℝ}
    (b : Fin B) {S : Matrix (Fin N) (Fin M) ℝ} {μ : ℝ} {u : Fin M → ℝ}
    (heig : weightedCorrelationMatrix X S *ᵥ u = μ • u) :
    weightedCorrelationMatrix X (blockPadCols b S) *ᵥ blockPadVec b u = μ • blockPadVec b u := by
  rw [weightedCorrelationMatrix_blockPadCols_mulVec_blockPadVec, heig, blockPadVec_smul]

/-- Exact mode invariance under block-zero-padding: if a padded eigensystem entry `(lamPad j,
vPad j)` lifts `(lam k, v k)` via `blockPadVec b`, it produces the exact same `weightedPodMode`
in `Fin N → ℝ`. -/
theorem weightedPodMode_blockPadCols_eq (b : Fin B) (S : Matrix (Fin N) (Fin M) ℝ)
    (lam : Fin M → ℝ) (v : Fin M → Fin M → ℝ)
    (lamPad : Fin (B * M) → ℝ) (vPad : Fin (B * M) → Fin (B * M) → ℝ)
    (k : Fin M) (j : Fin (B * M))
    (hlam : lamPad j = lam k) (hv : vPad j = blockPadVec b (v k)) :
    weightedPodMode (blockPadCols b S) lamPad vPad j = weightedPodMode S lam v k := by
  rw [weightedPodMode_def, weightedPodMode_def, hlam, hv, blockPadCols_mulVec_blockPadVec]

/-- Full sorted eigensystem lift under block-zero-padding: every sorted orthonormal weighted
correlation eigensystem `(lam, v)` of `(X, S)` lifts to a sorted orthonormal eigensystem
`(lamPad, vPad)` of `(X, blockPadCols b S)` whose leading `M` eigenvalues, lifted eigenvectors,
and `weightedPodMode`s coincide identically with `(lam, blockPadVec b ∘ v, weightedPodMode S lam v)`
and whose trailing `(B - 1) * M` eigenvalues vanish. -/
theorem exists_isWeightedCorrelationEigenSystem_blockPadCols
    {X : Matrix (Fin N) (Fin N) ℝ} {S : Matrix (Fin N) (Fin M) ℝ}
    {lam : Fin M → ℝ} {v : Fin M → Fin M → ℝ}
    (heig : IsWeightedCorrelationEigenSystem X S lam v) (b : Fin B) :
    ∃ (lamPad : Fin (B * M) → ℝ) (vPad : Fin (B * M) → Fin (B * M) → ℝ),
      IsWeightedCorrelationEigenSystem X (blockPadCols b S) lamPad vPad ∧
      (∀ k : Fin M,
        lamPad (Fin.castLE (Nat.le_mul_of_pos_left M (Nat.zero_lt_of_lt b.isLt)) k) = lam k ∧
        vPad (Fin.castLE (Nat.le_mul_of_pos_left M (Nat.zero_lt_of_lt b.isLt)) k) =
          blockPadVec b (v k) ∧
        weightedPodMode (blockPadCols b S) lamPad vPad
          (Fin.castLE (Nat.le_mul_of_pos_left M (Nat.zero_lt_of_lt b.isLt)) k) =
          weightedPodMode S lam v k) ∧
      (∀ j : Fin (B * M), M ≤ j.val → lamPad j = 0) := by
  classical
  have hBpos : 0 < B := Nat.zero_lt_of_lt b.isLt
  have hMle : M ≤ B * M := Nat.le_mul_of_pos_left M hBpos
  have hcard :
      Fintype.card {j : Fin (B * M) // M ≤ j.val} =
        Fintype.card ({b' : Fin B // b' ≠ b} × Fin M) := by
    have h1 : Fintype.card {j : Fin (B * M) // M ≤ j.val} = B * M - M := by
      have hgeEquiv : {j : Fin (B * M) // M ≤ j.val} ≃ Fin (B * M - M) :=
        { toFun := fun j ↦ ⟨j.val.val - M, by omega⟩
          invFun := fun k ↦ ⟨⟨k.val + M, by omega⟩, by dsimp; omega⟩
          left_inv := fun j ↦ by ext; dsimp; omega
          right_inv := fun k ↦ by ext; dsimp; omega }
      simpa using Fintype.card_congr hgeEquiv
    have h2 : Fintype.card {b' : Fin B // b' ≠ b} = B - 1 := by simp [Fintype.card_fin]
    rw [h1, Fintype.card_prod, h2, Fintype.card_fin, Nat.sub_mul, one_mul]
  let e : {j : Fin (B * M) // M ≤ j.val} ≃ {b' : Fin B // b' ≠ b} × Fin M :=
    Fintype.equivOfCardEq hcard
  let lamPad : Fin (B * M) → ℝ := fun j ↦ if h : j.val < M then lam ⟨j.val, h⟩ else 0
  let vPad : Fin (B * M) → Fin (B * M) → ℝ := fun j ↦
    if h : j.val < M then blockPadVec b (v ⟨j.val, h⟩)
    else Pi.single (finProdFinEquiv ((e ⟨j, not_lt.mp h⟩).1.val, (e ⟨j, not_lt.mp h⟩).2)) (1 : ℝ)
  have hsingle_dot : ∀ (b' : Fin B) (m : Fin M) (u : Fin M → ℝ),
      b' ≠ b → blockPadVec b u ⬝ᵥ Pi.single (finProdFinEquiv (b', m)) (1 : ℝ) = 0 :=
    fun _ _ _ h ↦ by rw [dotProduct_single, mul_one, blockPadVec_apply_of_ne b _ h _]
  refine ⟨lamPad, vPad, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    have hij_val : i.val ≤ j.val := hij
    by_cases hi : i.val < M <;> by_cases hj : j.val < M
    · simp only [lamPad, hi, hj, ↓reduceDIte]
      exact heig.1 (show (⟨i.val, hi⟩ : Fin M) ≤ ⟨j.val, hj⟩ from hij)
    · simp only [lamPad, hi, hj, ↓reduceDIte]; exact heig.2.1 _
    · exact absurd (lt_of_le_of_lt hij_val hj) hi
    · simp only [lamPad, hi, hj, ↓reduceDIte, le_refl]
  · intro j
    by_cases hj : j.val < M
    · simp only [lamPad, hj, ↓reduceDIte]; exact heig.2.1 _
    · simp only [lamPad, hj, ↓reduceDIte, le_refl]
  · intro i j
    by_cases hi : i.val < M <;> by_cases hj : j.val < M
    · simp only [vPad, hi, hj, ↓reduceDIte, dotProduct_blockPadVec, heig.2.2.1]
      have hiff : (⟨i.val, hi⟩ : Fin M) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simp [hiff]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [vPad, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      exact hsingle_dot _ _ _ (e ⟨j, not_lt.mp hj⟩).1.property
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [vPad, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      rw [dotProduct_comm]; exact hsingle_dot _ _ _ (e ⟨i, not_lt.mp hi⟩).1.property
    · simp only [vPad, hi, hj, ↓reduceDIte, dotProduct_single, mul_one, Pi.single_apply]
      have hiff :
          finProdFinEquiv ((e ⟨i, not_lt.mp hi⟩).1.val, (e ⟨i, not_lt.mp hi⟩).2) =
            finProdFinEquiv ((e ⟨j, not_lt.mp hj⟩).1.val, (e ⟨j, not_lt.mp hj⟩).2) ↔ i = j := by
        rw [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Subtype.val_inj, ← Prod.ext_iff,
          e.injective.eq_iff, Subtype.mk.injEq]
      simp [hiff, eq_comm]
  · intro j
    by_cases hj : j.val < M
    · simp only [lamPad, vPad, hj, ↓reduceDIte]
      exact weightedCorrelationMatrix_blockPadCols_eigenpair b (heig.2.2.2 ⟨j.val, hj⟩)
    · simp only [lamPad, vPad, hj, ↓reduceDIte, zero_smul]
      ext k; obtain ⟨⟨b₁, i⟩, rfl⟩ := finProdFinEquiv.surjective k
      rw [Matrix.mulVec_single, Pi.zero_apply, MulOpposite.op_one, one_smul]
      change weightedCorrelationMatrix X (blockPadCols b S) (finProdFinEquiv (b₁, i))
          (finProdFinEquiv ((e ⟨j, not_lt.mp hj⟩).1.val, (e ⟨j, not_lt.mp hj⟩).2)) = 0
      rw [weightedCorrelationMatrix_blockPadCols_apply]; simp [(e ⟨j, not_lt.mp hj⟩).1.property]
  · intro k
    have hlamk : lamPad (Fin.castLE hMle k) = lam k := by simp [lamPad, k.isLt]
    have hvk : vPad (Fin.castLE hMle k) = blockPadVec b (v k) := by simp [vPad, k.isLt]
    exact ⟨hlamk, hvk, weightedPodMode_blockPadCols_eq b S lam v lamPad vPad k _ hlamk hvk⟩
  · intro j hj; simp [lamPad, not_lt.mpr hj]

end BlockPaddedPod

/-! ### 4. Supremizer-Enriched Span Dimension Bound and Sharpness -/

section EnrichedModeFamilyDef

variable {V : Type*}

/-- Concatenated enriched mode family `Fin (n₁ + n₂) → V` combining velocity modes `Φ : Fin n₁ → V`
and supremizer modes `Ψ : Fin n₂ → V` via `Fin.append`. -/
def enrichedModeFamily {n₁ n₂ : ℕ} (Φ : Fin n₁ → V) (Ψ : Fin n₂ → V) : Fin (n₁ + n₂) → V :=
  Fin.append Φ Ψ

/-- Definitional unfolding of `PaperLib.ReducedOrder.enrichedModeFamily`. -/
theorem enrichedModeFamily_def {n₁ n₂ : ℕ} (Φ : Fin n₁ → V) (Ψ : Fin n₂ → V) :
    enrichedModeFamily Φ Ψ = Fin.append Φ Ψ := by rfl

/-- Left-block evaluation of `PaperLib.ReducedOrder.enrichedModeFamily`. -/
@[simp, grind =]
theorem enrichedModeFamily_castAdd {n₁ n₂ : ℕ} (Φ : Fin n₁ → V) (Ψ : Fin n₂ → V) (i : Fin n₁) :
    enrichedModeFamily Φ Ψ (Fin.castAdd n₂ i) = Φ i := by
  simp [enrichedModeFamily_def, Fin.append_left]

/-- Right-block evaluation of `PaperLib.ReducedOrder.enrichedModeFamily`. -/
@[simp, grind =]
theorem enrichedModeFamily_natAdd {n₁ n₂ : ℕ} (Φ : Fin n₁ → V) (Ψ : Fin n₂ → V) (j : Fin n₂) :
    enrichedModeFamily Φ Ψ (Fin.natAdd n₁ j) = Ψ j := by
  simp [enrichedModeFamily_def, Fin.append_right]

/-- The range of `enrichedModeFamily Φ Ψ` is the union `Set.range Φ ∪ Set.range Ψ`. -/
theorem range_enrichedModeFamily {n₁ n₂ : ℕ} (Φ : Fin n₁ → V) (Ψ : Fin n₂ → V) :
    Set.range (enrichedModeFamily Φ Ψ) = Set.range Φ ∪ Set.range Ψ := by
  ext v; simp only [Set.mem_range, Set.mem_union]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · revert hk
    refine Fin.addCases (fun i hk ↦ Or.inl ⟨i, ?_⟩) (fun j hk ↦ Or.inr ⟨j, ?_⟩) k
    · rwa [enrichedModeFamily_castAdd] at hk
    · rwa [enrichedModeFamily_natAdd] at hk
  · rcases h with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨Fin.castAdd n₂ i, enrichedModeFamily_castAdd Φ Ψ i⟩
    · exact ⟨Fin.natAdd n₁ j, enrichedModeFamily_natAdd Φ Ψ j⟩

end EnrichedModeFamilyDef

section EnrichedSpan

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The span of `enrichedModeFamily Φ Ψ` equals the supremum of the spans of `Φ` and `Ψ`. -/
theorem span_range_enrichedModeFamily {n₁ n₂ : ℕ} (Φ : Fin n₁ → V) (Ψ : Fin n₂ → V) :
    Submodule.span ℝ (Set.range (enrichedModeFamily Φ Ψ)) =
      Submodule.span ℝ (Set.range Φ) ⊔ Submodule.span ℝ (Set.range Ψ) := by
  rw [range_enrichedModeFamily, Submodule.span_union]

/-- Unconditional dimension upper bound for a supremizer-enriched subspace:
`Module.finrank ℝ (Submodule.span ℝ (Set.range (enrichedModeFamily Φ Ψ))) ≤ n₁ + n₂`. -/
theorem finrank_span_enrichedModeFamily_le {n₁ n₂ : ℕ} (Φ : Fin n₁ → V) (Ψ : Fin n₂ → V) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (enrichedModeFamily Φ Ψ))) ≤ n₁ + n₂ := by
  classical
  refine (finrank_span_le_card (R := ℝ) (Set.range (enrichedModeFamily Φ Ψ))).trans ?_
  calc (Set.range (enrichedModeFamily Φ Ψ)).toFinset.card
      = (Finset.univ.image (enrichedModeFamily Φ Ψ)).card := by congr 1; ext x; simp
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = n₁ + n₂ := by simp

/-- Characterization of linear independence of `enrichedModeFamily Φ Ψ`: it holds if and only if
`Φ` and `Ψ` are individually linearly independent and their spans are disjoint. -/
theorem linearIndependent_enrichedModeFamily_iff {n₁ n₂ : ℕ} {Φ : Fin n₁ → V} {Ψ : Fin n₂ → V} :
    LinearIndependent ℝ (enrichedModeFamily Φ Ψ) ↔
      LinearIndependent ℝ Φ ∧ LinearIndependent ℝ Ψ ∧
        Disjoint (Submodule.span ℝ (Set.range Φ)) (Submodule.span ℝ (Set.range Ψ)) := by
  have heq : enrichedModeFamily Φ Ψ = Sum.elim Φ Ψ ∘ finSumFinEquiv.symm := by
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [finSumFinEquiv_symm_apply_castAdd]
    · simp [finSumFinEquiv_symm_apply_natAdd]
  rw [heq, linearIndependent_equiv' finSumFinEquiv.symm (by rfl), linearIndependent_sum]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Full-rank characterization: the enriched span achieves dimension `n₁ + n₂` if and only if the
concatenated family `enrichedModeFamily Φ Ψ` is linearly independent. -/
theorem finrank_span_enrichedModeFamily_eq_add_iff_linearIndependent {n₁ n₂ : ℕ}
    {Φ : Fin n₁ → V} {Ψ : Fin n₂ → V} :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (enrichedModeFamily Φ Ψ))) = n₁ + n₂ ↔
      LinearIndependent ℝ (enrichedModeFamily Φ Ψ) := by
  refine ⟨fun hdim ↦ ?_, fun hli ↦ by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩
  let W := Submodule.span ℝ (Set.range (enrichedModeFamily Φ Ψ))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let f : Fin (n₁ + n₂) → W := fun k ↦ ⟨enrichedModeFamily Φ Ψ k, Submodule.subset_span ⟨k, rfl⟩⟩
  have hspan : (⊤ : Submodule ℝ W) ≤ Submodule.span ℝ (Set.range f) := fun w _ ↦ by
    have hrange : W.subtype '' Set.range f = Set.range (enrichedModeFamily Φ Ψ) := by
      ext x; simp [f]
    have hw' : w.val ∈ Submodule.map W.subtype (Submodule.span ℝ (Set.range f)) := by
      rw [Submodule.map_span, hrange]; exact w.property
    obtain ⟨y, hy, hyw⟩ := hw'
    rwa [← Subtype.ext hyw]
  have hcard : Fintype.card (Fin (n₁ + n₂)) = Module.finrank ℝ W := by rw [Fintype.card_fin, hdim]
  exact (linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard).map'
    W.subtype (Submodule.ker_subtype W)

/-- Sharp equality characterization for the enriched span dimension: given linearly independent
families `Φ` and `Ψ`, the enriched span has full dimension `n₁ + n₂` if and only if
`Submodule.span ℝ (Set.range Φ)` and `Submodule.span ℝ (Set.range Ψ)` are disjoint. -/
theorem finrank_span_enrichedModeFamily_eq_add_iff {n₁ n₂ : ℕ} {Φ : Fin n₁ → V} {Ψ : Fin n₂ → V}
    (hΦ : LinearIndependent ℝ Φ) (hΨ : LinearIndependent ℝ Ψ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (enrichedModeFamily Φ Ψ))) = n₁ + n₂ ↔
      Disjoint (Submodule.span ℝ (Set.range Φ)) (Submodule.span ℝ (Set.range Ψ)) := by
  rw [finrank_span_enrichedModeFamily_eq_add_iff_linearIndependent,
    linearIndependent_enrichedModeFamily_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hΦ, hΨ, h⟩⟩

end EnrichedSpan

section Witnesses

private theorem enrichedModeFamily_finrank_witness_and_sharpness_fin_two :
    ∃ (Φ Ψ_disj Ψ_overlap : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ Φ ∧ Orthonormal ℝ Ψ_disj ∧ Orthonormal ℝ Ψ_overlap ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (enrichedModeFamily Φ Ψ_disj))) = 2 ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (enrichedModeFamily Φ Ψ_overlap))) = 1 := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  let Φ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 0
  let Ψ_disj : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 1
  let Ψ_overlap : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e 0
  have hΦ : Orthonormal ℝ Φ := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j
    simpa [Φ] using (orthonormal_iff_ite.mp he 0 0)
  have hΨd : Orthonormal ℝ Ψ_disj := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j
    simpa [Ψ_disj] using (orthonormal_iff_ite.mp he 1 1)
  have hdisj :
      Disjoint (Submodule.span ℝ (Set.range Φ)) (Submodule.span ℝ (Set.range Ψ_disj)) := by
    rw [Submodule.disjoint_def]; intro x hx₁ hx₂
    have hr₁ : Set.range Φ = {e 0} := by ext v; simp [Φ]
    have hr₂ : Set.range Ψ_disj = {e 1} := by ext v; simp [Ψ_disj]
    rw [hr₁, Submodule.mem_span_singleton] at hx₁; rw [hr₂, Submodule.mem_span_singleton] at hx₂
    obtain ⟨a, rfl⟩ := hx₁; obtain ⟨b, hb⟩ := hx₂
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb
    simp [e] at h0; simp [← h0]
  have hdim_disj :
      Module.finrank ℝ (Submodule.span ℝ (Set.range (enrichedModeFamily Φ Ψ_disj))) = 2 :=
    (finrank_span_enrichedModeFamily_eq_add_iff hΦ.linearIndependent hΨd.linearIndependent).mpr
      hdisj
  have hdim_overlap :
      Module.finrank ℝ (Submodule.span ℝ (Set.range (enrichedModeFamily Φ Ψ_overlap))) = 1 := by
    have hrange : Set.range (enrichedModeFamily Φ Ψ_overlap) = Set.range Φ := by
      rw [range_enrichedModeFamily, Set.union_self]
    rw [hrange, finrank_span_eq_card hΦ.linearIndependent, Fintype.card_fin]
  exact ⟨Φ, Ψ_disj, Ψ_overlap, hΦ, hΨd, hΦ, hdim_disj, hdim_overlap⟩

end Witnesses

end PaperLib.ReducedOrder
