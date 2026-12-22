module

public import PaperLib.Analysis.OperatorSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Matrix Amplifications and Completely Bounded Maps

This module develops the morphism theory of abstract operator spaces over an `RCLike` scalar field
`𝕜` (`ℝ` or `ℂ`): entrywise `(m, n)`-matrix amplifications `u.opAmplify m n` of continuous linear
maps, dimensional monotonicity and equality of rectangular and square amplification suprema in
`ℝ≥0∞`, completely bounded maps, complete contractions, complete linear isometries, the Banach
space `CompletelyBoundedMap 𝕜 E F` and unital Banach algebra `CompletelyBoundedMap 𝕜 E E`,
automatic complete boundedness of scalar functionals `E →L[𝕜] 𝕜`, and infinite-dimensional
separation of boundedness from complete boundedness on `ℓ²(ℕ, 𝕜)`.

## Main declarations

- `ContinuousLinearMap.opAmplify`: `(m, n)`-matrix amplification
  `OpMatrix 𝕜 m n E →L[𝕜] OpMatrix 𝕜 m n F` of `u : E →L[𝕜] F`, with `‖u.opAmplify m n‖ ≤ m n ‖u‖`,
  bimodule/block equivariance, and dimensional monotonicity `norm_opAmplify_mono`.
- `ContinuousLinearMap.ecbNorm`: `[0, ∞]`-valued completely bounded norm
  `⨆ n : ℕ, (‖u.opAmplify n n‖₊ : ℝ≥0∞)`, satisfying `iSup_opAmplify_eq_ecbNorm`.
- `ContinuousLinearMap.IsCompletelyBounded`, `ContinuousLinearMap.IsCompleteContraction`,
  `ContinuousLinearMap.IsCompleteLinearIsometry`: predicates for completely bounded maps, complete
  contractions, and complete linear isometries, with boundedness and matrix-norm characterizations.
- `CompletelyBoundedMap`: bundled completely bounded `𝕜`-linear maps `E → F`, equipped with
  `NormedAddCommGroup`, `NormedSpace 𝕜`, `CompleteSpace` (when `CompleteSpace F`), composition,
  identity, and `NormedRing` / `NormedAlgebra 𝕜` / `NormOneClass` structures on endomorphisms.
- `ContinuousLinearMap.isCompletelyBounded_to_self`, `CompletelyBoundedMap.dualEquiv`: automatic
  complete boundedness of scalar functionals `φ : E →L[𝕜] 𝕜` with `‖φ‖_cb = ‖φ‖`, yielding the
  linear isometric equivalence `CompletelyBoundedMap 𝕜 E 𝕜 ≃ₗᵢ[𝕜] (E →L[𝕜] 𝕜)`.
- `ContinuousLinearMap.exists_not_isCompletelyBounded`: bounded `𝕜`-linear map
  `(lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] 𝕜) →L[𝕜] (𝕜 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)` that fails to be
  completely bounded.
-/

@[expose] public section
open scoped ENNReal NNReal Matrix Topology

/-! ### Matrix Amplifications, Monotonicity, and Extended CB Norm -/

namespace ContinuousLinearMap
section Amplify
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [OperatorSpace 𝕜 G]
/-- Entrywise `(m, n)`-matrix amplification `u^{(m,n)} : OpMatrix 𝕜 m n E →L[𝕜] OpMatrix 𝕜 m n F`
of a continuous linear map `u : E →L[𝕜] F`, bounded in operator norm by `m * n * ‖u‖`. -/
noncomputable def opAmplify (m n : ℕ) (u : E →L[𝕜] F) :
    OpMatrix 𝕜 m n E →L[𝕜] OpMatrix 𝕜 m n F :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ OpMatrix.ofMatrix (y.toMatrix.map u)
      map_add' := fun _ _ ↦ OpMatrix.ext <| Matrix.map_add u u.map_add _ _
      map_smul' := fun c _ ↦ OpMatrix.ext <| Matrix.map_smul u c (u.map_smul c) _ }
    ((m : ℝ) * (n : ℝ) * ‖u‖)
    (fun y ↦ by
      change OperatorSpace.matrixNorm 𝕜 m n (y.toMatrix.map u) ≤
        (m : ℝ) * (n : ℝ) * ‖u‖ * OperatorSpace.matrixNorm 𝕜 m n y.toMatrix
      calc OperatorSpace.matrixNorm 𝕜 m n (y.toMatrix.map u)
          ≤ ∑ i : Fin m, ∑ j : Fin n, ‖u (y.toMatrix i j)‖ :=
            OperatorSpace.matrixNorm_le_sum_norm _
        _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖u‖ * ‖y.toMatrix i j‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ u.le_opNorm _
        _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖u‖ * OperatorSpace.matrixNorm 𝕜 m n y.toMatrix :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (OperatorSpace.norm_entry_le_matrixNorm y.toMatrix i j)
                (norm_nonneg u)
        _ = (m : ℝ) * (n : ℝ) * ‖u‖ * OperatorSpace.matrixNorm 𝕜 m n y.toMatrix := by
            simp [mul_assoc])

/-- The underlying matrix of `u.opAmplify m n y` is the entrywise image `y.toMatrix.map u`. -/
@[simp, grind =] lemma toMatrix_opAmplify (m n : ℕ) (u : E →L[𝕜] F) (y : OpMatrix 𝕜 m n E) :
    (u.opAmplify m n y).toMatrix = y.toMatrix.map u := rfl

/-- Applying `u.opAmplify m n` to `OpMatrix.ofMatrix x` maps `u` entrywise over `x`. -/
@[simp] lemma opAmplify_ofMatrix (m n : ℕ) (u : E →L[𝕜] F) (x : Matrix (Fin m) (Fin n) E) :
    u.opAmplify m n (OpMatrix.ofMatrix x) = OpMatrix.ofMatrix (x.map u) := rfl

/-- The `(m, n)`-matrix amplification of the zero map is zero. -/
@[simp] lemma opAmplify_zero (m n : ℕ) : (0 : E →L[𝕜] F).opAmplify m n = 0 := by
  ext1 y; apply OpMatrix.ext; ext i j; simp

/-- Matrix amplification is additive in the linear map:
`(u + v).opAmplify m n = u.opAmplify m n + v.opAmplify m n`. -/
lemma opAmplify_add (m n : ℕ) (u v : E →L[𝕜] F) :
    (u + v).opAmplify m n = u.opAmplify m n + v.opAmplify m n := by
  ext1 y; apply OpMatrix.ext; ext i j; simp

/-- Matrix amplification is `𝕜`-homogeneous in the linear map:
`(c • u).opAmplify m n = c • u.opAmplify m n`. -/
lemma opAmplify_smul (m n : ℕ) (c : 𝕜) (u : E →L[𝕜] F) :
    (c • u).opAmplify m n = c • u.opAmplify m n := by
  ext1 y; apply OpMatrix.ext; ext i j; simp

/-- The `(m, n)`-matrix amplification of the identity map is the identity on `OpMatrix 𝕜 m n E`. -/
@[simp] lemma opAmplify_id (m n : ℕ) :
    (ContinuousLinearMap.id 𝕜 E).opAmplify m n = ContinuousLinearMap.id 𝕜 (OpMatrix 𝕜 m n E) :=
  ext fun y ↦ OpMatrix.ext (Matrix.map_id y.toMatrix)

/-- Matrix amplification is functorial under composition:
`(v.comp u).opAmplify m n = (v.opAmplify m n).comp (u.opAmplify m n)`. -/
@[simp] lemma opAmplify_comp (m n : ℕ) (v : F →L[𝕜] G) (u : E →L[𝕜] F) :
    (v.comp u).opAmplify m n = (v.opAmplify m n).comp (u.opAmplify m n) :=
  ext fun _ ↦ OpMatrix.ext Matrix.map_map.symm

/-- Entrywise matrix norm bound in terms of the `(m, n)`-amplification operator norm. -/
lemma matrixNorm_map_le_opAmplify (m n : ℕ) (u : E →L[𝕜] F) (x : Matrix (Fin m) (Fin n) E) :
    OperatorSpace.matrixNorm 𝕜 m n (x.map u) ≤
      ‖u.opAmplify m n‖ * OperatorSpace.matrixNorm 𝕜 m n x := by
  simpa only [opAmplify_ofMatrix, OpMatrix.norm_ofMatrix] using
    (u.opAmplify m n).le_opNorm (OpMatrix.ofMatrix x)

/-- Upper-bound characterization of `‖u.opAmplify m n‖` in terms of `OperatorSpace.matrixNorm`. -/
lemma norm_opAmplify_le_iff {m n : ℕ} (u : E →L[𝕜] F) {C : ℝ} (hC : 0 ≤ C) :
    ‖u.opAmplify m n‖ ≤ C ↔
      ∀ x : Matrix (Fin m) (Fin n) E,
        OperatorSpace.matrixNorm 𝕜 m n (x.map u) ≤ C * OperatorSpace.matrixNorm 𝕜 m n x := by
  refine ⟨fun h x ↦ (matrixNorm_map_le_opAmplify m n u x).trans
    (mul_le_mul_of_nonneg_right h (OperatorSpace.matrixNorm_nonneg x)),
    fun h ↦ (u.opAmplify m n).opNorm_le_bound hC fun y ↦ ?_⟩
  change OperatorSpace.matrixNorm 𝕜 m n (y.toMatrix.map u) ≤
    C * OperatorSpace.matrixNorm 𝕜 m n y.toMatrix
  exact h y.toMatrix

/-- Every `(m, n)`-amplification is bounded in operator norm by `m * n * ‖u‖`. -/
lemma norm_opAmplify_le_mul (m n : ℕ) (u : E →L[𝕜] F) :
    ‖u.opAmplify m n‖ ≤ (m : ℝ) * (n : ℝ) * ‖u‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)) (norm_nonneg u)) _

/-- Zero-row amplifications vanish identically in operator norm. -/
@[simp] lemma norm_opAmplify_zero_left (n : ℕ) (u : E →L[𝕜] F) : ‖u.opAmplify 0 n‖ = 0 :=
  le_antisymm (by simpa using norm_opAmplify_le_mul 0 n u) (norm_nonneg _)

/-- Zero-column amplifications vanish identically in operator norm. -/
@[simp] lemma norm_opAmplify_zero_right (m : ℕ) (u : E →L[𝕜] F) : ‖u.opAmplify m 0‖ = 0 :=
  le_antisymm (by simpa using norm_opAmplify_le_mul m 0 u) (norm_nonneg _)

/-- Equivariance of `opAmplify` under two-sided scalar matrix bimodule actions. -/
lemma opAmplify_opBimodule {p m n q : ℕ} (u : E →L[𝕜] F)
    (α : Matrix (Fin p) (Fin m) 𝕜) (x : Matrix (Fin m) (Fin n) E) (β : Matrix (Fin n) (Fin q) 𝕜) :
    u.opAmplify p q (OpMatrix.ofMatrix (Matrix.opBimodule α x β)) =
      OpMatrix.ofMatrix (Matrix.opBimodule α (x.map u) β) := by
  rw [opAmplify_ofMatrix, Matrix.map_opBimodule]

/-- Equivariance of `opAmplify` under block-diagonal direct sums `Matrix.finBlockDiag`. -/
lemma opAmplify_finBlockDiag {m₁ m₂ n₁ n₂ : ℕ} (u : E →L[𝕜] F)
    (x : Matrix (Fin m₁) (Fin n₁) E) (y : Matrix (Fin m₂) (Fin n₂) E) :
    u.opAmplify (m₁ + m₂) (n₁ + n₂) (OpMatrix.ofMatrix (Matrix.finBlockDiag x y)) =
      OpMatrix.ofMatrix (Matrix.finBlockDiag (x.map u) (y.map u)) := by
  rw [opAmplify_ofMatrix, Matrix.map_finBlockDiag]

/-- Dimensional monotonicity of amplification operator norms: `‖u^{(m,n)}‖ ≤ ‖u^{(m',n')}‖`
whenever `m ≤ m'` and `n ≤ n'`. -/
lemma norm_opAmplify_mono {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (u : E →L[𝕜] F) :
    ‖u.opAmplify m n‖ ≤ ‖u.opAmplify m' n'‖ := by
  rw [norm_opAmplify_le_iff u (norm_nonneg _)]
  intro x
  calc OperatorSpace.matrixNorm 𝕜 m n (x.map u)
      = OperatorSpace.matrixNorm 𝕜 m' n' (OperatorSpace.padMatrix hm hn (x.map u)) :=
        (OperatorSpace.matrixNorm_padMatrix hm hn (x.map u)).symm
    _ = OperatorSpace.matrixNorm 𝕜 m' n' ((OperatorSpace.padMatrix hm hn x).map u) := by
        rw [OperatorSpace.map_padMatrix]
    _ ≤ ‖u.opAmplify m' n'‖ *
          OperatorSpace.matrixNorm 𝕜 m' n' (OperatorSpace.padMatrix hm hn x) :=
        matrixNorm_map_le_opAmplify m' n' u _
    _ = ‖u.opAmplify m' n'‖ * OperatorSpace.matrixNorm 𝕜 m n x := by
        rw [OperatorSpace.matrixNorm_padMatrix]

/-- At level `(1, 1)`, the amplification operator norm coincides with `‖u‖`. -/
@[simp] lemma norm_opAmplify_one_one (u : E →L[𝕜] F) : ‖u.opAmplify 1 1‖ = ‖u‖ := by
  refine le_antisymm (by simpa using norm_opAmplify_le_mul 1 1 u)
    (u.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_)
  have h := matrixNorm_map_le_opAmplify 1 1 u (Matrix.of fun _ _ ↦ v)
  rw [OperatorSpace.matrixNorm_one_one_eq, OperatorSpace.matrixNorm_one_one] at h
  simpa using h

/-- For `m, n ≥ 1`, the operator norm `‖u‖` is bounded above by `‖u.opAmplify m n‖`. -/
lemma norm_le_opAmplify {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (u : E →L[𝕜] F) :
    ‖u‖ ≤ ‖u.opAmplify m n‖ := by
  rw [← norm_opAmplify_one_one u]; exact norm_opAmplify_mono hm hn u

/-- Extended completely bounded norm `‖u‖_cb ∈ [0, ∞]`, defined as the supremum in `ℝ≥0∞` of
square amplification norms `‖u^{(n,n)}‖₊` over all `n : ℕ`. -/
noncomputable def ecbNorm (u : E →L[𝕜] F) : ℝ≥0∞ := ⨆ n : ℕ, (‖u.opAmplify n n‖₊ : ℝ≥0∞)

/-- Definitional unfolding of `ContinuousLinearMap.ecbNorm` as the `ℝ≥0∞`-supremum of square
amplification `nnnorm`s. -/
lemma ecbNorm_def (u : E →L[𝕜] F) : u.ecbNorm = ⨆ n : ℕ, (‖u.opAmplify n n‖₊ : ℝ≥0∞) := rfl

/-- Equivalence of rectangular and square amplification suprema in `ℝ≥0∞`. -/
lemma iSup_opAmplify_eq_ecbNorm (u : E →L[𝕜] F) :
    (⨆ (m : ℕ) (n : ℕ), (‖u.opAmplify m n‖₊ : ℝ≥0∞)) = u.ecbNorm := by
  refine le_antisymm (iSup₂_le fun m n ↦ ?_)
    (iSup_le fun n ↦ le_iSup₂ (f := fun a b : ℕ ↦ (‖u.opAmplify a b‖₊ : ℝ≥0∞)) n n)
  have hmono : (‖u.opAmplify m n‖₊ : ℝ≥0∞) ≤ ‖u.opAmplify (max m n) (max m n)‖₊ := by
    exact_mod_cast norm_opAmplify_mono (le_max_left m n) (le_max_right m n) u
  exact hmono.trans (le_iSup (fun k : ℕ ↦ (‖u.opAmplify k k‖₊ : ℝ≥0∞)) (max m n))

/-- Every `(m, n)`-amplification `nnnorm` is bounded above by `u.ecbNorm` in `ℝ≥0∞`. -/
lemma le_ecbNorm_opAmplify (m n : ℕ) (u : E →L[𝕜] F) :
    (‖u.opAmplify m n‖₊ : ℝ≥0∞) ≤ u.ecbNorm := by
  rw [← iSup_opAmplify_eq_ecbNorm]
  exact le_iSup₂ (f := fun a b : ℕ ↦ (‖u.opAmplify a b‖₊ : ℝ≥0∞)) m n

/-- The operator `nnnorm` `‖u‖₊` is bounded above by `u.ecbNorm` in `ℝ≥0∞`. -/
lemma nnnorm_le_ecbNorm (u : E →L[𝕜] F) : (‖u‖₊ : ℝ≥0∞) ≤ u.ecbNorm := by
  have h := le_ecbNorm_opAmplify 1 1 u
  have h1 : (‖u.opAmplify 1 1‖₊ : ℝ≥0∞) = ‖u‖₊ := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_opAmplify_one_one, ← coe_nnNorm,
      ENNReal.ofReal_coe_nnreal]
  rwa [h1] at h

/-- The extended completely bounded norm of the zero map is `0`. -/
@[simp] lemma ecbNorm_zero : (0 : E →L[𝕜] F).ecbNorm = 0 := by simp [ecbNorm_def]

/-- Subadditivity of the extended completely bounded norm:
`(u + v).ecbNorm ≤ u.ecbNorm + v.ecbNorm`. -/
lemma ecbNorm_add_le (u v : E →L[𝕜] F) : (u + v).ecbNorm ≤ u.ecbNorm + v.ecbNorm := by
  refine iSup_le fun n ↦ ?_
  have h1 : (‖(u + v).opAmplify n n‖₊ : ℝ≥0∞) ≤
      (‖u.opAmplify n n‖₊ : ℝ≥0∞) + ‖v.opAmplify n n‖₊ := by
    rw [opAmplify_add, ← ENNReal.coe_add, ENNReal.coe_le_coe]
    exact nnNorm_add_le _ _
  exact h1.trans (add_le_add (le_ecbNorm_opAmplify n n u) (le_ecbNorm_opAmplify n n v))

/-- Scalar homogeneity of `ecbNorm`: `(c • u).ecbNorm = (‖c‖₊ : ℝ≥0∞) * u.ecbNorm`. -/
@[simp] lemma ecbNorm_smul (c : 𝕜) (u : E →L[𝕜] F) :
    (c • u).ecbNorm = (‖c‖₊ : ℝ≥0∞) * u.ecbNorm := by
  simp only [ecbNorm_def, opAmplify_smul, nnNorm_smul, ENNReal.coe_mul, ENNReal.mul_iSup]

/-- Negation preserves the extended completely bounded norm: `(-u).ecbNorm = u.ecbNorm`. -/
@[simp] lemma ecbNorm_neg (u : E →L[𝕜] F) : (-u).ecbNorm = u.ecbNorm := by
  rw [← neg_one_smul 𝕜 u, ecbNorm_smul]; simp

/-- Submultiplicativity of the extended completely bounded norm under composition:
`(v.comp u).ecbNorm ≤ v.ecbNorm * u.ecbNorm`. -/
lemma ecbNorm_comp_le (v : F →L[𝕜] G) (u : E →L[𝕜] F) :
    (v.comp u).ecbNorm ≤ v.ecbNorm * u.ecbNorm := by
  refine iSup_le fun n ↦ ?_
  have h1 : (‖(v.comp u).opAmplify n n‖₊ : ℝ≥0∞) ≤
      (‖v.opAmplify n n‖₊ : ℝ≥0∞) * ‖u.opAmplify n n‖₊ := by
    rw [opAmplify_comp, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact (v.opAmplify n n).opNorm_comp_le (u.opAmplify n n)
  exact h1.trans (mul_le_mul' (le_ecbNorm_opAmplify n n v) (le_ecbNorm_opAmplify n n u))

/-- The identity map on `E` has extended completely bounded norm at most `1`. -/
lemma ecbNorm_id_le : (ContinuousLinearMap.id 𝕜 E).ecbNorm ≤ 1 := by
  refine iSup_le fun n ↦ ?_
  rw [opAmplify_id]
  exact_mod_cast ContinuousLinearMap.norm_id_le
end Amplify

/-! ### Completely Bounded Maps, Complete Contractions, and Complete Linear Isometries -/

section Predicates
/-- A continuous `𝕜`-linear map `u : E →L[𝕜] F` between operator spaces is completely bounded if
its square amplifications have uniformly finite operator norm (`u.ecbNorm < ⊤`). -/
def IsCompletelyBounded (𝕜 : Type*) {E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
    (u : E →L[𝕜] F) : Prop := u.ecbNorm < ⊤

/-- A continuous `𝕜`-linear map `u : E →L[𝕜] F` is a complete contraction if `u.ecbNorm ≤ 1`. -/
def IsCompleteContraction (𝕜 : Type*) {E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
    (u : E →L[𝕜] F) : Prop := u.ecbNorm ≤ 1

/-- A continuous `𝕜`-linear map `u : E →L[𝕜] F` is a complete linear isometry if every `(m, n)`
amplification preserves `OperatorSpace.matrixNorm` identically. -/
def IsCompleteLinearIsometry (𝕜 : Type*) {E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
    (u : E →L[𝕜] F) : Prop :=
  ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E),
    OperatorSpace.matrixNorm 𝕜 m n (x.map u) = OperatorSpace.matrixNorm 𝕜 m n x
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
/-- A continuous linear map `u` is completely bounded iff `u.ecbNorm < ⊤`. -/
@[simp, grind =] lemma isCompletelyBounded_iff_ecbNorm_lt_top (u : E →L[𝕜] F) :
    u.IsCompletelyBounded 𝕜 ↔ u.ecbNorm < ⊤ := Iff.rfl

/-- Complete boundedness is equivalent to boundedness above of square amplification norms in `ℝ`. -/
lemma isCompletelyBounded_iff_bddAbove (u : E →L[𝕜] F) :
    u.IsCompletelyBounded 𝕜 ↔ BddAbove (Set.range fun n : ℕ ↦ ‖u.opAmplify n n‖) := by
  rw [isCompletelyBounded_iff_ecbNorm_lt_top]
  refine ⟨fun h ↦ ⟨u.ecbNorm.toReal, ?_⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    simpa only [ENNReal.coe_toReal, coe_nnNorm] using
      ENNReal.toReal_mono h.ne (le_ecbNorm_opAmplify n n u)
  · let C₀ : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
    refine lt_of_le_of_lt (b := (C₀ : ℝ≥0∞)) (iSup_le fun n ↦ ENNReal.coe_le_coe.mpr ?_)
      ENNReal.coe_lt_top
    change ‖u.opAmplify n n‖ ≤ max C 0
    exact (hC ⟨n, rfl⟩).trans (le_max_left C 0)

/-- Complete boundedness is equivalent to boundedness above of all rectangular amplification norms.
-/
lemma isCompletelyBounded_iff_bddAbove_rect (u : E →L[𝕜] F) :
    u.IsCompletelyBounded 𝕜 ↔ BddAbove (Set.range fun p : ℕ × ℕ ↦ ‖u.opAmplify p.1 p.2‖) := by
  rw [isCompletelyBounded_iff_bddAbove]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨max C 0, ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, ?_⟩⟩
  · rintro _ ⟨⟨m, n⟩, rfl⟩
    exact (norm_opAmplify_mono (le_max_left m n) (le_max_right m n) u).trans
      ((hC ⟨max m n, rfl⟩).trans (le_max_left C 0))
  · rintro _ ⟨n, rfl⟩
    exact hC ⟨(n, n), rfl⟩

/-- Explicit uniform matrix-norm bound characterization of `IsCompletelyBounded`. -/
lemma isCompletelyBounded_iff_exists_bound (u : E →L[𝕜] F) :
    u.IsCompletelyBounded 𝕜 ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) E),
        OperatorSpace.matrixNorm 𝕜 n n (x.map u) ≤ C * OperatorSpace.matrixNorm 𝕜 n n x := by
  rw [isCompletelyBounded_iff_bddAbove]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨max C 0, le_max_right C 0, fun n ↦ ?_⟩,
    fun ⟨C, hC, h⟩ ↦ ⟨C, ?_⟩⟩
  · rw [← norm_opAmplify_le_iff u (le_max_right C 0)]
    exact (hC ⟨n, rfl⟩).trans (le_max_left C 0)
  · rintro _ ⟨n, rfl⟩
    exact (norm_opAmplify_le_iff u hC).mpr (h n)

/-- A continuous linear map `u` is a complete contraction iff `u.ecbNorm ≤ 1`. -/
@[simp, grind =] lemma isCompleteContraction_iff (u : E →L[𝕜] F) :
    u.IsCompleteContraction 𝕜 ↔ u.ecbNorm ≤ 1 := Iff.rfl

/-- A map is a complete contraction iff every `(m, n)` amplification is contractive in
`OperatorSpace.matrixNorm`. -/
lemma isCompleteContraction_iff_forall_matrixNorm_le (u : E →L[𝕜] F) :
    u.IsCompleteContraction 𝕜 ↔
      ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E),
        OperatorSpace.matrixNorm 𝕜 m n (x.map u) ≤ OperatorSpace.matrixNorm 𝕜 m n x := by
  rw [isCompleteContraction_iff, ← iSup_opAmplify_eq_ecbNorm, iSup₂_le_iff]
  refine ⟨fun h m n x ↦ ?_, fun h m n ↦ ?_⟩
  · have hmn : ‖u.opAmplify m n‖ ≤ 1 := by exact_mod_cast h m n
    simpa only [one_mul] using (norm_opAmplify_le_iff u zero_le_one).mp hmn x
  · have hmn : ‖u.opAmplify m n‖ ≤ 1 :=
      (norm_opAmplify_le_iff u zero_le_one).mpr fun x ↦ by simpa only [one_mul] using h m n x
    exact_mod_cast hmn

/-- Every complete contraction is completely bounded. -/
lemma IsCompleteContraction.isCompletelyBounded {u : E →L[𝕜] F} (hu : u.IsCompleteContraction 𝕜) :
    u.IsCompletelyBounded 𝕜 :=
  hu.trans_lt ENNReal.one_lt_top

/-- A continuous linear map `u` is a complete linear isometry iff every `(m, n)` amplification
preserves `OperatorSpace.matrixNorm`. -/
@[grind =] lemma isCompleteLinearIsometry_iff (u : E →L[𝕜] F) :
    u.IsCompleteLinearIsometry 𝕜 ↔
      ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E),
        OperatorSpace.matrixNorm 𝕜 m n (x.map u) = OperatorSpace.matrixNorm 𝕜 m n x := Iff.rfl

/-- Every complete linear isometry is a complete contraction. -/
lemma IsCompleteLinearIsometry.isCompleteContraction {u : E →L[𝕜] F}
    (hu : u.IsCompleteLinearIsometry 𝕜) : u.IsCompleteContraction 𝕜 :=
  (isCompleteContraction_iff_forall_matrixNorm_le u).mpr fun m n x ↦ (hu m n x).le

/-- Every complete linear isometry is completely bounded. -/
lemma IsCompleteLinearIsometry.isCompletelyBounded {u : E →L[𝕜] F}
    (hu : u.IsCompleteLinearIsometry 𝕜) : u.IsCompletelyBounded 𝕜 :=
  hu.isCompleteContraction.isCompletelyBounded

/-- Every complete linear isometry is norm-preserving at level `(1, 1)`. -/
lemma IsCompleteLinearIsometry.norm_map {u : E →L[𝕜] F}
    (hu : u.IsCompleteLinearIsometry 𝕜) (v : E) : ‖u v‖ = ‖v‖ := by
  have h := hu 1 1 (Matrix.of fun _ _ ↦ v)
  rw [OperatorSpace.matrixNorm_one_one_eq, OperatorSpace.matrixNorm_one_one] at h
  simpa using h

/-- On a nontrivial operator space and positive dimensions `m, n ≥ 1`, every complete linear
isometry has `(m, n)`-amplification operator norm equal to `1`. -/
lemma IsCompleteLinearIsometry.norm_opAmplify [Nontrivial E] {m n : ℕ} [NeZero m] [NeZero n]
    {u : E →L[𝕜] F} (hu : u.IsCompleteLinearIsometry 𝕜) : ‖u.opAmplify m n‖ = 1 := by
  refine le_antisymm
    ((norm_opAmplify_le_iff u zero_le_one).mpr fun x ↦ by rw [hu m n x, one_mul]) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : Matrix (Fin m) (Fin n) E := Matrix.single 0 0 v
  have hx := matrixNorm_map_le_opAmplify m n u x
  rw [hu m n x, OperatorSpace.matrixNorm_single] at hx
  nlinarith
end Predicates
end ContinuousLinearMap

/-! ### Bundled Completely Bounded Maps, Banach Space, and Unital Banach Algebra -/

/-- Bundled completely bounded `𝕜`-linear maps `𝒞ℬ(E, F)` between operator spaces `E` and `F`. -/
structure CompletelyBoundedMap (𝕜 E F : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
    extends E →L[𝕜] F where
  /-- Uniform boundedness of square amplifications across all matrix levels. -/
  isCompletelyBounded' : toContinuousLinearMap.IsCompletelyBounded 𝕜
namespace CompletelyBoundedMap
section Core
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [OperatorSpace 𝕜 G]
/-- Function coercion on `CompletelyBoundedMap 𝕜 E F`. -/
instance instFunLike : FunLike (CompletelyBoundedMap 𝕜 E F) E F :=
  ⟨fun u ↦ u.toContinuousLinearMap, fun u v h ↦ by
    cases u; cases v; congr 1; exact DFunLike.coe_injective h⟩

/-- Continuous `𝕜`-linear map class instance on `CompletelyBoundedMap 𝕜 E F`. -/
instance instContinuousLinearMapClass :
    ContinuousLinearMapClass (CompletelyBoundedMap 𝕜 E F) 𝕜 E F where
  map_add u := u.toContinuousLinearMap.map_add
  map_smulₛₗ u := u.toContinuousLinearMap.map_smul
  map_continuous u := u.toContinuousLinearMap.cont

/-- Two completely bounded maps are equal if they agree pointwise on `E`. -/
@[ext] lemma ext {u v : CompletelyBoundedMap 𝕜 E F} (h : ∀ x, u x = v x) : u = v :=
  DFunLike.ext u v h

/-- The forgetful map `toContinuousLinearMap : CompletelyBoundedMap 𝕜 E F → (E →L[𝕜] F)` is
injective. -/
lemma toContinuousLinearMap_injective :
    Function.Injective (toContinuousLinearMap : CompletelyBoundedMap 𝕜 E F → E →L[𝕜] F) :=
  fun _ _ h ↦ ext fun x ↦ congrFun (congrArg DFunLike.coe h) x

/-- Coercion of a `CompletelyBoundedMap 𝕜 E F` to a `ContinuousLinearMap`. -/
@[coe] def coeCLM (u : CompletelyBoundedMap 𝕜 E F) : E →L[𝕜] F := u.toContinuousLinearMap

/-- `CoeOut` instance from `CompletelyBoundedMap 𝕜 E F` to `E →L[𝕜] F`. -/
instance instCoeToContinuousLinearMap : CoeOut (CompletelyBoundedMap 𝕜 E F) (E →L[𝕜] F) := ⟨coeCLM⟩

/-- The field `u.toContinuousLinearMap` coincides with the coercion `(u : E →L[𝕜] F)`. -/
lemma toContinuousLinearMap_eq_coe (u : CompletelyBoundedMap 𝕜 E F) :
    u.toContinuousLinearMap = (u : E →L[𝕜] F) := rfl

/-- Function coercion of `u.toContinuousLinearMap` agrees with function coercion of `u`. -/
@[simp] lemma coe_toContinuousLinearMap (u : CompletelyBoundedMap 𝕜 E F) :
    (u.toContinuousLinearMap : E → F) = u := rfl

/-- Pointwise evaluation of `⟨u, hu⟩ : CompletelyBoundedMap 𝕜 E F` equals `u x`. -/
@[simp] lemma mk_apply (u : E →L[𝕜] F) (hu : u.IsCompletelyBounded 𝕜) (x : E) :
    (⟨u, hu⟩ : CompletelyBoundedMap 𝕜 E F) x = u x := rfl

/-- Constructs a `CompletelyBoundedMap 𝕜 E F` from an explicit nonnegative uniform bound `C` on all
square matrix amplifications. -/
def mkOfBound (u : E →L[𝕜] F) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) E),
      OperatorSpace.matrixNorm 𝕜 n n (x.map u) ≤ C * OperatorSpace.matrixNorm 𝕜 n n x) :
    CompletelyBoundedMap 𝕜 E F :=
  ⟨u, (u.isCompletelyBounded_iff_exists_bound).mpr ⟨C, hC, h⟩⟩

/-- The underlying continuous linear map of `mkOfBound u C hC h` is `u`. -/
@[simp] lemma toContinuousLinearMap_mkOfBound (u : E →L[𝕜] F) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) E),
      OperatorSpace.matrixNorm 𝕜 n n (x.map u) ≤ C * OperatorSpace.matrixNorm 𝕜 n n x) :
    (mkOfBound u C hC h).toContinuousLinearMap = u := rfl

/-- Pointwise evaluation of `mkOfBound u C hC h` at `v` equals `u v`. -/
@[simp] lemma mkOfBound_apply (u : E →L[𝕜] F) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) E),
      OperatorSpace.matrixNorm 𝕜 n n (x.map u) ≤ C * OperatorSpace.matrixNorm 𝕜 n n x) (v : E) :
    mkOfBound u C hC h v = u v := rfl

/-- Zero completely bounded map. -/
instance instZero : Zero (CompletelyBoundedMap 𝕜 E F) :=
  ⟨⟨0, by simp [ContinuousLinearMap.IsCompletelyBounded]⟩⟩

/-- Pointwise addition of completely bounded maps. -/
instance instAdd : Add (CompletelyBoundedMap 𝕜 E F) :=
  ⟨fun u v ↦ ⟨u.toContinuousLinearMap + v.toContinuousLinearMap,
    (ContinuousLinearMap.ecbNorm_add_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨u.isCompletelyBounded', v.isCompletelyBounded'⟩)⟩⟩

/-- Pointwise negation of a completely bounded map. -/
instance instNeg : Neg (CompletelyBoundedMap 𝕜 E F) :=
  ⟨fun u ↦ ⟨-u.toContinuousLinearMap, by
    simpa only [ContinuousLinearMap.isCompletelyBounded_iff_ecbNorm_lt_top,
      ContinuousLinearMap.ecbNorm_neg] using u.isCompletelyBounded'⟩⟩

/-- Pointwise subtraction of completely bounded maps. -/
instance instSub : Sub (CompletelyBoundedMap 𝕜 E F) :=
  ⟨fun u v ↦ ⟨u.toContinuousLinearMap - v.toContinuousLinearMap, by
    change (u.toContinuousLinearMap - v.toContinuousLinearMap).ecbNorm < ⊤
    rw [sub_eq_add_neg]; exact (u + -v).isCompletelyBounded'⟩⟩

/-- Scalar multiplication by `𝕜` on `CompletelyBoundedMap 𝕜 E F`. -/
instance instSMul : SMul 𝕜 (CompletelyBoundedMap 𝕜 E F) :=
  ⟨fun c u ↦ ⟨c • u.toContinuousLinearMap,
    (ContinuousLinearMap.ecbNorm_smul c u.toContinuousLinearMap).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top u.isCompletelyBounded')⟩⟩

/-- Scalar multiplication by `ℕ` on `CompletelyBoundedMap 𝕜 E F`. -/
instance instSMulNat : SMul ℕ (CompletelyBoundedMap 𝕜 E F) :=
  ⟨fun n u ↦ ⟨n • u.toContinuousLinearMap, by
    rw [← Nat.cast_smul_eq_nsmul 𝕜]; exact ((n : 𝕜) • u).isCompletelyBounded'⟩⟩

/-- Scalar multiplication by `ℤ` on `CompletelyBoundedMap 𝕜 E F`. -/
instance instSMulInt : SMul ℤ (CompletelyBoundedMap 𝕜 E F) :=
  ⟨fun z u ↦ ⟨z • u.toContinuousLinearMap, by
    rw [← Int.cast_smul_eq_zsmul 𝕜]; exact ((z : 𝕜) • u).isCompletelyBounded'⟩⟩

/-- The underlying continuous linear map of `0 : CompletelyBoundedMap 𝕜 E F` is `0`. -/
@[simp] lemma toContinuousLinearMap_zero :
    (0 : CompletelyBoundedMap 𝕜 E F).toContinuousLinearMap = 0 := rfl

/-- The underlying continuous linear map of `u + v` is the sum of the underlying maps. -/
@[simp] lemma toContinuousLinearMap_add (u v : CompletelyBoundedMap 𝕜 E F) :
    (u + v).toContinuousLinearMap = u.toContinuousLinearMap + v.toContinuousLinearMap := rfl

/-- The underlying continuous linear map of `-u` is `-u.toContinuousLinearMap`. -/
@[simp] lemma toContinuousLinearMap_neg (u : CompletelyBoundedMap 𝕜 E F) :
    (-u).toContinuousLinearMap = -u.toContinuousLinearMap := rfl

/-- The underlying continuous linear map of `u - v` is the difference of the underlying maps. -/
@[simp] lemma toContinuousLinearMap_sub (u v : CompletelyBoundedMap 𝕜 E F) :
    (u - v).toContinuousLinearMap = u.toContinuousLinearMap - v.toContinuousLinearMap := rfl

/-- The underlying continuous linear map of `c • u` is `c • u.toContinuousLinearMap`. -/
@[simp] lemma toContinuousLinearMap_smul (c : 𝕜) (u : CompletelyBoundedMap 𝕜 E F) :
    (c • u).toContinuousLinearMap = c • u.toContinuousLinearMap := rfl

/-- Pointwise evaluation of the zero completely bounded map is `0`. -/
@[simp] lemma zero_apply (x : E) : (0 : CompletelyBoundedMap 𝕜 E F) x = 0 := rfl

/-- Pointwise evaluation of `u + v` is `u x + v x`. -/
@[simp] lemma add_apply (u v : CompletelyBoundedMap 𝕜 E F) (x : E) : (u + v) x = u x + v x := rfl

/-- Pointwise evaluation of `-u` is `-u x`. -/
@[simp] lemma neg_apply (u : CompletelyBoundedMap 𝕜 E F) (x : E) : (-u) x = -u x := rfl

/-- Pointwise evaluation of `u - v` is `u x - v x`. -/
@[simp] lemma sub_apply (u v : CompletelyBoundedMap 𝕜 E F) (x : E) : (u - v) x = u x - v x := rfl

/-- Pointwise evaluation of `c • u` is `c • u x`. -/
@[simp] lemma smul_apply (c : 𝕜) (u : CompletelyBoundedMap 𝕜 E F) (x : E) : (c • u) x = c • u x :=
  rfl

/-- Additive commutative group structure on `CompletelyBoundedMap 𝕜 E F`. -/
instance instAddCommGroup : AddCommGroup (CompletelyBoundedMap 𝕜 E F) :=
  toContinuousLinearMap_injective.addCommGroup toContinuousLinearMap
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `𝕜`-module structure on `CompletelyBoundedMap 𝕜 E F`. -/
instance instModule : Module 𝕜 (CompletelyBoundedMap 𝕜 E F) :=
  toContinuousLinearMap_injective.module 𝕜
    { toFun := toContinuousLinearMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Normed additive commutative group structure on `CompletelyBoundedMap 𝕜 E F` with norm
`‖u‖ = u.toContinuousLinearMap.ecbNorm.toReal`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (CompletelyBoundedMap 𝕜 E F) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ u.toContinuousLinearMap.ecbNorm.toReal
      map_zero' := by simp
      add_le' := fun u v ↦ (ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨u.isCompletelyBounded'.ne, v.isCompletelyBounded'.ne⟩)
        (ContinuousLinearMap.ecbNorm_add_le _ _)).trans_eq
        (ENNReal.toReal_add u.isCompletelyBounded'.ne v.isCompletelyBounded'.ne)
      neg' := fun u ↦ by simp
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        apply toContinuousLinearMap_injective; rw [toContinuousLinearMap_zero]
        refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
        have h := ENNReal.toReal_mono u.isCompletelyBounded'.ne
          u.toContinuousLinearMap.nnnorm_le_ecbNorm
        simpa only [ENNReal.coe_toReal, coe_nnNorm, hu] using h }

/-- Definitional unfolding of the completely bounded norm `‖u‖` as
`u.toContinuousLinearMap.ecbNorm.toReal`. -/
lemma norm_def (u : CompletelyBoundedMap 𝕜 E F) :
    ‖u‖ = u.toContinuousLinearMap.ecbNorm.toReal := rfl

/-- Coercing `‖u‖` via `ENNReal.ofReal` recovers `u.toContinuousLinearMap.ecbNorm`. -/
lemma ofReal_norm_eq_ecbNorm (u : CompletelyBoundedMap 𝕜 E F) :
    ENNReal.ofReal ‖u‖ = u.toContinuousLinearMap.ecbNorm :=
  ENNReal.ofReal_toReal u.isCompletelyBounded'.ne

/-- Normed `𝕜`-space structure on `CompletelyBoundedMap 𝕜 E F`. -/
noncomputable instance instNormedSpace : NormedSpace 𝕜 (CompletelyBoundedMap 𝕜 E F) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, toContinuousLinearMap_smul, ContinuousLinearMap.ecbNorm_smul,
      ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm]

/-- Coercing the `nnnorm` `‖u‖₊` to `ℝ≥0∞` recovers `u.toContinuousLinearMap.ecbNorm`. -/
@[simp] lemma coe_nnnorm_eq_ecbNorm (u : CompletelyBoundedMap 𝕜 E F) :
    (‖u‖₊ : ℝ≥0∞) = u.toContinuousLinearMap.ecbNorm := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ofReal_norm_eq_ecbNorm]

/-- Upper-bound characterization of the completely bounded norm `‖u‖`. -/
lemma norm_le_iff (u : CompletelyBoundedMap 𝕜 E F) {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ n : ℕ, ‖u.toContinuousLinearMap.opAmplify n n‖ ≤ C := by
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · have h1 := ENNReal.toReal_mono u.isCompletelyBounded'.ne
      (u.toContinuousLinearMap.le_ecbNorm_opAmplify n n)
    have h2 : ‖u.toContinuousLinearMap.opAmplify n n‖ ≤ ‖u‖ := by
      simpa only [ENNReal.coe_toReal, coe_nnNorm, norm_def] using h1
    exact h2.trans h
  · rw [norm_def]
    refine ENNReal.toReal_le_of_le_ofReal hC (iSup_le fun n ↦ ?_)
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]; exact ENNReal.ofReal_le_ofReal (h n)

/-- Norm bound for `CompletelyBoundedMap.mkOfBound`. -/
lemma norm_mkOfBound_le (u : E →L[𝕜] F) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) E),
      OperatorSpace.matrixNorm 𝕜 n n (x.map u) ≤ C * OperatorSpace.matrixNorm 𝕜 n n x) :
    ‖mkOfBound u C hC h‖ ≤ C :=
  (norm_le_iff _ hC).mpr fun n ↦ (u.norm_opAmplify_le_iff hC).mpr (h n)

/-- Every `(m, n)` amplification norm is bounded above by the completely bounded norm `‖u‖`. -/
lemma norm_opAmplify_le_norm (m n : ℕ) (u : CompletelyBoundedMap 𝕜 E F) :
    ‖u.toContinuousLinearMap.opAmplify m n‖ ≤ ‖u‖ := by
  have h := ENNReal.toReal_mono u.isCompletelyBounded'.ne
    (u.toContinuousLinearMap.le_ecbNorm_opAmplify m n)
  simpa only [ENNReal.coe_toReal, coe_nnNorm, norm_def] using h

/-- The operator norm `‖u.toContinuousLinearMap‖` is bounded above by `‖u‖`. -/
lemma norm_coe_le_norm (u : CompletelyBoundedMap 𝕜 E F) : ‖u.toContinuousLinearMap‖ ≤ ‖u‖ := by
  rw [← u.toContinuousLinearMap.norm_opAmplify_one_one]
  exact norm_opAmplify_le_norm 1 1 u

/-- For `m, n ≥ 1`, `‖u.toContinuousLinearMap‖` is bounded above by the `(m, n)` amplification
norm. -/
lemma norm_le_opAmplify {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (u : CompletelyBoundedMap 𝕜 E F) :
    ‖u.toContinuousLinearMap‖ ≤ ‖u.toContinuousLinearMap.opAmplify m n‖ :=
  u.toContinuousLinearMap.norm_le_opAmplify hm hn

/-- Entrywise application of `u : CompletelyBoundedMap 𝕜 E F` scales `OperatorSpace.matrixNorm` by
at most `‖u‖` at every rectangular matrix level `(m, n)`. -/
lemma matrixNorm_map_le (m n : ℕ) (u : CompletelyBoundedMap 𝕜 E F) (x : Matrix (Fin m) (Fin n) E) :
    OperatorSpace.matrixNorm 𝕜 m n (x.map u) ≤ ‖u‖ * OperatorSpace.matrixNorm 𝕜 m n x :=
  (u.toContinuousLinearMap.matrixNorm_map_le_opAmplify m n x).trans
    (mul_le_mul_of_nonneg_right (norm_opAmplify_le_norm m n u) (OperatorSpace.matrixNorm_nonneg x))

/-- Banach completeness of `CompletelyBoundedMap 𝕜 E F` whenever `F` is complete. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (CompletelyBoundedMap 𝕜 E F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_clm : CauchySeq (fun k ↦ (u k).toContinuousLinearMap) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨K, fun k hk l hl ↦ ?_⟩
      rw [dist_eq_norm]
      exact (norm_coe_le_norm (u k - u l)).trans_lt (by simpa [dist_eq_norm] using hK k hk l hl)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu_clm
  have hamp_lim : ∀ (k n : ℕ), Filter.Tendsto
      (fun l ↦ ‖((u k).toContinuousLinearMap - (u l).toContinuousLinearMap).opAmplify n n‖)
      Filter.atTop (𝓝 ‖((u k).toContinuousLinearMap - L).opAmplify n n‖) := fun k n ↦ by
    refine Filter.Tendsto.norm (Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_)
    let M : ℝ := (n : ℝ) * (n : ℝ) + 1
    have hM : 0 < M := by positivity
    filter_upwards [(Metric.tendsto_nhds.mp hL) (δ / M) (div_pos hδ hM)] with l hl
    rw [dist_eq_norm] at hl ⊢
    have hdiff : ((u k).toContinuousLinearMap - (u l).toContinuousLinearMap).opAmplify n n -
        ((u k).toContinuousLinearMap - L).opAmplify n n =
        (L - (u l).toContinuousLinearMap).opAmplify n n := by
      ext1 y; apply OpMatrix.ext; ext i j; simp [sub_sub_sub_cancel_left]
    rw [hdiff]
    calc ‖(L - (u l).toContinuousLinearMap).opAmplify n n‖
        ≤ (n : ℝ) * (n : ℝ) * ‖L - (u l).toContinuousLinearMap‖ :=
          ContinuousLinearMap.norm_opAmplify_le_mul n n _
      _ ≤ M * ‖(u l).toContinuousLinearMap - L‖ := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
      _ < M * (δ / M) := mul_lt_mul_of_pos_left hl hM
      _ = δ := mul_div_cancel₀ δ hM.ne'
  have htail : ∀ {ε : ℝ} (hε : 0 < ε), ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ,
      ‖((u k).toContinuousLinearMap - L).opAmplify n n‖ ≤ ε / 2 := fun {ε} hε ↦ by
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    refine ⟨K, fun k hk n ↦ le_of_tendsto (hamp_lim k n) ?_⟩
    filter_upwards [Filter.eventually_ge_atTop K] with l hl
    exact (norm_opAmplify_le_norm n n (u k - u l)).trans
      (by simpa [dist_eq_norm] using (hK k hk l hl).le)
  obtain ⟨K₀, hK₀⟩ := htail zero_lt_two
  have hL_cb : L.IsCompletelyBounded 𝕜 := by
    rw [L.isCompletelyBounded_iff_bddAbove]
    refine ⟨‖u K₀‖ + 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 := hK₀ K₀ le_rfl n
    have h2 : L.opAmplify n n = (u K₀).toContinuousLinearMap.opAmplify n n -
        ((u K₀).toContinuousLinearMap - L).opAmplify n n := by
      ext1 y; apply OpMatrix.ext; ext i j; simp
    change ‖L.opAmplify n n‖ ≤ ‖u K₀‖ + 1
    rw [h2]
    calc ‖(u K₀).toContinuousLinearMap.opAmplify n n -
            ((u K₀).toContinuousLinearMap - L).opAmplify n n‖
        ≤ ‖(u K₀).toContinuousLinearMap.opAmplify n n‖ +
            ‖((u K₀).toContinuousLinearMap - L).opAmplify n n‖ := norm_sub_le _ _
      _ ≤ ‖u K₀‖ + 1 := add_le_add (norm_opAmplify_le_norm n n (u K₀)) (by linarith)
  let L_cb : CompletelyBoundedMap 𝕜 E F := ⟨L, hL_cb⟩
  refine ⟨L_cb, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := htail hε
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  rw [dist_eq_norm]
  exact ((norm_le_iff (u k - L_cb) (half_pos hε).le).mpr (hK k hk)).trans_lt (half_lt_self hε)

/-- Composition of completely bounded maps. -/
def comp (v : CompletelyBoundedMap 𝕜 F G) (u : CompletelyBoundedMap 𝕜 E F) :
    CompletelyBoundedMap 𝕜 E G :=
  ⟨v.toContinuousLinearMap.comp u.toContinuousLinearMap,
    (ContinuousLinearMap.ecbNorm_comp_le _ _).trans_lt
      (ENNReal.mul_lt_top v.isCompletelyBounded' u.isCompletelyBounded')⟩

/-- The underlying continuous linear map of `v.comp u` is
`v.toContinuousLinearMap.comp u.toContinuousLinearMap`. -/
@[simp] lemma toContinuousLinearMap_comp (v : CompletelyBoundedMap 𝕜 F G)
    (u : CompletelyBoundedMap 𝕜 E F) :
    (v.comp u).toContinuousLinearMap = v.toContinuousLinearMap.comp u.toContinuousLinearMap := rfl

/-- Pointwise evaluation of `v.comp u` at `x` is `v (u x)`. -/
@[simp] lemma comp_apply (v : CompletelyBoundedMap 𝕜 F G) (u : CompletelyBoundedMap 𝕜 E F) (x : E) :
    v.comp u x = v (u x) := rfl

/-- Functoriality of `(m, n)` matrix amplifications under `CompletelyBoundedMap.comp`. -/
lemma opAmplify_comp (m n : ℕ) (v : CompletelyBoundedMap 𝕜 F G) (u : CompletelyBoundedMap 𝕜 E F) :
    (v.comp u).toContinuousLinearMap.opAmplify m n =
      (v.toContinuousLinearMap.opAmplify m n).comp (u.toContinuousLinearMap.opAmplify m n) :=
  ContinuousLinearMap.opAmplify_comp m n v.toContinuousLinearMap u.toContinuousLinearMap

/-- Submultiplicativity `‖v.comp u‖ ≤ ‖v‖ * ‖u‖` of the completely bounded norm. -/
lemma norm_comp_le (v : CompletelyBoundedMap 𝕜 F G) (u : CompletelyBoundedMap 𝕜 E F) :
    ‖v.comp u‖ ≤ ‖v‖ * ‖u‖ := by
  rw [norm_def, norm_def, norm_def, toContinuousLinearMap_comp, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top v.isCompletelyBounded'.ne u.isCompletelyBounded'.ne)
    (ContinuousLinearMap.ecbNorm_comp_le v.toContinuousLinearMap u.toContinuousLinearMap)
end Core

/-- Identity completely bounded map on an operator space `E`. -/
def id (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E] :
    CompletelyBoundedMap 𝕜 E E :=
  ⟨ContinuousLinearMap.id 𝕜 E, ContinuousLinearMap.ecbNorm_id_le.trans_lt ENNReal.one_lt_top⟩

section Algebra
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
/-- The underlying continuous linear map of `CompletelyBoundedMap.id 𝕜 E` is
`ContinuousLinearMap.id 𝕜 E`. -/
@[simp] lemma toContinuousLinearMap_id :
    (id 𝕜 E).toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E := rfl

/-- Pointwise evaluation of `CompletelyBoundedMap.id 𝕜 E` at `x` is `x`. -/
@[simp] lemma id_apply (x : E) : id 𝕜 E x = x := rfl

/-- The identity completely bounded map has completely bounded norm at most `1`. -/
lemma norm_id_le : ‖id 𝕜 E‖ ≤ 1 := by
  rw [norm_def, toContinuousLinearMap_id]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using ContinuousLinearMap.ecbNorm_id_le (𝕜 := 𝕜) (E := E))

/-- On a nontrivial operator space `E`, `‖CompletelyBoundedMap.id 𝕜 E‖ = 1`. -/
@[simp] lemma norm_id [Nontrivial E] : ‖id 𝕜 E‖ = 1 :=
  le_antisymm norm_id_le <| by
    have h : ‖(id 𝕜 E).toContinuousLinearMap‖ = 1 := ContinuousLinearMap.norm_id
    exact h ▸ norm_coe_le_norm (id 𝕜 E)

/-- On a subsingleton operator space `E`, `‖CompletelyBoundedMap.id 𝕜 E‖ = 0`. -/
lemma norm_id_of_subsingleton [Subsingleton E] : ‖id 𝕜 E‖ = 0 := by
  have hid : id 𝕜 E = 0 := ext fun x ↦ Subsingleton.elim x 0
  rw [hid, norm_zero]

/-- Multiplicative identity `1 = CompletelyBoundedMap.id 𝕜 E` on endomorphisms. -/
instance instOne : One (CompletelyBoundedMap 𝕜 E E) := ⟨id 𝕜 E⟩

/-- Composition multiplication on `CompletelyBoundedMap 𝕜 E E`. -/
instance instMul : Mul (CompletelyBoundedMap 𝕜 E E) := ⟨comp⟩

/-- The multiplicative unit `1` on `CompletelyBoundedMap 𝕜 E E` is `id 𝕜 E`. -/
lemma one_def : (1 : CompletelyBoundedMap 𝕜 E E) = id 𝕜 E := rfl

/-- Multiplication on `CompletelyBoundedMap 𝕜 E E` is composition `u.comp v`. -/
lemma mul_def (u v : CompletelyBoundedMap 𝕜 E E) : u * v = u.comp v := rfl

/-- Pointwise evaluation of `1 : CompletelyBoundedMap 𝕜 E E` at `x` is `x`. -/
@[simp] lemma one_apply (x : E) : (1 : CompletelyBoundedMap 𝕜 E E) x = x := rfl

/-- Pointwise evaluation of `u * v` at `x` is `u (v x)`. -/
@[simp] lemma mul_apply (u v : CompletelyBoundedMap 𝕜 E E) (x : E) : (u * v) x = u (v x) := rfl

/-- Unital ring structure on `CompletelyBoundedMap 𝕜 E E` under composition. -/
instance instRing : Ring (CompletelyBoundedMap 𝕜 E E) where
  __ := instAddCommGroup
  one := 1
  mul := (· * ·)
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  left_distrib u _ _ := ext fun _ ↦ map_add u _ _
  right_distrib _ _ _ := ext fun _ ↦ rfl
  zero_mul _ := ext fun _ ↦ rfl
  mul_zero u := ext fun _ ↦ map_zero u

/-- Normed ring structure on `CompletelyBoundedMap 𝕜 E E`. -/
noncomputable instance instNormedRing : NormedRing (CompletelyBoundedMap 𝕜 E E) :=
  NormedRing.mk (fun _ _ ↦ by rw [dist_eq_norm, add_comm, ← sub_eq_add_neg, norm_sub_rev])
    norm_comp_le

/-- Unital `𝕜`-algebra structure on `CompletelyBoundedMap 𝕜 E E`. -/
instance instAlgebra : Algebra 𝕜 (CompletelyBoundedMap 𝕜 E E) :=
  Algebra.ofModule
    (fun _ _ _ ↦ ext fun _ ↦ rfl)
    (fun c u v ↦ ext fun x ↦ map_smul u c (v x))

/-- Unital normed `𝕜`-algebra structure on `CompletelyBoundedMap 𝕜 E E` (hence a unital Banach
`𝕜`-algebra whenever `[CompleteSpace E]`). -/
noncomputable instance instNormedAlgebra : NormedAlgebra 𝕜 (CompletelyBoundedMap 𝕜 E E) where
  __ := instAlgebra
  norm_smul_le c u := (norm_smul c u).le

/-- On a nontrivial operator space `E`, `CompletelyBoundedMap 𝕜 E E` has `‖(1 : _)‖ = 1`. -/
instance instNormOneClass [Nontrivial E] : NormOneClass (CompletelyBoundedMap 𝕜 E E) where
  norm_one := norm_id
end Algebra
end CompletelyBoundedMap

/-! ### Automatic Complete Boundedness of Scalar Functionals -/

namespace ContinuousLinearMap
section ScalarFunctional
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
/-- Every `(m, n)` matrix amplification of a continuous scalar functional `φ : E →L[𝕜] 𝕜` has
operator norm bounded by `‖φ‖`. -/
lemma norm_opAmplify_to_self_le (m n : ℕ) (φ : E →L[𝕜] 𝕜) : ‖φ.opAmplify m n‖ ≤ ‖φ‖ := by
  rw [norm_opAmplify_le_iff φ (norm_nonneg φ)]
  intro x
  rw [OperatorSpace.matrixNorm_self, Matrix.l2OpNorm_def]
  set T := Matrix.toEuclideanRectCLM (x.map φ)
  have hM : 0 ≤ ‖φ‖ * OperatorSpace.matrixNorm 𝕜 m n x :=
    mul_nonneg (norm_nonneg φ) (OperatorSpace.matrixNorm_nonneg x)
  refine T.opNorm_le_bound hM fun ξ ↦ ?_
  by_cases hTξ : ‖T ξ‖ = 0
  · rw [hTξ]; exact mul_nonneg hM (norm_nonneg ξ)
  let η : EuclideanSpace 𝕜 (Fin m) := T ξ
  let α : Matrix (Fin 1) (Fin m) 𝕜 := Matrix.of fun _ i ↦ star (η.ofLp i)
  let β : Matrix (Fin n) (Fin 1) 𝕜 := Matrix.of fun j _ ↦ ξ.ofLp j
  have hrow : ∀ {k : ℕ} (v : EuclideanSpace 𝕜 (Fin k)),
      Matrix.l2OpNorm (Matrix.of fun (_ : Fin 1) i ↦ star (v.ofLp i)) ≤ ‖v‖ := fun v ↦ by
    rw [Matrix.l2OpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun ζ ↦ ?_
    have h0 : (Matrix.toEuclideanRectCLM
        (Matrix.of fun (_ : Fin 1) i ↦ star (v.ofLp i)) ζ).ofLp 0 = inner 𝕜 v ζ := by
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
    have hnorm : ‖Matrix.toEuclideanRectCLM
        (Matrix.of fun (_ : Fin 1) i ↦ star (v.ofLp i)) ζ‖ = ‖inner 𝕜 v ζ‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one, h0]
    rw [hnorm]; exact norm_inner_le_norm v ζ
  have hα : Matrix.l2OpNorm α ≤ ‖η‖ := hrow η
  have hβ : Matrix.l2OpNorm β ≤ ‖ξ‖ := by
    rw [← Matrix.l2OpNorm_conjTranspose]; exact hrow ξ
  have hsq : ‖T ξ‖ ^ 2 = ‖φ (Matrix.opBimodule α x β 0 0)‖ := by
    have h1 : φ (Matrix.opBimodule α x β 0 0) = inner 𝕜 η (T ξ) := by
      simp only [Matrix.opBimodule_apply, map_sum, map_smul, smul_eq_mul, α, β, Matrix.of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, T]
      change (∑ i, ∑ j, (star (η.ofLp i) * ξ.ofLp j) * φ (x i j)) =
        ∑ i, ((x.map φ) *ᵥ ξ.ofLp) i * star (η.ofLp i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]
    change ‖η‖ ^ 2 = ‖inner 𝕜 η η‖
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg η)]
  have hbound : ‖T ξ‖ ^ 2 ≤ (‖φ‖ * OperatorSpace.matrixNorm 𝕜 m n x * ‖ξ‖) * ‖T ξ‖ := by
    rw [hsq]
    calc ‖φ (Matrix.opBimodule α x β 0 0)‖
        ≤ ‖φ‖ * ‖Matrix.opBimodule α x β 0 0‖ := φ.le_opNorm _
      _ = ‖φ‖ * OperatorSpace.matrixNorm 𝕜 1 1 (Matrix.opBimodule α x β) := by
          rw [OperatorSpace.matrixNorm_one_one_eq]
      _ ≤ ‖φ‖ * (Matrix.l2OpNorm α * OperatorSpace.matrixNorm 𝕜 m n x * Matrix.l2OpNorm β) :=
          mul_le_mul_of_nonneg_left (OperatorSpace.ruan_bimodule_le α x β) (norm_nonneg φ)
      _ ≤ ‖φ‖ * (‖η‖ * OperatorSpace.matrixNorm 𝕜 m n x * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_right hα (OperatorSpace.matrixNorm_nonneg x)) hβ
              (Matrix.l2OpNorm_nonneg β)
              (mul_nonneg (norm_nonneg η) (OperatorSpace.matrixNorm_nonneg x)))
            (norm_nonneg φ)
      _ = (‖φ‖ * OperatorSpace.matrixNorm 𝕜 m n x * ‖ξ‖) * ‖T ξ‖ := by dsimp [η]; ring
  have hTξ_pos : 0 < ‖T ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTξ)
  nlinarith

/-- For every continuous scalar functional `φ : E →L[𝕜] 𝕜`, `φ.ecbNorm = ‖φ‖₊`. -/
@[simp] lemma ecbNorm_to_self (φ : E →L[𝕜] 𝕜) : φ.ecbNorm = ‖φ‖₊ :=
  le_antisymm
    (iSup_le fun n ↦ by exact_mod_cast norm_opAmplify_to_self_le n n φ)
    (nnnorm_le_ecbNorm φ)

/-- Every continuous scalar functional `φ : E →L[𝕜] 𝕜` is automatically completely bounded. -/
theorem isCompletelyBounded_to_self (φ : E →L[𝕜] 𝕜) : φ.IsCompletelyBounded 𝕜 := by
  rw [isCompletelyBounded_iff_ecbNorm_lt_top, ecbNorm_to_self]
  exact ENNReal.coe_lt_top
end ScalarFunctional
end ContinuousLinearMap

namespace CompletelyBoundedMap
/-- Surjective `𝕜`-linear isometric equivalence identifying `CompletelyBoundedMap 𝕜 E 𝕜` with the
continuous dual space `E →L[𝕜] 𝕜`. -/
noncomputable def dualEquiv {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E] :
    CompletelyBoundedMap 𝕜 E 𝕜 ≃ₗᵢ[𝕜] (E →L[𝕜] 𝕜) :=
  { toFun := fun u ↦ u.toContinuousLinearMap
    invFun := fun φ ↦ ⟨φ, φ.isCompletelyBounded_to_self⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    norm_map' := fun u ↦ by
      change ‖u.toContinuousLinearMap‖ = ‖u‖
      rw [norm_def, u.toContinuousLinearMap.ecbNorm_to_self, ENNReal.coe_toReal, coe_nnNorm] }

/-- The forward direction of `dualEquiv` maps `u : CompletelyBoundedMap 𝕜 E 𝕜` to
`u.toContinuousLinearMap`. -/
@[simp] lemma dualEquiv_apply {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    (u : CompletelyBoundedMap 𝕜 E 𝕜) : dualEquiv u = u.toContinuousLinearMap := rfl

/-- Pointwise evaluation of `dualEquiv.symm φ` at `v` equals `φ v`. -/
@[simp] lemma dualEquiv_symm_apply {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    (φ : E →L[𝕜] 𝕜) (v : E) : dualEquiv.symm φ v = φ v := rfl
end CompletelyBoundedMap

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

namespace ContinuousLinearMap
/-- On `𝕜 →L[𝕜] 𝕜`, `id` is a complete linear isometry while `0` is not. -/
theorem exists_isCompleteLinearIsometry_and_not (𝕜 : Type*) [RCLike 𝕜] :
    (∃ u : 𝕜 →L[𝕜] 𝕜, u.IsCompleteLinearIsometry 𝕜) ∧
      ∃ v : 𝕜 →L[𝕜] 𝕜, ¬ v.IsCompleteLinearIsometry 𝕜 :=
  ⟨⟨ContinuousLinearMap.id 𝕜 𝕜, fun m n x ↦ congrArg _ (Matrix.map_id x)⟩,
    ⟨0, fun h0 ↦ by simpa using h0.norm_map 1⟩⟩

/-- On `𝕜 →L[𝕜] 𝕜`, `0` is a complete contraction that is not a complete linear isometry, while
`2 • id` is completely bounded yet not a complete contraction. -/
theorem exists_isCompleteContraction_and_not (𝕜 : Type*) [RCLike 𝕜] :
    (∃ u : 𝕜 →L[𝕜] 𝕜, u.IsCompleteContraction 𝕜 ∧ ¬ u.IsCompleteLinearIsometry 𝕜) ∧
      ∃ v : 𝕜 →L[𝕜] 𝕜, v.IsCompletelyBounded 𝕜 ∧ ¬ v.IsCompleteContraction 𝕜 := by
  refine ⟨⟨0, by simp [IsCompleteContraction], fun h0 ↦ by simpa using h0.norm_map 1⟩,
    ⟨(2 : 𝕜) • ContinuousLinearMap.id 𝕜 𝕜, isCompletelyBounded_to_self _, ?_⟩⟩
  rw [isCompleteContraction_iff, ecbNorm_to_self]
  have h2 : ‖(2 : 𝕜) • ContinuousLinearMap.id 𝕜 𝕜‖ = 2 := by
    rw [norm_smul, ContinuousLinearMap.norm_id, RCLike.norm_ofNat, mul_one]
  intro hle
  have hle' : ‖(2 : 𝕜) • ContinuousLinearMap.id 𝕜 𝕜‖ ≤ 1 := by exact_mod_cast hle
  linarith

/-- Infinite-dimensional Hilbert-space witness separating boundedness from complete boundedness:
the Riesz-type map `(lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] 𝕜) →L[𝕜] (𝕜 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)` sending
the `k`-th coordinate functional to `c ↦ c • e_k` is bounded of norm `1`, yet its `(n, 1)` matrix
amplification has norm at least `√n`, so it fails to be completely bounded. -/
theorem exists_not_isCompletelyBounded (𝕜 : Type*) [RCLike 𝕜] :
    ∃ u : (lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] 𝕜) →L[𝕜] (𝕜 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2),
      ¬ u.IsCompletelyBounded 𝕜 := by
  let H := lp (fun _ : ℕ ↦ 𝕜) 2
  have hmem_star : ∀ η : H, Memℓp (fun k : ℕ ↦ star (η k)) 2 := fun η ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff h2]
    simpa only [norm_star] using (memℓp_gen_iff h2).mp η.memℓp
  let conjH : H ≃ₗᵢ⋆[𝕜] H :=
    { toFun := fun η ↦ ⟨fun k ↦ star (η k), hmem_star η⟩
      invFun := fun η ↦ ⟨fun k ↦ star (η k), hmem_star η⟩
      left_inv := fun η ↦ by ext k; exact star_star (η k)
      right_inv := fun η ↦ by ext k; exact star_star (η k)
      map_add' := fun x y ↦ by ext k; exact star_add (x k) (y k)
      map_smul' := fun c x ↦ by
        ext k; change star (c * x k) = star c * star (x k); rw [star_mul, mul_comm]
      norm_map' := fun η ↦ by
        have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        refine Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) ?_
        dsimp only; rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
        congr 1; ext k; exact congrArg (· ^ (2 : ℝ≥0∞).toReal) (norm_star (η k)) }
  let Φ : (H →L[𝕜] 𝕜) ≃ₗᵢ[𝕜] H := (InnerProductSpace.toDual 𝕜 H).symm.trans conjH
  let ιH : H →L[𝕜] (𝕜 →L[𝕜] H) :=
    ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 𝕜 H (ContinuousLinearMap.id 𝕜 𝕜)
  let u : (H →L[𝕜] 𝕜) →L[𝕜] (𝕜 →L[𝕜] H) :=
    ιH.comp Φ.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨u, fun hu ↦ ?_⟩
  let u_cb : CompletelyBoundedMap 𝕜 (H →L[𝕜] 𝕜) (𝕜 →L[𝕜] H) := ⟨u, hu⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (‖u_cb‖ ^ 2)
  let b : HilbertBasis ℕ 𝕜 H := ⟨LinearIsometryEquiv.refl 𝕜 H⟩
  let X : Matrix (Fin n) (Fin 1) (H →L[𝕜] 𝕜) :=
    Matrix.of fun i _ ↦ InnerProductSpace.toDual 𝕜 H (b i.val)
  have hX_le : OperatorSpace.matrixNorm 𝕜 n 1 X ≤ 1 := by
    rw [ContinuousLinearMap.matrixNorm_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    have hξ : ‖ξ‖ ^ 2 = ‖ξ 0‖ ^ 2 := by simp [PiLp.norm_sq_eq_of_L2]
    rw [hξ]
    calc ∑ i : Fin n, ‖ContinuousLinearMap.blockCLM X ξ i‖ ^ 2
        = ∑ i : Fin n, ‖inner 𝕜 (b i.val) (ξ 0)‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by simp [X]
      _ = ∑ k ∈ Finset.univ.map ⟨Fin.val, Fin.val_injective⟩, ‖inner 𝕜 (b k) (ξ 0)‖ ^ 2 := by
            rw [Finset.sum_map]; rfl
      _ ≤ ‖ξ 0‖ ^ 2 := b.orthonormal.sum_inner_products_le (ξ 0)
  have huX_ge : (n : ℝ) ≤ OperatorSpace.matrixNorm 𝕜 n 1 (X.map u) ^ 2 := by
    rw [ContinuousLinearMap.matrixNorm_apply]
    let ξ₀ : PiLp 2 (fun _ : Fin 1 ↦ 𝕜) := WithLp.toLp 2 (fun _ ↦ 1)
    have hξ₀ : ‖ξ₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by simp [PiLp.norm_sq_eq_of_L2, ξ₀])
    have hb_norm : ‖ContinuousLinearMap.blockCLM (X.map u) ξ₀‖ ^ 2 = (n : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hentry : ∀ i : Fin n, ContinuousLinearMap.blockCLM (X.map u) ξ₀ i = b i.val := fun i ↦ by
        have huX : u (X i 0) = ιH (conjH (b i.val)) := by
          change ιH (conjH ((InnerProductSpace.toDual 𝕜 H).symm
            (InnerProductSpace.toDual 𝕜 H (b i.val)))) = _
          rw [LinearIsometryEquiv.symm_apply_apply]
        have hconj : conjH (b i.val) = b i.val := by
          have hb_eq : b i.val = lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i.val (1 : 𝕜) :=
            (b.repr_symm_single i.val).symm
          rw [hb_eq]; ext k
          change star (lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i.val (1 : 𝕜) k) =
            lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i.val (1 : 𝕜) k
          rw [lp.single_apply]
          by_cases hik : k = i.val <;> simp [hik]
        simp only [ContinuousLinearMap.blockCLM_apply, Fin.sum_univ_one, Matrix.map_apply, huX,
          hconj, ξ₀]
        exact one_smul 𝕜 (b i.val)
      simp_rw [hentry, b.orthonormal.1]; simp
    have hle := (ContinuousLinearMap.blockCLM (X.map u)).le_opNorm ξ₀
    rw [hξ₀, mul_one] at hle
    nlinarith [norm_nonneg (ContinuousLinearMap.blockCLM (X.map u) ξ₀)]
  have hstep := u_cb.matrixNorm_map_le n 1 X
  have hle_u : OperatorSpace.matrixNorm 𝕜 n 1 (X.map u) ≤ ‖u_cb‖ :=
    hstep.trans ((mul_le_mul_of_nonneg_left hX_le (norm_nonneg u_cb)).trans_eq (mul_one _))
  have hsq_le : OperatorSpace.matrixNorm 𝕜 n 1 (X.map u) ^ 2 ≤ ‖u_cb‖ ^ 2 :=
    sq_le_sq₀ (OperatorSpace.matrixNorm_nonneg _) (norm_nonneg u_cb) |>.mpr hle_u
  linarith
end ContinuousLinearMap
