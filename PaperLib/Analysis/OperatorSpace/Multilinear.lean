module

public import PaperLib.Analysis.OperatorSpace.CStarAlgebra
public import PaperLib.Analysis.OperatorSpace.Choi
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Multilinear Matrix Amplifications and Completely Bounded Multilinear Forms

Matrix-product amplifications and complete boundedness for continuous multilinear scalar forms on
operator spaces over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), together with subspace restriction
functoriality, the isometric block-slice operator bridge on `OpMatrix ℂ m m (CStarMatrix κ κ ℂ)`,
matrix-unit coefficient tensor expansion, automatic complete boundedness on `CStarMatrix κ κ ℂ`
and its operator subspaces, and concrete finite- and infinite-dimensional separation witnesses.

## Main declarations

- `ContinuousMultilinearMap.matrixAmplify`, `ContinuousMultilinearMap.norm_matrixAmplify_le_pow`,
  `ContinuousMultilinearMap.norm_matrixAmplify_zero`,
  `ContinuousMultilinearMap.matrixAmplify_apply_zero_arity`,
  `ContinuousMultilinearMap.matrixAmplify_apply_one_arity`,
  `ContinuousMultilinearMap.norm_matrixAmplify_one`,
  `ContinuousMultilinearMap.norm_matrixAmplify_mono`: $m$-th matrix-product amplifications,
  boundary formulas at $t = 0, 1$ and $m = 0$, level-$1$ isometry, and dimensional monotonicity.
- `ContinuousMultilinearMap.restrictSubmodules`,
  `ContinuousMultilinearMap.matrixAmplify_restrictSubmodules`,
  `ContinuousMultilinearMap.norm_matrixAmplify_restrictSubmodules_le`: restriction of continuous
  multilinear forms to tuples of operator subspaces with amplification functoriality and
  contraction.
- `ContinuousMultilinearMap.ecbNorm`, `ContinuousMultilinearMap.IsCompletelyBounded`,
  `ContinuousMultilinearMap.cbNorm`, `ContinuousMultilinearMap.isCompletelyBounded_iff_bddAbove`,
  `ContinuousMultilinearMap.isCompletelyBounded_iff_exists_bound`,
  `ContinuousMultilinearMap.cbNorm_le_iff`, `ContinuousMultilinearMap.cbNorm_eq_sSup`,
  `ContinuousMultilinearMap.norm_le_cbNorm`,
  `ContinuousMultilinearMap.cbNorm_restrictSubmodules_le`: extended and real completely bounded
  multilinear norms and their basic algebraic, order, and subspace-contraction properties.
- `OpMatrix.cstarBlockSlice`, `OpMatrix.cstarBlockSliceCLM`,
  `OpMatrix.norm_eq_norm_blockCLM_cstarBlockSliceCLM`, `OpMatrix.norm_cstarBlockSliceCLM_le`:
  scalar block slices of `OpMatrix ℂ m m (CStarMatrix κ κ ℂ)`, exact isometric block-operator
  identification, and slice contractivity.
- `ContinuousMultilinearMap.matrixCoeffTensor`,
  `ContinuousMultilinearMap.apply_eq_sum_matrixCoeffTensor`,
  `ContinuousMultilinearMap.toMatrix_matrixAmplify_eq_sum_matrixCoeffTensor`,
  `ContinuousMultilinearMap.matrixAmplify_eq_sum_matrixCoeffTensor`,
  `ContinuousMultilinearMap.norm_matrixAmplify_le_sum_matrixCoeffTensor`,
  `ContinuousMultilinearMap.isCompletelyBounded_cstarMatrix`,
  `ContinuousMultilinearMap.cbNorm_le_sum_matrixCoeffTensor`,
  `ContinuousMultilinearMap.isCompletelyBounded_cstarMatrix_submodule`: matrix-unit coefficient
  tensor expansion, amplified operator-product decomposition, explicit $\ell^1$ tensor bound, and
  automatic complete boundedness on `CStarMatrix κ κ ℂ` and arbitrary operator subspaces.
- `ContinuousMultilinearMap.exists_cstarMatrix_trace_cbNorm_eq_two`,
  `ContinuousMultilinearMap.exists_cstarMatrix_bilinear_norm_lt_cbNorm`,
  `ContinuousMultilinearMap.exists_not_isCompletelyBounded`: concrete $t = 1$ and $t = 2$
  sharpness witnesses on $M_2(\mathbb{C})$ and an infinite-dimensional non-CB bilinear pairing on
  $\ell^2(\mathbb{N}, \mathbb{C})$.

## References

* Francisco Escudero-Gutiérrez, *Understanding Christensen-Sinclair factorization via
  semidefinite programming*, arXiv:2407.13716 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped ENNReal NNReal Matrix ComplexOrder

/-! ### Multilinear Matrix-Product Amplifications -/
namespace ContinuousMultilinearMap
section MatrixAmplify
variable {𝕜 : Type*} [RCLike 𝕜] {t : ℕ} {E : Fin t → Type*}
  [∀ r, NormedAddCommGroup (E r)] [∀ r, NormedSpace 𝕜 (E r)] [∀ r, OperatorSpace 𝕜 (E r)]
omit [RCLike 𝕜] [∀ r, NormedAddCommGroup (E r)] [∀ r, NormedSpace 𝕜 (E r)]
  [∀ r, OperatorSpace 𝕜 (E r)] in
private lemma update_opMatrix_entry {m : ℕ} [DecidableEq (Fin t)] (X : ∀ r, OpMatrix 𝕜 m m (E r))
    (r : Fin t) (Y : OpMatrix 𝕜 m m (E r)) (p : Fin (t + 1) → Fin m) :
    (fun s : Fin t ↦ (Function.update X r Y s).toMatrix (p s.castSucc) (p s.succ)) =
      Function.update (fun s : Fin t ↦ (X s).toMatrix (p s.castSucc) (p s.succ)) r
        (Y.toMatrix (p r.castSucc) (p r.succ)) := by
  funext s; by_cases hs : s = r
  · subst hs; simp
  · simp [hs]

/-- The `m`-th matrix-product amplification of `T : ContinuousMultilinearMap 𝕜 E 𝕜`, whose `(i, j)`
entry contracts `T` along all index paths `p : Fin (t + 1) → Fin m` from `i` to `j`. -/
noncomputable def matrixAmplify (T : ContinuousMultilinearMap 𝕜 E 𝕜) (m : ℕ) :
    ContinuousMultilinearMap 𝕜 (fun r ↦ OpMatrix 𝕜 m m (E r)) (OpMatrix 𝕜 m m 𝕜) :=
  MultilinearMap.mkContinuous
    { toFun := fun X ↦ OpMatrix.ofMatrix <| Matrix.of fun i j ↦
        ∑ p : { p : Fin (t + 1) → Fin m // p 0 = i ∧ p (Fin.last t) = j },
          T (fun r ↦ (X r).toMatrix (p.val r.castSucc) (p.val r.succ))
      map_update_add' := fun X r Y₁ Y₂ ↦ by
        apply OpMatrix.ext; ext i j
        simp only [OpMatrix.toMatrix_ofMatrix, OpMatrix.toMatrix_add, Matrix.of_apply,
          Matrix.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [update_opMatrix_entry X r (Y₁ + Y₂), update_opMatrix_entry X r Y₁,
          update_opMatrix_entry X r Y₂, OpMatrix.toMatrix_add, Matrix.add_apply, T.map_update_add]
      map_update_smul' := fun X r c Y ↦ by
        apply OpMatrix.ext; ext i j
        simp only [OpMatrix.toMatrix_ofMatrix, OpMatrix.toMatrix_smul, Matrix.of_apply,
          Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [update_opMatrix_entry X r (c • Y), update_opMatrix_entry X r Y,
          OpMatrix.toMatrix_smul, Matrix.smul_apply, T.map_update_smul] }
    ((m : ℝ) ^ (t + 1) * ‖T‖) fun X ↦ by
      change ‖OpMatrix.ofMatrix (𝕜 := 𝕜) _‖ ≤ _; rw [OpMatrix.norm_ofMatrix]
      let e : (Σ i : Fin m, Σ j : Fin m,
          { q : Fin (t + 1) → Fin m // q 0 = i ∧ q (Fin.last t) = j }) ≃ (Fin (t + 1) → Fin m) :=
        ⟨fun s ↦ s.2.2.val, fun q ↦ ⟨q 0, q (Fin.last t), ⟨q, rfl, rfl⟩⟩,
         fun ⟨_, _, ⟨_, hi, hj⟩⟩ ↦ by subst hi; subst hj; rfl, fun _ ↦ rfl⟩
      refine (OperatorSpace.matrixNorm_le_sum_norm _).trans <|
        (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦
            (T.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦
                OperatorSpace.norm_entry_le_matrixNorm (𝕜 := 𝕜) (X r).toMatrix _ _)
              (norm_nonneg T)).trans_eq ?_
      simp_rw [← Fintype.sum_sigma', ← OpMatrix.norm_def]
      rw [Fintype.sum_equiv e _ (fun _ ↦ ‖T‖ * ∏ r, ‖X r‖) fun _ ↦ rfl]
      simp [Finset.sum_const, mul_assoc]

/-- Definitional unfolding of `T.matrixAmplify m X` as an `OpMatrix` of path-contraction sums. -/
lemma matrixAmplify_def (T : ContinuousMultilinearMap 𝕜 E 𝕜) (m : ℕ)
    (X : ∀ r, OpMatrix 𝕜 m m (E r)) :
    T.matrixAmplify m X = OpMatrix.ofMatrix (Matrix.of fun i j ↦
      ∑ p : { p : Fin (t + 1) → Fin m // p 0 = i ∧ p (Fin.last t) = j },
        T (fun r ↦ (X r).toMatrix (p.val r.castSucc) (p.val r.succ))) := rfl

/-- Entrywise evaluation of `T.matrixAmplify m X` at `(i, j)` as the sum of `T` along all index
paths `p : Fin (t + 1) → Fin m` from `i` to `j`. -/
@[simp, grind =] lemma matrixAmplify_apply (T : ContinuousMultilinearMap 𝕜 E 𝕜) (m : ℕ)
    (X : ∀ r, OpMatrix 𝕜 m m (E r)) (i j : Fin m) :
    (T.matrixAmplify m X).toMatrix i j =
      ∑ p : { p : Fin (t + 1) → Fin m // p 0 = i ∧ p (Fin.last t) = j },
        T (fun r ↦ (X r).toMatrix (p.val r.castSucc) (p.val r.succ)) := rfl

/-- The `m`-th matrix-product amplification of the zero multilinear form is zero. -/
@[simp] lemma matrixAmplify_zero (m : ℕ) :
    (0 : ContinuousMultilinearMap 𝕜 E 𝕜).matrixAmplify m = 0 := by ext X i j; simp

/-- Matrix-product amplification is additive in the multilinear form:
`(T + S).matrixAmplify m = T.matrixAmplify m + S.matrixAmplify m`. -/
lemma matrixAmplify_add (T S : ContinuousMultilinearMap 𝕜 E 𝕜) (m : ℕ) :
    (T + S).matrixAmplify m = T.matrixAmplify m + S.matrixAmplify m := by
  ext X i j; simp [Finset.sum_add_distrib]

/-- Matrix-product amplification is `𝕜`-homogeneous in the multilinear form:
`(c • T).matrixAmplify m = c • T.matrixAmplify m`. -/
lemma matrixAmplify_smul (c : 𝕜) (T : ContinuousMultilinearMap 𝕜 E 𝕜) (m : ℕ) :
    (c • T).matrixAmplify m = c • T.matrixAmplify m := by ext X i j; simp [Finset.mul_sum]

/-- Matrix-product amplification commutes with negation:
`(-T).matrixAmplify m = -(T.matrixAmplify m)`. -/
@[simp] lemma matrixAmplify_neg (T : ContinuousMultilinearMap 𝕜 E 𝕜) (m : ℕ) :
    (-T).matrixAmplify m = -(T.matrixAmplify m) := by ext X i j; simp

/-- Matrix-product amplification respects subtraction:
`(T - S).matrixAmplify m = T.matrixAmplify m - S.matrixAmplify m`. -/
lemma matrixAmplify_sub (T S : ContinuousMultilinearMap 𝕜 E 𝕜) (m : ℕ) :
    (T - S).matrixAmplify m = T.matrixAmplify m - S.matrixAmplify m := by
  rw [sub_eq_add_neg, matrixAmplify_add, matrixAmplify_neg, sub_eq_add_neg]

/-- Crude power bound `‖T.matrixAmplify m‖ ≤ m ^ (t + 1) * ‖T‖`. -/
lemma norm_matrixAmplify_le_pow (T : ContinuousMultilinearMap 𝕜 E 𝕜) (m : ℕ) :
    ‖T.matrixAmplify m‖ ≤ (m : ℝ) ^ (t + 1) * ‖T‖ :=
  MultilinearMap.mkContinuous_norm_le _ (by positivity) _

/-- At level `m = 0`, every matrix-product amplification has operator norm `0`. -/
@[simp] lemma norm_matrixAmplify_zero (T : ContinuousMultilinearMap 𝕜 E 𝕜) :
    ‖T.matrixAmplify 0‖ = 0 :=
  le_antisymm (by simpa using norm_matrixAmplify_le_pow T 0) (norm_nonneg _)

/-- Boundary formula for `0`-ary forms (`t = 0`): `T.matrixAmplify m X` is `(T Fin.elim0) • I_m`. -/
lemma matrixAmplify_apply_zero_arity {E₀ : Fin 0 → Type*}
    [∀ r, NormedAddCommGroup (E₀ r)] [∀ r, NormedSpace 𝕜 (E₀ r)] [∀ r, OperatorSpace 𝕜 (E₀ r)]
    (T : ContinuousMultilinearMap 𝕜 E₀ 𝕜) (m : ℕ) (X : ∀ r, OpMatrix 𝕜 m m (E₀ r)) (i j : Fin m) :
    (T.matrixAmplify m X).toMatrix i j = if i = j then T (fun r ↦ Fin.elim0 r) else 0 := by
  rw [matrixAmplify_apply]; by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single ⟨fun _ ↦ i, rfl, rfl⟩]
    · exact congrArg T (funext fun r ↦ Fin.elim0 r)
    · exact fun p _ hp ↦ absurd (Subtype.ext <| funext fun k ↦ by
        rw [show k = 0 from Fin.ext (by omega), p.property.1]) hp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact Finset.sum_eq_zero fun p _ ↦ absurd (p.property.1.symm.trans p.property.2) hij

/-- Boundary formula for `1`-ary forms (`t = 1`): `T.matrixAmplify m` applies `T` entrywise. -/
lemma matrixAmplify_apply_one_arity {E₁ : Fin 1 → Type*}
    [∀ r, NormedAddCommGroup (E₁ r)] [∀ r, NormedSpace 𝕜 (E₁ r)] [∀ r, OperatorSpace 𝕜 (E₁ r)]
    (T : ContinuousMultilinearMap 𝕜 E₁ 𝕜) (m : ℕ) (X : ∀ r, OpMatrix 𝕜 m m (E₁ r)) (i j : Fin m) :
    (T.matrixAmplify m X).toMatrix i j = T (fun r ↦ (X r).toMatrix i j) := by
  rw [matrixAmplify_apply, Finset.sum_eq_single ⟨![i, j], rfl, rfl⟩]
  · exact congrArg T <| funext fun r ↦ by rcases Subsingleton.elim r 0 with rfl; rfl
  · exact fun p _ hp ↦ absurd (Subtype.ext <| funext fun k ↦ by
      fin_cases k; exacts [p.property.1, p.property.2]) hp
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private noncomputable def opMatrixOneEquiv (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [OperatorSpace 𝕜 F] : F ≃ₗᵢ[𝕜] OpMatrix 𝕜 1 1 F :=
  ⟨⟨⟨⟨fun v ↦ OpMatrix.ofMatrix (Matrix.of fun _ _ ↦ v), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    fun y ↦ y.toMatrix 0 0, fun _ ↦ rfl, fun y ↦ OpMatrix.ext <| Matrix.ext fun i j ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl⟩, OperatorSpace.matrixNorm_one_one⟩

/-- Level-1 isometry: `‖T.matrixAmplify 1‖ = ‖T‖` for every continuous multilinear scalar form. -/
@[simp] theorem norm_matrixAmplify_one (T : ContinuousMultilinearMap 𝕜 E 𝕜) :
    ‖T.matrixAmplify 1‖ = ‖T‖ := by
  let eOut := (opMatrixOneEquiv (𝕜 := 𝕜) 𝕜).toLinearIsometry.toContinuousLinearMap
  have hcomp : eOut.compContinuousMultilinearMap T = (T.matrixAmplify 1).compContinuousLinearMap
      (fun r ↦ (opMatrixOneEquiv (𝕜 := 𝕜) (E r) : E r →L[𝕜] OpMatrix 𝕜 1 1 (E r))) := by
    ext x i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [compContinuousLinearMap_apply, matrixAmplify_apply]
    rw [Finset.sum_eq_single ⟨fun _ ↦ 0, rfl, rfl⟩]
    · rfl
    · exact fun p _ hp ↦ absurd (Subtype.ext <| funext fun k ↦ Subsingleton.elim (p.val k) 0) hp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [← LinearIsometry.norm_compContinuousMultilinearMap
      (opMatrixOneEquiv (𝕜 := 𝕜) 𝕜).toLinearIsometry T,
    show _ = eOut.compContinuousMultilinearMap T from rfl, hcomp,
    norm_compContinuous_linearIsometryEquiv]

/-- Dimensional monotonicity: `m ≤ m' → ‖T.matrixAmplify m‖ ≤ ‖T.matrixAmplify m'‖`. -/
theorem norm_matrixAmplify_mono (T : ContinuousMultilinearMap 𝕜 E 𝕜) {m m' : ℕ} (hm : m ≤ m') :
    ‖T.matrixAmplify m‖ ≤ ‖T.matrixAmplify m'‖ := by
  refine opNorm_le_bound (norm_nonneg _) fun X ↦ ?_
  let X' : ∀ r, OpMatrix 𝕜 m' m' (E r) :=
    fun r ↦ OpMatrix.ofMatrix (OperatorSpace.padMatrix hm hm (X r).toMatrix)
  have hsub : (T.matrixAmplify m X).toMatrix =
      ((T.matrixAmplify m' X').toMatrix).submatrix (Fin.castLEEmb hm) (Fin.castLEEmb hm) := by
    ext i j; simp only [matrixAmplify_apply, Matrix.submatrix_apply, Fin.castLEEmb_apply]
    let ι : { p : Fin (t + 1) → Fin m // p 0 = i ∧ p (Fin.last t) = j } ↪
        { q : Fin (t + 1) → Fin m' // q 0 = Fin.castLE hm i ∧ q (Fin.last t) = Fin.castLE hm j } :=
      ⟨fun p ↦ ⟨fun k ↦ Fin.castLE hm (p.val k), congrArg _ p.property.1, congrArg _ p.property.2⟩,
       fun _ _ h ↦ Subtype.ext <| funext fun k ↦
         Fin.castLE_injective hm (congrFun (congrArg Subtype.val h) k)⟩
    symm
    rw [(Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))
      (f := fun q ↦ T (fun r ↦ (X' r).toMatrix (q.val r.castSucc) (q.val r.succ))) fun q _ hq ↦ by
      obtain ⟨k, hk⟩ : ∃ k : Fin (t + 1), ¬ (q.val k).val < m := by
        by_contra hall; push Not at hall; exact hq <| Finset.mem_map.mpr
          ⟨⟨fun k ↦ ⟨(q.val k).val, hall k⟩, Fin.ext (by simpa using congrArg Fin.val q.property.1),
            Fin.ext (by simpa using congrArg Fin.val q.property.2)⟩, Finset.mem_univ _, rfl⟩
      have hk0 : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦
        hk (by rw [show k = 0 from Fin.ext h0, q.property.1]; exact i.isLt)
      let r : Fin t := ⟨k.val - 1, by omega⟩
      refine T.map_coord_zero r ?_
      rw [show r.succ = k from Fin.ext (by dsimp [r]; omega)]
      simp only [X', OpMatrix.toMatrix_ofMatrix, OperatorSpace.padMatrix_apply]
      by_cases h1 : (q.val r.castSucc).val < m <;> simp [h1, hk]).symm, Finset.sum_map]
    exact Finset.sum_congr rfl fun p _ ↦ congrArg T <| funext fun r ↦
      OperatorSpace.padMatrix_castLE_castLE hm hm (X r).toMatrix (p.val r.castSucc) (p.val r.succ)
  refine (show ‖T.matrixAmplify m X‖ ≤ ‖T.matrixAmplify m' X'‖ by
    rw [OpMatrix.norm_def, hsub]
    exact OperatorSpace.matrixNorm_submatrix_embedding_le (Fin.castLEEmb hm) (Fin.castLEEmb hm) _)
    |>.trans <| ((T.matrixAmplify m').le_opNorm X').trans_eq (by simp [X', OpMatrix.norm_def])
end MatrixAmplify

section RestrictSubmodules
variable {𝕜 : Type*} [RCLike 𝕜] {t : ℕ} {E : Fin t → Type*}
  [∀ r, NormedAddCommGroup (E r)] [∀ r, NormedSpace 𝕜 (E r)]

/-- Restricts `T : ContinuousMultilinearMap 𝕜 E 𝕜` to `V : ∀ r, Submodule 𝕜 (E r)`. -/
noncomputable def restrictSubmodules (T : ContinuousMultilinearMap 𝕜 E 𝕜)
    (V : ∀ r, Submodule 𝕜 (E r)) : ContinuousMultilinearMap 𝕜 (fun r ↦ ↥(V r)) 𝕜 :=
  T.compContinuousLinearMap fun r ↦ (V r).subtypeₗᵢ.toContinuousLinearMap

/-- Definitional unfolding of `T.restrictSubmodules V` as composition with the submodule inclusion
isometries. -/
lemma restrictSubmodules_def (T : ContinuousMultilinearMap 𝕜 E 𝕜) (V : ∀ r, Submodule 𝕜 (E r)) :
    T.restrictSubmodules V =
      T.compContinuousLinearMap fun r ↦ (V r).subtypeₗᵢ.toContinuousLinearMap := rfl

/-- Pointwise evaluation of `T.restrictSubmodules V` coerces each argument from `V r` to `E r`. -/
@[simp, grind =] lemma restrictSubmodules_apply (T : ContinuousMultilinearMap 𝕜 E 𝕜)
    (V : ∀ r, Submodule 𝕜 (E r)) (x : ∀ r, ↥(V r)) :
    T.restrictSubmodules V x = T (fun r ↦ (x r : E r)) := rfl

/-- Functoriality of `matrixAmplify` under `restrictSubmodules`. -/
lemma matrixAmplify_restrictSubmodules [∀ r, OperatorSpace 𝕜 (E r)]
    (T : ContinuousMultilinearMap 𝕜 E 𝕜) (V : ∀ r, Submodule 𝕜 (E r)) (m : ℕ)
    (X : ∀ r, OpMatrix 𝕜 m m ↥(V r)) :
    (T.restrictSubmodules V).matrixAmplify m X =
      T.matrixAmplify m (fun r ↦ OpMatrix.ofMatrix ((X r).toMatrix.map (V r).subtype)) := by
  apply OpMatrix.ext; ext i j; simp

/-- Subspace restriction contracts the `m`-th matrix amplification operator norm. -/
theorem norm_matrixAmplify_restrictSubmodules_le [∀ r, OperatorSpace 𝕜 (E r)]
    (T : ContinuousMultilinearMap 𝕜 E 𝕜) (V : ∀ r, Submodule 𝕜 (E r)) (m : ℕ) :
    ‖(T.restrictSubmodules V).matrixAmplify m‖ ≤ ‖T.matrixAmplify m‖ := by
  let incl : ∀ r, OpMatrix 𝕜 m m ↥(V r) →ₗᵢ[𝕜] OpMatrix 𝕜 m m (E r) := fun r ↦
    ⟨⟨⟨fun Y ↦ OpMatrix.ofMatrix (Y.toMatrix.map (V r).subtype),
       fun _ _ ↦ OpMatrix.ext <| Matrix.map_add _ (map_add _) _ _⟩,
      fun c _ ↦ OpMatrix.ext <| Matrix.map_smul _ c (map_smul _ c) _⟩, fun _ ↦ rfl⟩
  rw [show (T.restrictSubmodules V).matrixAmplify m =
      (T.matrixAmplify m).compContinuousLinearMap fun r ↦ (incl r).toContinuousLinearMap from by
    ext X i j; exact congrArg (fun M ↦ M.toMatrix i j) (matrixAmplify_restrictSubmodules T V m X)]
  exact norm_compContinuous_linearIsometry_le (T.matrixAmplify m) incl
end RestrictSubmodules

/-! ### Multilinear Completely Bounded Norm and `IsCompletelyBounded` -/
section CompletelyBounded
variable {𝕜 : Type*} [RCLike 𝕜] {t : ℕ} {E : Fin t → Type*}
  [∀ r, NormedAddCommGroup (E r)] [∀ r, NormedSpace 𝕜 (E r)] [∀ r, OperatorSpace 𝕜 (E r)]

/-- Extended `[0, ∞]`-valued completely bounded norm of `T : ContinuousMultilinearMap 𝕜 E 𝕜`. -/
noncomputable def ecbNorm (T : ContinuousMultilinearMap 𝕜 E 𝕜) : ℝ≥0∞ :=
  ⨆ m : ℕ, ENNReal.ofReal ‖T.matrixAmplify m‖

/-- Definitional unfolding of `T.ecbNorm` as the `ℝ≥0∞`-supremum of
`ENNReal.ofReal ‖T.matrixAmplify m‖` over all `m : ℕ`. -/
lemma ecbNorm_def (T : ContinuousMultilinearMap 𝕜 E 𝕜) :
    T.ecbNorm = ⨆ m : ℕ, ENNReal.ofReal ‖T.matrixAmplify m‖ := rfl

/-- A continuous multilinear scalar form `T` is completely bounded if `T.ecbNorm ≠ ⊤`. -/
def IsCompletelyBounded (T : ContinuousMultilinearMap 𝕜 E 𝕜) : Prop := T.ecbNorm ≠ ⊤

/-- Definitional unfolding of `T.IsCompletelyBounded` as `T.ecbNorm ≠ ⊤`. -/
lemma isCompletelyBounded_def (T : ContinuousMultilinearMap 𝕜 E 𝕜) :
    T.IsCompletelyBounded ↔ T.ecbNorm ≠ ⊤ := Iff.rfl

/-- Characterization of `T.IsCompletelyBounded` as finiteness `T.ecbNorm ≠ ⊤` in `ℝ≥0∞`. -/
@[simp, grind =] lemma isCompletelyBounded_iff_ecbNorm_ne_top (T : ContinuousMultilinearMap 𝕜 E 𝕜) :
    T.IsCompletelyBounded ↔ T.ecbNorm ≠ ⊤ := Iff.rfl

/-- Real-valued completely bounded norm `‖T‖_cb := T.ecbNorm.toReal`. -/
noncomputable def cbNorm (T : ContinuousMultilinearMap 𝕜 E 𝕜) : ℝ := T.ecbNorm.toReal

/-- Definitional unfolding of `T.cbNorm` as `T.ecbNorm.toReal`. -/
lemma cbNorm_def (T : ContinuousMultilinearMap 𝕜 E 𝕜) : T.cbNorm = T.ecbNorm.toReal := rfl

/-- Each amplification norm `ENNReal.ofReal ‖T.matrixAmplify m‖` is bounded above by
`T.ecbNorm`. -/
lemma le_ecbNorm_matrixAmplify (T : ContinuousMultilinearMap 𝕜 E 𝕜) (m : ℕ) :
    ENNReal.ofReal ‖T.matrixAmplify m‖ ≤ T.ecbNorm :=
  le_iSup (fun n : ℕ ↦ ENNReal.ofReal ‖T.matrixAmplify n‖) m

/-- The extended completely bounded norm of the zero multilinear form is `0`. -/
@[simp] lemma ecbNorm_zero : (0 : ContinuousMultilinearMap 𝕜 E 𝕜).ecbNorm = 0 := by
  simp [ecbNorm_def]

/-- Negation preserves the extended completely bounded norm: `(-T).ecbNorm = T.ecbNorm`. -/
@[simp] lemma ecbNorm_neg (T : ContinuousMultilinearMap 𝕜 E 𝕜) : (-T).ecbNorm = T.ecbNorm := by
  simp [ecbNorm_def]

/-- Scalar multiplication scales `ecbNorm` by `ENNReal.ofReal ‖c‖`. -/
@[simp] lemma ecbNorm_smul (c : 𝕜) (T : ContinuousMultilinearMap 𝕜 E 𝕜) :
    (c • T).ecbNorm = ENNReal.ofReal ‖c‖ * T.ecbNorm := by
  simp only [ecbNorm_def, matrixAmplify_smul, norm_smul, ENNReal.ofReal_mul (norm_nonneg c),
    ENNReal.mul_iSup]

/-- Subadditivity of the extended completely bounded norm:
`(T + S).ecbNorm ≤ T.ecbNorm + S.ecbNorm`. -/
lemma ecbNorm_add_le (T S : ContinuousMultilinearMap 𝕜 E 𝕜) :
    (T + S).ecbNorm ≤ T.ecbNorm + S.ecbNorm :=
  iSup_le fun m ↦ by
    rw [matrixAmplify_add]
    exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans <|
      (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)).trans_le <|
        add_le_add (le_ecbNorm_matrixAmplify T m) (le_ecbNorm_matrixAmplify S m)

/-- Restricting a continuous multilinear form to operator subspaces contracts `ecbNorm`. -/
lemma ecbNorm_restrictSubmodules_le (T : ContinuousMultilinearMap 𝕜 E 𝕜)
    (V : ∀ r, Submodule 𝕜 (E r)) : (T.restrictSubmodules V).ecbNorm ≤ T.ecbNorm :=
  iSup_le fun m ↦ (ENNReal.ofReal_le_ofReal (norm_matrixAmplify_restrictSubmodules_le T V m)).trans
    (le_ecbNorm_matrixAmplify T m)

/-- Complete boundedness is equivalent to boundedness above of the amplification norms in `ℝ`. -/
theorem isCompletelyBounded_iff_bddAbove (T : ContinuousMultilinearMap 𝕜 E 𝕜) :
    T.IsCompletelyBounded ↔ BddAbove (Set.range fun m : ℕ ↦ ‖T.matrixAmplify m‖) :=
  ⟨fun h ↦ ⟨T.ecbNorm.toReal, fun _ ⟨m, hm⟩ ↦ hm ▸
      (ENNReal.toReal_ofReal (norm_nonneg _)).symm.trans_le
        (ENNReal.toReal_mono h (le_ecbNorm_matrixAmplify T m))⟩,
   fun ⟨_, hC⟩ ↦ ne_of_lt
     ((iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (hC ⟨m, rfl⟩)).trans_lt ENNReal.ofReal_lt_top)⟩

/-- A continuous multilinear form `T` is completely bounded iff there exists `C ≥ 0` bounding
`‖T.matrixAmplify m‖` uniformly over all `m : ℕ`. -/
lemma isCompletelyBounded_iff_exists_bound (T : ContinuousMultilinearMap 𝕜 E 𝕜) :
    T.IsCompletelyBounded ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖T.matrixAmplify m‖ ≤ C := by
  rw [isCompletelyBounded_iff_bddAbove]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨max C 0, le_max_right _ _, fun m ↦ (hC ⟨m, rfl⟩).trans (le_max_left _ _)⟩,
    fun ⟨C, _, hC⟩ ↦ ⟨C, by rintro _ ⟨m, rfl⟩; exact hC m⟩⟩

/-- The zero continuous multilinear form is completely bounded. -/
lemma isCompletelyBounded_zero : (0 : ContinuousMultilinearMap 𝕜 E 𝕜).IsCompletelyBounded := by simp

/-- Negation preserves complete boundedness of a continuous multilinear form. -/
lemma IsCompletelyBounded.neg {T : ContinuousMultilinearMap 𝕜 E 𝕜} (hT : T.IsCompletelyBounded) :
    (-T).IsCompletelyBounded := by simpa using hT

/-- Scalar multiplication preserves complete boundedness of a continuous multilinear form. -/
lemma IsCompletelyBounded.smul {T : ContinuousMultilinearMap 𝕜 E 𝕜} (hT : T.IsCompletelyBounded)
    (c : 𝕜) : (c • T).IsCompletelyBounded := by
  rw [isCompletelyBounded_def, ecbNorm_smul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT

/-- The sum of two completely bounded continuous multilinear forms is completely bounded. -/
lemma IsCompletelyBounded.add {T S : ContinuousMultilinearMap 𝕜 E 𝕜} (hT : T.IsCompletelyBounded)
    (hS : S.IsCompletelyBounded) : (T + S).IsCompletelyBounded :=
  ne_of_lt ((ecbNorm_add_le T S).trans_lt (ENNReal.add_lt_top.mpr ⟨hT.lt_top, hS.lt_top⟩))

/-- Restricting a completely bounded multilinear form to operator subspaces preserves complete
boundedness. -/
theorem IsCompletelyBounded.restrictSubmodules {T : ContinuousMultilinearMap 𝕜 E 𝕜}
    (hT : T.IsCompletelyBounded) (V : ∀ r, Submodule 𝕜 (E r)) :
    (T.restrictSubmodules V).IsCompletelyBounded :=
  ne_of_lt ((ecbNorm_restrictSubmodules_le T V).trans_lt hT.lt_top)

/-- The real completely bounded norm `T.cbNorm` is always nonnegative. -/
@[simp] lemma cbNorm_nonneg (T : ContinuousMultilinearMap 𝕜 E 𝕜) : 0 ≤ T.cbNorm :=
  ENNReal.toReal_nonneg

/-- The real completely bounded norm of the zero multilinear form is `0`. -/
@[simp] lemma cbNorm_zero : (0 : ContinuousMultilinearMap 𝕜 E 𝕜).cbNorm = 0 := by simp [cbNorm_def]

/-- Negation preserves the real completely bounded norm: `(-T).cbNorm = T.cbNorm`. -/
@[simp] lemma cbNorm_neg (T : ContinuousMultilinearMap 𝕜 E 𝕜) : (-T).cbNorm = T.cbNorm := by
  simp [cbNorm_def]

/-- Scalar multiplication scales `cbNorm` homogeneously: `(c • T).cbNorm = ‖c‖ * T.cbNorm`. -/
@[simp] lemma cbNorm_smul (c : 𝕜) (T : ContinuousMultilinearMap 𝕜 E 𝕜) :
    (c • T).cbNorm = ‖c‖ * T.cbNorm := by
  rw [cbNorm_def, cbNorm_def, ecbNorm_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_nonneg c)]

/-- Subadditivity of `cbNorm` for completely bounded multilinear forms:
`(T + S).cbNorm ≤ T.cbNorm + S.cbNorm`. -/
lemma cbNorm_add_le {T S : ContinuousMultilinearMap 𝕜 E 𝕜}
    (hT : T.IsCompletelyBounded) (hS : S.IsCompletelyBounded) :
    (T + S).cbNorm ≤ T.cbNorm + S.cbNorm := by
  rw [cbNorm_def, cbNorm_def, cbNorm_def, ← ENNReal.toReal_add hT hS]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hT, hS⟩) (ecbNorm_add_le T S)

/-- Every `m`-th matrix amplification norm `‖T.matrixAmplify m‖` is bounded above by `T.cbNorm`
when `T` is completely bounded. -/
lemma norm_matrixAmplify_le_cbNorm {T : ContinuousMultilinearMap 𝕜 E 𝕜}
    (hT : T.IsCompletelyBounded) (m : ℕ) : ‖T.matrixAmplify m‖ ≤ T.cbNorm :=
  (ENNReal.toReal_ofReal (norm_nonneg _)).symm.trans_le
    (ENNReal.toReal_mono hT (le_ecbNorm_matrixAmplify T m))

/-- Upper-bound characterization of `T.cbNorm` for a completely bounded multilinear form. -/
theorem cbNorm_le_iff {T : ContinuousMultilinearMap 𝕜 E 𝕜}
    (hT : T.IsCompletelyBounded) {c : ℝ} (hc : 0 ≤ c) :
    T.cbNorm ≤ c ↔ ∀ m : ℕ, ‖T.matrixAmplify m‖ ≤ c :=
  ⟨fun h m ↦ (norm_matrixAmplify_le_cbNorm hT m).trans h,
   fun h ↦ ENNReal.toReal_le_of_le_ofReal hc (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (h m))⟩

/-- For a completely bounded multilinear form, `T.cbNorm` equals `sSup` of amplification norms. -/
theorem cbNorm_eq_sSup {T : ContinuousMultilinearMap 𝕜 E 𝕜} (hT : T.IsCompletelyBounded) :
    T.cbNorm = sSup (Set.range fun m : ℕ ↦ ‖T.matrixAmplify m‖) :=
  let hbdd := (isCompletelyBounded_iff_bddAbove T).mp hT
  le_antisymm
    ((cbNorm_le_iff hT ((norm_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩))).mpr
      fun m ↦ le_csSup hbdd ⟨m, rfl⟩)
    (csSup_le (Set.range_nonempty _) fun _ ⟨m, hm⟩ ↦ hm ▸ norm_matrixAmplify_le_cbNorm hT m)

/-- The multilinear operator norm `‖T‖` is bounded above by `T.cbNorm` for every completely bounded
multilinear form. -/
theorem norm_le_cbNorm {T : ContinuousMultilinearMap 𝕜 E 𝕜} (hT : T.IsCompletelyBounded) :
    ‖T‖ ≤ T.cbNorm := by rw [← norm_matrixAmplify_one T]; exact norm_matrixAmplify_le_cbNorm hT 1

/-- Subspace restriction contracts `cbNorm` for every completely bounded multilinear form. -/
theorem cbNorm_restrictSubmodules_le {T : ContinuousMultilinearMap 𝕜 E 𝕜}
    (hT : T.IsCompletelyBounded) (V : ∀ r, Submodule 𝕜 (E r)) :
    (T.restrictSubmodules V).cbNorm ≤ T.cbNorm :=
  ENNReal.toReal_mono hT (ecbNorm_restrictSubmodules_le T V)
end CompletelyBounded
end ContinuousMultilinearMap

/-! ### Block-Slice Operator Bridge on `OpMatrix ℂ m m (CStarMatrix κ κ ℂ)` -/
namespace OpMatrix
section CStarBlockSlice

/-- The `(a, b)` scalar block slice of `Y : OpMatrix ℂ m m (CStarMatrix κ κ ℂ)`. -/
def cstarBlockSlice {m : ℕ} {κ : Type*} (Y : OpMatrix ℂ m m (CStarMatrix κ κ ℂ)) (a b : κ) :
    Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ Y.toMatrix i j a b

/-- Definitional unfolding of `Y.cstarBlockSlice a b` as the scalar matrix
`fun i j ↦ Y.toMatrix i j a b`. -/
lemma cstarBlockSlice_def {m : ℕ} {κ : Type*} (Y : OpMatrix ℂ m m (CStarMatrix κ κ ℂ)) (a b : κ) :
    Y.cstarBlockSlice a b = Matrix.of fun i j ↦ Y.toMatrix i j a b := rfl

/-- Entrywise evaluation of the `(a, b)` scalar block slice:
`Y.cstarBlockSlice a b i j = Y.toMatrix i j a b`. -/
@[simp, grind =] lemma cstarBlockSlice_apply {m : ℕ} {κ : Type*}
    (Y : OpMatrix ℂ m m (CStarMatrix κ κ ℂ)) (a b : κ) (i j : Fin m) :
    Y.cstarBlockSlice a b i j = Y.toMatrix i j a b := rfl

/-- Bounded operator on `EuclideanSpace ℂ (Fin m)` represented by `Y.cstarBlockSlice a b`. -/
noncomputable def cstarBlockSliceCLM {m : ℕ} {κ : Type*}
    (Y : OpMatrix ℂ m m (CStarMatrix κ κ ℂ)) (a b : κ) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  Matrix.toEuclideanRectCLM (Y.cstarBlockSlice a b)

/-- Definitional unfolding of `Y.cstarBlockSliceCLM a b` via `Matrix.toEuclideanRectCLM`. -/
lemma cstarBlockSliceCLM_def {m : ℕ} {κ : Type*} (Y : OpMatrix ℂ m m (CStarMatrix κ κ ℂ))
    (a b : κ) : Y.cstarBlockSliceCLM a b = Matrix.toEuclideanRectCLM (Y.cstarBlockSlice a b) := rfl

/-- Coordinatewise action of `Y.cstarBlockSliceCLM a b` on `v : EuclideanSpace ℂ (Fin m)`. -/
@[simp] lemma cstarBlockSliceCLM_apply {m : ℕ} {κ : Type*} (Y : OpMatrix ℂ m m (CStarMatrix κ κ ℂ))
    (a b : κ) (v : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    (Y.cstarBlockSliceCLM a b v).ofLp i = ∑ j : Fin m, Y.toMatrix i j a b * v.ofLp j := by
  simp [cstarBlockSliceCLM_def, Matrix.mulVec, dotProduct]

private noncomputable def euclideanProdEquivPiLp (m : ℕ) (κ : Type*) [Fintype κ] :
    EuclideanSpace ℂ (Fin m × κ) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ (Fin m)) :=
  ⟨⟨⟨⟨fun ξ ↦ WithLp.toLp 2 fun a ↦ WithLp.toLp 2 fun i ↦ ξ.ofLp (i, a), fun _ _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩, fun η ↦ WithLp.toLp 2 fun p ↦ (η.ofLp p.2).ofLp p.1,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun ξ ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]; exact Finset.sum_comm⟩

/-- Exact isometric identification between `‖Y‖` on `OpMatrix ℂ m m (CStarMatrix κ κ ℂ)` and the
block-operator norm of `Y.cstarBlockSliceCLM a b`. -/
theorem norm_eq_norm_blockCLM_cstarBlockSliceCLM {m : ℕ} {κ : Type*} [Fintype κ]
    (Y : OpMatrix ℂ m m (CStarMatrix κ κ ℂ)) :
    ‖Y‖ = ‖ContinuousLinearMap.blockCLM (Matrix.of fun a b : κ ↦ Y.cstarBlockSliceCLM a b)‖ := by
  classical
  let Z := CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.ofMatrix Y.toMatrix)
  let e := (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin m × κ) (A := ℂ)).symm.trans
    Matrix.toEuclideanCLM
  let U := euclideanProdEquivPiLp m κ
  let B := ContinuousLinearMap.blockCLM (Matrix.of fun a b : κ ↦ Y.cstarBlockSliceCLM a b)
  have hconj : B = (U : _ →L[ℂ] _).comp ((e Z).comp (U.symm : _ →L[ℂ] _)) := by
    ext η a i; simp only [B, ContinuousLinearMap.blockCLM_apply, ContinuousLinearMap.comp_apply,
      cstarBlockSliceCLM_apply, WithLp.ofLp_sum, Finset.sum_apply, Matrix.of_apply]
    change (∑ b : κ, ∑ j : Fin m, Y.toMatrix i j a b * (η.ofLp b).ofLp j) =
      ((e Z) (U.symm η)).ofLp (i, a)
    have heZ : ((e Z) (U.symm η)).ofLp (i, a) =
        ∑ p : Fin m × κ, Z (i, a) p * (U.symm η).ofLp p :=
      congrFun (Matrix.ofLp_toEuclideanCLM (n := Fin m × κ) (𝕜 := ℂ)
        (CStarMatrix.ofMatrix.symm Z) (U.symm η)) (i, a)
    rw [heZ, Fintype.sum_prod_type, Finset.sum_comm]; rfl
  rw [OpMatrix.norm_def, CStarAlgebra.matrixNorm_apply,
    ← CStarMatrix.norm_blockNonUnitalStarAlgEquiv, ← StarAlgEquiv.norm_map e Z,
    show ‖B‖ = ‖e Z‖ by rw [hconj, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]]

/-- Every block slice `Y.cstarBlockSliceCLM a b` is contractive relative to `‖Y‖`. -/
theorem norm_cstarBlockSliceCLM_le {m : ℕ} {κ : Type*} [Fintype κ]
    (Y : OpMatrix ℂ m m (CStarMatrix κ κ ℂ)) (a b : κ) :
    ‖Y.cstarBlockSliceCLM a b‖ ≤ ‖Y‖ := by
  classical
  rw [norm_eq_norm_blockCLM_cstarBlockSliceCLM Y]
  set B := ContinuousLinearMap.blockCLM (Matrix.of fun a' b' : κ ↦ Y.cstarBlockSliceCLM a' b')
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_
  let ξ : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ (Fin m)) := PiLp.single 2 b v
  have hBξ_a : (B ξ).ofLp a = Y.cstarBlockSliceCLM a b v := by
    rw [ContinuousLinearMap.blockCLM_apply, Finset.sum_eq_single b]
    · simp [ξ]
    · exact fun _ _ hc ↦ by simp [ξ, hc]
    · exact fun h ↦ absurd (Finset.mem_univ b) h
  exact (hBξ_a ▸ PiLp.norm_apply_le (B ξ) a).trans <| (B.le_opNorm ξ).trans_eq (by simp [ξ])
end CStarBlockSlice
end OpMatrix

/-! ### Matrix-Unit Coefficient Tensor Expansion and Automatic Complete Boundedness -/
namespace ContinuousMultilinearMap
section CStarMatrixTensor
variable {t : ℕ} {κ : Type*}

/-- Matrix-unit coefficient tensor of `T` on `CStarMatrix κ κ ℂ`. -/
noncomputable def matrixCoeffTensor [DecidableEq κ]
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin t ↦ CStarMatrix κ κ ℂ) ℂ) (I : Fin t → κ × κ) :
    ℂ := T (fun r ↦ CStarMatrix.stdBasis (I r).1 (I r).2)

/-- Definitional unfolding of `T.matrixCoeffTensor I` as the value of `T` on standard matrix
units. -/
lemma matrixCoeffTensor_def [DecidableEq κ]
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin t ↦ CStarMatrix κ κ ℂ) ℂ) (I : Fin t → κ × κ) :
    T.matrixCoeffTensor I = T (fun r ↦ CStarMatrix.stdBasis (I r).1 (I r).2) := rfl

/-- The matrix-unit coefficient tensor of the zero multilinear form vanishes identically. -/
@[simp] lemma matrixCoeffTensor_zero [DecidableEq κ] (I : Fin t → κ × κ) :
    (0 : ContinuousMultilinearMap ℂ (fun _ : Fin t ↦ CStarMatrix κ κ ℂ) ℂ).matrixCoeffTensor I =
      0 := rfl

/-- The matrix-unit coefficient tensor is additive in the multilinear form. -/
lemma matrixCoeffTensor_add [DecidableEq κ]
    (T S : ContinuousMultilinearMap ℂ (fun _ : Fin t ↦ CStarMatrix κ κ ℂ) ℂ) (I : Fin t → κ × κ) :
    (T + S).matrixCoeffTensor I = T.matrixCoeffTensor I + S.matrixCoeffTensor I := rfl

/-- The matrix-unit coefficient tensor is `ℂ`-homogeneous in the multilinear form. -/
lemma matrixCoeffTensor_smul [DecidableEq κ] (c : ℂ)
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin t ↦ CStarMatrix κ κ ℂ) ℂ) (I : Fin t → κ × κ) :
    (c • T).matrixCoeffTensor I = c * T.matrixCoeffTensor I := rfl

/-- The matrix-unit coefficient tensor commutes with negation. -/
@[simp] lemma matrixCoeffTensor_neg [DecidableEq κ]
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin t ↦ CStarMatrix κ κ ℂ) ℂ) (I : Fin t → κ × κ) :
    (-T).matrixCoeffTensor I = -T.matrixCoeffTensor I := rfl

/-- Expansion of a multilinear form on `CStarMatrix κ κ ℂ` in the standard matrix-unit basis. -/
theorem apply_eq_sum_matrixCoeffTensor [Fintype κ] [DecidableEq κ]
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin t ↦ CStarMatrix κ κ ℂ) ℂ)
    (X : Fin t → CStarMatrix κ κ ℂ) :
    T X = ∑ I : Fin t → κ × κ, T.matrixCoeffTensor I * ∏ r : Fin t, X r (I r).1 (I r).2 :=
  (congrArg T (funext fun r ↦ by
      rw [Fintype.sum_prod_type]; exact CStarMatrix.matrix_eq_sum_stdBasis (X r))).trans <|
    (T.toMultilinearMap.map_sum
      (g := fun (r : Fin t) (p : κ × κ) ↦ X r p.1 p.2 • CStarMatrix.stdBasis p.1 p.2)).trans <|
    Finset.sum_congr rfl fun I _ ↦ by
      rw [T.toMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]; rfl

private lemma list_ofFn_prod_matrix_apply {m : ℕ} :
    ∀ {t : ℕ} (A : Fin t → Matrix (Fin m) (Fin m) ℂ) (i j : Fin m),
      (List.ofFn A).prod i j =
        ∑ p : { p : Fin (t + 1) → Fin m // p 0 = i ∧ p (Fin.last t) = j },
          ∏ r : Fin t, A r (p.val r.castSucc) (p.val r.succ)
  | 0, _, i, j => by
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply, Finset.univ_eq_empty,
      Finset.prod_empty]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single ⟨fun _ ↦ i, rfl, rfl⟩]
      · exact fun p _ hp ↦ absurd (Subtype.ext <| funext fun k ↦ by
          rw [show k = 0 from Fin.ext (by omega), p.property.1]) hp
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      exact (Finset.sum_eq_zero fun p _ ↦ absurd (p.property.1.symm.trans p.property.2) hij).symm
  | t + 1, A, i, j => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [list_ofFn_prod_matrix_apply (fun r : Fin t ↦ A r.succ), Finset.mul_sum]
    rw [← Fintype.sum_sigma']
    let e : (Σ k : Fin m, { q : Fin (t + 1) → Fin m // q 0 = k ∧ q (Fin.last t) = j }) ≃
        { p : Fin (t + 2) → Fin m // p 0 = i ∧ p (Fin.last (t + 1)) = j } :=
      ⟨fun ⟨_, q⟩ ↦ ⟨Fin.cons i q.val, rfl, by simpa using q.property.2⟩,
       fun p ↦ ⟨p.val 1, ⟨fun s ↦ p.val s.succ, rfl, p.property.2⟩⟩,
       fun ⟨_, ⟨_, hq0, _⟩⟩ ↦ by subst hq0; rfl,
       fun p ↦ Subtype.ext <| funext fun s ↦ Fin.cases p.property.1.symm (fun _ ↦ rfl) s⟩
    exact Fintype.sum_equiv e _ _ fun ⟨k, q⟩ ↦ by
      rw [Fin.prod_univ_succ]; congr 1; change A 0 i k = A 0 i (q.val 0); rw [q.property.1]

/-- Matrix-product expansion of `T.matrixAmplify m X` via `T.matrixCoeffTensor` and block slices. -/
theorem toMatrix_matrixAmplify_eq_sum_matrixCoeffTensor [Fintype κ] [DecidableEq κ]
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin t ↦ CStarMatrix κ κ ℂ) ℂ) (m : ℕ)
    (X : Fin t → OpMatrix ℂ m m (CStarMatrix κ κ ℂ)) :
    (T.matrixAmplify m X).toMatrix =
      ∑ I : Fin t → κ × κ, T.matrixCoeffTensor I •
        (List.ofFn fun r : Fin t ↦ (X r).cstarBlockSlice (I r).1 (I r).2).prod := by
  ext i j; rw [matrixAmplify_apply, Matrix.sum_apply]
  simp_rw [apply_eq_sum_matrixCoeffTensor T]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun I _ ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, list_ofFn_prod_matrix_apply, Finset.mul_sum]; rfl

/-- Operator-product expansion of `Matrix.toEuclideanRectCLM (T.matrixAmplify m X).toMatrix`. -/
theorem matrixAmplify_eq_sum_matrixCoeffTensor [Fintype κ] [DecidableEq κ]
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin t ↦ CStarMatrix κ κ ℂ) ℂ) (m : ℕ)
    (X : Fin t → OpMatrix ℂ m m (CStarMatrix κ κ ℂ)) :
    Matrix.toEuclideanRectCLM (T.matrixAmplify m X).toMatrix =
      ∑ I : Fin t → κ × κ, T.matrixCoeffTensor I •
        (List.ofFn fun r : Fin t ↦ (X r).cstarBlockSliceCLM (I r).1 (I r).2).prod := by
  rw [toMatrix_matrixAmplify_eq_sum_matrixCoeffTensor]
  let f := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).toAlgEquiv.toAlgHom
  change f _ = _; rw [_root_.map_sum f]
  exact Finset.sum_congr rfl fun I _ ↦ by
    rw [_root_.map_smul f, _root_.map_list_prod f, List.map_ofFn]; rfl

private lemma norm_list_prod_clm_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    ∀ l : List (H →L[ℂ] H), ‖l.prod‖ ≤ (l.map norm).prod
  | [] => ContinuousLinearMap.norm_id_le
  | a :: l => (a.opNorm_comp_le l.prod).trans <|
      mul_le_mul_of_nonneg_left (norm_list_prod_clm_le l) (norm_nonneg a)

/-- Uniform amplification norm bound `‖T.matrixAmplify m‖ ≤ ∑ I, ‖T.matrixCoeffTensor I‖`. -/
theorem norm_matrixAmplify_le_sum_matrixCoeffTensor [Fintype κ] [DecidableEq κ]
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin t ↦ CStarMatrix κ κ ℂ) ℂ) (m : ℕ) :
    ‖T.matrixAmplify m‖ ≤ ∑ I : Fin t → κ × κ, ‖T.matrixCoeffTensor I‖ := by
  refine opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun X ↦ ?_
  change ‖Matrix.toEuclideanRectCLM (T.matrixAmplify m X).toMatrix‖ ≤ _
  rw [matrixAmplify_eq_sum_matrixCoeffTensor, Finset.sum_mul]
  refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun I _ ↦ ?_
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_list_prod_clm_le _).trans ?_) (norm_nonneg _)
  rw [List.map_ofFn, Fin.prod_ofFn]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦
    OpMatrix.norm_cstarBlockSliceCLM_le (X r) (I r).1 (I r).2

/-- Every continuous multilinear scalar form on `CStarMatrix κ κ ℂ` (`[Fintype κ]`) is completely
bounded. -/
theorem isCompletelyBounded_cstarMatrix [Fintype κ]
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin t ↦ CStarMatrix κ κ ℂ) ℂ) :
    T.IsCompletelyBounded := by
  classical
  exact (isCompletelyBounded_iff_exists_bound T).mpr ⟨_, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    norm_matrixAmplify_le_sum_matrixCoeffTensor T⟩

/-- Explicit `ℓ¹` coefficient-tensor upper bound on `T.cbNorm` on `CStarMatrix κ κ ℂ`. -/
theorem cbNorm_le_sum_matrixCoeffTensor [Fintype κ] [DecidableEq κ]
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin t ↦ CStarMatrix κ κ ℂ) ℂ) :
    T.cbNorm ≤ ∑ I : Fin t → κ × κ, ‖T.matrixCoeffTensor I‖ :=
  (cbNorm_le_iff (isCompletelyBounded_cstarMatrix T)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr (norm_matrixAmplify_le_sum_matrixCoeffTensor T)

/-- Every continuous multilinear form on subspaces of `CStarMatrix κ κ ℂ` is automatically
completely bounded. -/
theorem isCompletelyBounded_cstarMatrix_submodule [Fintype κ]
    (V : Fin t → Submodule ℂ (CStarMatrix κ κ ℂ))
    (T : ContinuousMultilinearMap ℂ (fun r : Fin t ↦ ↥(V r)) ℂ) :
    T.IsCompletelyBounded := by
  have : FiniteDimensional ℂ (CStarMatrix κ κ ℂ) :=
    Module.Finite.equiv (CStarMatrix.ofMatrixₗ (m := κ) (n := κ) (R := ℂ) (A := ℂ))
  choose P hP using (fun r : Fin t ↦ let ⟨W, hW⟩ := Submodule.exists_isCompl (V r)
    let p := Submodule.projectionOnto (V r) W hW
    ⟨⟨p, LinearMap.continuous_of_finiteDimensional p⟩,
      fun v ↦ Submodule.projectionOnto_apply_left hW v⟩ :
    ∀ r : Fin t, ∃ P : CStarMatrix κ κ ℂ →L[ℂ] ↥(V r), ∀ v : ↥(V r), P v = v)
  rw [show T = (T.compContinuousLinearMap P).restrictSubmodules V from
    by ext x; exact (congrArg T <| funext fun r ↦ hP r (x r)).symm]
  exact (isCompletelyBounded_cstarMatrix _).restrictSubmodules V
end CStarMatrixTensor

/-! ### Concrete Witnesses and Non-Completely-Bounded Separation -/
section Witnesses

/-- Concrete `t = 1` witness on `M₂(ℂ)`: the trace functional has exact `cbNorm = 2`. -/
theorem exists_cstarMatrix_trace_cbNorm_eq_two :
    ∃ T : ContinuousMultilinearMap ℂ (fun _ : Fin 1 ↦ CStarMatrix (Fin 2) (Fin 2) ℂ) ℂ,
      T.IsCompletelyBounded ∧ T.cbNorm = 2 := by
  let trL : CStarMatrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ := LinearMap.mkContinuous
    ⟨⟨fun M ↦ M 0 0 + M 1 1, fun _ _ ↦ by simp; ring⟩, fun _ _ ↦ by simp; ring⟩ 2 fun M ↦
    (norm_add_le _ _).trans <|
      (add_le_add CStarMatrix.norm_entry_le_norm CStarMatrix.norm_entry_le_norm).trans_eq (by ring)
  let T := ContinuousMultilinearMap.ofSubsingleton ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) ℂ
    (0 : Fin 1) trL
  have hcb := isCompletelyBounded_cstarMatrix T
  refine ⟨T, hcb, le_antisymm ((cbNorm_le_sum_matrixCoeffTensor T).trans ?_) ?_⟩
  · rw [show ∑ I : Fin 1 → Fin 2 × Fin 2, ‖T.matrixCoeffTensor I‖ = ∑ p : Fin 2 × Fin 2,
        ‖CStarMatrix.stdBasis p.1 p.2 0 0 + CStarMatrix.stdBasis p.1 p.2 1 1‖ from
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2 × Fin 2)) _ _ fun _ ↦ rfl]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, CStarMatrix.stdBasis_apply]; norm_num
  · have hev := T.le_opNorm (fun _ : Fin 1 ↦ (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))
    rw [show ‖T (fun _ ↦ 1)‖ = 2 by
        change ‖(1 : ℂ) + 1‖ = 2; rw [one_add_one_eq_two, Complex.norm_ofNat],
      show ∏ _r : Fin 1, ‖(1 : CStarMatrix (Fin 2) (Fin 2) ℂ)‖ = 1 by simp, mul_one] at hev
    exact hev.trans (norm_le_cbNorm hcb)

/-- Concrete `t = 2` witness on `M₂(ℂ)`: `B(A, C) = A 0 0 * C 0 0 + A 1 0 * C 0 1` has
`‖B‖ = 1` yet `B.cbNorm = 2` (attained at `m = 2`). -/
theorem exists_cstarMatrix_bilinear_norm_lt_cbNorm :
    ∃ T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ CStarMatrix (Fin 2) (Fin 2) ℂ) ℂ,
      T.IsCompletelyBounded ∧ ‖T‖ = 1 ∧ T.cbNorm = 2 := by
  let Bml : (Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ) →ₘₗ[ℂ] ℂ :=
    ⟨fun X ↦ X 0 0 0 * X 1 0 0 + X 0 1 0 * X 1 0 1,
     fun X r M₁ M₂ ↦ by fin_cases r <;> simp <;> ring,
     fun X r c M ↦ by fin_cases r <;> simp <;> ring⟩
  have hcol (A : CStarMatrix (Fin 2) (Fin 2) ℂ) : ‖A 0 0‖ ^ 2 + ‖A 1 0‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have hent : (star A * A) 0 0 = ((‖A 0 0‖ ^ 2 + ‖A 1 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.star_apply, CStarMatrix.star_apply]
      push_cast; simp only [RCLike.star_def, Complex.conj_mul']
    exact (by rw [hent, Complex.norm_of_nonneg (by positivity)] :
        ‖A 0 0‖ ^ 2 + ‖A 1 0‖ ^ 2 = ‖(star A * A) 0 0‖).trans_le <|
      CStarMatrix.norm_entry_le_norm.trans_eq (by rw [CStarRing.norm_star_mul_self, sq])
  let T := Bml.mkContinuous 1 fun X ↦ by
    rw [one_mul, Fin.prod_univ_two]
    exact (norm_add_le _ _).trans <| by
      rw [norm_mul, norm_mul]; exact (sq_le_sq₀ (by positivity) (by positivity)).mp <|
        (by nlinarith [sq_nonneg (‖X 0 0 0‖ * ‖X 1 0 1‖ - ‖X 0 1 0‖ * ‖X 1 0 0‖)] :
          (‖X 0 0 0‖ * ‖X 1 0 0‖ + ‖X 0 1 0‖ * ‖X 1 0 1‖) ^ 2 ≤
            (‖X 0 0 0‖ ^ 2 + ‖X 0 1 0‖ ^ 2) * (‖X 1 0 0‖ ^ 2 + ‖X 1 0 1‖ ^ 2)).trans <| by
          rw [mul_pow]; exact mul_le_mul (hcol (X 0))
            (by simpa [norm_star, CStarMatrix.star_apply] using hcol (star (X 1)))
            (by positivity) (by positivity)
  have hcb := isCompletelyBounded_cstarMatrix T
  refine ⟨T, hcb, le_antisymm (MultilinearMap.mkContinuous_norm_le _ zero_le_one _) ?_,
    le_antisymm ((cbNorm_le_sum_matrixCoeffTensor T).trans ?_) ?_⟩
  · simpa [T, Bml] using T.le_opNorm (fun _ : Fin 2 ↦ (1 : CStarMatrix (Fin 2) (Fin 2) ℂ))
  · let e2 : (Fin 2 → Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
      ⟨fun I ↦ (I 0, I 1), fun p ↦ ![p.1, p.2], fun _ ↦ funext fun r ↦ by fin_cases r <;> rfl,
       fun _ ↦ rfl⟩
    rw [show ∑ I : Fin 2 → Fin 2 × Fin 2, ‖T.matrixCoeffTensor I‖ =
        ∑ p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
          ‖CStarMatrix.stdBasis p.1.1 p.1.2 0 0 * CStarMatrix.stdBasis p.2.1 p.2.2 0 0 +
            CStarMatrix.stdBasis p.1.1 p.1.2 1 0 * CStarMatrix.stdBasis p.2.1 p.2.2 0 1‖ from
      Fintype.sum_equiv e2 _ _ fun _ ↦ rfl]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, CStarMatrix.stdBasis_apply]; norm_num
  · let A₀ : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) := CStarMatrix.ofMatrix <|
      Matrix.of fun i j ↦ if i = 0 then
        (if j = 0 then CStarMatrix.stdBasis 0 0 else CStarMatrix.stdBasis 1 0) else 0
    have hA₀ : ‖A₀‖ = 1 := by
      have hsq : ‖A₀‖ * ‖A₀‖ = 1 := by
        rw [← CStarRing.norm_self_mul_star,
          show A₀ * star A₀ = CStarMatrix.ofMatrix
            (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) by
            ext i j a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
              simp [A₀, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two,
                CStarMatrix.stdBasis_apply],
          ← CStarAlgebra.matrixNorm_apply, OperatorSpace.matrixNorm_single]; exact norm_one
      nlinarith [norm_nonneg A₀]
    let X : Fin 2 → OpMatrix ℂ 2 2 (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      ![OpMatrix.ofMatrix (CStarMatrix.ofMatrix.symm A₀),
        OpMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (star A₀))]
    have hentry : (T.matrixAmplify 2 X).toMatrix 0 0 = 2 := by
      rw [matrixAmplify_apply]
      let e3 : Fin 2 ≃ { p : Fin 3 → Fin 2 // p 0 = 0 ∧ p (Fin.last 2) = 0 } :=
        ⟨fun k ↦ ⟨![0, k, 0], rfl, rfl⟩, fun p ↦ p.val 1, fun _ ↦ rfl, fun p ↦ Subtype.ext <|
          funext fun s ↦ by fin_cases s; exacts [p.property.1.symm, rfl, p.property.2.symm]⟩
      rw [← Fintype.sum_equiv e3 (fun _ : Fin 2 ↦ (1 : ℂ)) _ fun k ↦ by
        fin_cases k <;> simp [e3, T, Bml, X, A₀, CStarMatrix.star_apply,
          CStarMatrix.stdBasis_apply]]; simp
    have hle := (T.matrixAmplify 2).le_opNorm X
    rw [Fin.prod_univ_two, show ‖X 0‖ = 1 by
        rw [OpMatrix.norm_def, CStarAlgebra.matrixNorm_apply]; exact hA₀,
      show ‖X 1‖ = 1 by
        rw [OpMatrix.norm_def, CStarAlgebra.matrixNorm_apply]; exact (norm_star A₀).trans hA₀,
      mul_one, mul_one] at hle
    exact ((show (2 : ℝ) ≤ ‖T.matrixAmplify 2 X‖ by
      have h := OperatorSpace.norm_entry_le_matrixNorm (𝕜 := ℂ) (T.matrixAmplify 2 X).toMatrix 0 0
      rw [hentry, Complex.norm_ofNat] at h; exact h).trans hle).trans
        (norm_matrixAmplify_le_cbNorm hcb 2)

/-- Infinite-dimensional negative witness: on `H = ℓ²(ℕ, ℂ)` with `E = (ℂ →L[ℂ] H) × (H →L[ℂ] ℂ)`,
the bounded bilinear pairing `((v, _), (_, φ)) ↦ φ (v 1)` is not completely bounded. -/
theorem exists_not_isCompletelyBounded :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ (ℂ →L[ℂ] H) × (H →L[ℂ] ℂ)) ℂ,
      ¬ T.IsCompletelyBounded := by
  intro H; let E := (ℂ →L[ℂ] H) × (H →L[ℂ] ℂ)
  let Bml : (Fin 2 → E) →ₘₗ[ℂ] ℂ :=
    ⟨fun x ↦ (x 1).2 ((x 0).1 1),
     fun x r u v ↦ by
       fin_cases r
       · simp only [Fin.zero_eta, Function.update_self,
           Function.update_of_ne (by omega : (1 : Fin 2) ≠ 0)]; exact _root_.map_add (x 1).2 _ _
       · simp only [Fin.mk_one, Function.update_self,
           Function.update_of_ne (by omega : (0 : Fin 2) ≠ 1)]; rfl,
     fun x r c u ↦ by
       fin_cases r
       · simp only [Fin.zero_eta, Function.update_self, RingHom.id_apply,
           Function.update_of_ne (by omega : (1 : Fin 2) ≠ 0)]; exact _root_.map_smul (x 1).2 c _
       · simp only [Fin.mk_one, Function.update_self, RingHom.id_apply,
           Function.update_of_ne (by omega : (0 : Fin 2) ≠ 1)]; rfl⟩
  let T := Bml.mkContinuous 1 fun x ↦ by
    rw [one_mul, Fin.prod_univ_two, mul_comm]; change ‖(x 1).2 ((x 0).1 1)‖ ≤ ‖x 1‖ * ‖x 0‖
    exact ((x 1).2.le_opNorm _).trans <|
      (mul_le_mul (le_max_right _ _) ((x 0).1.le_opNorm 1) (norm_nonneg _)
        (norm_nonneg (x 1))).trans <| by
        rw [norm_one, mul_one]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg (x 1))
  refine ⟨T, fun hcb ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt T.cbNorm
  let b : HilbertBasis ℕ ℂ H := ⟨LinearIsometryEquiv.refl ℂ H⟩
  let i₀ : Fin m := ⟨0, by exact_mod_cast (cbNorm_nonneg T).trans_lt hm⟩
  let A : Matrix (Fin m) (Fin m) (ℂ →L[ℂ] H) := Matrix.of fun i k ↦
    if i = i₀ then ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (b k.val) else 0
  let C : Matrix (Fin m) (Fin m) (H →L[ℂ] ℂ) := Matrix.of fun k j ↦
    if j = i₀ then InnerProductSpace.toDual ℂ H (b k.val) else 0
  have hA_le : OperatorSpace.matrixNorm ℂ m m A ≤ 1 := by
    rw [ContinuousLinearMap.matrixNorm_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i₀]
    · rw [show ContinuousLinearMap.blockCLM A ξ i₀ = ∑ k : Fin m, ξ.ofLp k • b k.val by simp [A]]
      exact (Complex.ofReal_injective <|
        (by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl :
          ((‖∑ k : Fin m, ξ.ofLp k • b k.val‖ ^ 2 : ℝ) : ℂ) = inner ℂ _ _).trans <|
        ((b.orthonormal.comp _ Fin.val_injective).inner_sum _ _ _).trans <| by
          rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
            simpa [Complex.ofReal_pow] using Complex.conj_mul' (ξ.ofLp k)).le
    · exact fun i _ hi ↦ by
        rw [show ContinuousLinearMap.blockCLM A ξ i = 0 by simp [A, hi], norm_zero,
          zero_pow two_ne_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  have hC_le : OperatorSpace.matrixNorm ℂ m m C ≤ 1 := by
    rw [ContinuousLinearMap.matrixNorm_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun η ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine (show ∑ k : Fin m, ‖ContinuousLinearMap.blockCLM C η k‖ ^ 2 =
        ∑ n ∈ Finset.univ.map ⟨Fin.val, Fin.val_injective⟩, ‖inner ℂ (b n) (η.ofLp i₀)‖ ^ 2 by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun k _ ↦ congrArg (‖·‖ ^ 2) <| by
        rw [ContinuousLinearMap.blockCLM_apply, Finset.sum_eq_single i₀]
        · simp [C]
        · exact fun _ _ hj ↦ by simp [C, hj]
        · exact fun h ↦ absurd (Finset.mem_univ i₀) h).trans_le <|
      (b.orthonormal.sum_inner_products_le (η.ofLp i₀)).trans <|
        Finset.single_le_sum (f := fun j : Fin m ↦ ‖η.ofLp j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i₀)
  let X : Fin 2 → OpMatrix ℂ m m E :=
    ![OpMatrix.ofMatrix (Matrix.of fun i j ↦ (A i j, 0)),
      OpMatrix.ofMatrix (Matrix.of fun i j ↦ (0, C i j))]
  have hX0 : ‖X 0‖ ≤ 1 := by
    rw [OpMatrix.norm_def, Prod.matrixNorm_apply]
    change max (OperatorSpace.matrixNorm ℂ m m A) (OperatorSpace.matrixNorm ℂ m m 0) ≤ 1
    rw [OperatorSpace.matrixNorm_zero]; exact max_le hA_le zero_le_one
  have hX1 : ‖X 1‖ ≤ 1 := by
    rw [OpMatrix.norm_def, Prod.matrixNorm_apply]
    change max (OperatorSpace.matrixNorm ℂ m m 0) (OperatorSpace.matrixNorm ℂ m m C) ≤ 1
    rw [OperatorSpace.matrixNorm_zero]; exact max_le zero_le_one hC_le
  have hentry : (T.matrixAmplify m X).toMatrix i₀ i₀ = (m : ℂ) := by
    rw [matrixAmplify_apply]
    let e : Fin m ≃ { p : Fin 3 → Fin m // p 0 = i₀ ∧ p (Fin.last 2) = i₀ } :=
      ⟨fun k ↦ ⟨![i₀, k, i₀], rfl, rfl⟩, fun p ↦ p.val 1, fun _ ↦ rfl, fun p ↦ Subtype.ext <|
        funext fun s ↦ by fin_cases s; exacts [p.property.1.symm, rfl, p.property.2.symm]⟩
    rw [← Fintype.sum_equiv e (fun _ : Fin m ↦ (1 : ℂ)) _ fun k ↦ by
      change (1 : ℂ) = inner ℂ (b k.val) ((1 : ℂ) • b k.val)
      rw [one_smul, inner_self_eq_norm_sq_to_K, b.orthonormal.1]; simp]; simp
  have hbound : (m : ℝ) ≤ ‖T.matrixAmplify m‖ :=
    (show (m : ℝ) ≤ ‖T.matrixAmplify m X‖ by
      have h := OperatorSpace.norm_entry_le_matrixNorm (𝕜 := ℂ) (T.matrixAmplify m X).toMatrix i₀ i₀
      rw [hentry, Complex.norm_natCast] at h; exact h).trans <|
      ((T.matrixAmplify m).le_opNorm X).trans <| by
        rw [Fin.prod_univ_two]
        exact (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (X 0), norm_nonneg (X 1)])
          (norm_nonneg _)).trans_eq (mul_one _)
  linarith [norm_matrixAmplify_le_cbNorm hcb m]
end Witnesses
end ContinuousMultilinearMap
