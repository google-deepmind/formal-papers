module

public import PaperLib.Analysis.OperatorIdeal.SummingPolynomial

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# The Aron--Berner Extension and Davie--Gamelin Norm Preservation

This module develops, using only standard Lean axioms, the Banach-space theory of symmetric
polarization, the canonical Arens extension of continuous multilinear forms, the Davie--Gamelin
norm preservation theorem, and the scalar and vector-valued Aron--Berner extensions of continuous
homogeneous polynomials.

## Main declarations

- `PaperLib.ContinuousHomogeneousPoly`: `compCLM`, `ofCLM`, `toCLM`, `polarize_domDomCongr`,
  `polarize_compCLM`, `polarize_unique`, `norm_le_norm_polarize`, `factorial_smul_polarize`,
  `norm_sub_le_of_mem_closedBall`, `norm_sub_le_polarConst_of_mem_closedBall`,
  `norm_arensExtend_polarize_diag_le`, `aronBernerScalar`, `norm_aronBernerScalar`, `aronBerner`,
  `norm_aronBerner`, `aronBernerLinearIsometry`, `aronBerner_ofCLM_apply`, `IsNormAttaining`,
  `exists_isNormAttaining_quadraticReal`, `exists_not_isNormAttaining_lpOne`.
- `PaperLib.ContinuousMultilinearMap`: `curryRightCLM`, `bidualStep`, `arensExtend`,
  `norm_arensExtend_eq`, `partialBidualEval`, `partialBidualEval_eq`, `partialBidualEval_top`,
  `partialBidualEval_step`, `partialBidualEval_zero`, `arensExtendVec`.

## References

* Vasudevarao Allu, Raju Biswas, Rajib Mandal, *Bohr inequalities for holomorphic mappings in
  higher-dimensional complex Banach spaces*, arXiv:2511.18953 (2025) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

namespace PaperLib

open Filter Finset Metric Topology
open scoped BigOperators ENNReal NNReal

namespace ContinuousHomogeneousPoly

/-! ### Part 1: Post-composition, degree-1 equivalence, polarization, and Lipschitz bounds -/

section CompCLM
variable {𝕜 E F G : Type*} {n : ℕ} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
/-- Post-composition of a continuous `n`-homogeneous polynomial `P : E → F` with `L : F →L[𝕜] G`. -/
def compCLM (L : F →L[𝕜] G) (P : ContinuousHomogeneousPoly 𝕜 n E F) :
    ContinuousHomogeneousPoly 𝕜 n E G := ⟨L ∘ P,
  let ⟨A, h⟩ := P.exists_multilinear; ⟨L.compContinuousMultilinearMap A, fun x ↦ congrArg L (h x)⟩⟩

@[simp, grind =] theorem compCLM_apply (L : F →L[𝕜] G) (P : ContinuousHomogeneousPoly 𝕜 n E F)
    (x : E) : compCLM L P x = L (P x) := (rfl)

/-- Operator norm bound `‖compCLM L P‖ ≤ ‖L‖ * ‖P‖`. -/
theorem norm_compCLM_le (L : F →L[𝕜] G) (P : ContinuousHomogeneousPoly 𝕜 n E F) :
    ‖compCLM L P‖ ≤ ‖L‖ * ‖P‖ :=
  (norm_le_iff (mul_nonneg (norm_nonneg L) (norm_nonneg P))).2 fun x ↦ (L.le_opNorm (P x)).trans <|
    (mul_le_mul_of_nonneg_left (P.le_norm_mul_pow x) (norm_nonneg L)).trans_eq (by ring)

@[simp] theorem compCLM_zero (L : F →L[𝕜] G) :
    compCLM L (0 : ContinuousHomogeneousPoly 𝕜 n E F) = 0 := ext fun _ ↦ by simp

@[simp] theorem compCLM_add (L : F →L[𝕜] G) (P Q : ContinuousHomogeneousPoly 𝕜 n E F) :
    compCLM L (P + Q) = compCLM L P + compCLM L Q := ext fun _ ↦ by simp

@[simp] theorem compCLM_sub (L : F →L[𝕜] G) (P Q : ContinuousHomogeneousPoly 𝕜 n E F) :
    compCLM L (P - Q) = compCLM L P - compCLM L Q := ext fun _ ↦ by simp

@[simp] theorem compCLM_smul (L : F →L[𝕜] G) (c : 𝕜) (P : ContinuousHomogeneousPoly 𝕜 n E F) :
    compCLM L (c • P) = c • compCLM L P := ext fun _ ↦ by simp
end CompCLM

section DegreeOne
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- View a continuous linear map `T : E →L[𝕜] F` as a continuous `1`-homogeneous polynomial. -/
def ofCLM (T : E →L[𝕜] F) : ContinuousHomogeneousPoly 𝕜 1 E F :=
  ofMultilinear (_root_.ContinuousMultilinearMap.ofSubsingleton 𝕜 E F (0 : Fin 1) T)

@[simp, grind =] theorem ofCLM_apply (T : E →L[𝕜] F) (x : E) : ofCLM T x = T x := by simp [ofCLM]

/-- Extract the underlying continuous linear map from a continuous `1`-homogeneous polynomial. -/
def toCLM (P : ContinuousHomogeneousPoly 𝕜 1 E F) : E →L[𝕜] F :=
  (_root_.ContinuousMultilinearMap.ofSubsingleton 𝕜 E F (0 : Fin 1)).symm
    (Classical.choose P.exists_multilinear)

@[simp, grind =] theorem toCLM_apply (P : ContinuousHomogeneousPoly 𝕜 1 E F) (x : E) :
    toCLM P x = P x := (Classical.choose_spec P.exists_multilinear x).symm

@[simp] theorem ofCLM_toCLM (P : ContinuousHomogeneousPoly 𝕜 1 E F) :
    ofCLM (toCLM P) = P := ext fun _ ↦ by simp

@[simp] theorem toCLM_ofCLM (T : E →L[𝕜] F) :
    toCLM (ofCLM T) = T := ContinuousLinearMap.ext fun _ ↦ by simp

/-- `ofCLM` preserves the operator norm. -/
theorem norm_ofCLM (T : E →L[𝕜] F) : ‖ofCLM T‖ = ‖T‖ :=
  le_antisymm ((norm_le_iff (norm_nonneg T)).2 fun x ↦ by simpa using T.le_opNorm x)
    (T.opNorm_le_bound (norm_nonneg (ofCLM T)) fun x ↦ by simpa using le_norm_mul_pow (ofCLM T) x)

/-- `toCLM` preserves the operator norm. -/
theorem norm_toCLM (P : ContinuousHomogeneousPoly 𝕜 1 E F) : ‖toCLM P‖ = ‖P‖ := by
  rw [← norm_ofCLM (toCLM P), ofCLM_toCLM]
end DegreeOne

section PolarizationAPI
variable {𝕜 E F G : Type*} {n : ℕ} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
/-- `polarize P` is symmetric: invariant under every coordinate permutation. -/
theorem polarize_domDomCongr (P : ContinuousHomogeneousPoly 𝕜 n E F) (σ : Equiv.Perm (Fin n)) :
    (polarize P).domDomCongr σ = polarize P := by
  ext x; rw [_root_.ContinuousMultilinearMap.domDomCongr_apply, polarize_apply, polarize_apply]
  congr 1; symm
  refine (Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl ℤˣ)) (fun ε : Fin n → ℤˣ ↦
    (∏ j : Fin n, ((ε j : ℤ) : 𝕜)) • P (∑ j : Fin n, ((ε j : ℤ) : 𝕜) • x j))).symm.trans
    (Finset.sum_congr rfl fun ε _ ↦ ?_)
  have h1 : ∏ j : Fin n, (((Equiv.arrowCongr σ (Equiv.refl ℤˣ) ε) j : ℤ) : 𝕜) =
      ∏ j : Fin n, ((ε j : ℤ) : 𝕜) := by
    simpa [Equiv.arrowCongr_apply] using Equiv.prod_comp σ.symm (fun j : Fin n ↦ ((ε j : ℤ) : 𝕜))
  have h2 : ∑ j : Fin n, (((Equiv.arrowCongr σ (Equiv.refl ℤˣ) ε) j : ℤ) : 𝕜) • x j =
      ∑ j : Fin n, ((ε j : ℤ) : 𝕜) • x (σ j) := by
    simpa [Equiv.arrowCongr_apply] using
      (Equiv.sum_comp σ (fun j : Fin n ↦ ((ε (σ.symm j) : ℤ) : 𝕜) • x j)).symm
  rw [h1, h2]

@[simp] theorem polarize_zero : polarize (0 : ContinuousHomogeneousPoly 𝕜 n E F) = 0 := by
  ext x; simp [polarize_apply]

theorem polarize_add (P Q : ContinuousHomogeneousPoly 𝕜 n E F) :
    polarize (P + Q) = polarize P + polarize Q := by
  ext x; simp only [polarize_apply, _root_.add_apply, ContinuousHomogeneousPoly.add_apply,
    smul_add, Finset.sum_add_distrib]

theorem polarize_smul (c : 𝕜) (P : ContinuousHomogeneousPoly 𝕜 n E F) :
    polarize (c • P) = c • polarize P := by
  ext x; simp only [polarize_apply, _root_.smul_apply, ContinuousHomogeneousPoly.smul_apply,
    Finset.smul_sum, smul_comm _ c]

theorem polarize_neg (P : ContinuousHomogeneousPoly 𝕜 n E F) : polarize (-P) = -polarize P := by
  ext x; simp only [polarize_apply, _root_.neg_apply, ContinuousHomogeneousPoly.neg_apply,
    smul_neg, Finset.sum_neg_distrib]

/-- Polarization commutes with post-composition by a continuous linear map. -/
theorem polarize_compCLM (L : F →L[𝕜] G) (P : ContinuousHomogeneousPoly 𝕜 n E F) :
    polarize (compCLM L P) = L.compContinuousMultilinearMap (polarize P) := by
  ext x; simp only [polarize_apply, compCLM_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rw [L.map_smul, _root_.map_sum]; simp only [L.map_smul]

private lemma sum_perm_symm {A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) F}
    (hsym : ∀ σ : Equiv.Perm (Fin n), A.domDomCongr σ = A) (x : Fin n → E) :
    (∑ σ : Equiv.Perm (Fin n), A.toMultilinearMap (fun i ↦ x (σ i))) = (n.factorial : 𝕜) • A x := by
  have hterm (σ : Equiv.Perm (Fin n)) : A.toMultilinearMap (fun i ↦ x (σ i)) = A x := by
    simpa [_root_.ContinuousMultilinearMap.domDomCongr_apply] using DFunLike.congr_fun (hsym σ) x
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- **Uniqueness of symmetric polarization**: any symmetric continuous `n`-multilinear map whose
diagonal equals `P` coincides with `polarize P`. -/
theorem polarize_unique {P : ContinuousHomogeneousPoly 𝕜 n E F}
    {A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) F}
    (hsym : ∀ σ : Equiv.Perm (Fin n), A.domDomCongr σ = A)
    (hdiag : ∀ x : E, A (fun _ ↦ x) = P x) : A = polarize P := by
  ext x
  have h1 := MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl A.toMultilinearMap x
  have h2 :=
    MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl (polarize P).toMultilinearMap x
  have heq : (n.factorial : 𝕜) • A x = (n.factorial : 𝕜) • polarize P x := by
    rw [← sum_perm_symm hsym x, ← sum_perm_symm (polarize_domDomCongr P) x, ← h1, ← h2]
    exact Finset.sum_congr rfl fun S _ ↦ by
      simp only [_root_.ContinuousMultilinearMap.coe_coe, hdiag, polarize_diag]
  exact smul_right_injective F (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)) heq

/-- The polynomial norm is bounded above by the operator norm of its symmetric polarization. -/
theorem norm_le_norm_polarize (P : ContinuousHomogeneousPoly 𝕜 n E F) : ‖P‖ ≤ ‖polarize P‖ := by
  conv_lhs => rw [show P = ofMultilinear (polarize P) from
    ext fun x ↦ by rw [ofMultilinear_apply, polarize_diag]]
  exact norm_ofMultilinear_le (polarize P)

/-- **Finite-difference polarization identity**:
`n! • polarize P v = ∑ F : Finset (Fin n), (-1)^(n - #F) • P (∑ j ∈ F, v j)`. -/
theorem factorial_smul_polarize (P : ContinuousHomogeneousPoly 𝕜 n E F) (v : Fin n → E) :
    (n.factorial : 𝕜) • polarize P v =
      ∑ F : Finset (Fin n), (-1 : 𝕜) ^ (n - #F) • P (∑ j ∈ F, v j) := by
  rw [← sum_perm_symm (polarize_domDomCongr P) v,
    ← MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl (polarize P).toMultilinearMap v]
  let e : Finset (Fin n) ≃ Finset (Fin n) := ⟨fun S ↦ Sᶜ, fun S ↦ Sᶜ, compl_compl, compl_compl⟩
  refine (Equiv.sum_comp e (fun S : Finset (Fin n) ↦
    (-1 : 𝕜) ^ #S • (polarize P).toMultilinearMap (fun _ ↦ ∑ i ∈ Sᶜ, v i))).symm.trans
    (Finset.sum_congr rfl fun F _ ↦ ?_)
  simp only [e, Equiv.coe_fn_mk, compl_compl, Finset.card_compl, Fintype.card_fin,
    _root_.ContinuousMultilinearMap.coe_coe, polarize_diag]

/-- **Unit-ball Lipschitz estimate (in terms of `‖polarize P‖`)**: for `x, y ∈ closedBall 0 1`,
`‖P x - P y‖ ≤ n * ‖polarize P‖ * ‖x - y‖`. -/
theorem norm_sub_le_of_mem_closedBall (P : ContinuousHomogeneousPoly 𝕜 n E F) {x y : E}
    (hx : x ∈ closedBall (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1) :
    ‖P x - P y‖ ≤ (n : ℝ) * ‖polarize P‖ * ‖x - y‖ := by
  have hdiff : P x - P y = ∑ i : Fin n,
      polarize P (fun j ↦ if j < i then x else if i = j then x - y else y) := by
    rw [← polarize_diag P x, ← polarize_diag P y]
    simpa [Finset.piecewise_univ] using (polarize P).toMultilinearMap.map_sub_map_piecewise
      (fun _ : Fin n ↦ x) (fun _ : Fin n ↦ y) Finset.univ
  have hterm (i : Fin n) :
      ‖polarize P (fun j ↦ if j < i then x else if i = j then x - y else y)‖ ≤
        ‖polarize P‖ * ‖x - y‖ := by
    refine ((polarize P).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [lt_irrefl, ↓reduceIte]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ by
        rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
        split_ifs <;> exact mem_closedBall_zero_iff.1 ‹_›)
  rw [hdiff]
  exact (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp [mul_assoc]))

/-- **Unit-ball Lipschitz estimate (in terms of `‖P‖`)**: for `x, y ∈ closedBall 0 1`,
`‖P x - P y‖ ≤ n * (n ^ n / n!) * ‖P‖ * ‖x - y‖`. -/
theorem norm_sub_le_polarConst_of_mem_closedBall (P : ContinuousHomogeneousPoly 𝕜 n E F) {x y : E}
    (hx : x ∈ closedBall (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1) :
    ‖P x - P y‖ ≤ (n : ℝ) * ((n : ℝ) ^ n / (n.factorial : ℝ)) * ‖P‖ * ‖x - y‖ := by
  refine (norm_sub_le_of_mem_closedBall P hx hy).trans ?_
  have := mul_le_mul_of_nonneg_right (norm_polarize_le P)
    (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg (x - y)))
  linarith
end PolarizationAPI
end ContinuousHomogeneousPoly

/-! ### Part 2: Canonical Arens extension of scalar continuous multilinear forms -/

namespace ContinuousMultilinearMap

open _root_.ContinuousMultilinearMap

private lemma snoc_update_castSucc {α : Type*} {r : ℕ} [DecidableEq (Fin r)]
    (v : Fin r → α) (i : Fin r) (u w : α) :
    Fin.snoc (α := fun _ : Fin (r + 1) ↦ α) (Function.update v i u) w =
      Function.update (Fin.snoc (α := fun _ : Fin (r + 1) ↦ α) v w) i.castSucc u := by
  ext k; refine Fin.lastCases (by simp [Function.update_of_ne (Fin.castSucc_ne_last i).symm])
    (fun m ↦ ?_) k
  by_cases hmi : m = i
  · subst hmi; simp
  · simp [Function.update_of_ne hmi, Function.update_of_ne (Fin.castSucc_injective r |>.ne hmi)]

private lemma init_update_last {α : Type*} {r : ℕ} [DecidableEq (Fin (r + 1))]
    (z : Fin (r + 1) → α) (w : α) :
    Fin.init (Function.update z (Fin.last r) w) = Fin.init z := by ext k; simp [Fin.init]

private lemma init_update_castSucc {α : Type*} {r : ℕ} [DecidableEq (Fin (r + 1))]
    [DecidableEq (Fin r)] (z : Fin (r + 1) → α) (j : Fin r) (w : α) :
    Fin.init (Function.update z j.castSucc w) = Function.update (Fin.init z) j w := by
  ext k; by_cases hkj : k = j
  · subst hkj; simp [Fin.init]
  · simp [Fin.init, Function.update_of_ne hkj,
      Function.update_of_ne (Fin.castSucc_injective r |>.ne hkj)]

section ArensScalar
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
private lemma snoc_eq_update_last {r : ℕ} (v : Fin r → E) (x : E) :
    Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) v x =
      Function.update (Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) v 0) (Fin.last r) x := by
  ext k; exact Fin.lastCases (by simp) (fun _ ↦ by simp) k

private lemma norm_snoc_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {r : ℕ}
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) F) (v : Fin r → E) (x : E) :
    ‖A (Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) v x)‖ ≤ (‖A‖ * ∏ i : Fin r, ‖v i‖) * ‖x‖ := by
  refine (A.le_opNorm _).trans_eq ?_
  rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring

private def curryRightCLMAux {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {r : ℕ}
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) F) (v : Fin r → E) : E →L[𝕜] F :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ A (Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) v x)
      map_add' := fun x y ↦ by
        rw [snoc_eq_update_last v (x + y), snoc_eq_update_last v x, snoc_eq_update_last v y]
        exact A.map_update_add _ (Fin.last r) x y
      map_smul' := fun c x ↦ by
        rw [snoc_eq_update_last v (c • x), snoc_eq_update_last v x, RingHom.id_apply]
        exact A.map_update_smul _ (Fin.last r) c x } (‖A‖ * ∏ i : Fin r, ‖v i‖) (norm_snoc_le A v)

private lemma norm_curryRightCLMAux_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {r : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) F) (v : Fin r → E) :
    ‖curryRightCLMAux A v‖ ≤ ‖A‖ * ∏ i : Fin r, ‖v i‖ :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg A) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (norm_snoc_le A v)

/-- Currying the last variable of a continuous `(r + 1)`-multilinear map on seminormed spaces. -/
def curryRightCLM {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {r : ℕ}
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) F) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin r ↦ E) (E →L[𝕜] F) :=
  MultilinearMap.mkContinuous
    { toFun := curryRightCLMAux A
      map_update_add' := fun v i x y ↦ ContinuousLinearMap.ext fun w ↦ by
        change A (Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) (Function.update v i (x + y)) w) =
          A (Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) (Function.update v i x) w) +
            A (Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) (Function.update v i y) w)
        rw [snoc_update_castSucc v i (x + y) w, snoc_update_castSucc v i x w,
          snoc_update_castSucc v i y w]
        exact A.map_update_add _ i.castSucc x y
      map_update_smul' := fun v i c x ↦ ContinuousLinearMap.ext fun w ↦ by
        change A (Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) (Function.update v i (c • x)) w) =
          c • A (Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) (Function.update v i x) w)
        rw [snoc_update_castSucc v i (c • x) w, snoc_update_castSucc v i x w]
        exact A.map_update_smul _ i.castSucc c x } ‖A‖ (norm_curryRightCLMAux_le A)

@[simp, grind =] theorem curryRightCLM_apply {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] {r : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) F)
    (v : Fin r → E) (x : E) :
    curryRightCLM A v x = A (Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) v x) := (rfl)

theorem norm_curryRightCLM_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {r : ℕ}
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) F) : ‖curryRightCLM A‖ ≤ ‖A‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg A) (norm_curryRightCLMAux_le A)

/-- Single bidual extension step (`r + 1 → r`): `bidualStep A z v = z (curryRightCLM A v)`. -/
def bidualStep {r : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) 𝕜)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) : ContinuousMultilinearMap 𝕜 (fun _ : Fin r ↦ E) 𝕜 :=
  z.compContinuousMultilinearMap (curryRightCLM A)

@[simp, grind =] theorem bidualStep_apply {r : ℕ}
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) 𝕜)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) (v : Fin r → E) :
    bidualStep A z v = z (curryRightCLM A v) := (rfl)

/-- Norm bound `‖bidualStep A z‖ ≤ ‖A‖ * ‖z‖`. -/
theorem norm_bidualStep_le {r : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) 𝕜)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) : ‖bidualStep A z‖ ≤ ‖A‖ * ‖z‖ :=
  opNorm_le_bound (mul_nonneg (norm_nonneg A) (norm_nonneg z)) fun v ↦
    (z.le_opNorm (curryRightCLM A v)).trans <|
      (mul_le_mul_of_nonneg_left (((curryRightCLM A).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_curryRightCLM_le A)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))) (norm_nonneg z)).trans_eq (by ring)

@[simp] theorem bidualStep_zero_left {r : ℕ} (z : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    bidualStep (0 : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) 𝕜) z = 0 := by
  ext v; simp [bidualStep_apply, show curryRightCLM (0 : E [×r + 1]→L[𝕜] 𝕜) v = 0 by ext; simp]

@[simp] theorem bidualStep_zero_right {r : ℕ}
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) 𝕜) :
    bidualStep A (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) = 0 := by ext v; simp [bidualStep_apply]

theorem bidualStep_add_left {r : ℕ} (A B : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) 𝕜)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    bidualStep (A + B) z = bidualStep A z + bidualStep B z := by
  ext v; simp [bidualStep_apply,
    show curryRightCLM (A + B) v = curryRightCLM A v + curryRightCLM B v by ext; simp]

theorem bidualStep_smul_left {r : ℕ} (c : 𝕜)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) 𝕜)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) : bidualStep (c • A) z = c • bidualStep A z := by
  ext v; simp [bidualStep_apply,
    show curryRightCLM (c • A) v = c • curryRightCLM A v by ext; simp]

theorem bidualStep_add_right {r : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) 𝕜)
    (z₁ z₂ : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    bidualStep A (z₁ + z₂) = bidualStep A z₁ + bidualStep A z₂ := by ext v; simp [bidualStep_apply]

theorem bidualStep_smul_right {r : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) 𝕜)
    (c : 𝕜) (z : StrongDual 𝕜 (StrongDual 𝕜 E)) : bidualStep A (c • z) = c • bidualStep A z := by
  ext v; simp [bidualStep_apply]

/-- On `J x`, `bidualStep A (J x) v = A (Fin.snoc v x)`. -/
theorem bidualStep_inclusionInDoubleDual {r : ℕ}
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (r + 1) ↦ E) 𝕜) (x : E) (v : Fin r → E) :
    bidualStep A (NormedSpace.inclusionInDoubleDual 𝕜 E x) v =
      A (Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) v x) := by
  rw [bidualStep_apply, NormedSpace.dual_def, curryRightCLM_apply]

private def arensExtendPack : ∀ n : ℕ,
    { F : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜 →
        ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ StrongDual 𝕜 (StrongDual 𝕜 E)) 𝕜 //
      (∀ A B, F (A + B) = F A + F B) ∧ (∀ (c : 𝕜) A, F (c • A) = c • F A) ∧ (∀ A, ‖F A‖ ≤ ‖A‖) }
  | 0 => ⟨fun A ↦ _root_.ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 ↦ _) (A ![]),
      fun _ _ ↦ by ext; simp, fun _ _ ↦ by ext; simp,
      fun A ↦ by rw [norm_constOfIsEmpty]; simpa using A.le_opNorm ![]⟩
  | n + 1 =>
    let ⟨Fn, hadd, hsmul, hnorm⟩ := arensExtendPack n
    ⟨fun A ↦ MultilinearMap.mkContinuous
      { toFun := fun z ↦ Fn (bidualStep A (z (Fin.last n))) (Fin.init z)
        map_update_add' := fun z i w₁ w₂ ↦ Fin.lastCases
          (by simp only [Function.update_self, bidualStep_add_right, init_update_last, hadd]; rfl)
          (fun j ↦ by
            classical
            simp only [Function.update_of_ne (Fin.castSucc_ne_last j).symm, init_update_castSucc]
            exact (Fn (bidualStep A (z (Fin.last n)))).map_update_add (Fin.init z) j w₁ w₂) i
        map_update_smul' := fun z i c w ↦ Fin.lastCases
          (by simp only [Function.update_self, bidualStep_smul_right, init_update_last, hsmul]; rfl)
          (fun j ↦ by
            classical
            simp only [Function.update_of_ne (Fin.castSucc_ne_last j).symm, init_update_castSucc]
            exact (Fn (bidualStep A (z (Fin.last n)))).map_update_smul (Fin.init z) j c w) i }
      ‖A‖ (fun z ↦ by
        change ‖Fn (bidualStep A (z (Fin.last n))) (Fin.init z)‖ ≤ ‖A‖ * ∏ i, ‖z i‖
        refine ((Fn (bidualStep A (z (Fin.last n)))).le_opNorm (Fin.init z)).trans ?_
        refine (mul_le_mul_of_nonneg_right ((hnorm _).trans (norm_bidualStep_le A _))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq ?_
        rw [Fin.prod_univ_castSucc]; simp [Fin.init]; ring),
      fun A B ↦ ext fun z ↦ by
        change Fn (bidualStep (A + B) (z (Fin.last n))) (Fin.init z) =
          Fn (bidualStep A (z (Fin.last n))) (Fin.init z) +
            Fn (bidualStep B (z (Fin.last n))) (Fin.init z)
        rw [bidualStep_add_left, hadd]; rfl,
      fun c A ↦ ext fun z ↦ by
        change Fn (bidualStep (c • A) (z (Fin.last n))) (Fin.init z) =
          c • Fn (bidualStep A (z (Fin.last n))) (Fin.init z)
        rw [bidualStep_smul_left, hsmul]; rfl,
      fun A ↦ MultilinearMap.mkContinuous_norm_le _ (norm_nonneg A) _⟩

/-- Canonical Arens extension of a continuous scalar `n`-linear form `A` on `E` to `E**`,
defined recursively by extending the last variable first. -/
def arensExtend {n : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ StrongDual 𝕜 (StrongDual 𝕜 E)) 𝕜 :=
  (arensExtendPack n).val A

@[simp, grind =] theorem arensExtend_zero_apply
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin 0 ↦ E) 𝕜)
    (z : Fin 0 → StrongDual 𝕜 (StrongDual 𝕜 E)) : arensExtend A z = A ![] := (rfl)

/-- Recursive evaluation law for `arensExtend` on `Fin (n + 1)`. -/
theorem arensExtend_succ_apply {n : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ E) 𝕜)
    (z : Fin (n + 1) → StrongDual 𝕜 (StrongDual 𝕜 E)) :
    arensExtend A z = arensExtend (bidualStep A (z (Fin.last n))) (Fin.init z) := (rfl)

@[simp, grind =] theorem arensExtend_apply_snoc {n : ℕ}
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ E) 𝕜)
    (z : Fin n → StrongDual 𝕜 (StrongDual 𝕜 E)) (w : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    arensExtend A (Fin.snoc (α := fun _ : Fin (n + 1) ↦ _) z w) =
      arensExtend (bidualStep A w) z := by rw [arensExtend_succ_apply, Fin.snoc_last, Fin.init_snoc]

/-- Norm contraction `‖arensExtend A‖ ≤ ‖A‖`. -/
theorem norm_arensExtend_le {n : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜) :
    ‖arensExtend A‖ ≤ ‖A‖ := (arensExtendPack n).property.2.2 A

theorem arensExtend_add {n : ℕ} (A B : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜) :
    arensExtend (A + B) = arensExtend A + arensExtend B := (arensExtendPack n).property.1 A B

theorem arensExtend_smul {n : ℕ} (c : 𝕜) (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜) :
    arensExtend (c • A) = c • arensExtend A := (arensExtendPack n).property.2.1 c A

@[simp] theorem arensExtend_zero {n : ℕ} :
    arensExtend (0 : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜) = 0 := by
  simpa using arensExtend_smul (0 : 𝕜) (0 : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜)

theorem arensExtend_neg {n : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜) :
    arensExtend (-A) = -arensExtend A := by
  ext z; simpa using DFunLike.congr_fun (arensExtend_smul (-1 : 𝕜) A) z

theorem arensExtend_sub {n : ℕ} (A B : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜) :
    arensExtend (A - B) = arensExtend A - arensExtend B := by
  rw [sub_eq_add_neg, arensExtend_add, arensExtend_neg, ← sub_eq_add_neg]

/-- `arensExtend A` extends `A` along the canonical embedding `J : E → E**`. -/
theorem arensExtend_inclusionInDoubleDual : ∀ {n : ℕ}
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜) (x : Fin n → E),
    arensExtend A (fun i ↦ NormedSpace.inclusionInDoubleDual 𝕜 E (x i)) = A x
  | 0, A, x => by rw [arensExtend_zero_apply]; congr 1; ext i; exact Fin.elim0 i
  | n + 1, A, x => by
    rw [arensExtend_succ_apply]
    change arensExtend (bidualStep A _)
      (fun i ↦ NormedSpace.inclusionInDoubleDual 𝕜 E (Fin.init x i)) = A x
    rw [arensExtend_inclusionInDoubleDual (bidualStep A _) (Fin.init x),
      bidualStep_inclusionInDoubleDual, Fin.snoc_init_self]

/-- **Norm preservation for the Arens extension**: `‖arensExtend A‖ = ‖A‖`. -/
theorem norm_arensExtend_eq {n : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜) :
    ‖arensExtend A‖ = ‖A‖ :=
  le_antisymm (norm_arensExtend_le A) <| opNorm_le_bound (norm_nonneg (arensExtend A)) fun x ↦ by
    rw [← arensExtend_inclusionInDoubleDual A x]
    exact ((arensExtend A).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        NormedSpace.double_dual_bound 𝕜 E (x i)) (norm_nonneg _))

/-- Recursive partial bidual evaluation `A_r` (`0 ≤ r ≤ n`) along a fixed `z ∈ E**`, starting from
`A_n = A` and applying `bidualStep · z` repeatedly `n - r` times. -/
def partialBidualEval : ∀ {n : ℕ} (_A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜)
    (_z : StrongDual 𝕜 (StrongDual 𝕜 E)) (r : ℕ) (_hr : r ≤ n),
    ContinuousMultilinearMap 𝕜 (fun _ : Fin r ↦ E) 𝕜
  | 0, A, _, _, hr => Nat.eq_zero_of_le_zero hr ▸ A
  | n + 1, A, z, r, hr =>
    if h : r = n + 1 then h ▸ A
    else partialBidualEval (bidualStep A z) z r (Nat.le_of_lt_succ (lt_of_le_of_ne hr h))

/-- Defining recursion equation for `partialBidualEval` at degree `n + 1`. -/
theorem partialBidualEval_eq {n : ℕ}
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (n + 1) ↦ E) 𝕜)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) (r : ℕ) (hr : r ≤ n + 1) :
    partialBidualEval A z r hr =
      if h : r = n + 1 then h ▸ A
      else partialBidualEval (bidualStep A z) z r (Nat.le_of_lt_succ (lt_of_le_of_ne hr h)) := by
  rw [partialBidualEval]

/-- At `r = n`, `partialBidualEval A z n le_rfl = A`. -/
@[simp] theorem partialBidualEval_top {n : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    partialBidualEval A z n le_rfl = A := by cases n <;> simp [partialBidualEval]

/-- One-step recursion `partialBidualEval A z r _ = bidualStep (partialBidualEval A z (r + 1) _) z`.
-/
theorem partialBidualEval_step : ∀ {n : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) {r : ℕ} (hr : r + 1 ≤ n),
    partialBidualEval A z r (Nat.le_of_succ_le hr) =
      bidualStep (partialBidualEval A z (r + 1) hr) z
  | 0, _, _, _, hr => absurd hr (Nat.not_succ_le_zero _)
  | n + 1, A, z, r, hr => by
    rw [partialBidualEval, dite_eq_right (by omega : r ≠ n + 1)]
    by_cases hrn : r + 1 = n + 1
    · obtain rfl : r = n := by omega
      rw [partialBidualEval_top, partialBidualEval_top]
    · rw [partialBidualEval, dite_eq_right hrn]
      exact partialBidualEval_step (bidualStep A z) z (Nat.le_of_lt_succ (lt_of_le_of_ne hr hrn))

/-- At `r = 0`, `partialBidualEval A z 0 _ ![] = arensExtend A (fun _ ↦ z)`. -/
theorem partialBidualEval_zero : ∀ {n : ℕ} (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)),
    partialBidualEval A z 0 (Nat.zero_le n) ![] = arensExtend A (fun _ ↦ z)
  | 0, _, _ => by simp [partialBidualEval]
  | n + 1, A, z => by
    rw [partialBidualEval, dite_eq_right (Nat.succ_ne_zero n).symm,
      partialBidualEval_zero (bidualStep A z) z, arensExtend_succ_apply]; rfl

/-- Norm bound `‖partialBidualEval A z r hr‖ ≤ ‖A‖ * ‖z‖ ^ (n - r)`. -/
theorem norm_partialBidualEval_le : ∀ {n : ℕ}
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) (r : ℕ) (hr : r ≤ n),
    ‖partialBidualEval A z r hr‖ ≤ ‖A‖ * ‖z‖ ^ (n - r)
  | 0, _, _, r, hr => by obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr; simp
  | n + 1, A, z, r, hr => by
    by_cases h : r = n + 1
    · subst h; simp
    · rw [partialBidualEval, dite_eq_right h]
      refine (norm_partialBidualEval_le (bidualStep A z) z r
        (Nat.le_of_lt_succ (lt_of_le_of_ne hr h))).trans ?_
      rw [show n + 1 - r = (n - r) + 1 by omega, pow_succ]
      exact (mul_le_mul_of_nonneg_right (norm_bidualStep_le A z)
        (pow_nonneg (norm_nonneg z) _)).trans_eq (by ring)
end ArensScalar
end ContinuousMultilinearMap

/-! ### Part 3: Davie--Gamelin norm preservation theorem -/

namespace ContinuousHomogeneousPoly

section DavieGamelin
variable {𝕜 E : Type*} {n : ℕ} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
private lemma exists_mem_closedBall_forall_norm_sub_lt
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) (hz : ‖z‖ ≤ 1)
    {ι : Type*} [Finite ι] (φ : ι → StrongDual 𝕜 E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ closedBall (0 : E) 1, ∀ i : ι, ‖z (φ i) - φ i x‖ < δ := by
  let U : Set (WeakDual 𝕜 (StrongDual 𝕜 E)) :=
    ⋂ i : ι, {w : WeakDual 𝕜 (StrongDual 𝕜 E) | ‖z (φ i) - w (φ i)‖ < δ}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_lt ((continuous_const.sub (WeakDual.continuous_eval continuous_id (φ i))).norm)
      continuous_const
  have hzU : StrongDual.toWeakDual z ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, StrongDual.toWeakDual_apply, sub_self,
      norm_zero, hδ, implies_true]
  have hz_cl : StrongDual.toWeakDual z ∈ closure (NormedSpace.inclusionInDoubleDualWeak 𝕜 E ''
      (toWeakSpace 𝕜 E '' closedBall (0 : E) 1)) := by
    rw [NormedSpace.closure_image_inclusionInDoubleDualWeak_closedBall_zero_one]
    exact (mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 E))).2 hz
  obtain ⟨w, hwU, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_closure_iff.1 hz_cl U hU hzU
  refine ⟨x, hx, fun i ↦ ?_⟩
  have hmem := Set.mem_iInter.1 hwU i
  simpa only [Set.mem_ofPred_eq, NormedSpace.inclusionInDoubleDualWeak_apply,
    LinearEquiv.symm_apply_apply, StrongDual.toWeakDual_apply, NormedSpace.dual_def] using hmem

private lemma exists_davieGamelin_seq (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) (hz : ‖z‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ N : ℕ, ∃ x : Fin N → E, (∀ k : Fin N, x k ∈ closedBall (0 : E) 1) ∧
      ∀ (k : Fin N) (r : ℕ) (hr : r + 1 ≤ n) (j : Fin r → Fin N), (∀ i : Fin r, j i < k) →
        ‖ContinuousMultilinearMap.partialBidualEval A z r (Nat.le_of_succ_le hr) (x ∘ j) -
          ContinuousMultilinearMap.partialBidualEval A z (r + 1) hr
            (Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) (x ∘ j) (x k))‖ < δ
  | 0 => ⟨Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  | N + 1 => by
    obtain ⟨x, hx_ball, hx_approx⟩ := exists_davieGamelin_seq A z hz hδ N
    let φ : (Σ r : Fin n, (Fin r.val → Fin N)) → StrongDual 𝕜 E := fun ⟨r, j⟩ ↦
      ContinuousMultilinearMap.curryRightCLM
        (ContinuousMultilinearMap.partialBidualEval A z (r.val + 1) (Nat.succ_le_of_lt r.isLt))
        (x ∘ j)
    obtain ⟨y, hy_ball, hy_approx⟩ := exists_mem_closedBall_forall_norm_sub_lt z hz φ hδ
    refine ⟨Fin.snoc (α := fun _ : Fin (N + 1) ↦ E) x y,
      fun k ↦ Fin.lastCases (by simpa using hy_ball) (fun m ↦ by simpa using hx_ball m) k,
      fun k r hr j ↦ Fin.lastCases (fun hjk ↦ ?_) (fun m hjk ↦ ?_) k⟩
    · let j' : Fin r → Fin N := fun i ↦ ⟨(j i).val, Fin.lt_def.1 (hjk i)⟩
      have hcomp : Fin.snoc (α := fun _ : Fin (N + 1) ↦ E) x y ∘ j = x ∘ j' := funext fun i ↦ by
        change Fin.snoc (α := fun _ : Fin (N + 1) ↦ E) x y (j i) = x (j' i)
        rw [show j i = (j' i).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
      rw [hcomp, Fin.snoc_last]
      simpa only [φ, ContinuousMultilinearMap.partialBidualEval_step A z hr,
        ContinuousMultilinearMap.bidualStep_apply,
        ContinuousMultilinearMap.curryRightCLM_apply] using
          hy_approx ⟨⟨r, Nat.lt_of_succ_le hr⟩, j'⟩
    · let j' : Fin r → Fin N := fun i ↦ ⟨(j i).val, (Fin.lt_def.1 (hjk i)).trans m.isLt⟩
      have hcomp : Fin.snoc (α := fun _ : Fin (N + 1) ↦ E) x y ∘ j = x ∘ j' := funext fun i ↦ by
        change Fin.snoc (α := fun _ : Fin (N + 1) ↦ E) x y (j i) = x (j' i)
        rw [show j i = (j' i).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
      rw [hcomp, Fin.snoc_castSucc]
      exact hx_approx m r hr j' fun i ↦ Fin.lt_def.2 (Fin.lt_def.1 (hjk i))

private lemma davieGamelin_telescope (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) 𝕜)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) {N : ℕ} {x : Fin N → E} {δ : ℝ} (hδ : 0 ≤ δ)
    (happrox : ∀ (k : Fin N) (r : ℕ) (hr : r + 1 ≤ n) (j : Fin r → Fin N),
      (∀ i : Fin r, j i < k) →
      ‖ContinuousMultilinearMap.partialBidualEval A z r (Nat.le_of_succ_le hr) (x ∘ j) -
        ContinuousMultilinearMap.partialBidualEval A z (r + 1) hr
          (Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) (x ∘ j) (x k))‖ < δ) :
    ∀ (r : ℕ) (hr : r ≤ n) (j : Fin r → Fin N), StrictMono j →
      ‖ContinuousMultilinearMap.partialBidualEval A z r hr (x ∘ j) -
        ContinuousMultilinearMap.arensExtend A (fun _ ↦ z)‖ ≤ (r : ℝ) * δ
  | 0, _, j, _ => by
    rw [show x ∘ j = ![] from funext fun i ↦ Fin.elim0 i,
      ContinuousMultilinearMap.partialBidualEval_zero]; simp
  | r + 1, hr, j, hj => by
    have h1 := happrox (j (Fin.last r)) r hr (Fin.init j) fun i ↦ hj (Fin.castSucc_lt_last i)
    have h2 := davieGamelin_telescope A z hδ happrox r (Nat.le_of_succ_le hr) (Fin.init j)
      (fun _ _ hab ↦ hj (Fin.castSucc_lt_castSucc_iff.2 hab))
    rw [show Fin.snoc (α := fun _ : Fin (r + 1) ↦ E) (x ∘ Fin.init j) (x (j (Fin.last r))) = x ∘ j
      from funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.init]) i] at h1
    have htri :
        ‖ContinuousMultilinearMap.partialBidualEval A z (r + 1) hr (x ∘ j) -
          ContinuousMultilinearMap.arensExtend A (fun _ ↦ z)‖ ≤
        ‖ContinuousMultilinearMap.partialBidualEval A z r
            (Nat.le_of_succ_le hr) (x ∘ Fin.init j) -
          ContinuousMultilinearMap.partialBidualEval A z (r + 1) hr (x ∘ j)‖ +
        ‖ContinuousMultilinearMap.partialBidualEval A z r
            (Nat.le_of_succ_le hr) (x ∘ Fin.init j) -
          ContinuousMultilinearMap.arensExtend A (fun _ ↦ z)‖ := by
      rw [norm_sub_rev (ContinuousMultilinearMap.partialBidualEval A z r _ _)]
      simpa only [sub_add_sub_cancel] using norm_add_le
        (ContinuousMultilinearMap.partialBidualEval A z (r + 1) hr (x ∘ j) -
          ContinuousMultilinearMap.partialBidualEval A z r
            (Nat.le_of_succ_le hr) (x ∘ Fin.init j))
        (ContinuousMultilinearMap.partialBidualEval A z r
            (Nat.le_of_succ_le hr) (x ∘ Fin.init j) -
          ContinuousMultilinearMap.arensExtend A (fun _ ↦ z))
    push_cast; linarith

private lemma tendsto_descFactorial_div_pow (n : ℕ) :
    Tendsto (fun N : ℕ ↦ (N.descFactorial n : ℝ) / (N : ℝ) ^ n) atTop (𝓝 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hfac : ∀ᶠ N : ℕ in atTop, ((N.descFactorial (k + 1) : ℝ) / (N : ℝ) ^ (k + 1)) =
        (1 - (k : ℝ) / (N : ℝ)) * ((N.descFactorial k : ℝ) / (N : ℝ) ^ k) := by
      filter_upwards [Filter.eventually_ge_atTop (k + 1)] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ N), pow_succ]
      field_simp [hN0]
    exact Filter.Tendsto.congr' (hfac.mono fun _ h ↦ h.symm)
      (by simpa using (tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul ih)

private lemma card_injective_fin (n N : ℕ)
    [DecidablePred (Function.Injective (α := Fin n) (β := Fin N))] :
    #(Finset.univ.filter fun j : Fin n → Fin N ↦ Function.Injective j) = N.descFactorial n := by
  rw [show #(Finset.univ.filter fun j : Fin n → Fin N ↦ Function.Injective j) =
      Fintype.card (Fin n ↪ Fin N) from
    Finset.card_bij (fun f hf ↦ ⟨f, (Finset.mem_filter.1 hf).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg DFunLike.coe h)
      (fun e _ ↦ ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, e.injective⟩, rfl⟩),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- **Davie--Gamelin Norm Preservation Theorem** (Davie--Gamelin 1989, Theorems 1 & 3):
for every continuous `n`-homogeneous polynomial `P : E → 𝕜` over `ℝ` or `ℂ` and every
`z ∈ closedBall (0 : E**) 1`,
`‖ContinuousMultilinearMap.arensExtend (polarize P) (fun _ ↦ z)‖ ≤ ‖P‖`. -/
theorem norm_arensExtend_polarize_diag_le (P : ContinuousHomogeneousPoly 𝕜 n E 𝕜)
    {z : StrongDual 𝕜 (StrongDual 𝕜 E)} (hz : ‖z‖ ≤ 1) :
    ‖ContinuousMultilinearMap.arensExtend (polarize P) (fun _ ↦ z)‖ ≤ ‖P‖ := by
  set A := polarize P; set c : 𝕜 := ContinuousMultilinearMap.arensExtend A (fun _ ↦ z)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / (2 * ((n : ℝ) + 1)); have hδ : 0 < δ := by positivity
  have hlim : Tendsto (fun N : ℕ ↦
      ((1 : ℝ) - (N.descFactorial n : ℝ) / (N : ℝ) ^ n) * (‖A‖ + ‖c‖)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_descFactorial_div_pow n)).mul_const (‖A‖ + ‖c‖)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (by positivity)
  set N : ℕ := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  have htail_lt : ((1 : ℝ) - (N.descFactorial n : ℝ) / (N : ℝ) ^ n) * (‖A‖ + ‖c‖) < ε / 2 := by
    have hdist := hN₀ N (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hdist; exact (le_abs_self _).trans_lt hdist
  obtain ⟨x, hx_ball, hx_approx⟩ := exists_davieGamelin_seq A z hz hδ N
  let α : 𝕜 := (((N : ℝ)⁻¹ : ℝ) : 𝕜)
  have hα_norm : ‖α‖ = (N : ℝ)⁻¹ := by rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hN_real)]
  let u : E := α • ∑ k : Fin N, x k
  have hu_ball : ‖u‖ ≤ 1 := by
    rw [norm_smul, hα_norm]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ mem_closedBall_zero_iff.1 (hx_ball k)).trans_eq (by simp)))
      (inv_nonneg.2 hN_real.le)).trans_eq (inv_mul_cancel₀ hN_real.ne')
  have hPu : ‖P u‖ ≤ ‖P‖ := (P.le_norm_mul_pow u).trans
    (mul_le_of_le_one_right (norm_nonneg P) (pow_le_one₀ (norm_nonneg u) hu_ball))
  have hdiff_eq : P u - c = (α ^ n) • ∑ j : Fin n → Fin N, (A (x ∘ j) - c) := by
    have hPu_expand : P u = (α ^ n) • ∑ j : Fin n → Fin N, A (x ∘ j) := by
      rw [P.map_smul, ← polarize_diag P]; congr 1
      simpa [Fintype.piFinset_univ, Function.comp_def] using
        A.toMultilinearMap.map_sum_finset (fun (_ : Fin n) (k : Fin N) ↦ x k)
          (fun _ : Fin n ↦ Finset.univ)
    rw [hPu_expand, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
      show α = (N : 𝕜)⁻¹ by simp [α], Nat.cast_pow, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hN_pos.ne')), one_smul]
  have hterm_inj (j : Fin n → Fin N) (hinj : Function.Injective j) :
      ‖A (x ∘ j) - c‖ ≤ (n : ℝ) * δ := by
    let σ : Equiv.Perm (Fin n) := Tuple.sort j
    rw [show A (x ∘ j) = A (x ∘ (j ∘ σ)) by
      simpa [A, _root_.ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def] using
        (DFunLike.congr_fun (polarize_domDomCongr P σ) (x ∘ j)).symm]
    simpa [ContinuousMultilinearMap.partialBidualEval_top] using
      davieGamelin_telescope A z hδ.le hx_approx n le_rfl (j ∘ σ)
        ((Tuple.monotone_sort j).strictMono_of_injective (hinj.comp σ.injective))
  have hterm_any (j : Fin n → Fin N) : ‖A (x ∘ j) - c‖ ≤ ‖A‖ + ‖c‖ :=
    (norm_sub_le _ _).trans (add_le_add ((A.le_opNorm (x ∘ j)).trans (mul_le_of_le_one_right
      (norm_nonneg A) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        mem_closedBall_zero_iff.1 (hx_ball (j i))))) le_rfl)
  classical
  have hinj_card := card_injective_fin n N
  have hdesc_le : N.descFactorial n ≤ N ^ n := by
    rw [← hinj_card]; exact (Finset.card_le_univ _).trans_eq (by simp)
  have hcompl_card : #(Finset.univ.filter fun j : Fin n → Fin N ↦ ¬Function.Injective j) =
      N ^ n - N.descFactorial n := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Fin N))) (p := Function.Injective)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hinj_card] at htot
    omega
  have hsum_bd : ‖∑ j : Fin n → Fin N, (A (x ∘ j) - c)‖ ≤
      (N.descFactorial n : ℝ) * ((n : ℝ) * δ) +
        ((N : ℝ) ^ n - (N.descFactorial n : ℝ)) * (‖A‖ + ‖c‖) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun j hj ↦ hterm_inj j (Finset.mem_filter.1 hj).2).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, hinj_card]))
    · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm_any j).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hcompl_card, Nat.cast_sub hdesc_le, Nat.cast_pow]))
  have hdiff_le : ‖P u - c‖ ≤ (n : ℝ) * δ +
      ((1 : ℝ) - (N.descFactorial n : ℝ) / (N : ℝ) ^ n) * (‖A‖ + ‖c‖) := by
    rw [hdiff_eq, norm_smul, norm_pow, hα_norm, inv_pow]
    refine (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans ?_
    have hNpow : (0 : ℝ) < (N : ℝ) ^ n := pow_pos hN_real n
    have h1' : ((N : ℝ) ^ n)⁻¹ * ((N.descFactorial n : ℝ) * ((n : ℝ) * δ)) ≤ (n : ℝ) * δ := by
      rw [show ((N : ℝ) ^ n)⁻¹ * ((N.descFactorial n : ℝ) * ((n : ℝ) * δ)) =
        ((N.descFactorial n : ℝ) / (N : ℝ) ^ n) * ((n : ℝ) * δ) by ring]
      exact mul_le_of_le_one_left (by positivity)
        ((div_le_one hNpow).2 (by exact_mod_cast hdesc_le))
    have h2' : ((N : ℝ) ^ n)⁻¹ * (((N : ℝ) ^ n - (N.descFactorial n : ℝ)) * (‖A‖ + ‖c‖)) =
        ((1 : ℝ) - (N.descFactorial n : ℝ) / (N : ℝ) ^ n) * (‖A‖ + ‖c‖) := by
      field_simp [hNpow.ne']
    rw [mul_add, h2']; linarith
  have hnδ : (n : ℝ) * δ ≤ ε / 2 := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show (n : ℝ) * δ = ((n : ℝ) / ((n : ℝ) + 1)) * (ε / 2) by
      dsimp [δ]; field_simp [hpos.ne']]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hpos).2 (by linarith))
  have hc_le : ‖c‖ ≤ ‖P u‖ + ‖P u - c‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (P u) (P u - c)
  linarith
end DavieGamelin

/-! ### Part 4: Scalar and vector-valued Aron--Berner extensions -/

section AronBernerScalar
variable {𝕜 E : Type*} {n : ℕ} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- The scalar Aron--Berner extension `P̃ : E** → 𝕜` of `P : E → 𝕜`, defined as the diagonal of
`arensExtend (polarize P)`. -/
def aronBernerScalar (P : ContinuousHomogeneousPoly 𝕜 n E 𝕜) :
    ContinuousHomogeneousPoly 𝕜 n (StrongDual 𝕜 (StrongDual 𝕜 E)) 𝕜 :=
  ofMultilinear (ContinuousMultilinearMap.arensExtend (polarize P))

@[simp, grind =] theorem aronBernerScalar_apply (P : ContinuousHomogeneousPoly 𝕜 n E 𝕜)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    aronBernerScalar P z = ContinuousMultilinearMap.arensExtend (polarize P) (fun _ ↦ z) := by
  rw [aronBernerScalar, ofMultilinear_apply]

/-- `aronBernerScalar P` extends `P` along `J : E → E**`. -/
theorem aronBernerScalar_inclusionInDoubleDual
    (P : ContinuousHomogeneousPoly 𝕜 n E 𝕜) (x : E) :
    aronBernerScalar P (NormedSpace.inclusionInDoubleDual 𝕜 E x) = P x := by
  rw [aronBernerScalar_apply,
    ContinuousMultilinearMap.arensExtend_inclusionInDoubleDual (polarize P) (fun _ ↦ x),
    polarize_diag]

@[simp] theorem aronBernerScalar_zero :
    aronBernerScalar (0 : ContinuousHomogeneousPoly 𝕜 n E 𝕜) = 0 := ext fun _ ↦ by simp

theorem aronBernerScalar_add (P Q : ContinuousHomogeneousPoly 𝕜 n E 𝕜) :
    aronBernerScalar (P + Q) = aronBernerScalar P + aronBernerScalar Q := ext fun z ↦ by
  rw [aronBernerScalar_apply, ContinuousHomogeneousPoly.add_apply,
    aronBernerScalar_apply, aronBernerScalar_apply, polarize_add,
    ContinuousMultilinearMap.arensExtend_add, _root_.add_apply]

theorem aronBernerScalar_smul (c : 𝕜) (P : ContinuousHomogeneousPoly 𝕜 n E 𝕜) :
    aronBernerScalar (c • P) = c • aronBernerScalar P := ext fun z ↦ by
  rw [aronBernerScalar_apply, ContinuousHomogeneousPoly.smul_apply,
    aronBernerScalar_apply, polarize_smul, ContinuousMultilinearMap.arensExtend_smul,
    _root_.smul_apply]

theorem aronBernerScalar_neg (P : ContinuousHomogeneousPoly 𝕜 n E 𝕜) :
    aronBernerScalar (-P) = -aronBernerScalar P := ext fun z ↦ by
  rw [aronBernerScalar_apply, ContinuousHomogeneousPoly.neg_apply,
    aronBernerScalar_apply, polarize_neg, ContinuousMultilinearMap.arensExtend_neg,
    _root_.neg_apply]

theorem aronBernerScalar_sub (P Q : ContinuousHomogeneousPoly 𝕜 n E 𝕜) :
    aronBernerScalar (P - Q) = aronBernerScalar P - aronBernerScalar Q := ext fun z ↦ by
  rw [aronBernerScalar_apply, ContinuousHomogeneousPoly.sub_apply,
    aronBernerScalar_apply, aronBernerScalar_apply, polarize_sub,
    ContinuousMultilinearMap.arensExtend_sub, _root_.sub_apply]

/-- **Davie--Gamelin isometry for scalar Aron--Berner extensions**: `‖aronBernerScalar P‖ = ‖P‖`. -/
theorem norm_aronBernerScalar (P : ContinuousHomogeneousPoly 𝕜 n E 𝕜) :
    ‖aronBernerScalar P‖ = ‖P‖ := by
  refine le_antisymm ?_ ((norm_le_iff (norm_nonneg (aronBernerScalar P))).2 fun x ↦ ?_)
  · rw [norm_eq_sSup_closedBall]
    refine csSup_le ⟨‖aronBernerScalar P 0‖, 0,
      (mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 E))).2 (by simp), rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [aronBernerScalar_apply]
    exact norm_arensExtend_polarize_diag_le P
      ((mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 E))).1 hz)
  · rw [← aronBernerScalar_inclusionInDoubleDual P x]
    exact ((aronBernerScalar P).le_norm_mul_pow _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (NormedSpace.double_dual_bound 𝕜 E x) n) (norm_nonneg _))
end AronBernerScalar
end ContinuousHomogeneousPoly

namespace ContinuousMultilinearMap

open _root_.ContinuousMultilinearMap

section ArensVector
variable {𝕜 E F : Type*} {n : ℕ} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
private lemma norm_arensComp_le (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) F)
    (z : Fin n → StrongDual 𝕜 (StrongDual 𝕜 E)) (φ : StrongDual 𝕜 F) :
    ‖arensExtend (φ.compContinuousMultilinearMap A) z‖ ≤ (‖A‖ * ∏ i : Fin n, ‖z i‖) * ‖φ‖ :=
  ((arensExtend (φ.compContinuousMultilinearMap A)).le_opNorm z).trans <|
    (mul_le_mul_of_nonneg_right
      ((norm_arensExtend_le _).trans (φ.norm_compContinuousMultilinearMap_le A))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (by ring)

private def arensExtendVecAux (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) F)
    (z : Fin n → StrongDual 𝕜 (StrongDual 𝕜 E)) : StrongDual 𝕜 (StrongDual 𝕜 F) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ arensExtend (φ.compContinuousMultilinearMap A) z
      map_add' := fun φ₁ φ₂ ↦ by
        rw [show (φ₁ + φ₂).compContinuousMultilinearMap A =
          φ₁.compContinuousMultilinearMap A + φ₂.compContinuousMultilinearMap A by ext; simp,
          arensExtend_add]; rfl
      map_smul' := fun c φ ↦ by
        rw [show (c • φ).compContinuousMultilinearMap A =
          c • φ.compContinuousMultilinearMap A by ext; simp, arensExtend_smul]; rfl }
    (‖A‖ * ∏ i : Fin n, ‖z i‖) (norm_arensComp_le A z)

private lemma norm_arensExtendVecAux_le (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) F)
    (z : Fin n → StrongDual 𝕜 (StrongDual 𝕜 E)) :
    ‖arensExtendVecAux A z‖ ≤ ‖A‖ * ∏ i : Fin n, ‖z i‖ :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg A) (prod_nonneg fun _ _ ↦ norm_nonneg _)) (norm_arensComp_le A z)

/-- Canonical Arens extension of a vector-valued continuous `n`-linear map `A : E^n → F` to
`(E**)^n → F**`, defined by `arensExtendVec A z y* = arensExtend (y* ∘ A) z`. -/
def arensExtendVec (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) F) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ StrongDual 𝕜 (StrongDual 𝕜 E))
      (StrongDual 𝕜 (StrongDual 𝕜 F)) :=
  MultilinearMap.mkContinuous
    { toFun := arensExtendVecAux A
      map_update_add' := fun z i w₁ w₂ ↦ ContinuousLinearMap.ext fun φ ↦
        (arensExtend (φ.compContinuousMultilinearMap A)).map_update_add z i w₁ w₂
      map_update_smul' := fun z i c w ↦ ContinuousLinearMap.ext fun φ ↦
        (arensExtend (φ.compContinuousMultilinearMap A)).map_update_smul z i c w }
    ‖A‖ (norm_arensExtendVecAux_le A)

@[simp, grind =] theorem arensExtendVec_apply_apply (A : E [×n]→L[𝕜] F)
    (z : Fin n → StrongDual 𝕜 (StrongDual 𝕜 E)) (φ : StrongDual 𝕜 F) :
    arensExtendVec A z φ = arensExtend (φ.compContinuousMultilinearMap A) z := (rfl)

/-- Norm bound `‖arensExtendVec A‖ ≤ ‖A‖`. -/
theorem norm_arensExtendVec_le (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) F) :
    ‖arensExtendVec A‖ ≤ ‖A‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg A) (norm_arensExtendVecAux_le A)
end ArensVector
end ContinuousMultilinearMap

namespace ContinuousHomogeneousPoly

section AronBernerVector
variable {𝕜 E F : Type*} {n : ℕ} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- The vector-valued Aron--Berner extension `P̃ : E** → F**` of `P : E → F`, satisfying
`aronBerner P z y* = aronBernerScalar (compCLM y* P) z`. -/
def aronBerner (P : ContinuousHomogeneousPoly 𝕜 n E F) :
    ContinuousHomogeneousPoly 𝕜 n (StrongDual 𝕜 (StrongDual 𝕜 E))
      (StrongDual 𝕜 (StrongDual 𝕜 F)) :=
  ofMultilinear (ContinuousMultilinearMap.arensExtendVec (polarize P))

@[simp, grind =] theorem aronBerner_apply_apply (P : ContinuousHomogeneousPoly 𝕜 n E F)
    (z : StrongDual 𝕜 (StrongDual 𝕜 E)) (φ : StrongDual 𝕜 F) :
    aronBerner P z φ = aronBernerScalar (compCLM φ P) z := by
  rw [aronBerner, ofMultilinear_apply, ContinuousMultilinearMap.arensExtendVec_apply_apply,
    aronBernerScalar_apply, polarize_compCLM]

/-- `aronBerner P` extends `P` along the canonical bidual embeddings `J_E` and `J_F`. -/
theorem aronBerner_inclusionInDoubleDual (P : ContinuousHomogeneousPoly 𝕜 n E F) (x : E) :
    aronBerner P (NormedSpace.inclusionInDoubleDual 𝕜 E x) =
      NormedSpace.inclusionInDoubleDual 𝕜 F (P x) := by
  ext φ; rw [aronBerner_apply_apply, aronBernerScalar_inclusionInDoubleDual, compCLM_apply,
    NormedSpace.dual_def]

@[simp] theorem aronBerner_zero : aronBerner (0 : ContinuousHomogeneousPoly 𝕜 n E F) = 0 :=
  ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp

theorem aronBerner_add (P Q : ContinuousHomogeneousPoly 𝕜 n E F) :
    aronBerner (P + Q) = aronBerner P + aronBerner Q :=
  ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [aronBerner_apply_apply, aronBernerScalar_add]

theorem aronBerner_smul (c : 𝕜) (P : ContinuousHomogeneousPoly 𝕜 n E F) :
    aronBerner (c • P) = c • aronBerner P :=
  ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [aronBernerScalar_smul]

theorem aronBerner_neg (P : ContinuousHomogeneousPoly 𝕜 n E F) :
    aronBerner (-P) = -aronBerner P := ext fun z ↦ ContinuousLinearMap.ext fun φ ↦ by
  rw [ContinuousHomogeneousPoly.neg_apply, _root_.neg_apply, aronBerner_apply_apply,
    show compCLM φ (-P) = -(compCLM φ P) from ext fun _ ↦ by simp,
    aronBernerScalar_neg, ContinuousHomogeneousPoly.neg_apply, aronBerner_apply_apply]

theorem aronBerner_sub (P Q : ContinuousHomogeneousPoly 𝕜 n E F) :
    aronBerner (P - Q) = aronBerner P - aronBerner Q :=
  ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [aronBernerScalar_sub]

/-- **Vector-valued Aron--Berner norm preservation**: `‖aronBerner P‖ = ‖P‖`. -/
theorem norm_aronBerner (P : ContinuousHomogeneousPoly 𝕜 n E F) : ‖aronBerner P‖ = ‖P‖ := by
  refine le_antisymm ((norm_le_iff (norm_nonneg P)).2 fun z ↦ ?_)
    ((norm_le_iff (norm_nonneg (aronBerner P))).2 fun x ↦ ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg P)
      (pow_nonneg (norm_nonneg z) n)) fun φ ↦ ?_
    rw [aronBerner_apply_apply]
    refine ((aronBernerScalar (compCLM φ P)).le_norm_mul_pow z).trans ?_
    rw [norm_aronBernerScalar]
    exact (mul_le_mul_of_nonneg_right (norm_compCLM_le φ P)
      (pow_nonneg (norm_nonneg z) n)).trans_eq (by ring)
  · rw [← (NormedSpace.inclusionInDoubleDualLi (E := F) 𝕜).norm_map (P x)]
    change ‖NormedSpace.inclusionInDoubleDual 𝕜 F (P x)‖ ≤ _
    rw [← aronBerner_inclusionInDoubleDual P x]
    exact ((aronBerner P).le_norm_mul_pow _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (NormedSpace.double_dual_bound 𝕜 E x) n) (norm_nonneg _))

/-- The vector-valued Aron--Berner extension as a linear isometry. -/
def aronBernerLinearIsometry : ContinuousHomogeneousPoly 𝕜 n E F →ₗᵢ[𝕜]
    ContinuousHomogeneousPoly 𝕜 n (StrongDual 𝕜 (StrongDual 𝕜 E))
      (StrongDual 𝕜 (StrongDual 𝕜 F)) :=
  ⟨⟨⟨aronBerner, aronBerner_add⟩, aronBerner_smul⟩, norm_aronBerner⟩

@[simp, grind =] theorem aronBernerLinearIsometry_apply (P : ContinuousHomogeneousPoly 𝕜 n E F) :
    aronBernerLinearIsometry P = aronBerner P := (rfl)

/-- In degree `1`, `aronBerner (ofCLM T)` coincides with `T** = precomp 𝕜 (precomp 𝕜 T)`. -/
theorem aronBerner_ofCLM_apply (T : E →L[𝕜] F) (z : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    aronBerner (ofCLM T) z =
      ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T) z := by
  ext φ; rw [aronBerner_apply_apply, aronBernerScalar_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
  have hpol : polarize (compCLM φ (ofCLM T)) =
      _root_.ContinuousMultilinearMap.ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) (φ.comp T) :=
    (polarize_unique (fun _ ↦ _root_.ContinuousMultilinearMap.ext fun v ↦ congrArg _
      (funext fun _ ↦ congrArg v (Subsingleton.elim _ _))) (fun _ ↦ by simp)).symm
  rw [hpol]
  change ContinuousMultilinearMap.arensExtend
      (_root_.ContinuousMultilinearMap.ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) (φ.comp T))
      (fun _ ↦ z) = z (φ.comp T)
  rw [ContinuousMultilinearMap.arensExtend_succ_apply,
    ContinuousMultilinearMap.arensExtend_zero_apply, ContinuousMultilinearMap.bidualStep_apply]
  exact congrArg z (ContinuousLinearMap.ext fun _ ↦ by
    simp [ContinuousMultilinearMap.curryRightCLM_apply])
end AronBernerVector

/-! ### Part 5: Norm-attaining homogeneous polynomials and `[Nontrivial]` witnesses -/

section NormAttaining
variable {𝕜 E F : Type*} {n : ℕ} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- A continuous `n`-homogeneous polynomial `P : E → F` is *norm-attaining* on `closedBall 0 1`. -/
def IsNormAttaining (P : ContinuousHomogeneousPoly 𝕜 n E F) : Prop :=
  ∃ x ∈ closedBall (0 : E) 1, ‖P x‖ = ‖P‖

/-- Definitional characterization of `IsNormAttaining`. -/
theorem isNormAttaining_def (P : ContinuousHomogeneousPoly 𝕜 n E F) :
    IsNormAttaining P ↔ ∃ x ∈ closedBall (0 : E) 1, ‖P x‖ = ‖P‖ := Iff.rfl

@[grind =] theorem isNormAttaining_iff (P : ContinuousHomogeneousPoly 𝕜 n E F) :
    IsNormAttaining P ↔ ∃ x : E, ‖x‖ ≤ 1 ∧ ‖P x‖ = ‖P‖ := by simp [isNormAttaining_def]

/-- The zero polynomial attains its norm (at `0`). -/
@[simp] theorem isNormAttaining_zero : IsNormAttaining (0 : ContinuousHomogeneousPoly 𝕜 n E F) :=
  ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩

/-- Scalar multiples of norm-attaining polynomials are norm-attaining. -/
theorem IsNormAttaining.smul (c : 𝕜) {P : ContinuousHomogeneousPoly 𝕜 n E F}
    (hP : IsNormAttaining P) : IsNormAttaining (c • P) :=
  let ⟨x, hx, hnorm⟩ := hP; ⟨x, hx, by simp [norm_smul, hnorm]⟩

/-- Positive `[Nontrivial]` witness: on `ℝ`, `P(x) = x ^ 2` attains its norm `1` at `x = 1`. -/
theorem exists_isNormAttaining_quadraticReal :
    ∃ P : ContinuousHomogeneousPoly ℝ 2 ℝ ℝ, ‖P‖ = 1 ∧ IsNormAttaining P :=
  ⟨ofFunctional 2 (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ), by simp [norm_ofFunctional],
    (1 : ℝ), by rw [mem_closedBall_zero_iff, norm_one], by simp [norm_ofFunctional]⟩

/-- Negative `[Nontrivial]` witness: on `ℓ¹(ℕ, ℝ)`, `x ↦ ∑' k, ((k + 1) / (k + 2)) * x k` as a
degree-`1` polynomial has norm `1` and does not attain its norm on `closedBall 0 1`. -/
theorem exists_not_isNormAttaining_lpOne :
    ∃ P : ContinuousHomogeneousPoly ℝ 1 (lp (fun _ : ℕ ↦ ℝ) 1) ℝ,
      ‖P‖ = 1 ∧ ¬IsNormAttaining P := by
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)
  have ha0 (k : ℕ) : 0 ≤ a k := by positivity
  have ha1 (k : ℕ) : a k < 1 := by dsimp [a]; rw [div_lt_one (by positivity)]; linarith
  have hsum_x (x : lp (fun _ : ℕ ↦ ℝ) 1) : Summable (fun k ↦ ‖x k‖) := by
    simpa [ENNReal.toReal_one, Real.rpow_one] using
      (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  have hnorm_x (x : lp (fun _ : ℕ ↦ ℝ) 1) : ‖x‖ = ∑' k, ‖x k‖ := by
    rw [lp.norm_eq_tsum_rpow (by simp)]; simp
  have hterm_le (x : lp (fun _ : ℕ ↦ ℝ) 1) (k : ℕ) : ‖a k * x k‖ ≤ ‖x k‖ := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ha0 k)]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha1 k).le
  have hsum_ax (x : lp (fun _ : ℕ ↦ ℝ) 1) : Summable (fun k ↦ a k * x k) :=
    (hsum_x x).of_norm_bounded (hterm_le x)
  have hbound (x : lp (fun _ : ℕ ↦ ℝ) 1) : ‖∑' k, a k * x k‖ ≤ 1 * ‖x‖ := by
    rw [one_mul, hnorm_x x]
    exact (norm_tsum_le_tsum_norm (hsum_ax x).norm).trans <|
      (hsum_ax x).norm.tsum_le_tsum (hterm_le x) (hsum_x x)
  let φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' k, a k * x k
      map_add' := fun x y ↦ by simpa [mul_add] using (hsum_ax x).tsum_add (hsum_ax y)
      map_smul' := fun c x ↦ by
        simpa [mul_left_comm] using tsum_mul_left (a := c) (f := fun k ↦ a k * x k) } 1 hbound
  have hφ_norm : ‖φ‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one hbound)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    let ek : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single (E := fun _ : ℕ ↦ ℝ) 1 k 1
    have hsingle : φ ek = a k := by
      change ∑' j, a j * ek j = a k
      rw [tsum_eq_single k (fun j hjk ↦ by simp [ek, Pi.single_eq_of_ne hjk])]; simp [ek]
    have h1 : a k ≤ ‖φ‖ := by
      have h := φ.le_opNorm ek
      rw [hsingle, show ‖ek‖ = 1 by simp [ek], mul_one, Real.norm_eq_abs, abs_of_nonneg (ha0 k)]
        at h; exact h
    have : 1 < ε * (k : ℝ) := by have := (div_lt_iff₀ hε).1 hk; linarith
    have : 1 - ε < a k := by dsimp [a]; rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  refine ⟨ofCLM φ, by rw [norm_ofCLM, hφ_norm], fun ⟨x, hx, hnorm⟩ ↦ ?_⟩
  rw [norm_ofCLM, hφ_norm, ofCLM_apply] at hnorm
  have hx_le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    rw [h0, ContinuousLinearMap.map_zero, norm_zero] at hnorm; norm_num at hnorm
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, x k₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx_ne (lp.ext (funext hall))
  have hstrict : ∑' k, ‖a k * x k‖ < ∑' k, ‖x k‖ :=
    (hsum_ax x).norm.tsum_lt_tsum (i := k₀) (hterm_le x) (by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ha0 k₀)]
      exact mul_lt_of_lt_one_left (norm_pos_iff.2 hk₀) (ha1 k₀)) (hsum_x x)
  have hφx : ‖φ x‖ ≤ ∑' k, ‖a k * x k‖ := norm_tsum_le_tsum_norm (hsum_ax x).norm
  have := hnorm_x x; linarith
end NormAttaining
end ContinuousHomogeneousPoly
end PaperLib

end
