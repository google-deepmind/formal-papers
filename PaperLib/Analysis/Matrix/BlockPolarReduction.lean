module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Data.Matrix.Block

import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Polar.Unitary
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Block Matrix Padding, Unitary Polar Reduction, and Power-Trace Continuity

For finite matrices over `[RCLike 𝕜]`, this module collects the reusable structural reductions
for `2 × 2` positive semidefinite block matrices `fromBlocks P Q Qᴴ R`:

1. **Block-diagonal CFC, trace, and Loewner compression**:
   - `PaperLib.Matrix.trace_fromBlocks`, `PaperLib.Matrix.PosSemidef.schattenNorm_rpow_eq_re_trace`,
     `PaperLib.Matrix.PosSemidef.fromBlocks_diag`, `PaperLib.Matrix.cfc_fromBlocks_diag`,
     `PaperLib.Matrix.fromBlocks_diag_rpow`.
   - `PaperLib.Matrix.PosSemidef.two_smul_le_add_of_fromBlocks`: `(2 : ℝ) • Q ≤ P + R` for
     Hermitian `Q`.
2. **Schatten embeddings, zero-padding, and unitary polar reduction**:
   - `PaperLib.Matrix.schattenNorm_fromBlocks_topLeft`,
     `PaperLib.Matrix.schattenNorm_fromBlocks_topRight`,
     `PaperLib.Matrix.schattenNorm_fromBlocks_botRight`,
     `PaperLib.Matrix.schattenNorm_fromBlocks_pad`.
   - `PaperLib.Matrix.PosSemidef.fromBlocks_pad`,
     `PaperLib.Matrix.PosSemidef.exists_polar_reduction_fromBlocks`.
3. **Positive-definite perturbations, segments, and power-trace continuity**:
   - `PaperLib.Matrix.posSemidef_fromBlocks_one_one`,
     `PaperLib.Matrix.PosDef.fromBlocks_two_one_one_two`,
     `PaperLib.Matrix.PosSemidef.fromBlocks_add_two_smul_one_posDef`,
     `PaperLib.Matrix.PosDef.fromBlocks_smul_offDiag`.
   - `PaperLib.Matrix.PosSemidef.tendsto_re_trace_rpow_add_smul`,
     `PaperLib.Matrix.continuous_schattenNorm_rpow`,
     `PaperLib.Matrix.tendsto_schattenNorm_rpow_left`.

## Main results

- `PaperLib.Matrix.PosSemidef.fromBlocks_pad`,
  `PaperLib.Matrix.PosSemidef.exists_polar_reduction_fromBlocks`
- `PaperLib.Matrix.PosSemidef.fromBlocks_add_two_smul_one_posDef`,
  `PaperLib.Matrix.PosDef.fromBlocks_smul_offDiag`
- `PaperLib.Matrix.PosSemidef.tendsto_re_trace_rpow_add_smul`,
  `PaperLib.Matrix.tendsto_schattenNorm_rpow_left`

## References

* K. M. R. Audenaert, *A norm compression inequality for block partitioned positive semidefinite
  matrices*, Linear Algebra Appl. 413(1):155–176, 2006.
* R. Bhatia, *Matrix Analysis*, Springer, 1997.

All proofs use standard Lean axioms.
* Xing Li, Bin Zhou, *A negative exponent range for Audenaert's complementary McCarthy trace
  inequality*, arXiv:2608.20937 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology _root_.Matrix
open scoped InnerProductSpace ComplexOrder Matrix MatrixOrder

namespace PaperLib.Matrix

/-! ### Block Trace, Diagonal CFC, and Loewner Order -/

section BlockDiagAndLoewner

/-- Trace additivity for `2 × 2` block matrices. -/
theorem trace_fromBlocks {R m n : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- For positive semidefinite `A`, `schattenNorm p A ^ p = RCLike.re (A ^ p).trace`. -/
theorem PosSemidef.schattenNorm_rpow_eq_re_trace {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p) :
    schattenNorm p A ^ p = RCLike.re (A ^ p).trace := by
  have hnonneg : 0 ≤ RCLike.re (A ^ p).trace := by
    simpa only [map_zero] using (RCLike.le_iff_re_im.mp (posSemidef_rpow A p).trace_nonneg).1
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hA, ← Real.rpow_mul hnonneg,
    one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma dotProduct_elim {α m n : Type*} [Fintype m] [Fintype n] [AddCommMonoid α] [Mul α]
    (u x : m → α) (v y : n → α) :
    Sum.elim u v ⬝ᵥ Sum.elim x y = u ⬝ᵥ x + v ⬝ᵥ y := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- A block-diagonal matrix `fromBlocks A 0 0 D` of positive semidefinite blocks is positive
semidefinite. -/
theorem PosSemidef.fromBlocks_diag {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A 0 0 D).PosSemidef := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero,
    hA.isHermitian.eq, hD.isHermitian.eq], fun v ↦ ?_⟩
  have hmul : (fromBlocks A 0 0 D) *ᵥ v = Sum.elim (A *ᵥ (v ∘ Sum.inl)) (D *ᵥ (v ∘ Sum.inr)) := by
    rw [← Sum.elim_comp_inl_inr v, fromBlocks_mulVec]; simp [zero_mulVec]
  have hstar : star v = Sum.elim (star (v ∘ Sum.inl)) (star (v ∘ Sum.inr)) := by ext (i | j) <;> rfl
  rw [hmul, hstar, dotProduct_elim]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

private lemma posDef_fromBlocks_diag {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero,
    hA.isHermitian.eq, hD.isHermitian.eq], fun v hv ↦ ?_⟩
  have hmul : (fromBlocks A 0 0 D) *ᵥ v =
      Sum.elim (A *ᵥ (v ∘ Sum.inl)) (D *ᵥ (v ∘ Sum.inr)) := by
    rw [← Sum.elim_comp_inl_inr v, fromBlocks_mulVec]; simp [zero_mulVec]
  have hstar : star v = Sum.elim (star (v ∘ Sum.inl)) (star (v ∘ Sum.inr)) := by
    ext (i | j) <;> rfl
  rw [hmul, hstar, dotProduct_elim]
  by_cases hl : v ∘ Sum.inl = 0
  · have hr : v ∘ Sum.inr ≠ 0 := fun hr ↦ hv <| funext fun
      | Sum.inl i => congrFun hl i
      | Sum.inr j => congrFun hr j
    simpa [hl] using hD.dotProduct_mulVec_pos hr
  · exact lt_of_lt_of_le (hA.dotProduct_mulVec_pos hl)
      (le_add_of_nonneg_right (hD.posSemidef.dotProduct_mulVec_nonneg _))

/-- Continuous functional calculus commutes with block-diagonal concatenation of Hermitian
matrices. -/
theorem cfc_fromBlocks_diag {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (g : ℝ → ℝ) :
    cfc g (fromBlocks A 0 0 B) = fromBlocks (cfc g A) 0 0 (cfc g B) := by
  have hAB : (fromBlocks A 0 0 B).IsHermitian := by
    simp only [IsHermitian, fromBlocks_conjTranspose, hA.eq, hB.eq, conjTranspose_zero]
  let P₁ : Matrix (m ⊕ n) m 𝕜 :=
    Matrix.of fun p j ↦ Sum.casesOn p (fun i ↦ if i = j then 1 else 0) (fun _ ↦ 0)
  let P₂ : Matrix (m ⊕ n) n 𝕜 :=
    Matrix.of fun p j ↦ Sum.casesOn p (fun _ ↦ 0) (fun i ↦ if i = j then 1 else 0)
  have hc1 := hAB.cfc_mul_eq_mul_cfc hA (show fromBlocks A 0 0 B * P₁ = P₁ * A by
    ext (i | i) j <;> simp [P₁, Matrix.mul_apply, Fintype.sum_sum_type]) g
  have hc2 := hAB.cfc_mul_eq_mul_cfc hB (show fromBlocks A 0 0 B * P₂ = P₂ * B by
    ext (i | i) j <;> simp [P₂, Matrix.mul_apply, Fintype.sum_sum_type]) g
  ext (i | i) (j | j)
  · simpa [P₁, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hc1 (Sum.inl i)) j
  · simpa [P₂, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hc2 (Sum.inl i)) j
  · simpa [P₁, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hc1 (Sum.inr i)) j
  · simpa [P₂, Matrix.mul_apply, Fintype.sum_sum_type] using congrFun (congrFun hc2 (Sum.inr i)) j

/-- Real CFC power commutes with block-diagonal concatenation of positive semidefinite
matrices. -/
theorem fromBlocks_diag_rpow {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m 𝕜} {D : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hD : D.PosSemidef) (q : ℝ) :
    (fromBlocks A 0 0 D) ^ q = fromBlocks (A ^ q) 0 0 (D ^ q) := by
  have hAD := PosSemidef.fromBlocks_diag hA hD
  rw [CFC.rpow_eq_cfc_real hAD.nonneg, CFC.rpow_eq_cfc_real hA.nonneg,
    CFC.rpow_eq_cfc_real hD.nonneg, cfc_fromBlocks_diag hA.isHermitian hD.isHermitian]

/-- **Block-diagonal Loewner domination.** If `fromBlocks P Q Q R` is positive semidefinite and
`Q` is Hermitian, then `(2 : ℝ) • Q ≤ P + R` in the Loewner order. -/
theorem PosSemidef.two_smul_le_add_of_fromBlocks {𝕜 n : Type*} [RCLike 𝕜] [Finite n]
    {P Q R : Matrix n n 𝕜} (hM : (fromBlocks P Q Q R).PosSemidef) (hQ : Q.IsHermitian) :
    (2 : ℝ) • Q ≤ P + R := by
  cases nonempty_fintype n
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  have hP : P.IsHermitian := by
    ext i j; simpa using hM.isHermitian.apply (Sum.inl i) (Sum.inl j)
  have hR : R.IsHermitian := by
    ext i j; simpa using hM.isHermitian.apply (Sum.inr i) (Sum.inr j)
  have h2Q : ((2 : ℝ) • Q).IsHermitian := by ext i j; simp [hQ.apply]
  refine ⟨(hP.add hR).sub h2Q, fun x ↦ ?_⟩
  have hquad := hM.dotProduct_mulVec_nonneg (Sum.elim x (-x))
  have hsum :
      star (Sum.elim x (-x)) ⬝ᵥ (fromBlocks P Q Q R) *ᵥ (Sum.elim x (-x)) =
        star x ⬝ᵥ (P + R - (2 : ℝ) • Q) *ᵥ x := by
    have hmul : (fromBlocks P Q Q R) *ᵥ (Sum.elim x (-x)) =
        Sum.elim (P *ᵥ x - Q *ᵥ x) (Q *ᵥ x - R *ᵥ x) := by
      rw [fromBlocks_mulVec]; simp [mulVec_neg, sub_eq_add_neg]
    have hstar : star (Sum.elim x (-x)) = Sum.elim (star x) (-(star x)) := by ext (i | j) <;> simp
    rw [hmul, hstar, dotProduct_elim]
    simp only [sub_mulVec, add_mulVec, smul_mulVec, neg_dotProduct, dotProduct_sub,
      dotProduct_add, dotProduct_smul, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_ofNat]
    ring
  exact hsum ▸ hquad

end BlockDiagAndLoewner

/-! ### Schatten Embeddings, Zero-Padding, and Polar Reduction -/

section PaddingAndPolar

private lemma sum_singularValues_rpow {𝕜 a b : Type*} [RCLike 𝕜] [Fintype a] [Fintype b]
    [DecidableEq b] (M : Matrix a b 𝕜) {p : ℝ} (hp : 0 < p) :
    ∑ i : Fin (Fintype.card b), M.toEuclideanLin.singularValues i ^ p =
      M.toEuclideanLin.singularValues.sum fun _ s ↦ s ^ p := by
  rw [← M.toEuclideanLin.sum_fin_singularValues (fun s ↦ s ^ p) (Real.zero_rpow hp.ne')]
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace.symm) _ _ fun i ↦ by simp

private lemma schattenNorm_eq_of_singularValues_eq {𝕜 m₁ n₁ m₂ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    {A : Matrix m₁ n₁ 𝕜} {B : Matrix m₂ n₂ 𝕜} {p : ℝ} (hp : 0 < p)
    (hsv : B.toEuclideanLin.singularValues = A.toEuclideanLin.singularValues) :
    schattenNorm p B = schattenNorm p A := by
  rw [schattenNorm_def, schattenNorm_def, sum_singularValues_rpow B hp,
    sum_singularValues_rpow A hp, hsv]

private lemma adjoint_piLpExtendByZero_apply {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    (f : ι ↪ κ) (x : EuclideanSpace 𝕜 κ) :
    (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f).toLinearMap.adjoint x =
      WithLp.toLp 2 (fun i ↦ x (f i)) := by
  apply ext_inner_left 𝕜; intro y
  rw [LinearMap.adjoint_inner_right]
  simp only [LinearIsometry.coe_toLinearMap, PiLp.inner_apply, RCLike.inner_apply']
  have hsum := LinearIsometry.sum_mul_piLpExtendByZero (p := 2) f y (fun b ↦ star (x b))
  calc ∑ i : κ, star (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f y i) * x i
      = star (∑ i : κ, star (x i) * LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f y i) := by
        simp [mul_comm, RCLike.star_def]
    _ = star (∑ i : ι, star (x (f i)) * y i) := by rw [hsum]
    _ = ∑ i : ι, star (y i) * x (f i) := by simp [mul_comm, RCLike.star_def]

private lemma schattenNorm_eq_of_emb {𝕜 a b c d : Type*} [RCLike 𝕜]
    [Fintype a] [Fintype b] [Fintype c] [Fintype d] [DecidableEq b] [DecidableEq d]
    (fL : a ↪ c) (fR : b ↪ d) (A : Matrix a b 𝕜) (B : Matrix c d 𝕜) {p : ℝ} (hp : 0 < p)
    (h1 : ∀ (x : d → 𝕜) (i : a), (B *ᵥ x) (fL i) = (A *ᵥ fun j ↦ x (fR j)) i)
    (h0 : ∀ (x : d → 𝕜) (k : c), k ∉ Set.range fL → (B *ᵥ x) k = 0) :
    schattenNorm p B = schattenNorm p A := by
  refine schattenNorm_eq_of_singularValues_eq hp ?_
  suffices hB : B.toEuclideanLin =
      (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 fL).toLinearMap ∘ₗ A.toEuclideanLin ∘ₗ
        (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 fR).toLinearMap.adjoint by
    rw [hB, LinearMap.singularValues_linearIsometry_comp,
      LinearMap.singularValues_comp_adjoint_linearIsometry]
  ext x k
  simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, toLpLin_apply,
    WithLp.ofLp_toLp, adjoint_piLpExtendByZero_apply]
  by_cases hk : k ∈ Set.range fL
  · obtain ⟨i, rfl⟩ := hk
    rw [LinearIsometry.piLpExtendByZero_apply_apply]
    exact h1 x.ofLp i
  · rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hk]
    exact h0 x.ofLp k hk

/-- Embedding a top-left block `P` into `(m ⊕ n) × (m ⊕ n)` preserves its Schatten `p`-norm. -/
theorem schattenNorm_fromBlocks_topLeft {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (P : Matrix m m 𝕜) {p : ℝ} (hp : 0 < p) :
    schattenNorm p (fromBlocks P (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) 0) = schattenNorm p P :=
  schattenNorm_eq_of_emb .inl .inl P _ hp
    (fun _ _ ↦ by simp [fromBlocks_mulVec]; rfl)
    (fun _ k hk ↦ by
      rcases k with i | _
      · exact False.elim (hk ⟨i, rfl⟩)
      · simp [fromBlocks_mulVec])

/-- Embedding a top-right block `Q` into `(m ⊕ n) × (m ⊕ n)` preserves its Schatten `p`-norm. -/
theorem schattenNorm_fromBlocks_topRight {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Q : Matrix m n 𝕜) {p : ℝ} (hp : 0 < p) :
    schattenNorm p (fromBlocks (0 : Matrix m m 𝕜) Q (0 : Matrix n m 𝕜) 0) = schattenNorm p Q :=
  schattenNorm_eq_of_emb .inl .inr Q _ hp
    (fun _ _ ↦ by simp [fromBlocks_mulVec]; rfl)
    (fun _ k hk ↦ by
      rcases k with i | _
      · exact False.elim (hk ⟨i, rfl⟩)
      · simp [fromBlocks_mulVec])

/-- Embedding a bottom-right block `R` into `(m ⊕ n) × (m ⊕ n)` preserves its Schatten `p`-norm. -/
theorem schattenNorm_fromBlocks_botRight {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (R : Matrix n n 𝕜) {p : ℝ} (hp : 0 < p) :
    schattenNorm p (fromBlocks (0 : Matrix m m 𝕜) (0 : Matrix m n 𝕜) 0 R) = schattenNorm p R :=
  schattenNorm_eq_of_emb .inr .inr R _ hp
    (fun _ _ ↦ by simp [fromBlocks_mulVec]; rfl)
    (fun _ k hk ↦ by
      rcases k with _ | j
      · simp [fromBlocks_mulVec]
      · exact False.elim (hk ⟨j, rfl⟩))

private def diagPadEmb (m n : Type*) : m ⊕ n ↪ (m ⊕ n) ⊕ (m ⊕ n) where
  toFun := Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
    · exact nomatch h
    · exact nomatch h
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h))

private lemma fromBlocks_pad_mulVec {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (P : Matrix m m 𝕜) (Q : Matrix m n 𝕜) (R : Matrix n n 𝕜) (v : (m ⊕ n) ⊕ (m ⊕ n) → 𝕜) :
    (fromBlocks
      (fromBlocks P (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) (0 : Matrix n n 𝕜))
      (fromBlocks (0 : Matrix m m 𝕜) Q (0 : Matrix n m 𝕜) (0 : Matrix n n 𝕜))
      (fromBlocks (0 : Matrix m m 𝕜) Q (0 : Matrix n m 𝕜) (0 : Matrix n n 𝕜))ᴴ
      (fromBlocks (0 : Matrix m m 𝕜) (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) R)) *ᵥ v =
      Sum.elim (Sum.elim (P *ᵥ (fun i ↦ v (Sum.inl (Sum.inl i))) +
        Q *ᵥ (fun j ↦ v (Sum.inr (Sum.inr j)))) 0)
        (Sum.elim 0 (Qᴴ *ᵥ (fun i ↦ v (Sum.inl (Sum.inl i))) +
          R *ᵥ (fun j ↦ v (Sum.inr (Sum.inr j))))) := by
  ext ((i | j) | (i | j)) <;>
    simp [mulVec, dotProduct, Fintype.sum_sum_type, conjTranspose_apply]

/-- Zero-padding `fromBlocks P Q Qᴴ R` to a `2 × 2` block matrix with square `(m ⊕ n)` blocks
preserves positive semidefiniteness. -/
theorem PosSemidef.fromBlocks_pad {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) :
    (fromBlocks
      (fromBlocks P (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) (0 : Matrix n n 𝕜))
      (fromBlocks (0 : Matrix m m 𝕜) Q (0 : Matrix n m 𝕜) (0 : Matrix n n 𝕜))
      (fromBlocks (0 : Matrix m m 𝕜) Q (0 : Matrix n m 𝕜) (0 : Matrix n n 𝕜))ᴴ
      (fromBlocks (0 : Matrix m m 𝕜) (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) R)).PosSemidef := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  have hP : P.PosSemidef := (by ext i j; rfl : (fromBlocks P Q Qᴴ R).submatrix .inl .inl = P) ▸
    hM.submatrix Sum.inl
  have hR : R.PosSemidef := (by ext i j; rfl : (fromBlocks P Q Qᴴ R).submatrix .inr .inr = R) ▸
    hM.submatrix Sum.inr
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero,
    hP.isHermitian.eq, hR.isHermitian.eq], fun v ↦ ?_⟩
  let w : m ⊕ n → 𝕜 :=
    Sum.elim (fun i ↦ v (Sum.inl (Sum.inl i))) (fun j ↦ v (Sum.inr (Sum.inr j)))
  have hquad : star v ⬝ᵥ
      (fromBlocks
        (fromBlocks P (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) (0 : Matrix n n 𝕜))
        (fromBlocks (0 : Matrix m m 𝕜) Q (0 : Matrix n m 𝕜) (0 : Matrix n n 𝕜))
        (fromBlocks (0 : Matrix m m 𝕜) Q (0 : Matrix n m 𝕜) (0 : Matrix n n 𝕜))ᴴ
        (fromBlocks (0 : Matrix m m 𝕜) (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) R)) *ᵥ v =
      star w ⬝ᵥ (fromBlocks P Q Qᴴ R) *ᵥ w := by
    rw [fromBlocks_pad_mulVec]
    simp [w, dotProduct, mulVec, Fintype.sum_sum_type]
  exact hquad ▸ hM.dotProduct_mulVec_nonneg w

private lemma diagPadEmb_inl {m n : Type*} (a : m) :
    diagPadEmb m n (Sum.inl a) = Sum.inl (Sum.inl a) := rfl

private lemma diagPadEmb_inr {m n : Type*} (b : n) :
    diagPadEmb m n (Sum.inr b) = Sum.inr (Sum.inr b) := rfl

/-- Zero-padding `fromBlocks P Q Qᴴ R` to square `(m ⊕ n)` blocks preserves Schatten
`p`-norms. -/
theorem schattenNorm_fromBlocks_pad {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (P : Matrix m m 𝕜) (Q : Matrix m n 𝕜) (R : Matrix n n 𝕜)
    {p : ℝ} (hp : 0 < p) :
    schattenNorm p (fromBlocks
      (fromBlocks P (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) (0 : Matrix n n 𝕜))
      (fromBlocks (0 : Matrix m m 𝕜) Q (0 : Matrix n m 𝕜) (0 : Matrix n n 𝕜))
      (fromBlocks (0 : Matrix m m 𝕜) Q (0 : Matrix n m 𝕜) (0 : Matrix n n 𝕜))ᴴ
      (fromBlocks (0 : Matrix m m 𝕜) (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) R)) =
      schattenNorm p (fromBlocks P Q Qᴴ R) := by
  refine schattenNorm_eq_of_emb (diagPadEmb m n) (diagPadEmb m n) (fromBlocks P Q Qᴴ R) _ hp
    (fun x i ↦ by
      rw [fromBlocks_pad_mulVec]
      rcases i with a | b <;>
        simp [diagPadEmb_inl, diagPadEmb_inr, mulVec, dotProduct, Fintype.sum_sum_type])
    (fun x k hk ↦ by
      rw [fromBlocks_pad_mulVec]
      rcases k with (a | b) | (a | b)
      · exact False.elim (hk ⟨Sum.inl a, rfl⟩)
      · rfl
      · rfl
      · exact False.elim (hk ⟨Sum.inr b, rfl⟩))

/-- **Unitary polar reduction** for square `2 × 2` positive semidefinite block matrices: replacing
`Q` by `Q' = CFC.abs Qᴴ ≥ 0` and conjugating `R` by a polar unitary preserves block positive
semidefiniteness and all Schatten `p`-norms (`p > 0`). -/
theorem PosSemidef.exists_polar_reduction_fromBlocks {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {P Q R : Matrix n n 𝕜} (hM : (fromBlocks P Q Qᴴ R).PosSemidef) :
    ∃ Q' R' : Matrix n n 𝕜, Q'.PosSemidef ∧ (fromBlocks P Q' Q' R').PosSemidef ∧
      ∀ {p : ℝ}, 0 < p → schattenNorm p Q' = schattenNorm p Q ∧
        schattenNorm p R' = schattenNorm p R ∧
        schattenNorm p (fromBlocks P Q' Q' R') = schattenNorm p (fromBlocks P Q Qᴴ R) := by
  obtain ⟨U_iso, hU_iso⟩ :=
    LinearMap.exists_linearIsometryEquiv_comp_operatorAbs_eq Qᴴ.toEuclideanLin rfl
  obtain ⟨U, hU⟩ := (UnitaryGroup.toLinearIsometryEquiv (ι := n) (𝕜 := 𝕜)).surjective U_iso
  have hQabs_pos : (CFC.abs Qᴴ).toEuclideanLin.IsPositive := by
    rw [LinearMap.isPositive_iff]
    have hsym := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_abs Qᴴ)
    refine ⟨hsym, fun x ↦ RCLike.nonneg_iff.mpr ⟨?_,
      RCLike.conj_eq_iff_im.mp ((inner_conj_symm _ _).trans (hsym x x).symm)⟩⟩
    have hre0 : 0 ≤ RCLike.re (star x.ofLp ⬝ᵥ (CFC.abs Qᴴ) *ᵥ x.ofLp) :=
      (RCLike.nonneg_iff.mp ((posSemidef_abs Qᴴ).dotProduct_mulVec_nonneg x.ofLp)).1
    have hinner : ⟪x, (CFC.abs Qᴴ).toEuclideanLin x⟫_𝕜 =
        star x.ofLp ⬝ᵥ (CFC.abs Qᴴ) *ᵥ x.ofLp := by
      simp only [toLpLin_apply, PiLp.inner_apply, dotProduct, RCLike.inner_apply']
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← RCLike.star_def]; rfl
    rw [← inner_conj_symm, hinner, RCLike.conj_re]; exact hre0
  have hcomp : (CFC.abs Qᴴ).toEuclideanLin ∘ₗ (CFC.abs Qᴴ).toEuclideanLin =
      LinearMap.adjoint Qᴴ.toEuclideanLin ∘ₗ Qᴴ.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    simpa only [toEuclideanLin, toLpLin_mul_same] using
      congrArg (toEuclideanLin (𝕜 := 𝕜) (m := n) (n := n)) (abs_mul_self Qᴴ)
  have hU_lin : (U : Matrix n n 𝕜).toEuclideanLin =
      (U_iso : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) := by
    ext x i; rw [← hU]; simp [UnitaryGroup.toLinearIsometryEquiv_apply, toLpLin_apply]
  have hU_mul : (U : Matrix n n 𝕜) * CFC.abs Qᴴ = Qᴴ := by
    apply toEuclideanLin.injective
    have h1 : ((U : Matrix n n 𝕜) * CFC.abs Qᴴ).toEuclideanLin =
        (U : Matrix n n 𝕜).toEuclideanLin ∘ₗ (CFC.abs Qᴴ).toEuclideanLin := by
      simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) (U : Matrix n n 𝕜) (CFC.abs Qᴴ)
    rw [h1, hU_lin, hQabs_pos.eq_operatorAbs hcomp, hU_iso]
  have hQU : Q * (U : Matrix n n 𝕜) = CFC.abs Qᴴ := by
    have h := congrArg Matrix.conjTranspose hU_mul
    rw [conjTranspose_mul, (isHermitian_abs Qᴴ).eq, conjTranspose_conjTranspose] at h
    have h' := congrArg (fun X ↦ X * (U : Matrix n n 𝕜)) h
    rw [Matrix.mul_assoc, show (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 from by
      simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U, Matrix.mul_one] at h'
    exact h'.symm
  let W : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks 1 0 0 (U : Matrix n n 𝕜)
  have hW_mem : W ∈ unitaryGroup (n ⊕ n) 𝕜 := by
    rw [mem_unitaryGroup_iff]
    simp only [W, fromBlocks_multiply, star_eq_conjTranspose, fromBlocks_conjTranspose,
      conjTranspose_one, conjTranspose_zero, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    rw [show (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)ᴴ = 1 from by
      simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U, fromBlocks_one]
  let Wu : unitaryGroup (n ⊕ n) 𝕜 := ⟨W, hW_mem⟩
  have hconj_eq : Wᴴ * fromBlocks P Q Qᴴ R * W =
      fromBlocks P (CFC.abs Qᴴ) (CFC.abs Qᴴ) ((U : Matrix n n 𝕜)ᴴ * R * (U : Matrix n n 𝕜)) := by
    simp only [W, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, hQU]
    rw [show (U : Matrix n n 𝕜)ᴴ * Qᴴ = CFC.abs Qᴴ by
      simpa [conjTranspose_mul, (isHermitian_abs Qᴴ).eq] using congrArg Matrix.conjTranspose hQU]
  refine ⟨CFC.abs Qᴴ, (U : Matrix n n 𝕜)ᴴ * R * (U : Matrix n n 𝕜), posSemidef_abs Qᴴ,
    hconj_eq ▸ hM.conjTranspose_mul_mul_same W, fun {p} hp ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [schattenNorm_eq_of_singularValues_eq hp
      (LinearMap.singularValues_eq_of_norm_apply_eq (norm_toEuclideanLin_abs Qᴴ)),
      schattenNorm_conjTranspose hp Q]
  · rw [show (U : Matrix n n 𝕜)ᴴ = ((U⁻¹ : unitaryGroup n 𝕜) : Matrix n n 𝕜) from rfl,
      schattenNorm_mul_unitary p _ U, schattenNorm_unitary_mul p U⁻¹ R]
  · rw [← hconj_eq, show Wᴴ = ((Wu⁻¹ : unitaryGroup (n ⊕ n) 𝕜) : Matrix (n ⊕ n) (n ⊕ n) 𝕜) from
      rfl, schattenNorm_mul_unitary p _ Wu, schattenNorm_unitary_mul p Wu⁻¹ (fromBlocks P Q Qᴴ R)]

end PaddingAndPolar

/-! ### Positive-Definite Perturbation, Block Segments, and Power Continuity -/

section PerturbationAndContinuity

/-- The all-ones block matrix `fromBlocks 1 1 1 1` is positive semidefinite. -/
theorem posSemidef_fromBlocks_one_one {𝕜 n : Type*} [RCLike 𝕜] [Finite n] [DecidableEq n] :
    (fromBlocks (1 : Matrix n n 𝕜) (1 : Matrix n n 𝕜) 1 1).PosSemidef := by
  let _ := Fintype.ofFinite n
  have hfac : fromBlocks (1 : Matrix n n 𝕜) (1 : Matrix n n 𝕜) 1 1 =
      (fromBlocks (1 : Matrix n n 𝕜) (1 : Matrix n n 𝕜) 0 0)ᴴ *
        fromBlocks (1 : Matrix n n 𝕜) (1 : Matrix n n 𝕜) 0 (0 : Matrix n n 𝕜) := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  exact hfac ▸ posSemidef_conjTranspose_mul_self _

/-- The block matrix `fromBlocks (2 • 1) 1 1 (2 • 1)` is positive definite. -/
theorem PosDef.fromBlocks_two_one_one_two {𝕜 n : Type*} [RCLike 𝕜] [Finite n] [DecidableEq n] :
    (fromBlocks ((2 : ℝ) • (1 : Matrix n n 𝕜)) (1 : Matrix n n 𝕜) 1
      ((2 : ℝ) • (1 : Matrix n n 𝕜))).PosDef := by
  let _ := Fintype.ofFinite n
  rw [show fromBlocks ((2 : ℝ) • (1 : Matrix n n 𝕜)) (1 : Matrix n n 𝕜) 1
        ((2 : ℝ) • (1 : Matrix n n 𝕜)) =
      fromBlocks (1 : Matrix n n 𝕜) (1 : Matrix n n 𝕜) 1 1 +
        (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) by
    ext (i | i) (j | j) <;> simp [two_smul, Matrix.one_apply]]
  exact PosDef.posSemidef_add posSemidef_fromBlocks_one_one _root_.Matrix.PosDef.one

/-- Perturbing `fromBlocks P Q Q R ≥ 0` with `Q ≥ 0` by `ε • fromBlocks (2•1) 1 1 (2•1)`
(`ε > 0`) makes both `Q + ε • 1` and the perturbed block matrix positive definite. -/
theorem PosSemidef.fromBlocks_add_two_smul_one_posDef {𝕜 n : Type*} [RCLike 𝕜] [Finite n]
    [DecidableEq n] {P Q R : Matrix n n 𝕜} (hM : (fromBlocks P Q Q R).PosSemidef)
    (hQ : Q.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (Q + ε • (1 : Matrix n n 𝕜)).PosDef ∧
      (fromBlocks (P + (2 * ε) • (1 : Matrix n n 𝕜)) (Q + ε • 1) (Q + ε • 1)ᴴ
        (R + (2 * ε) • 1)).PosDef := by
  let _ := Fintype.ofFinite n
  refine ⟨by rw [add_comm]; exact (_root_.Matrix.PosDef.one.smul hε).add_posSemidef hQ, ?_⟩
  have heq : fromBlocks (P + (2 * ε) • (1 : Matrix n n 𝕜)) (Q + ε • 1) (Q + ε • 1)ᴴ
        (R + (2 * ε) • 1) =
      ε • fromBlocks ((2 : ℝ) • (1 : Matrix n n 𝕜)) 1 1 ((2 : ℝ) • (1 : Matrix n n 𝕜)) +
        fromBlocks P Q Q R := by
    rw [conjTranspose_add, hQ.isHermitian.eq, conjTranspose_smul, star_trivial, conjTranspose_one]
    ext (i | i) (j | j) <;> simp [RCLike.real_smul_eq_coe_mul] <;> ring
  exact heq ▸ (_root_.Matrix.PosDef.smul (PosDef.fromBlocks_two_one_one_two (𝕜 := 𝕜) (n := n))
    hε).add_posSemidef hM

/-- Convex interpolation between `fromBlocks P 0 0 R` and `fromBlocks P Q Qᴴ R` stays positive
definite for `t ∈ [0, 1]`. -/
theorem PosDef.fromBlocks_smul_offDiag {𝕜 n : Type*} [RCLike 𝕜] [Finite n]
    {P Q R : Matrix n n 𝕜} (hM : (fromBlocks P Q Qᴴ R).PosDef) (hQ : Q.IsHermitian)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (fromBlocks P (t • Q) (t • Q) R).PosDef := by
  let _ := Fintype.ofFinite n
  classical
  have hP : P.PosDef := (by ext i j; rfl : (fromBlocks P Q Qᴴ R).submatrix .inl .inl = P) ▸
    hM.submatrix Sum.inl_injective
  have hR : R.PosDef := (by ext i j; rfl : (fromBlocks P Q Qᴴ R).submatrix .inr .inr = R) ▸
    hM.submatrix Sum.inr_injective
  have hdiag : (fromBlocks P (0 : Matrix n n 𝕜) 0 R).PosDef :=
    posDef_fromBlocks_diag hP hR
  have hcomb : fromBlocks P (t • Q) (t • Q) R =
      (1 - t) • fromBlocks P 0 0 R + t • fromBlocks P Q Qᴴ R := by
    rw [hQ.eq]
    ext (i | i) (j | j) <;> simp [Matrix.add_apply, Matrix.smul_apply] <;> module
  exact hcomb ▸ _root_.Matrix.PosDef.one_sub_smul_add_smul hdiag hM ht

private def posRpow (q x : ℝ) : ℝ := if 0 ≤ x then x ^ q else 0

private lemma continuous_posRpow {q : ℝ} (hq : 0 < q) : Continuous (posRpow q) :=
  Continuous.if_le (Real.continuous_rpow_const hq.le) continuous_const
    continuous_const continuous_id fun x hx ↦ by simp [← hx, Real.zero_rpow hq.ne']

private lemma hasDerivAt_posRpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (posRpow p) (p * posRpow (p - 1) x) x := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · have hfg : posRpow p =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ p :=
      Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ (h hy.le).elim
    simpa [posRpow, hx.le] using
      ((hasDerivAt_id x).rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq hfg
  · have hp1 : 0 < p - 1 := sub_pos.mpr hp
    simp only [posRpow, le_refl, ↓reduceIte, Real.zero_rpow hp1.ne', mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hc0 : Continuous (fun h : ℝ ↦ |h| ^ (p - 1)) :=
      (Real.continuous_rpow_const hp1.le).comp continuous_abs
    have ht : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp1.ne'] using (hc0.continuousAt (x := 0)).tendsto
    filter_upwards [ht.eventually (ge_mem_nhds hc)] with h hh
    simp only [zero_add, sub_zero, smul_zero, Real.norm_eq_abs]
    dsimp only [posRpow]
    rcases lt_trichotomy 0 h with hh0 | rfl | hh0
    · rw [ite_eq_left_iff.mpr fun h' ↦ (h' hh0.le).elim,
        ite_eq_left_iff.mpr fun h' ↦ (h' le_rfl).elim,
        Real.zero_rpow (by linarith : p ≠ 0), sub_zero,
        abs_of_nonneg (Real.rpow_nonneg hh0.le p), abs_of_pos hh0]
      rw [abs_of_pos hh0] at hh
      calc h ^ p = h ^ (p - 1) * h := by rw [← Real.rpow_add_one hh0.ne', sub_add_cancel]
        _ ≤ c * h := mul_le_mul_of_nonneg_right hh hh0.le
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [ite_eq_right_iff.mpr fun h' ↦ (not_le.mpr hh0 h').elim,
        ite_eq_left_iff.mpr fun h' ↦ (h' le_rfl).elim, Real.zero_rpow (by linarith : p ≠ 0),
        sub_self, abs_zero]
      positivity
  · have hfg : posRpow p =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.Eventually.mono (Iio_mem_nhds hx) fun y hy ↦
        ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hy h).elim
    simpa [posRpow, not_le.mpr hx] using (hasDerivAt_const x 0).congr_of_eventuallyEq hfg

private def toSpanRealLM : ℝ →ₗ[ℝ] (ℝ →L[ℝ] ℝ) where
  toFun := ContinuousLinearMap.toSpanSingleton ℝ
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp; ring
  map_smul' r a := ContinuousLinearMap.ext fun y ↦ by
    change y * (r * a) = r * (y * a); ring

private def toSpanRealCLM : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
  ⟨toSpanRealLM, LinearMap.continuous_of_finiteDimensional toSpanRealLM⟩

private lemma toSpanRealCLM_apply (c : ℝ) :
    toSpanRealCLM c = ContinuousLinearMap.toSpanSingleton ℝ c := by ext; rfl

private lemma contDiff_one_posRpow {p : ℝ} (hp : 1 < p) : ContDiff ℝ 1 (posRpow p) := by
  refine contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_one_iff.mpr
    ⟨fun y ↦ toSpanRealCLM (p * posRpow (p - 1) y), univ, univ_mem, ?_, fun y _ ↦ ?_⟩
  · exact (toSpanRealCLM.continuous.comp
      (continuous_const.mul (continuous_posRpow (sub_pos.mpr hp)))).continuousOn
  · simpa only [toSpanRealCLM_apply] using (hasDerivAt_posRpow hp y).hasFDerivAt

private lemma posSemidef_real_smul' {𝕜 n : Type*} [RCLike 𝕜] [Finite n] {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) : (c • A).PosSemidef := by
  let _ := Fintype.ofFinite n
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [IsHermitian, conjTranspose_smul, hA.isHermitian.eq], fun x ↦ ?_⟩
  rw [smul_mulVec, dotProduct_smul, ← algebraMap_smul 𝕜 c, smul_eq_mul, RCLike.algebraMap_eq_ofReal]
  exact mul_nonneg (RCLike.ofReal_nonneg.mpr hc) (hA.dotProduct_mulVec_nonneg x)

private lemma trace_rpow_eq_traceSpectralFun_posRpow {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) (p : ℝ) :
    (A ^ p).trace = traceSpectralFun (posRpow p) ⟨A, hA.isHermitian.isSelfAdjoint⟩ := by
  rw [traceSpectralFun_def, CFC.rpow_eq_cfc_real hA.nonneg]
  congr 1
  refine cfc_congr fun x hx ↦ ?_
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  simp [posRpow, hA.eigenvalues_nonneg i]

/-- Continuity of `ε ↦ RCLike.re ((A + ε • B) ^ p).trace` as `ε → 0⁺` for `1 < p` and `A, B ≥ 0`.
-/
theorem PosSemidef.tendsto_re_trace_rpow_add_smul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {p : ℝ} (hp : 1 < p) :
    Tendsto (fun ε : ℝ ↦ RCLike.re ((A + ε • B) ^ p).trace) (𝓝[>] 0)
      (𝓝 (RCLike.re (A ^ p).trace)) := by
  let g : ℝ → selfAdjoint (Matrix n n 𝕜) := fun ε ↦ ⟨A + ε • B,
    (hA.isHermitian.add (by simp [IsHermitian, conjTranspose_smul,
      hB.isHermitian.eq])).isSelfAdjoint⟩
  have hg_cont : Continuous g :=
    Continuous.subtype_mk
      (Continuous.add continuous_const (continuous_id.smul continuous_const) :
        Continuous fun ε : ℝ ↦ A + ε • B) _
  let _ : ContinuousSMul ℝ (selfAdjoint (Matrix n n 𝕜)) :=
    ⟨continuous_induced_rng.mpr (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))⟩
  have hf_cont : ContinuousAt (fun X ↦ RCLike.re (traceSpectralFun (posRpow p) X)) (g 0) :=
    RCLike.reCLM.continuous.continuousAt.comp
      (hasFDerivAt_traceSpectralFun (contDiff_one_posRpow hp) (g 0)).continuousAt
  have hlim : Tendsto (fun ε : ℝ ↦ RCLike.re (traceSpectralFun (posRpow p) (g ε))) (𝓝[>] 0)
      (𝓝 (RCLike.re (traceSpectralFun (posRpow p) (g 0)))) :=
    (hf_cont.comp hg_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hg0 : RCLike.re (traceSpectralFun (posRpow p) (g 0)) = RCLike.re (A ^ p).trace := by
    rw [trace_rpow_eq_traceSpectralFun_posRpow hA p]
    exact congrArg (fun X ↦ RCLike.re (traceSpectralFun (posRpow p) X)) (Subtype.ext (by simp [g]))
  rw [hg0] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [trace_rpow_eq_traceSpectralFun_posRpow (hA.add (posSemidef_real_smul' hε.le hB)) p]

/-- Continuity of `A ↦ schattenNorm p A ^ p` for `1 ≤ p` in the default matrix norm topology. -/
theorem continuous_schattenNorm_rpow {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {p : ℝ} (hp : 1 ≤ p) :
    Continuous (fun A : Matrix m n 𝕜 ↦ schattenNorm p A ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsn : Continuous (fun A : Matrix m n 𝕜 ↦ schattenNorm p A) := by
    open scoped Matrix.Norms.L2Operator in
    rw [continuous_iff_continuousAt]
    intro A₀
    have hcont : Continuous (fun A : Matrix m n 𝕜 ↦ ‖A - A₀‖) :=
      (continuous_id.fun_sub continuous_const).norm
    have hg : Tendsto (fun A : Matrix m n 𝕜 ↦
        (Fintype.card n : ℝ) ^ (1 / p) * ‖A - A₀‖) (𝓝 A₀) (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using
        (tendsto_const_nhds (x := (Fintype.card n : ℝ) ^ (1 / p))).mul (hcont.tendsto A₀)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun A ↦ ?_) hg)
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    have htri (X Y : Matrix m n 𝕜) :
        schattenNorm p X - schattenNorm p Y ≤ schattenNorm p (X - Y) := by
      have h := schattenNorm_add_le hp (X - Y) Y; rw [sub_add_cancel] at h; linarith
    have hneg : schattenNorm p (A₀ - A) = schattenNorm p (A - A₀) := by
      rw [show A₀ - A = (-1 : 𝕜) • (A - A₀) by simp [sub_eq_add_neg, add_comm],
        schattenNorm_smul hp0, norm_neg, norm_one, one_mul]
    exact ⟨(htri A A₀).trans (schattenNorm_le_card_rpow_mul_l2_opNorm hp0 _),
      (htri A₀ A).trans (hneg ▸ schattenNorm_le_card_rpow_mul_l2_opNorm hp0 _)⟩
  exact (Real.continuous_rpow_const hp0.le).comp hsn

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Left-continuity of `p ↦ schattenNorm p A ^ p` at `p₀ > 0`. -/
theorem tendsto_schattenNorm_rpow_left {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    Tendsto (fun p : ℝ ↦ schattenNorm p A ^ p) (𝓝[<] p₀) (𝓝 (schattenNorm p₀ A ^ p₀)) := by
  have h_eq {p : ℝ} (hp : 0 < p) : schattenNorm p A ^ p =
      ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p := by
    have hnn : 0 ≤ ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p
    rw [schattenNorm_def, ← Real.rpow_mul hnn, one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [h_eq hp₀]
  have hsum := tendsto_finset_sum' (Finset.univ : Finset (Fin (Fintype.card n))) (l := 𝓝[<] p₀)
      (f := fun (i : Fin (Fintype.card n)) p ↦ (A.toEuclideanLin.singularValues i) ^ p)
      (b := fun i ↦ (A.toEuclideanLin.singularValues i) ^ p₀) fun i _ ↦ by
    rcases eq_or_lt_of_le (A.toEuclideanLin.singularValues_nonneg i) with h0 | hpos
    · rw [← h0, Real.zero_rpow hp₀.ne']
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hp₀] with p hp; rw [Real.zero_rpow hp.1.ne']
    · exact ((Real.continuousAt_const_rpow hpos.ne').tendsto).mono_left nhdsWithin_le_nhds
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hp₀] with p hp; exact (h_eq hp.1).symm

end PerturbationAndContinuity

end PaperLib.Matrix
