module

public import PaperLib.KnotTheory.TristramLevine.Nullity
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Block-Diagonal Augmented Lagrangian Preconditioners for Saddle-Point Systems

Domain-agnostic algebraic and spectral theory for symmetric positive-definite block-diagonal
augmented Lagrangian preconditioners (`Matrix.blockDiagALPrecond`, Rees--Greif 2007) on $2 \times 2$
symmetric saddle-point matrices under standard Lean axioms:

1. **Block structure, augmented linear system equivalence, and positive definiteness**: definition
   of `Matrix.blockDiagALPrecond G A W = fromBlocks (G + Aᵀ * W⁻¹ * A) 0 0 W`, exact linear-system
   equivalence between `fromBlocks G Aᵀ A 0` and the augmented system
   `fromBlocks (G + Aᵀ * W⁻¹ * A) Aᵀ A 0`, and positive definiteness under `G.PosSemidef`,
   `W.PosDef`, and `ker G ⊓ ker A = ⊥` (as well as unconditionally when `G.PosDef` and `W.PosDef`).
2. **Explicit eigenspaces and Rees--Greif spectral enclosure**: explicit `1`-eigenvectors giving
   geometric multiplicity at least `Fintype.card n`, explicit `(-1)`-eigenvectors on `ker G` giving
   geometric multiplicity at least `G.nullity`, and complete real and complex spectral enclosures
   in `{1, -1} ∪ (-1, 0)` (and `{1} ∪ (-1, 0)` when `G.PosDef`).
3. **Concrete `[Nontrivial]` witnesses**: `Fin 2` / `Fin 1` SPD and singular-PSD witnesses.

## Main declarations

- `Matrix.blockDiagALPrecond`, `Matrix.blockDiagALPrecond_def`,
  `Matrix.blockDiagALPrecond_toBlocks₁₁`, `Matrix.blockDiagALPrecond_toBlocks₁₂`,
  `Matrix.blockDiagALPrecond_toBlocks₂₁`, `Matrix.blockDiagALPrecond_toBlocks₂₂`,
  `Matrix.blockDiagALPrecond_mulVec_sumElim`, `Matrix.isSymm_blockDiagALPrecond`,
  `Matrix.augmented_saddlePoint_mulVec_eq_iff`.
- `Matrix.posDef_blockDiagALPrecond`, `Matrix.posDef_blockDiagALPrecond_of_posDef`,
  `Matrix.blockDiagALPrecond_inv_mul_mulVec_one`,
  `Matrix.card_le_finrank_eigenspace_one_blockDiagALPrecond`,
  `Matrix.blockDiagALPrecond_inv_mul_mulVec_neg_one`,
  `Matrix.nullity_le_finrank_eigenspace_neg_one_blockDiagALPrecond`,
  `Matrix.eigenvalue_blockDiagALPrecond_mem`,
  `Matrix.eigenvalue_blockDiagALPrecond_mem_of_posDef`,
  `Matrix.complex_eigenvalue_blockDiagALPrecond_mem`,
  `Matrix.complex_eigenvalue_blockDiagALPrecond_mem_of_posDef`.
- `Matrix.exists_blockDiagALPrecond_posDef_witness`,
  `Matrix.exists_blockDiagALPrecond_singular_psd_witness`.

## References

* Samah Karim, Edgar Solomonik, *Efficient Preconditioners for Interior Point Methods via a New
  Schur Complement-Based Strategy*, arXiv:2104.12916 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

private lemma isUnit_mul_inv {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)

private lemma isUnit_inv_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M : Matrix n n R} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)

/-! ### 1. Block-Diagonal Augmented Lagrangian Preconditioner & Augmented System -/

section BlockDiagALBasic
variable {n m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- Block-diagonal augmented Lagrangian preconditioner `fromBlocks (G + Aᵀ * W⁻¹ * A) 0 0 W`. -/
noncomputable def blockDiagALPrecond (G : Matrix n n R) (A : Matrix m n R) (W : Matrix m m R) :
    Matrix (n ⊕ m) (n ⊕ m) R := fromBlocks (G + Aᵀ * W⁻¹ * A) 0 0 W

/-- Definitional unfolding of `Matrix.blockDiagALPrecond`. -/
theorem blockDiagALPrecond_def (G : Matrix n n R) (A : Matrix m n R) (W : Matrix m m R) :
    blockDiagALPrecond G A W = fromBlocks (G + Aᵀ * W⁻¹ * A) 0 0 W := by rfl

@[simp, grind =] theorem blockDiagALPrecond_toBlocks₁₁ (G : Matrix n n R) (A : Matrix m n R)
    (W : Matrix m m R) : (blockDiagALPrecond G A W).toBlocks₁₁ = G + Aᵀ * W⁻¹ * A := by rfl

@[simp, grind =] theorem blockDiagALPrecond_toBlocks₁₂ (G : Matrix n n R) (A : Matrix m n R)
    (W : Matrix m m R) : (blockDiagALPrecond G A W).toBlocks₁₂ = 0 := by rfl

@[simp, grind =] theorem blockDiagALPrecond_toBlocks₂₁ (G : Matrix n n R) (A : Matrix m n R)
    (W : Matrix m m R) : (blockDiagALPrecond G A W).toBlocks₂₁ = 0 := by rfl

@[simp, grind =] theorem blockDiagALPrecond_toBlocks₂₂ (G : Matrix n n R) (A : Matrix m n R)
    (W : Matrix m m R) : (blockDiagALPrecond G A W).toBlocks₂₂ = W := by rfl

/-- Block matrix-vector evaluation of `blockDiagALPrecond G A W`. -/
@[simp, grind =]
theorem blockDiagALPrecond_mulVec_sumElim [Fintype n] (G : Matrix n n R) (A : Matrix m n R)
    (W : Matrix m m R) (x : n → R) (y : m → R) :
    blockDiagALPrecond G A W *ᵥ Sum.elim x y = Sum.elim ((G + Aᵀ * W⁻¹ * A) *ᵥ x) (W *ᵥ y) := by
  rw [blockDiagALPrecond_def, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Symmetry of `blockDiagALPrecond G A W` when `G` and `W` are symmetric. -/
theorem isSymm_blockDiagALPrecond {G : Matrix n n R} {W : Matrix m m R}
    (hG : G.IsSymm) (hW : W.IsSymm) (A : Matrix m n R) : (blockDiagALPrecond G A W).IsSymm := by
  rw [Matrix.IsSymm, blockDiagALPrecond_def, fromBlocks_transpose, transpose_zero, transpose_zero,
    transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    hG.eq, hW.eq, Matrix.mul_assoc]

/-- Exact equivalence between the original and augmented saddle-point linear systems. -/
theorem augmented_saddlePoint_mulVec_eq_iff [Fintype n] (G : Matrix n n R) (A : Matrix m n R)
    (W : Matrix m m R) (x b : n → R) (y c : m → R) :
    fromBlocks G Aᵀ A 0 *ᵥ Sum.elim x y = Sum.elim b c ↔
      fromBlocks (G + Aᵀ * W⁻¹ * A) Aᵀ A 0 *ᵥ Sum.elim x y =
        Sum.elim (b + Aᵀ *ᵥ (W⁻¹ *ᵥ c)) c := by
  simp only [fromBlocks_mulVec, zero_mulVec, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr,
    add_mulVec]; constructor <;> intro h
  · have h1 : G *ᵥ x + Aᵀ *ᵥ y = b := by ext i; simpa using congrFun h (.inl i)
    have h2 : A *ᵥ x = c := by ext j; simpa using congrFun h (.inr j)
    ext (i | j)
    · have hi := congrFun h1 i; simp only [Sum.elim_inl, Pi.add_apply] at hi ⊢
      have hterm : ((Aᵀ * W⁻¹ * A) *ᵥ x) i = (Aᵀ *ᵥ (W⁻¹ *ᵥ c)) i := by
        rw [← h2]; simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [hterm]; linear_combination hi
    · exact congrFun h2 j
  · have h1 : G *ᵥ x + (Aᵀ * W⁻¹ * A) *ᵥ x + Aᵀ *ᵥ y = b + Aᵀ *ᵥ (W⁻¹ *ᵥ c) := by
      ext i; simpa using congrFun h (.inl i)
    have h2 : A *ᵥ x = c := by ext j; simpa using congrFun h (.inr j)
    ext (i | j)
    · have hi := congrFun h1 i; simp only [Sum.elim_inl, Pi.add_apply] at hi ⊢
      have hterm : ((Aᵀ * W⁻¹ * A) *ᵥ x) i = (Aᵀ *ᵥ (W⁻¹ *ᵥ c)) i := by
        rw [← h2]; simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [hterm] at hi; linear_combination hi
    · exact congrFun h2 j

end BlockDiagALBasic

/-! ### 2. Positive Definiteness & Rees--Greif Spectral Enclosure -/

section BlockDiagALReal
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

private lemma posDef_add_transpose_mul_inv_mul {G : Matrix n n ℝ} {A : Matrix m n ℝ}
    {W : Matrix m m ℝ} (hG : G.PosSemidef) (hW : W.PosDef)
    (hker : LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥) :
    (G + Aᵀ * W⁻¹ * A).PosDef := by
  have hAWA : (Aᵀ * W⁻¹ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hW.inv.posSemidef.conjTranspose_mul_mul_same A
  refine posDef_iff_dotProduct_mulVec.mpr ⟨(hG.add hAWA).isHermitian, fun x hx ↦ ?_⟩
  have h1 : 0 ≤ x ⬝ᵥ (G *ᵥ x) := by simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg x
  have h2 : 0 ≤ (A *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (A *ᵥ x)) := by
    simpa only [star_trivial] using hW.inv.posSemidef.dotProduct_mulVec_nonneg (A *ᵥ x)
  rw [show star x ⬝ᵥ ((G + Aᵀ * W⁻¹ * A) *ᵥ x) =
      x ⬝ᵥ (G *ᵥ x) + (A *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (A *ᵥ x)) by
    rw [star_trivial, add_mulVec, dotProduct_add]
    congr 1
    rw [show (Aᵀ * W⁻¹ * A) *ᵥ x = Aᵀ *ᵥ (W⁻¹ *ᵥ (A *ᵥ x)) by
      simp only [mulVec_mulVec, Matrix.mul_assoc], dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose]]
  refine lt_of_le_of_ne (add_nonneg h1 h2) fun heq ↦ hx ?_
  have hGx : G *ᵥ x = 0 := hG.dotProduct_mulVec_zero_iff.mp (by rw [star_trivial]; linarith)
  have hAx : A *ᵥ x = 0 := by
    by_contra hne
    linarith [show 0 < (A *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (A *ᵥ x)) by
      simpa only [star_trivial] using hW.inv.dotProduct_mulVec_pos hne]
  have hmem : x ∈ LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin := ⟨hGx, hAx⟩
  rwa [hker, Submodule.mem_bot] at hmem

/-- **Positive definiteness of `blockDiagALPrecond`**: SPD when `G.PosSemidef`, `W.PosDef`, and
`ker G ∩ ker A = ⊥`. -/
theorem posDef_blockDiagALPrecond {G : Matrix n n ℝ} {A : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hG : G.PosSemidef) (hW : W.PosDef)
    (hker : LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥) :
    (blockDiagALPrecond G A W).PosDef :=
  posDef_fromBlocks_zero₁₂_zero₂₁_iff.mpr ⟨posDef_add_transpose_mul_inv_mul hG hW hker, hW⟩

omit [Fintype n] in
/-- Positive definiteness of `blockDiagALPrecond` when both `G` and `W` are positive definite. -/
theorem posDef_blockDiagALPrecond_of_posDef [Finite n] {G : Matrix n n ℝ} (A : Matrix m n ℝ)
    {W : Matrix m m ℝ} (hG : G.PosDef) (hW : W.PosDef) : (blockDiagALPrecond G A W).PosDef := by
  have := Fintype.ofFinite n
  refine posDef_blockDiagALPrecond hG.posSemidef hW (eq_bot_iff.mpr fun x ⟨hGx, _⟩ ↦ ?_)
  have hGx' : G *ᵥ x = 0 := hGx
  exact hG.mulVec_injective (by simpa only [mulVec_zero] using hGx')

variable [DecidableEq n]

/-- **Rees--Greif explicit `1`-eigenvectors**: `Sum.elim x (W⁻¹ *ᵥ (A *ᵥ x))` is fixed by
`(blockDiagALPrecond G A W)⁻¹ * fromBlocks G Aᵀ A 0`. -/
theorem blockDiagALPrecond_inv_mul_mulVec_one {G : Matrix n n ℝ} {A : Matrix m n ℝ}
    {W : Matrix m m ℝ} (hG : G.PosSemidef) (hW : W.PosDef)
    (hker : LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥) (x : n → ℝ) :
    ((blockDiagALPrecond G A W)⁻¹ * fromBlocks G Aᵀ A 0) *ᵥ
        Sum.elim x (W⁻¹ *ᵥ (A *ᵥ x)) = Sum.elim x (W⁻¹ *ᵥ (A *ᵥ x)) := by
  have heq : fromBlocks G Aᵀ A 0 *ᵥ Sum.elim x (W⁻¹ *ᵥ (A *ᵥ x)) =
      blockDiagALPrecond G A W *ᵥ Sum.elim x (W⁻¹ *ᵥ (A *ᵥ x)) := by
    rw [blockDiagALPrecond_mulVec_sumElim, fromBlocks_mulVec, zero_mulVec, add_zero, add_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1
    · simp only [mulVec_mulVec, Matrix.mul_assoc]
    · rw [mulVec_mulVec, isUnit_mul_inv hW.isUnit, one_mulVec]
  rw [← mulVec_mulVec, heq, mulVec_mulVec,
    isUnit_inv_mul (posDef_blockDiagALPrecond hG hW hker).isUnit, one_mulVec]

/-- Geometric multiplicity of eigenvalue `1` is at least `Fintype.card n`. -/
theorem card_le_finrank_eigenspace_one_blockDiagALPrecond {G : Matrix n n ℝ} {A : Matrix m n ℝ}
    {W : Matrix m m ℝ} (hG : G.PosSemidef) (hW : W.PosDef)
    (hker : LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥) :
    Fintype.card n ≤ Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' ((blockDiagALPrecond G A W)⁻¹ * fromBlocks G Aᵀ A 0)) 1) := by
  let L := W⁻¹.mulVecLin.comp A.mulVecLin
  let ι : (n → ℝ) →ₗ[ℝ] Module.End.eigenspace
      ((blockDiagALPrecond G A W)⁻¹ * fromBlocks G Aᵀ A 0).mulVecLin 1 :=
    { toFun := fun x ↦ ⟨Sum.elim x (L x), by
        rw [Module.End.mem_eigenspace_iff, one_smul, Matrix.mulVecLin_apply]
        exact blockDiagALPrecond_inv_mul_mulVec_one hG hW hker x⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by ext (i | j) <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| by ext (i | j) <;> simp }
  have hinj : Function.Injective ι := fun _ _ h ↦ by
    ext i; simpa [ι] using congrFun (congrArg Subtype.val h) (Sum.inl i)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi] at h
  exact h

/-- **Rees--Greif explicit `(-1)`-eigenvectors**: for `x ∈ ker G`,
`Sum.elim x (-(W⁻¹ *ᵥ (A *ᵥ x)))` is a `(-1)`-eigenvector. -/
theorem blockDiagALPrecond_inv_mul_mulVec_neg_one {G : Matrix n n ℝ} {A : Matrix m n ℝ}
    {W : Matrix m m ℝ} (hG : G.PosSemidef) (hW : W.PosDef)
    (hker : LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥)
    {x : n → ℝ} (hx : x ∈ LinearMap.ker G.mulVecLin) :
    ((blockDiagALPrecond G A W)⁻¹ * fromBlocks G Aᵀ A 0) *ᵥ
        Sum.elim x (-(W⁻¹ *ᵥ (A *ᵥ x))) = (-1 : ℝ) • Sum.elim x (-(W⁻¹ *ᵥ (A *ᵥ x))) := by
  have hGx : G *ᵥ x = 0 := hx
  have heq : fromBlocks G Aᵀ A 0 *ᵥ Sum.elim x (-(W⁻¹ *ᵥ (A *ᵥ x))) =
      (-1 : ℝ) • (blockDiagALPrecond G A W *ᵥ Sum.elim x (-(W⁻¹ *ᵥ (A *ᵥ x)))) := by
    rw [blockDiagALPrecond_mulVec_sumElim, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, add_mulVec, hGx,
      zero_add, neg_one_smul]
    ext (i | j)
    · simp only [Sum.elim_inl, mulVec_neg, Pi.neg_apply, mulVec_mulVec, Matrix.mul_assoc]
    · have hWmul : W *ᵥ -(W⁻¹ *ᵥ (A *ᵥ x)) = -(A *ᵥ x) := by
        rw [mulVec_neg, mulVec_mulVec, isUnit_mul_inv hW.isUnit, one_mulVec]
      simp only [Sum.elim_inr, Pi.neg_apply, hWmul, neg_neg]
  rw [← mulVec_mulVec, heq, mulVec_smul, mulVec_mulVec,
    isUnit_inv_mul (posDef_blockDiagALPrecond hG hW hker).isUnit, one_mulVec]

/-- Geometric multiplicity of eigenvalue `-1` is at least `G.nullity`. -/
theorem nullity_le_finrank_eigenspace_neg_one_blockDiagALPrecond {G : Matrix n n ℝ}
    {A : Matrix m n ℝ} {W : Matrix m m ℝ} (hG : G.PosSemidef) (hW : W.PosDef)
    (hker : LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥) :
    G.nullity ≤ Module.finrank ℝ (Module.End.eigenspace
      (Matrix.toLin' ((blockDiagALPrecond G A W)⁻¹ * fromBlocks G Aᵀ A 0)) (-1)) := by
  let L := -(W⁻¹.mulVecLin.comp A.mulVecLin)
  let ι : LinearMap.ker G.mulVecLin →ₗ[ℝ] Module.End.eigenspace
      ((blockDiagALPrecond G A W)⁻¹ * fromBlocks G Aᵀ A 0).mulVecLin (-1) :=
    { toFun := fun x ↦ ⟨Sum.elim x.val (L x.val), by
        rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
        exact blockDiagALPrecond_inv_mul_mulVec_neg_one hG hW hker x.property⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by ext (i | j) <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| by ext (i | j) <;> simp }
  have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext <| by
    ext i; simpa [ι] using congrFun (congrArg Subtype.val h) (Sum.inl i)
  rw [G.nullity_def]
  exact LinearMap.finrank_le_finrank_of_injective hinj

private lemma blockDiagALPrecond_eigenvalue_dichotomy {G : Matrix n n ℝ} {A : Matrix m n ℝ}
    {W : Matrix m m ℝ} (hG : G.PosSemidef) (hW : W.PosDef) (hA : A.HasFullRowRank)
    (hker : LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥)
    {μ : ℝ} {v : n ⊕ m → ℝ} (hv : v ≠ 0)
    (heig : ((blockDiagALPrecond G A W)⁻¹ * fromBlocks G Aᵀ A 0) *ᵥ v = μ • v) :
    μ = 1 ∨ ∃ x : n → ℝ, x ≠ 0 ∧ 0 < (A *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (A *ᵥ x)) ∧
      μ * ((A *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (A *ᵥ x)) + x ⬝ᵥ (G *ᵥ x)) +
        (A *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (A *ᵥ x)) = 0 := by
  by_cases hμ1 : μ = 1
  · exact Or.inl hμ1
  right
  set x := v ∘ Sum.inl; set y := v ∘ Sum.inr
  have hv_eq : v = Sum.elim x y := (Sum.elim_comp_inl_inr v).symm
  have hgen : fromBlocks G Aᵀ A 0 *ᵥ Sum.elim x y =
      μ • (blockDiagALPrecond G A W *ᵥ Sum.elim x y) := by
    have hmul := congrArg (blockDiagALPrecond G A W *ᵥ ·) heig
    rwa [mulVec_mulVec, ← Matrix.mul_assoc,
      isUnit_mul_inv (posDef_blockDiagALPrecond hG hW hker).isUnit, Matrix.one_mul,
      mulVec_smul, hv_eq] at hmul
  rw [blockDiagALPrecond_mulVec_sumElim, fromBlocks_mulVec, zero_mulVec, add_zero] at hgen
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at hgen
  have hrow1 : G *ᵥ x + Aᵀ *ᵥ y = μ • ((G + Aᵀ * W⁻¹ * A) *ᵥ x) := by
    ext i; simpa using congrFun hgen (.inl i)
  have hrow2 : A *ᵥ x = μ • (W *ᵥ y) := by ext j; simpa using congrFun hgen (.inr j)
  have hμ0 : μ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hrow1 hrow2
    have hdot := congrArg (x ⬝ᵥ ·) hrow1
    have hATy : x ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hrow2, zero_dotProduct]
    rw [dotProduct_add, dotProduct_zero, hATy, add_zero] at hdot
    have hGx := hG.dotProduct_mulVec_zero_iff.mp (by rwa [star_trivial])
    have hx0 : x = 0 := by
      have hmem : x ∈ LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin := ⟨hGx, hrow2⟩
      rwa [hker, Submodule.mem_bot] at hmem
    rw [hx0, mulVec_zero, zero_add] at hrow1
    exact hv (by rw [hv_eq, hx0, hA.transpose_mulVec_eq_zero_iff.mp hrow1]; ext (i | j) <;> rfl)
  have hy_eq : y = μ⁻¹ • (W⁻¹ *ᵥ (A *ᵥ x)) := by
    calc y = W⁻¹ *ᵥ (W *ᵥ y) := by rw [mulVec_mulVec, isUnit_inv_mul hW.isUnit, one_mulVec]
      _ = μ⁻¹ • (W⁻¹ *ᵥ (μ • (W *ᵥ y))) := by
        rw [mulVec_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
      _ = μ⁻¹ • (W⁻¹ *ᵥ (A *ᵥ x)) := by rw [← hrow2]
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    rw [hx0, mulVec_zero, mulVec_zero, smul_zero] at hy_eq
    exact hv (by rw [hv_eq, hx0, hy_eq]; ext (i | j) <;> rfl)
  set g := x ⬝ᵥ (G *ᵥ x); set a := (A *ᵥ x) ⬝ᵥ (W⁻¹ *ᵥ (A *ᵥ x))
  have ha_nn : 0 ≤ a := by
    simpa only [star_trivial] using hW.inv.posSemidef.dotProduct_mulVec_nonneg (A *ᵥ x)
  have hquad : x ⬝ᵥ ((Aᵀ * W⁻¹ * A) *ᵥ x) = a := by
    rw [show (Aᵀ * W⁻¹ * A) *ᵥ x = Aᵀ *ᵥ (W⁻¹ *ᵥ (A *ᵥ x)) by
      simp only [mulVec_mulVec, Matrix.mul_assoc], dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose]
  have hag_pos : 0 < a + g := by
    have hpos : 0 < x ⬝ᵥ ((G + Aᵀ * W⁻¹ * A) *ᵥ x) := by
      simpa only [star_trivial] using
        (posDef_add_transpose_mul_inv_mul hG hW hker).dotProduct_mulVec_pos hx_ne
    rw [add_mulVec, dotProduct_add, hquad] at hpos
    linarith
  have hdot1 : g + μ⁻¹ * a = μ * (g + a) := by
    have hdot := congrArg (x ⬝ᵥ ·) hrow1
    have hATy : x ⬝ᵥ (Aᵀ *ᵥ y) = μ⁻¹ * a := by
      rw [hy_eq, mulVec_smul, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
        ← mulVec_transpose, transpose_transpose]
    rwa [dotProduct_add, hATy, dotProduct_smul, smul_eq_mul, add_mulVec, dotProduct_add,
      hquad] at hdot
  have hlin : μ * (a + g) + a = 0 :=
    (mul_eq_zero.mp (show (μ - 1) * (μ * (a + g) + a) = 0 by
      have hmul := congrArg (μ * ·) hdot1
      have hinv : μ * (μ⁻¹ * a) = a := by rw [← mul_assoc, mul_inv_cancel₀ hμ0, one_mul]
      linear_combination -hmul + hinv)).resolve_left (sub_ne_zero.mpr hμ1)
  have ha_pos : 0 < a := lt_of_le_of_ne ha_nn fun ha0 ↦ by
    rw [← ha0, add_zero, zero_add] at hlin; exact mul_ne_zero hμ0 (by linarith) hlin
  exact ⟨x, hx_ne, ha_pos, hlin⟩

/-- **Rees--Greif (2007) real spectral enclosure**: every real eigenvalue lies in
`{1, -1} ∪ (-1, 0)`. -/
theorem eigenvalue_blockDiagALPrecond_mem {G : Matrix n n ℝ} {A : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hG : G.PosSemidef) (hW : W.PosDef) (hA : A.HasFullRowRank)
    (hker : LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ ((blockDiagALPrecond G A W)⁻¹ * fromBlocks G Aᵀ A 0)) :
    μ = 1 ∨ μ = -1 ∨ μ ∈ Set.Ioo (-1 : ℝ) 0 := by
  obtain ⟨v, hv, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  rcases blockDiagALPrecond_eigenvalue_dichotomy hG hW hA hker hv heig with rfl | ⟨x, _, ha, hlin⟩
  · exact Or.inl rfl
  · right
    rcases (show 0 ≤ x ⬝ᵥ (G *ᵥ x) by
      simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg x).eq_or_lt with hg0 | hgpos
    · left; rw [← hg0, add_zero] at hlin; nlinarith
    · right; exact ⟨by nlinarith, by nlinarith⟩

/-- **Rees--Greif (2007) SPD real spectral enclosure**: when `G.PosDef`, every real eigenvalue lies
in `{1} ∪ (-1, 0)`. -/
theorem eigenvalue_blockDiagALPrecond_mem_of_posDef {G : Matrix n n ℝ} {A : Matrix m n ℝ}
    {W : Matrix m m ℝ} (hG : G.PosDef) (hW : W.PosDef) (hA : A.HasFullRowRank)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ ((blockDiagALPrecond G A W)⁻¹ * fromBlocks G Aᵀ A 0)) :
    μ = 1 ∨ μ ∈ Set.Ioo (-1 : ℝ) 0 := by
  have hker : LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥ := by
    refine eq_bot_iff.mpr fun x ⟨hGx, _⟩ ↦ ?_
    have hGx' : G *ᵥ x = 0 := hGx
    exact hG.mulVec_injective (by simpa only [mulVec_zero] using hGx')
  obtain ⟨v, hv, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  rcases blockDiagALPrecond_eigenvalue_dichotomy hG.posSemidef hW hA hker hv heig with
    rfl | ⟨x, hx, ha, hlin⟩
  · exact Or.inl rfl
  · right
    have hgpos : 0 < x ⬝ᵥ (G *ᵥ x) := by simpa only [star_trivial] using hG.dotProduct_mulVec_pos hx
    exact ⟨by nlinarith, by nlinarith⟩

open scoped ComplexOrder in
private lemma complex_eigenvalue_real_of_posDef_symm {I : Type*} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} (hP : P.PosDef) (hM : M.IsSymm)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((P⁻¹ * M).map Complex.ofReal)) :
    μ.im = 0 ∧ μ.re ∈ spectrum ℝ (P⁻¹ * M) := by
  obtain ⟨z, hz, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hPC := isUnit_map_ofReal_iff.mpr hP.isUnit
  have hinv : P⁻¹.map Complex.ofReal = (P.map Complex.ofReal)⁻¹ :=
    map_nonsing_inv Complex.ofRealHom P
  have hgen : M.map Complex.ofReal *ᵥ z = μ • (P.map Complex.ofReal *ᵥ z) := by
    have hmul := congrArg (P.map Complex.ofReal *ᵥ ·) heig
    rwa [map_ofReal_mul, hinv, mulVec_mulVec, ← Matrix.mul_assoc,
      isUnit_mul_inv hPC, Matrix.one_mul, mulVec_smul] at hmul
  have hdot := congrArg (star z ⬝ᵥ ·) hgen
  have hqP_ne : ((fun i ↦ (z i).re) ⬝ᵥ (P *ᵥ fun i ↦ (z i).re) +
      (fun i ↦ (z i).im) ⬝ᵥ (P *ᵥ fun i ↦ (z i).im)) ≠ 0 := by
    have hne : star z ⬝ᵥ (P.map Complex.ofReal *ᵥ z) ≠ 0 :=
      (hP.map_ofReal.dotProduct_mulVec_pos hz).ne'
    rwa [dotProduct_map_ofReal_mulVec hP.isHermitian z, ne_eq, Complex.ofReal_eq_zero] at hne
  rw [dotProduct_smul, smul_eq_mul, dotProduct_map_ofReal_mulVec (isHermitian_iff_isSymm.mpr hM) z,
    dotProduct_map_ofReal_mulVec hP.isHermitian z] at hdot
  have hμ_im : μ.im = 0 := by
    have him := congrArg Complex.im hdot
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him.symm).resolve_right hqP_ne
  refine ⟨hμ_im, ?_⟩
  rw [show μ = (μ.re : ℂ) from Complex.ext rfl hμ_im] at heig
  by_cases hzr : (fun i ↦ (z i).re) ≠ 0
  · refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun i ↦ (z i).re, hzr, ?_⟩
    ext i; have hi := congrArg Complex.re (congrFun heig i)
    simp only [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] at hi ⊢
    rwa [← congrFun (mulVec_re (P⁻¹ * M) z) i] at hi
  · refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun i ↦ (z i).im, fun hzi ↦
      hz (funext fun i ↦ Complex.ext (congrFun (not_not.mp hzr) i) (congrFun hzi i)), ?_⟩
    ext i; have hi := congrArg Complex.im (congrFun heig i)
    simp only [Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul] at hi ⊢
    rwa [← congrFun (mulVec_im (P⁻¹ * M) z) i] at hi

/-- **Rees--Greif (2007) complex spectral enclosure**: every complex eigenvalue is real and lies
in `{1, -1} ∪ (-1, 0)`. -/
theorem complex_eigenvalue_blockDiagALPrecond_mem {G : Matrix n n ℝ} {A : Matrix m n ℝ}
    {W : Matrix m m ℝ} (hG : G.PosSemidef) (hW : W.PosDef) (hA : A.HasFullRowRank)
    (hker : LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ
      (((blockDiagALPrecond G A W)⁻¹ * fromBlocks G Aᵀ A 0).map Complex.ofReal)) :
    μ.im = 0 ∧ (μ.re = 1 ∨ μ.re = -1 ∨ μ.re ∈ Set.Ioo (-1 : ℝ) 0) := by
  have hM : (fromBlocks G Aᵀ A 0).IsSymm := by
    rw [Matrix.IsSymm, fromBlocks_transpose, transpose_transpose, transpose_zero,
      hG.isHermitian.isSymm.eq]
  obtain ⟨him, hre⟩ := complex_eigenvalue_real_of_posDef_symm
    (posDef_blockDiagALPrecond hG hW hker) hM hμ
  exact ⟨him, eigenvalue_blockDiagALPrecond_mem hG hW hA hker hre⟩

/-- **Rees--Greif (2007) SPD complex spectral enclosure**: when `G.PosDef`, every complex
eigenvalue is real and lies in `{1} ∪ (-1, 0)`. -/
theorem complex_eigenvalue_blockDiagALPrecond_mem_of_posDef {G : Matrix n n ℝ} {A : Matrix m n ℝ}
    {W : Matrix m m ℝ} (hG : G.PosDef) (hW : W.PosDef) (hA : A.HasFullRowRank)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ
      (((blockDiagALPrecond G A W)⁻¹ * fromBlocks G Aᵀ A 0).map Complex.ofReal)) :
    μ.im = 0 ∧ (μ.re = 1 ∨ μ.re ∈ Set.Ioo (-1 : ℝ) 0) := by
  have hM : (fromBlocks G Aᵀ A 0).IsSymm := by
    rw [Matrix.IsSymm, fromBlocks_transpose, transpose_transpose, transpose_zero,
      hG.isHermitian.isSymm.eq]
  obtain ⟨him, hre⟩ := complex_eigenvalue_real_of_posDef_symm
    (posDef_blockDiagALPrecond_of_posDef A hG hW) hM hμ
  exact ⟨him, eigenvalue_blockDiagALPrecond_mem_of_posDef hG hW hA hre⟩

end BlockDiagALReal

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete SPD Rees--Greif witness on `Fin 2` / `Fin 1`: `H = 1`, `A = [1, 0]`, `W = 1` gives
exact geometric multiplicity `2` at eigenvalue `1` and remaining eigenvalue `-1 / 2 ∈ (-1, 0)`. -/
theorem exists_blockDiagALPrecond_posDef_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ) (W : Matrix (Fin 1) (Fin 1) ℝ),
      H.PosDef ∧ A.HasFullRowRank ∧ W.PosDef ∧
      (blockDiagALPrecond H A W).PosDef ∧
      Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' ((blockDiagALPrecond H A W)⁻¹ * fromBlocks H Aᵀ A 0)) 1) = 2 ∧
      (-1 / 2 : ℝ) ∈ spectrum ℝ ((blockDiagALPrecond H A W)⁻¹ * fromBlocks H Aᵀ A 0) ∧
      (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let W : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hH : H.PosDef := PosDef.one; have hW : W.PosDef := PosDef.one
  have hA : A.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨fun j ↦ if j = 0 then y 0 else 0, by ext i; fin_cases i; simp [A, mulVec, dotProduct]⟩
  have hP_pos : (blockDiagALPrecond H A W).PosDef := posDef_blockDiagALPrecond_of_posDef A hH hW
  have hneg_half_eig :
      ((blockDiagALPrecond H A W)⁻¹ * fromBlocks H Aᵀ A 0) *ᵥ
        Sum.elim (![1, 0] : Fin 2 → ℝ) (![-2] : Fin 1 → ℝ) =
      (-1 / 2 : ℝ) • Sum.elim (![1, 0] : Fin 2 → ℝ) (![-2] : Fin 1 → ℝ) := by
    have hgen : fromBlocks H Aᵀ A 0 *ᵥ Sum.elim (![1, 0] : Fin 2 → ℝ) (![-2] : Fin 1 → ℝ) =
        (-1 / 2 : ℝ) • (blockDiagALPrecond H A W *ᵥ
          Sum.elim (![1, 0] : Fin 2 → ℝ) (![-2] : Fin 1 → ℝ)) := by
      have hW_inv : W⁻¹ = 1 := inv_one
      rw [blockDiagALPrecond_mulVec_sumElim, hW_inv, fromBlocks_mulVec, zero_mulVec, add_zero]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
      ext (i | j)
      · fin_cases i
        · change (H *ᵥ ![1, 0]) 0 + (Aᵀ *ᵥ ![-2]) 0 =
            (-1 / 2 : ℝ) * (((H + Aᵀ * 1 * A) *ᵥ ![1, 0]) 0)
          simp [H, A, Matrix.mul_apply, mulVec, dotProduct]; norm_num
        · change (H *ᵥ ![1, 0]) 1 + (Aᵀ *ᵥ ![-2]) 1 =
            (-1 / 2 : ℝ) * (((H + Aᵀ * 1 * A) *ᵥ ![1, 0]) 1)
          simp [H, A, Matrix.mul_apply, mulVec, dotProduct]
      · fin_cases j
        change (A *ᵥ ![1, 0]) 0 = (-1 / 2 : ℝ) * ((W *ᵥ ![-2]) 0)
        simp [W, A, mulVec, dotProduct]
    have hmul := congrArg ((blockDiagALPrecond H A W)⁻¹ *ᵥ ·) hgen
    rwa [mulVec_smul, mulVec_mulVec, mulVec_mulVec, isUnit_inv_mul hP_pos.isUnit,
      one_mulVec] at hmul
  have hneg_half_mem :
      (-1 / 2 : ℝ) ∈ spectrum ℝ ((blockDiagALPrecond H A W)⁻¹ * fromBlocks H Aᵀ A 0) :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, fun h0 ↦ by
      have := congrFun h0 (.inl 0); norm_num at this, hneg_half_eig⟩
  let L_al := ((blockDiagALPrecond H A W)⁻¹ * fromBlocks H Aᵀ A 0).mulVecLin
  have hfin_one : Module.finrank ℝ (Module.End.eigenspace L_al 1) = 2 := by
    have hge : 2 ≤ Module.finrank ℝ (Module.End.eigenspace L_al 1) :=
      card_le_finrank_eigenspace_one_blockDiagALPrecond (A := A)
        hH.posSemidef hW (eq_bot_iff.mpr fun x ⟨hGx, _⟩ ↦
          hH.mulVec_injective (by simpa only [mulVec_zero] using (show H *ᵥ x = 0 from hGx)))
    have hdisj : Disjoint (Module.End.eigenspace L_al 1) (Module.End.eigenspace L_al (-1 / 2)) :=
      Submodule.disjoint_def.mpr fun v hv1 hv2 ↦ by
        rw [Module.End.mem_eigenspace_iff] at hv1 hv2
        have hsub : ((1 : ℝ) - (-1 / 2)) • v = 0 := by rw [sub_smul, ← hv1, ← hv2, sub_self]
        exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
    have hsum := Submodule.finrank_add_finrank_le_of_disjoint hdisj
    have hpos_nh : 1 ≤ Module.finrank ℝ (Module.End.eigenspace L_al (-1 / 2)) := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      have hmem : Sum.elim (![1, 0] : Fin 2 → ℝ) (![-2] : Fin 1 → ℝ) ∈
          Module.End.eigenspace L_al (-1 / 2) := by
        rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]; exact hneg_half_eig
      exact absurd (congrFun (congrArg Subtype.val
        (finrank_zero_iff_forall_zero.mp h0 ⟨_, hmem⟩)) (.inl 0)) (by norm_num)
    have hdim : Module.finrank ℝ (Fin 2 ⊕ Fin 1 → ℝ) = 3 := by simp
    rw [hdim] at hsum; omega
  exact ⟨H, A, W, hH, hA, hW, hP_pos, hfin_one, hneg_half_mem, by norm_num⟩

/-- Singular-PSD Rees--Greif witness on `Fin 2` / `Fin 1`: `G = diag(0, 1)` satisfies
`G.PosSemidef`, `¬ G.PosDef`, `G.nullity = 1`, `ker G ∩ ker A = ⊥`,
`(blockDiagALPrecond G A W).PosDef`, and `-1 ∈ spectrum ℝ`. -/
theorem exists_blockDiagALPrecond_singular_psd_witness :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ) (W : Matrix (Fin 1) (Fin 1) ℝ),
      G.PosSemidef ∧ ¬ G.PosDef ∧ G.nullity = 1 ∧ A.HasFullRowRank ∧ W.PosDef ∧
      LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥ ∧
      (blockDiagALPrecond G A W).PosDef ∧
      (-1 : ℝ) ∈ spectrum ℝ ((blockDiagALPrecond G A W)⁻¹ * fromBlocks G Aᵀ A 0) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let W : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hG : G.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hG_not : ¬ G.PosDef := fun h ↦ by
    have hpos := h.dotProduct_mulVec_pos (x := (![1, 0] : Fin 2 → ℝ))
      (fun h0 ↦ by have := congrFun h0 0; norm_num at this)
    simp [G, mulVec, dotProduct] at hpos
  have hG_null : G.nullity = 1 := by
    classical
    have hset : ({i : Fin 2 | (![0, 1] : Fin 2 → ℝ) i = 0} : Finset (Fin 2)) = {0} := by
      ext i; fin_cases i <;> simp
    rw [nullity_diagonal, hset]; rfl
  have hA : A.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨fun j ↦ if j = 0 then y 0 else 0, by ext i; fin_cases i; simp [A, mulVec, dotProduct]⟩
  have hW : W.PosDef := PosDef.one
  have hker : LinearMap.ker G.mulVecLin ⊓ LinearMap.ker A.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hGx, hAx⟩; ext i; fin_cases i
    · simpa [A, mulVec, dotProduct] using congrFun hAx 0
    · simpa [G, mulVec, dotProduct] using congrFun hGx 1
  have hx_ker : (![1, 0] : Fin 2 → ℝ) ∈ LinearMap.ker G.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]; ext i; fin_cases i <;> simp [G, mulVec, dotProduct]
  exact ⟨G, A, W, hG, hG_not, hG_null, hA, hW, hker, posDef_blockDiagALPrecond hG hW hker,
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, fun h0 ↦ by
      have := congrFun h0 (.inl 0); norm_num at this,
      blockDiagALPrecond_inv_mul_mulVec_neg_one hG hW hker hx_ker⟩⟩

end Witnesses

end Matrix
