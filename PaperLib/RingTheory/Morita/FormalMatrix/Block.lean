module

public import PaperLib.RingTheory.Morita.Context.Defs
public import PaperLib.RingTheory.Morita.FormalMatrix.Defs
public import PaperLib.RingTheory.Noetherian.FormalTriangular
public import Mathlib.Algebra.Module.PUnit

import Mathlib.Tactic.Abel

/-!
# Block Morita Decompositions, Triangular Embeddings, and Associativity Converse

This module develops block decompositions and Morita context bridges for formal matrix rings:

* Empty, subsingleton, and unique index specializations
  (`Ring.FormalMatrix.instSubsingletonOfIsEmpty`, `Ring.FormalMatrix.subsingletonRingEquiv`,
  `Ring.FormalMatrix.uniqueRingEquiv`).
* Restrictions of formal matrix pairings along embeddings (`Ring.FormalMatrixPairing.restrict`) and
  diamond-free rectangular off-diagonal bimodules (`Ring.BlockBimodule`) with associative two-block
  Morita decompositions (`Ring.FormalMatrixPairing.sumMoritaPairing`,
  `Ring.FormalMatrix.sumRingEquiv`, `Ring.FormalMatrix.sumBijectiveRingEquiv`,
  `Ring.FormalMatrix.finSuccBlockRingEquiv`).
* Bridges embedding `FormalTriangular` and `Algebra.MoritaPairing.MatrixRing` into `FormalMatrix`
  and realizing `FormalTriangular` as a zero-pairing `MoritaPairing`
  (`Algebra.MoritaPairing.ofTriangular`, `Algebra.MoritaPairing.triangularMatrixRingEquiv`,
  `Ring.FormalMatrixPairing.ofTriangular`, `Ring.FormalMatrix.triangularRingEquiv`,
  `Ring.FormalMatrixPairing.ofMoritaPairing`, `Ring.FormalMatrix.moritaRingEquiv`).
* The associativity converse for `2 × 2` formal matrix multiplication
  (`Algebra.MoritaPairing.ofBlockMulAssoc`).

## Main declarations

* `Ring.FormalMatrix.instSubsingletonOfIsEmpty`, `Ring.FormalMatrix.subsingletonRingEquiv`,
  `Ring.FormalMatrix.uniqueRingEquiv`.
* `Ring.FormalMatrixPairing.restrict`, `Ring.BlockBimodule`,
  `Ring.FormalMatrixPairing.sumMoritaPairing`, `Ring.FormalMatrix.sumRingEquiv`,
  `Ring.FormalMatrix.sumBijectiveRingEquiv`, `Ring.FormalMatrix.finSuccBlockRingEquiv`.
* `Algebra.MoritaPairing.ofTriangular`, `Algebra.MoritaPairing.triangularMatrixRingEquiv`,
  `Ring.FormalMatrixPairing.ofTriangular`, `Ring.FormalMatrix.triangularRingEquiv`,
  `Ring.FormalMatrixPairing.ofMoritaPairing`, `Ring.FormalMatrix.moritaRingEquiv`.
* `Algebra.MoritaPairing.blockMul`, `Algebra.MoritaPairing.ofBlockMulAssoc`.

## References

* Valeriya Kirova, *Formal Matrix Rings with the Involution Property*, arXiv:2610.04709 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MulOpposite

namespace Ring

/-! ### 1. Empty, Subsingleton, and Unique Formal Matrix Rings -/

namespace FormalMatrix

section DegenerateIndex

variable {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)] {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] {C : FormalMatrixPairing R M}

/-- When the index type `ι` is empty, `FormalMatrix C` is a subsingleton (zero ring). -/
instance instSubsingletonOfIsEmpty [IsEmpty ι] : Subsingleton (FormalMatrix C) :=
  subsingleton_iff.mpr fun i ↦ IsEmpty.elim inferInstance i

/-- For a subsingleton index type `ι` with `i₀ : ι`, `FormalMatrix C` is isomorphic to `R i₀`. -/
def subsingletonRingEquiv [Fintype ι] [DecidableEq ι] [Subsingleton ι]
    (C : FormalMatrixPairing R M) (i₀ : ι) : FormalMatrix C ≃+* R i₀ where
  toFun x := x.diag i₀
  invFun r :=
    ⟨fun j ↦ if h : i₀ = j then h ▸ r else 0,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  left_inv x := by
    ext i j hij
    · by_cases h : i₀ = i
      · subst h; simp
      · exact absurd (Subsingleton.elim i₀ i) h
    · exact absurd (Subsingleton.elim i j) hij
  right_inv r := by simp
  map_mul' x y := by
    simp only [mul_diag]
    have hsum : (∑ k : ι, if hk : i₀ ≠ k then
        C.mulDiag hk (x.offDiag i₀ k hk) (y.offDiag k i₀ hk.symm) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [Subsingleton.elim i₀ k]
    rw [hsum, add_zero]
  map_add' _ _ := rfl

@[simp, grind =]
theorem subsingletonRingEquiv_apply [Fintype ι] [DecidableEq ι] [Subsingleton ι]
    (C : FormalMatrixPairing R M) (i₀ : ι) (x : FormalMatrix C) :
    subsingletonRingEquiv C i₀ x = x.diag i₀ := rfl

@[simp, grind =]
theorem subsingletonRingEquiv_symm_apply_diag [Fintype ι] [DecidableEq ι] [Subsingleton ι]
    (C : FormalMatrixPairing R M) (i₀ j : ι) (r : R i₀) :
    ((subsingletonRingEquiv C i₀).symm r).diag j = if h : i₀ = j then h ▸ r else 0 := rfl

/-- For a `Unique` index type `ι`, `FormalMatrix C ≃+* R default`. -/
def uniqueRingEquiv [Fintype ι] [DecidableEq ι] [Unique ι] (C : FormalMatrixPairing R M) :
    FormalMatrix C ≃+* R default :=
  subsingletonRingEquiv C default

@[simp, grind =]
theorem uniqueRingEquiv_apply [Fintype ι] [DecidableEq ι] [Unique ι]
    (C : FormalMatrixPairing R M) (x : FormalMatrix C) :
    uniqueRingEquiv C x = x.diag default := rfl

@[simp, grind =]
theorem uniqueRingEquiv_symm_apply_diag [Fintype ι] [DecidableEq ι] [Unique ι]
    (C : FormalMatrixPairing R M) (r : R default) :
    ((uniqueRingEquiv C).symm r).diag default = r := by
  simp [uniqueRingEquiv]

end DegenerateIndex

end FormalMatrix

/-! ### 2. Restriction Along Embeddings and Block Bimodules -/

namespace FormalMatrixPairing

section Restrict

variable {ι ι₀ : Type*} {R : ι → Type*} [∀ i, Ring (R i)] {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]

/-- Restriction of a formal matrix pairing along an embedding `f : ι₀ ↪ ι`. -/
def restrict (f : ι₀ ↪ ι) (C : FormalMatrixPairing R M) :
    FormalMatrixPairing (fun i ↦ R (f i)) (fun i j ↦ M (f i) (f j)) where
  mulDiag hij := C.mulDiag (f.injective.ne hij)
  mulOff hij hjk hik := C.mulOff (f.injective.ne hij) (f.injective.ne hjk) (f.injective.ne hik)
  mulDiag_smul_left _ := C.mulDiag_smul_left _
  mulDiag_smul_right _ := C.mulDiag_smul_right _
  mulDiag_balance _ := C.mulDiag_balance _
  mulOff_smul_left _ _ _ := C.mulOff_smul_left _ _ _
  mulOff_smul_right _ _ _ := C.mulOff_smul_right _ _ _
  mulOff_balance _ _ _ := C.mulOff_balance _ _ _
  assoc_diag_self _ := C.assoc_diag_self _
  assoc_diag_off _ _ _ := C.assoc_diag_off _ _ _
  assoc_off_diag _ _ _ := C.assoc_off_diag _ _ _
  assoc_off_self _ _ _ := C.assoc_off_self _ _ _
  assoc_off_off _ _ _ _ _ _ := C.assoc_off_off _ _ _ _ _ _

@[simp, grind =]
theorem restrict_mulDiag (f : ι₀ ↪ ι) (C : FormalMatrixPairing R M)
    {i j : ι₀} (hij : i ≠ j) (x : M (f i) (f j)) (y : M (f j) (f i)) :
    (C.restrict f).mulDiag hij x y = C.mulDiag (f.injective.ne hij) x y := rfl

@[simp, grind =]
theorem restrict_mulOff (f : ι₀ ↪ ι) (C : FormalMatrixPairing R M)
    {i j k : ι₀} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x : M (f i) (f j)) (y : M (f j) (f k)) :
    (C.restrict f).mulOff hij hjk hik x y =
      C.mulOff (f.injective.ne hij) (f.injective.ne hjk) (f.injective.ne hik) x y := rfl

end Restrict

end FormalMatrixPairing

section BlockBimoduleDefs

/-- Diamond-free rectangular off-diagonal block bimodule `∏ i₁ i₂, M (f₁ i₁) (f₂ i₂)` attached to
a formal matrix pairing `C` and disjoint embeddings `f₁ : ι₁ ↪ ι`, `f₂ : ι₂ ↪ ι`. -/
@[ext]
structure BlockBimodule {ι ι₁ ι₂ : Type*} {R : ι → Type*} [∀ i, Ring (R i)]
    {M : ι → ι → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)]
    [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]
    (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) where
  /-- Matrix entry at block position `(i₁, i₂)`. -/
  entry : ∀ i₁ : ι₁, ∀ i₂ : ι₂, M (f₁ i₁) (f₂ i₂)

namespace BlockBimodule

section AddOps

variable {ι ι₁ ι₂ : Type*} {R : ι → Type*} [∀ i, Ring (R i)]
  {M : ι → ι → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)]
  [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]
  {C : FormalMatrixPairing R M} {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
  {hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂}

instance instZero : Zero (BlockBimodule C hf) where zero := ⟨0⟩
instance instInhabited : Inhabited (BlockBimodule C hf) where default := 0
instance instAdd : Add (BlockBimodule C hf) where
  add x y := ⟨fun i₁ i₂ ↦ x.entry i₁ i₂ + y.entry i₁ i₂⟩
instance instNeg : Neg (BlockBimodule C hf) where neg x := ⟨fun i₁ i₂ ↦ -x.entry i₁ i₂⟩
instance instSub : Sub (BlockBimodule C hf) where
  sub x y := ⟨fun i₁ i₂ ↦ x.entry i₁ i₂ - y.entry i₁ i₂⟩

@[simp, grind =]
theorem zero_entry (i₁ : ι₁) (i₂ : ι₂) : (0 : BlockBimodule C hf).entry i₁ i₂ = 0 := rfl
@[simp, grind =]
theorem add_entry (x y : BlockBimodule C hf) (i₁ : ι₁) (i₂ : ι₂) :
    (x + y).entry i₁ i₂ = x.entry i₁ i₂ + y.entry i₁ i₂ := rfl
@[simp, grind =]
theorem neg_entry (x : BlockBimodule C hf) (i₁ : ι₁) (i₂ : ι₂) :
    (-x).entry i₁ i₂ = -x.entry i₁ i₂ := rfl
@[simp, grind =]
theorem sub_entry (x y : BlockBimodule C hf) (i₁ : ι₁) (i₂ : ι₂) :
    (x - y).entry i₁ i₂ = x.entry i₁ i₂ - y.entry i₁ i₂ := rfl

instance instAddCommGroup : AddCommGroup (BlockBimodule C hf) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul n x := ⟨fun i₁ i₂ ↦ n • x.entry i₁ i₂⟩
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul z x := ⟨fun i₁ i₂ ↦ z • x.entry i₁ i₂⟩
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext i₁ i₂; exact SubNegMonoid.zsmul_succ' n (x.entry i₁ i₂)
  zsmul_neg' n x := by ext i₁ i₂; exact SubNegMonoid.zsmul_neg' n (x.entry i₁ i₂)
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

@[simp, grind =]
theorem nsmul_entry (n : ℕ) (x : BlockBimodule C hf) (i₁ : ι₁) (i₂ : ι₂) :
    (n • x).entry i₁ i₂ = n • x.entry i₁ i₂ := rfl
@[simp, grind =]
theorem zsmul_entry (z : ℤ) (x : BlockBimodule C hf) (i₁ : ι₁) (i₂ : ι₂) :
    (z • x).entry i₁ i₂ = z • x.entry i₁ i₂ := rfl

end AddOps

section BlockSMulLeft

variable {ι ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
  {R : ι → Type*} [∀ i, Ring (R i)] {M : ι → ι → Type*} [∀ i j, AddCommGroup (M i j)]
  [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] {C : FormalMatrixPairing R M}
  {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι} {hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂}

/-- Left scalar action of `FormalMatrix (C.restrict f₁)` on `BlockBimodule C hf`. -/
instance instSMulLeft : SMul (FormalMatrix (C.restrict f₁)) (BlockBimodule C hf) where
  smul X B :=
    ⟨fun i₁ i₂ ↦ X.diag i₁ • B.entry i₁ i₂ +
      ∑ k₁ : ι₁, if hk : i₁ ≠ k₁ then
        C.mulOff (f₁.injective.ne hk) (hf k₁ i₂) (hf i₁ i₂) (X.offDiag i₁ k₁ hk) (B.entry k₁ i₂)
      else 0⟩

@[simp, grind =]
theorem smul_left_entry (X : FormalMatrix (C.restrict f₁)) (B : BlockBimodule C hf)
    (i₁ : ι₁) (i₂ : ι₂) :
    (X • B).entry i₁ i₂ = X.diag i₁ • B.entry i₁ i₂ +
      ∑ k₁ : ι₁, if hk : i₁ ≠ k₁ then
        C.mulOff (f₁.injective.ne hk) (hf k₁ i₂) (hf i₁ i₂) (X.offDiag i₁ k₁ hk) (B.entry k₁ i₂)
      else 0 := rfl

end BlockSMulLeft

section BlockSMulRight

variable {ι ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
  {R : ι → Type*} [∀ i, Ring (R i)] {M : ι → ι → Type*} [∀ i j, AddCommGroup (M i j)]
  [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] {C : FormalMatrixPairing R M}
  {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι} {hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂}

/-- Right scalar action of `(FormalMatrix (C.restrict f₂))ᵐᵒᵖ` on `BlockBimodule C hf`. -/
instance instSMulRight : SMul (FormalMatrix (C.restrict f₂))ᵐᵒᵖ (BlockBimodule C hf) where
  smul Y B :=
    ⟨fun i₁ i₂ ↦ op (Y.unop.diag i₂) • B.entry i₁ i₂ +
      ∑ k₂ : ι₂, if hk : k₂ ≠ i₂ then
        C.mulOff (hf i₁ k₂) (f₂.injective.ne hk) (hf i₁ i₂)
          (B.entry i₁ k₂) (Y.unop.offDiag k₂ i₂ hk)
      else 0⟩

@[simp, grind =]
theorem smul_right_entry (Y : (FormalMatrix (C.restrict f₂))ᵐᵒᵖ) (B : BlockBimodule C hf)
    (i₁ : ι₁) (i₂ : ι₂) :
    (Y • B).entry i₁ i₂ = op (Y.unop.diag i₂) • B.entry i₁ i₂ +
      ∑ k₂ : ι₂, if hk : k₂ ≠ i₂ then
        C.mulOff (hf i₁ k₂) (f₂.injective.ne hk) (hf i₁ i₂)
          (B.entry i₁ k₂) (Y.unop.offDiag k₂ i₂ hk)
      else 0 := rfl

end BlockSMulRight

end BlockBimodule

end BlockBimoduleDefs

/-! ### 3. Two-Block Morita Decomposition via Corner Embedding -/

section SumEmbedding

variable {ι ι₁ ι₂ : Type*}

/-- Disjoint sum embedding `ι₁ ⊕ ι₂ ↪ ι` constructed from `f₁`, `f₂`, and `hf`. -/
def sumEmbedding (f₁ : ι₁ ↪ ι) (f₂ : ι₂ ↪ ι) (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) :
    ι₁ ⊕ ι₂ ↪ ι where
  toFun := Sum.elim f₁ f₂
  inj' a b h := by
    rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂
    · exact congrArg Sum.inl (f₁.injective h)
    · exact absurd h (hf a₁ b₂)
    · exact absurd h.symm (hf b₁ a₂)
    · exact congrArg Sum.inr (f₂.injective h)

@[grind =]
theorem sumEmbedding_inl (f₁ : ι₁ ↪ ι) (f₂ : ι₂ ↪ ι) (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (i₁ : ι₁) :
    sumEmbedding f₁ f₂ hf (Sum.inl i₁) = f₁ i₁ := rfl

@[grind =]
theorem sumEmbedding_inr (f₁ : ι₁ ↪ ι) (f₂ : ι₂ ↪ ι) (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (i₂ : ι₂) :
    sumEmbedding f₁ f₂ hf (Sum.inr i₂) = f₂ i₂ := rfl

end SumEmbedding

end Ring

end

section SumMoritaHelpers

open MulOpposite

namespace Ring

variable {ι ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {R : ι → Type*} [∀ i, Ring (R i)] {M : ι → ι → Type*} [∀ i j, AddCommGroup (M i j)]
  [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]

private abbrev SumFM (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) :=
  FormalMatrix (C.restrict (sumEmbedding f₁ f₂ hf))

private def injTL (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) : FormalMatrix (C.restrict f₁) →+ SumFM C hf where
  toFun X :=
    { diag := fun s ↦ match s with | Sum.inl i₁ => X.diag i₁ | Sum.inr _ => 0
      offDiag := fun s t hst ↦ match s, t with
        | Sum.inl i₁, Sum.inl j₁ => X.offDiag i₁ j₁ (fun h ↦ hst (congrArg Sum.inl h))
        | _, _ => 0 }
  map_zero' := by
    ext s t hst
    · rcases s with _ | _ <;> rfl
    · revert hst; rcases s with _ | _ <;> rcases t with _ | _ <;> intro hst <;> rfl
  map_add' _ _ := by
    ext s t hst
    · rcases s with _ | _ <;> first | rfl | exact (add_zero 0).symm
    · revert hst; rcases s with _ | _ <;> rcases t with _ | _ <;> intro hst <;>
        first | rfl | exact (add_zero 0).symm

@[simp] private lemma injTL_diag_inr (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (X : FormalMatrix (C.restrict f₁)) (i₂ : ι₂) :
    (injTL C hf X).diag (Sum.inr i₂) = 0 := rfl
@[simp] private lemma injTL_offDiag_inr (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (X : FormalMatrix (C.restrict f₁))
    (i₂ : ι₂) (t : ι₁ ⊕ ι₂) (h : Sum.inr i₂ ≠ t) :
    (injTL C hf X).offDiag (Sum.inr i₂) t h = 0 := by rcases t <;> rfl
@[simp] private lemma injTL_offDiag_right_inr (C : FormalMatrixPairing R M)
    {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι} (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂)
    (X : FormalMatrix (C.restrict f₁)) (s : ι₁ ⊕ ι₂) (j₂ : ι₂) (h : s ≠ Sum.inr j₂) :
    (injTL C hf X).offDiag s (Sum.inr j₂) h = 0 := by rcases s <;> rfl

private def injBR (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) : FormalMatrix (C.restrict f₂) →+ SumFM C hf where
  toFun Y :=
    { diag := fun s ↦ match s with | Sum.inl _ => 0 | Sum.inr i₂ => Y.diag i₂
      offDiag := fun s t hst ↦ match s, t with
        | Sum.inr i₂, Sum.inr j₂ => Y.offDiag i₂ j₂ (fun h ↦ hst (congrArg Sum.inr h))
        | _, _ => 0 }
  map_zero' := by
    ext s t hst
    · rcases s with _ | _ <;> rfl
    · revert hst; rcases s with _ | _ <;> rcases t with _ | _ <;> intro hst <;> rfl
  map_add' _ _ := by
    ext s t hst
    · rcases s with _ | _ <;> first | rfl | exact (add_zero 0).symm
    · revert hst; rcases s with _ | _ <;> rcases t with _ | _ <;> intro hst <;>
        first | rfl | exact (add_zero 0).symm

@[simp] private lemma injBR_diag_inl (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (Y : FormalMatrix (C.restrict f₂)) (i₁ : ι₁) :
    (injBR C hf Y).diag (Sum.inl i₁) = 0 := rfl
@[simp] private lemma injBR_offDiag_inl (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (Y : FormalMatrix (C.restrict f₂))
    (i₁ : ι₁) (t : ι₁ ⊕ ι₂) (h : Sum.inl i₁ ≠ t) :
    (injBR C hf Y).offDiag (Sum.inl i₁) t h = 0 := by rcases t <;> rfl
@[simp] private lemma injBR_offDiag_right_inl (C : FormalMatrixPairing R M)
    {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι} (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂)
    (Y : FormalMatrix (C.restrict f₂)) (s : ι₁ ⊕ ι₂) (j₁ : ι₁) (h : s ≠ Sum.inl j₁) :
    (injBR C hf Y).offDiag s (Sum.inl j₁) h = 0 := by rcases s <;> rfl

private def injTR (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) : BlockBimodule C hf →+ SumFM C hf where
  toFun B :=
    { diag := fun _ ↦ 0
      offDiag := fun s t _ ↦ match s, t with
        | Sum.inl i₁, Sum.inr i₂ => B.entry i₁ i₂
        | _, _ => 0 }
  map_zero' := by
    ext s t hst
    · rfl
    · revert hst; rcases s with _ | _ <;> rcases t with _ | _ <;> intro hst <;> rfl
  map_add' _ _ := by
    ext s t hst
    · exact (add_zero 0).symm
    · revert hst; rcases s with _ | _ <;> rcases t with _ | _ <;> intro hst <;>
        first | rfl | exact (add_zero 0).symm

@[simp] private lemma injTR_diag (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (B : BlockBimodule C hf) (s : ι₁ ⊕ ι₂) :
    (injTR C hf B).diag s = 0 := rfl
@[simp] private lemma injTR_offDiag_inr (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (B : BlockBimodule C hf)
    (i₂ : ι₂) (t : ι₁ ⊕ ι₂) (h : Sum.inr i₂ ≠ t) :
    (injTR C hf B).offDiag (Sum.inr i₂) t h = 0 := by rcases t <;> rfl
@[simp] private lemma injTR_offDiag_right_inl (C : FormalMatrixPairing R M)
    {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι} (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂)
    (B : BlockBimodule C hf) (s : ι₁ ⊕ ι₂) (j₁ : ι₁) (h : s ≠ Sum.inl j₁) :
    (injTR C hf B).offDiag s (Sum.inl j₁) h = 0 := by rcases s <;> rfl

private def injBL (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) :
    BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm) →+ SumFM C hf where
  toFun G :=
    { diag := fun _ ↦ 0
      offDiag := fun s t _ ↦ match s, t with
        | Sum.inr i₂, Sum.inl i₁ => G.entry i₂ i₁
        | _, _ => 0 }
  map_zero' := by
    ext s t hst
    · rfl
    · revert hst; rcases s with _ | _ <;> rcases t with _ | _ <;> intro hst <;> rfl
  map_add' _ _ := by
    ext s t hst
    · exact (add_zero 0).symm
    · revert hst; rcases s with _ | _ <;> rcases t with _ | _ <;> intro hst <;>
        first | rfl | exact (add_zero 0).symm

@[simp] private lemma injBL_diag (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (G : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm))
    (s : ι₁ ⊕ ι₂) : (injBL C hf G).diag s = 0 := rfl
@[simp] private lemma injBL_offDiag_inl (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (G : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm))
    (i₁ : ι₁) (t : ι₁ ⊕ ι₂) (h : Sum.inl i₁ ≠ t) :
    (injBL C hf G).offDiag (Sum.inl i₁) t h = 0 := by rcases t <;> rfl
@[simp] private lemma injBL_offDiag_right_inr (C : FormalMatrixPairing R M)
    {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι} (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂)
    (G : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm))
    (s : ι₁ ⊕ ι₂) (j₂ : ι₂) (h : s ≠ Sum.inr j₂) :
    (injBL C hf G).offDiag s (Sum.inr j₂) h = 0 := by rcases s <;> rfl

private lemma injTL_injective (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) : Function.Injective (injTL C hf) := by
  intro x y h
  ext i₁ j₁ hij₁
  · exact congrArg (fun z : SumFM C hf ↦ z.diag (Sum.inl i₁)) h
  · exact congrArg (fun z : SumFM C hf ↦ z.offDiag (Sum.inl i₁) (Sum.inl j₁)
      (by simpa using hij₁)) h

private lemma injBR_injective (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) : Function.Injective (injBR C hf) := by
  intro x y h
  ext i₂ j₂ hij₂
  · exact congrArg (fun z : SumFM C hf ↦ z.diag (Sum.inr i₂)) h
  · exact congrArg (fun z : SumFM C hf ↦ z.offDiag (Sum.inr i₂) (Sum.inr j₂)
      (by simpa using hij₂)) h

private lemma injTR_injective (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) : Function.Injective (injTR C hf) := by
  intro x y h
  ext i₁ i₂
  exact congrArg (fun z : SumFM C hf ↦ z.offDiag (Sum.inl i₁) (Sum.inr i₂) Sum.inl_ne_inr) h

private lemma injBL_injective (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) : Function.Injective (injBL C hf) := by
  intro x y h
  ext i₂ i₁
  exact congrArg (fun z : SumFM C hf ↦ z.offDiag (Sum.inr i₂) (Sum.inl i₁) Sum.inr_ne_inl) h

private def blockMulFst (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (B : BlockBimodule C hf)
    (G : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm)) : FormalMatrix (C.restrict f₁) where
  diag i₁ := ∑ k₂ : ι₂, C.mulDiag (hf i₁ k₂) (B.entry i₁ k₂) (G.entry k₂ i₁)
  offDiag i₁ j₁ hij := ∑ k₂ : ι₂, C.mulOff (hf i₁ k₂) (hf j₁ k₂).symm (f₁.injective.ne hij)
    (B.entry i₁ k₂) (G.entry k₂ j₁)

private def blockMulSnd (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (G : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm))
    (B : BlockBimodule C hf) : FormalMatrix (C.restrict f₂) where
  diag i₂ := ∑ k₁ : ι₁, C.mulDiag (hf k₁ i₂).symm (G.entry i₂ k₁) (B.entry k₁ i₂)
  offDiag i₂ j₂ hij := ∑ k₁ : ι₁, C.mulOff (hf k₁ i₂).symm (hf k₁ j₂) (f₂.injective.ne hij)
    (G.entry i₂ k₁) (B.entry k₁ j₂)

private lemma injTL_mul_injTL (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (X₁ X₂ : FormalMatrix (C.restrict f₁)) :
    injTL C hf X₁ * injTL C hf X₂ = injTL C hf (X₁ * X₂) := by
  ext s t hst
  · rcases s with i₁ | i₂
    · simp only [FormalMatrix.mul_diag, Fintype.sum_sum_type, injTL_offDiag_right_inr,
        map_zero, AddMonoidHom.zero_apply, Finset.sum_const_zero, add_zero, dite_eq_ite, ite_self]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
      by_cases h : i₁ = k
      · subst h; simp only [ne_eq, not_true_eq_false, ↓reduceDIte]; rfl
      · simp only [ne_eq, Sum.inl.injEq, h, not_false_eq_true, ↓reduceDIte]; rfl
    · simp [FormalMatrix.mul_diag]
  · rcases s with i₁ | i₂ <;> rcases t with j₁ | j₂
    · simp only [FormalMatrix.mul_offDiag, Fintype.sum_sum_type, injTL_offDiag_right_inr,
        injTL_offDiag_inr, map_zero, Finset.sum_const_zero, add_zero, dite_eq_ite, ite_self]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
      by_cases h₁ : i₁ = k
      · subst h₁; simp only [ne_eq, Sum.inl.injEq, not_true_eq_false, false_and, ↓reduceDIte]; rfl
      · by_cases h₂ : k = j₁
        · subst h₂
          simp only [ne_eq, Sum.inl.injEq, not_true_eq_false, and_false, ↓reduceDIte]; rfl
        · simp only [ne_eq, Sum.inl.injEq, h₁, h₂, not_false_eq_true, and_self, ↓reduceDIte]; rfl
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]

private lemma injBR_mul_injBR (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (Y₁ Y₂ : FormalMatrix (C.restrict f₂)) :
    injBR C hf Y₁ * injBR C hf Y₂ = injBR C hf (Y₁ * Y₂) := by
  ext s t hst
  · rcases s with i₁ | i₂
    · simp [FormalMatrix.mul_diag]
    · simp only [FormalMatrix.mul_diag, Fintype.sum_sum_type, injBR_offDiag_right_inl,
        map_zero, AddMonoidHom.zero_apply, Finset.sum_const_zero, zero_add, dite_eq_ite, ite_self]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
      by_cases h : i₂ = k
      · subst h; simp only [ne_eq, not_true_eq_false, ↓reduceDIte]; rfl
      · simp only [ne_eq, Sum.inr.injEq, h, not_false_eq_true, ↓reduceDIte]; rfl
  · rcases s with i₁ | i₂ <;> rcases t with j₁ | j₂
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp only [FormalMatrix.mul_offDiag, Fintype.sum_sum_type, injBR_offDiag_inl,
        injBR_offDiag_right_inl, map_zero, Finset.sum_const_zero, zero_add, dite_eq_ite, ite_self]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
      by_cases h₁ : i₂ = k
      · subst h₁; simp only [ne_eq, Sum.inr.injEq, not_true_eq_false, false_and, ↓reduceDIte]; rfl
      · by_cases h₂ : k = j₂
        · subst h₂
          simp only [ne_eq, Sum.inr.injEq, not_true_eq_false, and_false, ↓reduceDIte]; rfl
        · simp only [ne_eq, Sum.inr.injEq, h₁, h₂, not_false_eq_true, and_self, ↓reduceDIte]; rfl

private lemma injTL_mul_injTR (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (X : FormalMatrix (C.restrict f₁))
    (B : BlockBimodule C hf) :
    injTL C hf X * injTR C hf B = injTR C hf (X • B) := by
  ext s t hst
  · rcases s with i₁ | i₂
    · simp [FormalMatrix.mul_diag]
    · simp [FormalMatrix.mul_diag]
  · rcases s with i₁ | i₂ <;> rcases t with j₁ | j₂
    · simp [FormalMatrix.mul_offDiag]
    · simp only [FormalMatrix.mul_offDiag, Fintype.sum_sum_type, injTR_diag, op_zero, zero_smul,
        add_zero, injTL_offDiag_right_inr, map_zero, AddMonoidHom.zero_apply,
        Finset.sum_const_zero, dite_eq_ite, ite_self]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
      by_cases h : i₁ = k
      · subst h
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceDIte]; rfl
      · simp only [ne_eq, Sum.inl.injEq, Sum.inl_ne_inr, h, not_false_eq_true, and_self,
          ↓reduceDIte]; rfl
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]

private lemma injTR_mul_injBR (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (B : BlockBimodule C hf)
    (Y : FormalMatrix (C.restrict f₂)) :
    injTR C hf B * injBR C hf Y = injTR C hf (op Y • B) := by
  ext s t hst
  · rcases s with i₁ | i₂
    · simp [FormalMatrix.mul_diag]
    · simp [FormalMatrix.mul_diag]
  · rcases s with i₁ | i₂ <;> rcases t with j₁ | j₂
    · simp [FormalMatrix.mul_offDiag]
    · simp only [FormalMatrix.mul_offDiag, Fintype.sum_sum_type, injTR_diag, injBR_offDiag_inl,
        smul_zero, zero_add, injTR_offDiag_right_inl, map_zero, Finset.sum_const_zero,
        dite_eq_ite, ite_self]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
      by_cases h : k = j₂
      · subst h
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceDIte]; rfl
      · simp only [ne_eq, Sum.inl_ne_inr, Sum.inr.injEq, h, not_false_eq_true, and_self,
          ↓reduceDIte]; rfl
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]

private lemma injTR_mul_injBL (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (B : BlockBimodule C hf)
    (G : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm)) :
    injTR C hf B * injBL C hf G = injTL C hf (blockMulFst C hf B G) := by
  ext s t hst
  · rcases s with i₁ | i₂
    · simp only [FormalMatrix.mul_diag, injTR_diag, injBL_diag, mul_zero, zero_add,
        Fintype.sum_sum_type, injTR_offDiag_right_inl, map_zero, AddMonoidHom.zero_apply,
        Finset.sum_const_zero, dite_eq_ite, ite_self]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [ne_eq, Sum.inl_ne_inr, not_false_eq_true, ↓reduceDIte]; rfl
    · simp [FormalMatrix.mul_diag]
  · rcases s with i₁ | i₂ <;> rcases t with j₁ | j₂
    · simp only [FormalMatrix.mul_offDiag, injTR_diag, zero_smul, injBL_diag, op_zero, add_zero,
        Fintype.sum_sum_type, injTR_offDiag_right_inl, map_zero, AddMonoidHom.zero_apply,
        Finset.sum_const_zero, zero_add, dite_eq_ite, ite_self]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [ne_eq, Sum.inl_ne_inr, Sum.inr_ne_inl, not_false_eq_true, and_self,
          ↓reduceDIte]; rfl
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]

private lemma injBL_mul_injTL (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂)
    (G : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm))
    (X : FormalMatrix (C.restrict f₁)) :
    injBL C hf G * injTL C hf X = injBL C hf (op X • G) := by
  ext s t hst
  · rcases s with i₁ | i₂
    · simp [FormalMatrix.mul_diag]
    · simp [FormalMatrix.mul_diag]
  · rcases s with i₁ | i₂ <;> rcases t with j₁ | j₂
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp only [FormalMatrix.mul_offDiag, Fintype.sum_sum_type, injBL_diag, injTL_offDiag_inr,
        smul_zero, zero_add, injBL_offDiag_right_inr, map_zero, Finset.sum_const_zero,
        add_zero, dite_eq_ite, ite_self]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
      by_cases h : k = j₁
      · subst h
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceDIte]; rfl
      · simp only [ne_eq, Sum.inr_ne_inl, Sum.inl.injEq, h, not_false_eq_true, and_self,
          ↓reduceDIte]; rfl
    · simp [FormalMatrix.mul_offDiag]

private lemma injBR_mul_injBL (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (Y : FormalMatrix (C.restrict f₂))
    (G : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm)) :
    injBR C hf Y * injBL C hf G = injBL C hf (Y • G) := by
  ext s t hst
  · rcases s with i₁ | i₂
    · simp [FormalMatrix.mul_diag]
    · simp [FormalMatrix.mul_diag]
  · rcases s with i₁ | i₂ <;> rcases t with j₁ | j₂
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp only [FormalMatrix.mul_offDiag, Fintype.sum_sum_type, injBL_diag, op_zero, zero_smul,
        add_zero, injBR_offDiag_right_inl, map_zero, AddMonoidHom.zero_apply,
        Finset.sum_const_zero, zero_add, dite_eq_ite, ite_self]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ ?_)
      by_cases h : i₂ = k
      · subst h
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceDIte]; rfl
      · simp only [ne_eq, Sum.inr.injEq, Sum.inr_ne_inl, h, not_false_eq_true, and_self,
          ↓reduceDIte]; rfl
    · simp [FormalMatrix.mul_offDiag]

private lemma injBL_mul_injTR (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂)
    (G : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm)) (B : BlockBimodule C hf) :
    injBL C hf G * injTR C hf B = injBR C hf (blockMulSnd C hf G B) := by
  ext s t hst
  · rcases s with i₁ | i₂
    · simp [FormalMatrix.mul_diag]
    · simp only [FormalMatrix.mul_diag, injBL_diag, injTR_diag, mul_zero, zero_add,
        Fintype.sum_sum_type, injBL_offDiag_right_inr, map_zero, AddMonoidHom.zero_apply,
        Finset.sum_const_zero, add_zero, dite_eq_ite, ite_self]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [ne_eq, Sum.inr_ne_inl, not_false_eq_true, ↓reduceDIte]; rfl
  · rcases s with i₁ | i₂ <;> rcases t with j₁ | j₂
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp only [FormalMatrix.mul_offDiag, injBL_diag, zero_smul, injTR_diag, op_zero, add_zero,
        zero_add, Fintype.sum_sum_type, injBL_offDiag_right_inr, map_zero,
        AddMonoidHom.zero_apply, Finset.sum_const_zero, dite_eq_ite, ite_self]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [ne_eq, Sum.inr_ne_inl, Sum.inl_ne_inr, not_false_eq_true, and_self,
          ↓reduceDIte]; rfl

private lemma injTL_one_add_injBR_one (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) :
    injTL C hf 1 + injBR C hf 1 = 1 := by
  ext s t hst
  · rcases s with i₁ | i₂
    · simp; rfl
    · simp; rfl
  · rcases s with i₁ | i₂ <;> rcases t with j₁ | j₂
    · simp; rfl
    · simp
    · simp
    · simp; rfl

private lemma injTL_mul_injBR (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (X : FormalMatrix (C.restrict f₁))
    (Y : FormalMatrix (C.restrict f₂)) : injTL C hf X * injBR C hf Y = 0 := by
  ext s t hst
  · rcases s with _ | _ <;> simp [FormalMatrix.mul_diag]
  · rcases s with _ | _ <;> rcases t with _ | _
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag, Fintype.sum_sum_type]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]

private lemma injBR_mul_injTL (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (Y : FormalMatrix (C.restrict f₂))
    (X : FormalMatrix (C.restrict f₁)) : injBR C hf Y * injTL C hf X = 0 := by
  ext s t hst
  · rcases s with _ | _ <;> simp [FormalMatrix.mul_diag]
  · rcases s with _ | _ <;> rcases t with _ | _
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag, Fintype.sum_sum_type]
    · simp [FormalMatrix.mul_offDiag]

private lemma injTL_mul_injBL (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (X : FormalMatrix (C.restrict f₁))
    (G : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm)) :
    injTL C hf X * injBL C hf G = 0 := by
  ext s t hst
  · rcases s with _ | _
    · simp [FormalMatrix.mul_diag, Fintype.sum_sum_type]
    · simp [FormalMatrix.mul_diag]
  · rcases s with _ | _ <;> rcases t with _ | _
    · simp [FormalMatrix.mul_offDiag, Fintype.sum_sum_type]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]

private lemma injTR_mul_injTL (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (B : BlockBimodule C hf)
    (X : FormalMatrix (C.restrict f₁)) : injTR C hf B * injTL C hf X = 0 := by
  ext s t hst
  · rcases s with _ | _
    · simp [FormalMatrix.mul_diag, Fintype.sum_sum_type]
    · simp [FormalMatrix.mul_diag]
  · rcases s with _ | _ <;> rcases t with _ | _
    · simp [FormalMatrix.mul_offDiag, Fintype.sum_sum_type]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]

private lemma injTR_mul_injTR (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (B₁ B₂ : BlockBimodule C hf) :
    injTR C hf B₁ * injTR C hf B₂ = 0 := by
  ext s t hst
  · rcases s with _ | _ <;> simp [FormalMatrix.mul_diag]
  · rcases s with _ | _ <;> rcases t with _ | _ <;> simp [FormalMatrix.mul_offDiag]

private lemma injBL_mul_injBL (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂)
    (G₁ G₂ : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm)) :
    injBL C hf G₁ * injBL C hf G₂ = 0 := by
  ext s t hst
  · rcases s with _ | _ <;> simp [FormalMatrix.mul_diag]
  · rcases s with _ | _ <;> rcases t with _ | _ <;> simp [FormalMatrix.mul_offDiag]

private lemma injBL_mul_injBR (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂)
    (G : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm)) (Y : FormalMatrix (C.restrict f₂)) :
    injBL C hf G * injBR C hf Y = 0 := by
  ext s t hst
  · rcases s with _ | _
    · simp [FormalMatrix.mul_diag]
    · simp [FormalMatrix.mul_diag, Fintype.sum_sum_type]
  · rcases s with _ | _ <;> rcases t with _ | _
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag, Fintype.sum_sum_type]

private lemma injBR_mul_injTR (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) (Y : FormalMatrix (C.restrict f₂))
    (B : BlockBimodule C hf) : injBR C hf Y * injTR C hf B = 0 := by
  ext s t hst
  · rcases s with _ | _
    · simp [FormalMatrix.mul_diag]
    · simp [FormalMatrix.mul_diag, Fintype.sum_sum_type]
  · rcases s with _ | _ <;> rcases t with _ | _
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag]
    · simp [FormalMatrix.mul_offDiag, Fintype.sum_sum_type]

end Ring

end SumMoritaHelpers

@[expose] public section

open MulOpposite

namespace Ring

section SumMorita

variable {ι ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {R : ι → Type*} [∀ i, Ring (R i)] {M : ι → ι → Type*} [∀ i j, AddCommGroup (M i j)]
  [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]

/-- Left `FormalMatrix (C.restrict f₁)`-module structure on `BlockBimodule C hf`. -/
instance BlockBimodule.instModuleLeft (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    {hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂} :
    Module (FormalMatrix (C.restrict f₁)) (BlockBimodule C hf) where
  one_smul B := by
    refine injTR_injective C hf ?_
    have hsum : injTR C hf ((1 : FormalMatrix (C.restrict f₁)) • B) =
        (injTL C hf 1 + injBR C hf 1) * injTR C hf B := by
      rw [add_mul, injBR_mul_injTR, add_zero, injTL_mul_injTR]
    rw [injTL_one_add_injBR_one, one_mul] at hsum
    exact hsum
  mul_smul X₁ X₂ B := by
    refine injTR_injective C hf ?_
    rw [← injTL_mul_injTR, ← injTL_mul_injTL, mul_assoc, injTL_mul_injTR, injTL_mul_injTR]
  smul_zero X := by
    refine injTR_injective C hf ?_
    rw [← injTL_mul_injTR, map_zero, mul_zero]
  smul_add X B₁ B₂ := by
    refine injTR_injective C hf ?_
    rw [← injTL_mul_injTR, map_add, mul_add, injTL_mul_injTR, injTL_mul_injTR, map_add]
  add_smul X₁ X₂ B := by
    refine injTR_injective C hf ?_
    rw [← injTL_mul_injTR, map_add, add_mul, injTL_mul_injTR, injTL_mul_injTR, map_add]
  zero_smul B := by
    refine injTR_injective C hf ?_
    rw [← injTL_mul_injTR, map_zero, zero_mul, map_zero]

/-- Right `FormalMatrix (C.restrict f₂)`-module structure (`Module ...ᵐᵒᵖ`) on
`BlockBimodule C hf`. -/
instance BlockBimodule.instModuleRight (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    {hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂} :
    Module (FormalMatrix (C.restrict f₂))ᵐᵒᵖ (BlockBimodule C hf) where
  one_smul B := by
    refine injTR_injective C hf ?_
    have hsum : injTR C hf ((1 : (FormalMatrix (C.restrict f₂))ᵐᵒᵖ) • B) =
        injTR C hf B * (injTL C hf 1 + injBR C hf 1) := by
      rw [mul_add, injTR_mul_injTL, zero_add, injTR_mul_injBR]; rfl
    rw [injTL_one_add_injBR_one, mul_one] at hsum
    exact hsum
  mul_smul Y₁ Y₂ B := by
    refine injTR_injective C hf ?_
    change injTR C hf (op (Y₂.unop * Y₁.unop) • B) = injTR C hf (Y₁ • (Y₂ • B))
    rw [← injTR_mul_injBR, ← injBR_mul_injBR, ← mul_assoc, injTR_mul_injBR, injTR_mul_injBR]
    rfl
  smul_zero Y := by
    refine injTR_injective C hf ?_
    have hY : Y = op Y.unop := (op_unop Y).symm
    rw [hY, ← injTR_mul_injBR, map_zero, zero_mul]
  smul_add Y B₁ B₂ := by
    refine injTR_injective C hf ?_
    have hY : Y = op Y.unop := (op_unop Y).symm
    rw [hY, ← injTR_mul_injBR, map_add, add_mul, injTR_mul_injBR, injTR_mul_injBR, map_add]
  add_smul Y₁ Y₂ B := by
    refine injTR_injective C hf ?_
    change injTR C hf (op (Y₁.unop + Y₂.unop) • B) = injTR C hf (Y₁ • B + Y₂ • B)
    rw [← injTR_mul_injBR, map_add, mul_add, injTR_mul_injBR, injTR_mul_injBR, map_add]
    rfl
  zero_smul B := by
    refine injTR_injective C hf ?_
    change injTR C hf (op (0 : FormalMatrix (C.restrict f₂)) • B) = injTR C hf 0
    rw [← injTR_mul_injBR, map_zero, mul_zero, map_zero]

/-- Commutativity of the left and right block actions on `BlockBimodule C hf`. -/
instance BlockBimodule.instSMulCommClass (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι}
    {hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂} :
    SMulCommClass (FormalMatrix (C.restrict f₁)) (FormalMatrix (C.restrict f₂))ᵐᵒᵖ
      (BlockBimodule C hf) where
  smul_comm X Y B := by
    refine injTR_injective C hf ?_
    have hY : Y = op Y.unop := (op_unop Y).symm
    rw [hY, ← injTL_mul_injTR, ← injTR_mul_injBR, ← mul_assoc, injTL_mul_injTR, injTR_mul_injBR]

/-- Embedding `Unit ↪ Fin (n + 1)` selecting `Fin.last n`. -/
def finLastEmb (n : ℕ) : Unit ↪ Fin (n + 1) :=
  ⟨fun _ ↦ Fin.last n, fun _ _ _ ↦ rfl⟩

@[simp, grind =]
theorem finLastEmb_apply (n : ℕ) (u : Unit) : finLastEmb n u = Fin.last n := rfl

/-- `Fin.castSuccEmb i` is disjoint from `finLastEmb n u`. -/
theorem castSuccEmb_ne_finLastEmb {n : ℕ} (i : Fin n) (u : Unit) :
    Fin.castSuccEmb i ≠ finLastEmb n u :=
  (Fin.castSucc_lt_last i).ne

/-- Disjointness of left and right injections composed with `e : ι₁ ⊕ ι₂ ≃ ι`. -/
theorem sumEquiv_inl_ne_inr {ι ι₁ ι₂ : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) (i₁ : ι₁) (i₂ : ι₂) :
    (Function.Embedding.trans ⟨Sum.inl, fun _ _ h ↦ Sum.inl.inj h⟩ e.toEmbedding) i₁ ≠
      (Function.Embedding.trans ⟨Sum.inr, fun _ _ h ↦ Sum.inr.inj h⟩ e.toEmbedding) i₂ :=
  fun h ↦ Sum.inl_ne_inr (e.injective h)

end SumMorita

end Ring

end

public section

open MulOpposite

namespace Ring

section SumMoritaPublic

variable {ι ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  {R : ι → Type*} [∀ i, Ring (R i)] {M : ι → ι → Type*} [∀ i j, AddCommGroup (M i j)]
  [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
  [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]

/-- Two-block `ℤ`-linear Morita pairing associated to disjoint embeddings `f₁ : ι₁ ↪ ι` and
`f₂ : ι₂ ↪ ι`. -/
def FormalMatrixPairing.sumMoritaPairing (C : FormalMatrixPairing R M)
    {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι} (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) :
    Algebra.MoritaPairing ℤ (FormalMatrix (C.restrict f₁)) (FormalMatrix (C.restrict f₂))
      (BlockBimodule C hf) (BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm)) where
  fstPairing :=
    { toFun := fun B ↦
        { toFun := blockMulFst C hf B
          map_add' := fun G₁ G₂ ↦ injTL_injective C hf <| by
            rw [← injTR_mul_injBL, map_add, mul_add, injTR_mul_injBL, injTR_mul_injBL, map_add]
          map_smul' := fun z G ↦ by
            let f : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm) →+
                FormalMatrix (C.restrict f₁) :=
              ⟨⟨blockMulFst C hf B, injTL_injective C hf <| by
                rw [← injTR_mul_injBL, map_zero, mul_zero, map_zero]⟩,
                fun G₁ G₂ ↦ injTL_injective C hf <| by
                  rw [← injTR_mul_injBL, map_add, mul_add, injTR_mul_injBL, injTR_mul_injBL,
                    map_add]⟩
            exact map_zsmul f z G }
      map_add' := fun B₁ B₂ ↦ LinearMap.ext fun G ↦ injTL_injective C hf <| by
        dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← injTR_mul_injBL, map_add, add_mul, injTR_mul_injBL, injTR_mul_injBL, map_add]
      map_smul' := fun z B ↦ LinearMap.ext fun G ↦ by
        let f : BlockBimodule C hf →+ FormalMatrix (C.restrict f₁) :=
          ⟨⟨fun x ↦ blockMulFst C hf x G, injTL_injective C hf <| by
            rw [← injTR_mul_injBL, map_zero, zero_mul, map_zero]⟩,
            fun B₁ B₂ ↦ injTL_injective C hf <| by
              rw [← injTR_mul_injBL, map_add, add_mul, injTR_mul_injBL, injTR_mul_injBL,
                map_add]⟩
        exact map_zsmul f z B }
  sndPairing :=
    { toFun := fun G ↦
        { toFun := blockMulSnd C hf G
          map_add' := fun B₁ B₂ ↦ injBR_injective C hf <| by
            rw [← injBL_mul_injTR, map_add, mul_add, injBL_mul_injTR, injBL_mul_injTR, map_add]
          map_smul' := fun z B ↦ by
            let f : BlockBimodule C hf →+ FormalMatrix (C.restrict f₂) :=
              ⟨⟨blockMulSnd C hf G, injBR_injective C hf <| by
                rw [← injBL_mul_injTR, map_zero, mul_zero, map_zero]⟩,
                fun B₁ B₂ ↦ injBR_injective C hf <| by
                  rw [← injBL_mul_injTR, map_add, mul_add, injBL_mul_injTR, injBL_mul_injTR,
                    map_add]⟩
            exact map_zsmul f z B }
      map_add' := fun G₁ G₂ ↦ LinearMap.ext fun B ↦ injBR_injective C hf <| by
        dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← injBL_mul_injTR, map_add, add_mul, injBL_mul_injTR, injBL_mul_injTR, map_add]
      map_smul' := fun z G ↦ LinearMap.ext fun B ↦ by
        let f : BlockBimodule C (fun i₂ i₁ ↦ (hf i₁ i₂).symm) →+
            FormalMatrix (C.restrict f₂) :=
          ⟨⟨fun x ↦ blockMulSnd C hf x B, injBR_injective C hf <| by
            rw [← injBL_mul_injTR, map_zero, zero_mul, map_zero]⟩,
            fun G₁ G₂ ↦ injBR_injective C hf <| by
              rw [← injBL_mul_injTR, map_add, add_mul, injBL_mul_injTR, injBL_mul_injTR,
                map_add]⟩
        exact map_zsmul f z G }
  fstPairing_smul_left X B G := injTL_injective C hf <| by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← injTR_mul_injBL, ← injTL_mul_injTR, mul_assoc, injTR_mul_injBL, injTL_mul_injTL]
  fstPairing_smul_right X B G := injTL_injective C hf <| by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← injTR_mul_injBL, ← injBL_mul_injTL, ← mul_assoc, injTR_mul_injBL, injTL_mul_injTL]
  fstPairing_balance Y B G := injTL_injective C hf <| by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← injTR_mul_injBL, ← injTR_mul_injBR, mul_assoc, injBR_mul_injBL, injTR_mul_injBL]
  sndPairing_smul_left Y G B := injBR_injective C hf <| by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← injBL_mul_injTR, ← injBR_mul_injBL, mul_assoc, injBL_mul_injTR, injBR_mul_injBR]
  sndPairing_smul_right Y G B := injBR_injective C hf <| by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← injBL_mul_injTR, ← injTR_mul_injBR, ← mul_assoc, injBL_mul_injTR, injBR_mul_injBR]
  sndPairing_balance X G B := injBR_injective C hf <| by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← injBL_mul_injTR, ← injBL_mul_injTL, mul_assoc, injTL_mul_injTR, injBL_mul_injTR]
  fstPairing_smul_eq_sndPairing B₁ B₂ G := injTR_injective C hf <| by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← injTL_mul_injTR, ← injTR_mul_injBL, mul_assoc, injBL_mul_injTR, injTR_mul_injBR]
  sndPairing_smul_eq_fstPairing G₁ G₂ B := injBL_injective C hf <| by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← injBR_mul_injBL, ← injBL_mul_injTR, mul_assoc, injTR_mul_injBL, injBL_mul_injTL]

private def sumMatrixRingEquivSumFM (C : FormalMatrixPairing R M)
    {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι} (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂) :
    (C.sumMoritaPairing hf).MatrixRing ≃+* SumFM C hf where
  toFun m := injTL C hf m.tl + injTR C hf m.tr + injBL C hf m.bl + injBR C hf m.br
  invFun z :=
    { tl := ⟨fun i₁ ↦ z.diag (Sum.inl i₁),
        fun i₁ j₁ hij₁ ↦ z.offDiag (Sum.inl i₁) (Sum.inl j₁) (by simpa using hij₁)⟩
      tr := ⟨fun i₁ i₂ ↦ z.offDiag (Sum.inl i₁) (Sum.inr i₂) Sum.inl_ne_inr⟩
      bl := ⟨fun i₂ i₁ ↦ z.offDiag (Sum.inr i₂) (Sum.inl i₁) Sum.inr_ne_inl⟩
      br := ⟨fun i₂ ↦ z.diag (Sum.inr i₂),
        fun i₂ j₂ hij₂ ↦ z.offDiag (Sum.inr i₂) (Sum.inr j₂) (by simpa using hij₂)⟩ }
  left_inv m := by
    ext i₁ j₁ hij₁
    · change m.tl.diag i₁ + 0 + 0 + 0 = m.tl.diag i₁; simp
    · change m.tl.offDiag i₁ j₁ hij₁ + 0 + 0 + 0 = m.tl.offDiag i₁ j₁ hij₁; simp
    · change 0 + m.tr.entry i₁ j₁ + 0 + 0 = m.tr.entry i₁ j₁; simp
    · change 0 + 0 + m.bl.entry i₁ j₁ + 0 = m.bl.entry i₁ j₁; simp
    · change 0 + 0 + 0 + m.br.diag i₁ = m.br.diag i₁; simp
    · change 0 + 0 + 0 + m.br.offDiag i₁ j₁ hij₁ = m.br.offDiag i₁ j₁ hij₁; simp
  right_inv z := by
    ext s t hst
    · rcases s with i₁ | i₂
      · change z.diag (Sum.inl i₁) + 0 + 0 + 0 = z.diag (Sum.inl i₁); simp
      · change 0 + 0 + 0 + z.diag (Sum.inr i₂) = z.diag (Sum.inr i₂); simp
    · rcases s with i₁ | i₂ <;> rcases t with j₁ | j₂
      · change z.offDiag (Sum.inl i₁) (Sum.inl j₁) _ + 0 + 0 + 0 = _; simp
      · change 0 + z.offDiag (Sum.inl i₁) (Sum.inr j₂) _ + 0 + 0 = _; simp
      · change 0 + 0 + z.offDiag (Sum.inr i₂) (Sum.inl j₁) _ + 0 = _; simp
      · change 0 + 0 + 0 + z.offDiag (Sum.inr i₂) (Sum.inr j₂) _ = _; simp
  map_mul' x y := by
    rw [Algebra.MoritaPairing.MatrixRing.mul_tl, Algebra.MoritaPairing.MatrixRing.mul_tr,
      Algebra.MoritaPairing.MatrixRing.mul_bl, Algebra.MoritaPairing.MatrixRing.mul_br]
    change injTL C hf (x.tl * y.tl + blockMulFst C hf x.tr y.bl) +
        injTR C hf (x.tl • y.tr + op y.br • x.tr) +
        injBL C hf (op y.tl • x.bl + x.br • y.bl) +
        injBR C hf (blockMulSnd C hf x.bl y.tr + x.br * y.br) =
      (injTL C hf x.tl + injTR C hf x.tr + injBL C hf x.bl + injBR C hf x.br) *
        (injTL C hf y.tl + injTR C hf y.tr + injBL C hf y.bl + injBR C hf y.br)
    simp only [map_add, add_mul, mul_add]
    rw [injTL_mul_injTL, injTL_mul_injTR, injTL_mul_injBL, injTL_mul_injBR,
      injTR_mul_injTL, injTR_mul_injTR, injTR_mul_injBL, injTR_mul_injBR,
      injBL_mul_injTL, injBL_mul_injTR, injBL_mul_injBL, injBL_mul_injBR,
      injBR_mul_injTL, injBR_mul_injTR, injBR_mul_injBL, injBR_mul_injBR]
    abel
  map_add' x y := by
    rw [Algebra.MoritaPairing.MatrixRing.add_tl, Algebra.MoritaPairing.MatrixRing.add_tr,
      Algebra.MoritaPairing.MatrixRing.add_bl, Algebra.MoritaPairing.MatrixRing.add_br]
    simp only [map_add]
    abel

private def reindexToSumFMEquiv (C : FormalMatrixPairing R M) (e : ι₁ ⊕ ι₂ ≃ ι) :
    FormalMatrix (C.reindex e) ≃+* SumFM C (sumEquiv_inl_ne_inr e) where
  toFun z :=
    { diag := fun | Sum.inl i₁ => z.diag (Sum.inl i₁) | Sum.inr i₂ => z.diag (Sum.inr i₂)
      offDiag := fun s t hst ↦ match s, t with
        | Sum.inl i₁, Sum.inl j₁ => z.offDiag (Sum.inl i₁) (Sum.inl j₁) hst
        | Sum.inl i₁, Sum.inr j₂ => z.offDiag (Sum.inl i₁) (Sum.inr j₂) hst
        | Sum.inr i₂, Sum.inl j₁ => z.offDiag (Sum.inr i₂) (Sum.inl j₁) hst
        | Sum.inr i₂, Sum.inr j₂ => z.offDiag (Sum.inr i₂) (Sum.inr j₂) hst }
  invFun w :=
    { diag := fun | Sum.inl i₁ => w.diag (Sum.inl i₁) | Sum.inr i₂ => w.diag (Sum.inr i₂)
      offDiag := fun s t hst ↦ match s, t with
        | Sum.inl i₁, Sum.inl j₁ => w.offDiag (Sum.inl i₁) (Sum.inl j₁) hst
        | Sum.inl i₁, Sum.inr j₂ => w.offDiag (Sum.inl i₁) (Sum.inr j₂) hst
        | Sum.inr i₂, Sum.inl j₁ => w.offDiag (Sum.inr i₂) (Sum.inl j₁) hst
        | Sum.inr i₂, Sum.inr j₂ => w.offDiag (Sum.inr i₂) (Sum.inr j₂) hst }
  left_inv z := by
    ext s t hst
    · rcases s with _ | _ <;> rfl
    · rcases s with _ | _ <;> rcases t with _ | _ <;> rfl
  right_inv w := by
    ext s t hst
    · rcases s with _ | _ <;> rfl
    · rcases s with _ | _ <;> rcases t with _ | _ <;> rfl
  map_mul' x y := by
    ext s t hst
    · rcases s with i₁ | i₂ <;>
        · dsimp only
          rw [FormalMatrix.mul_diag, FormalMatrix.mul_diag]
          congr 1
          simp only [Fintype.sum_sum_type]
          congr 1
    · rcases s with i₁ | i₂ <;> rcases t with j₁ | j₂ <;>
        · dsimp only
          rw [FormalMatrix.mul_offDiag, FormalMatrix.mul_offDiag]
          congr 1
          simp only [Fintype.sum_sum_type]
          congr 1
  map_add' x y := by
    ext s t hst
    · rcases s with _ | _ <;> rfl
    · rcases s with _ | _ <;> rcases t with _ | _ <;> rfl

/-- Canonical ring equivalence decomposing `FormalMatrix C` into a `2 × 2` Morita matrix ring
along any bijection `e : ι₁ ⊕ ι₂ ≃ ι`. -/
def FormalMatrix.sumRingEquiv [Fintype ι] [DecidableEq ι] (C : FormalMatrixPairing R M)
    (e : ι₁ ⊕ ι₂ ≃ ι) :
    FormalMatrix C ≃+*
      (C.sumMoritaPairing
        (f₁ := Function.Embedding.trans ⟨Sum.inl, fun _ _ h ↦ Sum.inl.inj h⟩ e.toEmbedding)
        (f₂ := Function.Embedding.trans ⟨Sum.inr, fun _ _ h ↦ Sum.inr.inj h⟩ e.toEmbedding)
        (sumEquiv_inl_ne_inr e)).MatrixRing :=
  ((FormalMatrix.reindexRingEquiv e C).symm.trans (reindexToSumFMEquiv C e)).trans
    (sumMatrixRingEquivSumFM C _).symm

/-- Canonical ring equivalence decomposing `FormalMatrix C` into a `2 × 2` Morita matrix ring
along jointly surjective disjoint embeddings `f₁ : ι₁ ↪ ι` and `f₂ : ι₂ ↪ ι`. -/
noncomputable def FormalMatrix.sumBijectiveRingEquiv [Fintype ι] [DecidableEq ι]
    (C : FormalMatrixPairing R M) {f₁ : ι₁ ↪ ι} {f₂ : ι₂ ↪ ι} (hf : ∀ i₁ i₂, f₁ i₁ ≠ f₂ i₂)
    (hsurj : Function.Surjective (sumEmbedding f₁ f₂ hf)) :
    FormalMatrix C ≃+* (C.sumMoritaPairing hf).MatrixRing :=
  let e : ι₁ ⊕ ι₂ ≃ ι :=
    Equiv.ofBijective (sumEmbedding f₁ f₂ hf) ⟨(sumEmbedding f₁ f₂ hf).injective, hsurj⟩
  (FormalMatrix.reindexRingEquiv e C).symm.trans (sumMatrixRingEquivSumFM C hf).symm

/-- Canonical ring equivalence decomposing an `(n + 1) × (n + 1)` formal matrix ring
`FormalMatrix C` over `Fin (n + 1)` into a `2 × 2` Morita matrix ring between the `n × n`
upper-left block `FormalMatrix (C.restrict Fin.castSuccEmb)` and the `(n + 1)`-th corner
`FormalMatrix (C.restrict (finLastEmb n))` (isomorphic to `R (Fin.last n)` via
`uniqueRingEquiv`). -/
noncomputable def FormalMatrix.finSuccBlockRingEquiv {n : ℕ} {R : Fin (n + 1) → Type*}
    [∀ i, Ring (R i)] {M : Fin (n + 1) → Fin (n + 1) → Type*} [∀ i j, AddCommGroup (M i j)]
    [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
    [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] (C : FormalMatrixPairing R M) :
    FormalMatrix C ≃+*
      (C.sumMoritaPairing
        (f₁ := Fin.castSuccEmb) (f₂ := finLastEmb n)
        castSuccEmb_ne_finLastEmb).MatrixRing :=
  FormalMatrix.sumBijectiveRingEquiv C castSuccEmb_ne_finLastEmb <|
    Fin.lastCases ⟨Sum.inr (), rfl⟩ fun i ↦ ⟨Sum.inl i, rfl⟩

end SumMoritaPublic

end Ring

end

@[expose] public section

open MulOpposite

/-! ### 4. Triangular and Morita-Context Specializations, and Associativity Converse -/

namespace Algebra

namespace MoritaPairing

section TriangularBridge

universe v

variable (R A B : Type*) (M : Type v) [CommSemiring R] [Ring A] [Algebra R A] [Ring B]
  [Algebra R B] [AddCommGroup M] [Module R M] [Module A M] [Module Bᵐᵒᵖ M]

/-- Zero-pairing Morita context `ofTriangular R A B M` realizing `FormalTriangular A B M` as a
`2 × 2` generalized matrix ring. -/
def ofTriangular : MoritaPairing R A B M PUnit.{v + 1} where
  fstPairing := 0
  sndPairing := 0
  fstPairing_smul_left _ _ _ := by simp
  fstPairing_smul_right _ _ _ := by simp
  fstPairing_balance _ _ _ := by simp
  sndPairing_smul_left _ _ _ := by simp
  sndPairing_smul_right _ _ _ := by simp
  sndPairing_balance _ _ _ := by simp
  fstPairing_smul_eq_sndPairing _ _ _ := by simp
  sndPairing_smul_eq_fstPairing _ _ _ := Subsingleton.elim _ _

@[simp, grind =]
theorem ofTriangular_fstPairing : (ofTriangular R A B M).fstPairing = 0 := rfl
@[simp, grind =]
theorem ofTriangular_sndPairing : (ofTriangular R A B M).sndPairing = 0 := rfl

/-- Canonical ring equivalence `(ofTriangular R A B M).MatrixRing ≃+* FormalTriangular A B M`. -/
def triangularMatrixRingEquiv : (ofTriangular R A B M).MatrixRing ≃+* FormalTriangular A B M where
  toFun x := ⟨x.tl, x.tr, x.br⟩
  invFun y := ⟨y.fst, y.offDiag, PUnit.unit, y.snd⟩
  left_inv x := by ext <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := rfl

@[simp, grind =]
theorem triangularMatrixRingEquiv_apply (x : (ofTriangular R A B M).MatrixRing) :
    triangularMatrixRingEquiv R A B M x = ⟨x.tl, x.tr, x.br⟩ := rfl
@[simp, grind =]
theorem triangularMatrixRingEquiv_symm_apply (y : FormalTriangular A B M) :
    (triangularMatrixRingEquiv R A B M).symm y = ⟨y.fst, y.offDiag, PUnit.unit, y.snd⟩ := rfl

end TriangularBridge

section BlockMul

variable {A B P Q : Type*} [AddCommMonoid A] [Mul A] [AddCommMonoid B] [Mul B]
  [AddCommMonoid P] [SMul A P] [SMul Bᵐᵒᵖ P] [AddCommMonoid Q] [SMul B Q] [SMul Aᵐᵒᵖ Q]

/-- Raw `2 × 2` formal matrix multiplication on `A × P × Q × B` determined by bi-additive maps
`φ : P →+ Q →+ A` and `ψ : Q →+ P →+ B`. -/
def blockMul (φ : P →+ Q →+ A) (ψ : Q →+ P →+ B) (x y : A × P × Q × B) : A × P × Q × B :=
  (x.1 * y.1 + φ x.2.1 y.2.2.1,
   x.1 • y.2.1 + op y.2.2.2 • x.2.1,
   op y.1 • x.2.2.1 + x.2.2.2 • y.2.2.1,
   ψ x.2.2.1 y.2.1 + x.2.2.2 * y.2.2.2)

@[simp, grind =]
theorem blockMul_fst (φ : P →+ Q →+ A) (ψ : Q →+ P →+ B) (x y : A × P × Q × B) :
    (blockMul φ ψ x y).1 = x.1 * y.1 + φ x.2.1 y.2.2.1 := rfl
@[simp, grind =]
theorem blockMul_snd_fst (φ : P →+ Q →+ A) (ψ : Q →+ P →+ B) (x y : A × P × Q × B) :
    (blockMul φ ψ x y).2.1 = x.1 • y.2.1 + op y.2.2.2 • x.2.1 := rfl
@[simp, grind =]
theorem blockMul_snd_snd_fst (φ : P →+ Q →+ A) (ψ : Q →+ P →+ B) (x y : A × P × Q × B) :
    (blockMul φ ψ x y).2.2.1 = op y.1 • x.2.2.1 + x.2.2.2 • y.2.2.1 := rfl
@[simp, grind =]
theorem blockMul_snd_snd_snd (φ : P →+ Q →+ A) (ψ : Q →+ P →+ B) (x y : A × P × Q × B) :
    (blockMul φ ψ x y).2.2.2 = ψ x.2.2.1 y.2.1 + x.2.2.2 * y.2.2.2 := rfl

end BlockMul

section AssocConverse

variable {A B P Q : Type*} [Ring A] [Ring B]
  [AddCommGroup P] [Module A P] [Module Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module B Q] [Module Aᵐᵒᵖ Q]

/-- **Associativity converse for `2 × 2` formal matrix rings**: if the `2 × 2` block
multiplication `blockMul φ ψ` on `A × P × Q × B` is associative, then `φ` and `ψ` automatically
satisfy all bimodule linearity, balancing, and mixed associativity identities, yielding a canonical
`MoritaPairing ℤ A B P Q`. -/
def ofBlockMulAssoc (φ : P →+ Q →+ A) (ψ : Q →+ P →+ B)
    (hassoc : ∀ x y z : A × P × Q × B,
      blockMul φ ψ (blockMul φ ψ x y) z = blockMul φ ψ x (blockMul φ ψ y z)) :
    MoritaPairing ℤ A B P Q where
  fstPairing :=
    { toFun := fun p ↦ (φ p).toIntLinearMap
      map_add' := fun p₁ p₂ ↦ LinearMap.ext fun q ↦ by simp
      map_smul' := fun z p ↦ LinearMap.ext fun q ↦ by simp }
  sndPairing :=
    { toFun := fun q ↦ (ψ q).toIntLinearMap
      map_add' := fun q₁ q₂ ↦ LinearMap.ext fun p ↦ by simp
      map_smul' := fun z q ↦ LinearMap.ext fun p ↦ by simp }
  fstPairing_smul_left a p q := by
    simpa [blockMul] using congrArg Prod.fst (hassoc (a, 0, 0, 0) (0, p, 0, 0) (0, 0, q, 0))
  fstPairing_smul_right a p q := by
    simpa [blockMul] using (congrArg Prod.fst (hassoc (0, p, 0, 0) (0, 0, q, 0) (a, 0, 0, 0))).symm
  fstPairing_balance b p q := by
    simpa [blockMul] using congrArg Prod.fst (hassoc (0, p, 0, 0) (0, 0, 0, b) (0, 0, q, 0))
  sndPairing_smul_left b q p := by
    simpa [blockMul] using
      congrArg (fun u : A × P × Q × B ↦ u.2.2.2) (hassoc (0, 0, 0, b) (0, 0, q, 0) (0, p, 0, 0))
  sndPairing_smul_right b q p := by
    simpa [blockMul] using (congrArg (fun u : A × P × Q × B ↦ u.2.2.2)
      (hassoc (0, 0, q, 0) (0, p, 0, 0) (0, 0, 0, b))).symm
  sndPairing_balance a q p := by
    simpa [blockMul] using
      congrArg (fun u : A × P × Q × B ↦ u.2.2.2) (hassoc (0, 0, q, 0) (a, 0, 0, 0) (0, p, 0, 0))
  fstPairing_smul_eq_sndPairing p p' q := by
    simpa [blockMul] using
      congrArg (fun u : A × P × Q × B ↦ u.2.1) (hassoc (0, p, 0, 0) (0, 0, q, 0) (0, p', 0, 0))
  sndPairing_smul_eq_fstPairing q q' p := by
    simpa [blockMul] using
      congrArg (fun u : A × P × Q × B ↦ u.2.2.1) (hassoc (0, 0, q, 0) (0, p, 0, 0) (0, 0, q', 0))

@[simp, grind =]
theorem ofBlockMulAssoc_fstPairing (φ : P →+ Q →+ A) (ψ : Q →+ P →+ B)
    (hassoc : ∀ x y z : A × P × Q × B,
      blockMul φ ψ (blockMul φ ψ x y) z = blockMul φ ψ x (blockMul φ ψ y z))
    (p : P) (q : Q) : (ofBlockMulAssoc φ ψ hassoc).fstPairing p q = φ p q := rfl

@[simp, grind =]
theorem ofBlockMulAssoc_sndPairing (φ : P →+ Q →+ A) (ψ : Q →+ P →+ B)
    (hassoc : ∀ x y z : A × P × Q × B,
      blockMul φ ψ (blockMul φ ψ x y) z = blockMul φ ψ x (blockMul φ ψ y z))
    (q : Q) (p : P) : (ofBlockMulAssoc φ ψ hassoc).sndPairing q p = ψ q p := rfl

end AssocConverse

end MoritaPairing

end Algebra

namespace Ring

/-! ### 5. Embedding Morita Context Rings and Triangular Rings into `FormalMatrix` -/

section MoritaFormalBridge

universe u v

/-- Two-index family of diagonal rings `false ↦ A`, `true ↦ B` on `Bool`. -/
def twoBlockDiagRing (A : Type u) (B : Type u) : Bool → Type u
  | false => A
  | true => B

instance instRingTwoBlockDiagRing {A B : Type u} [Ring A] [Ring B] :
    ∀ b : Bool, Ring (twoBlockDiagRing A B b)
  | false => inferInstanceAs (Ring A)
  | true => inferInstanceAs (Ring B)

/-- Two-index family of off-diagonal bimodules `(false, true) ↦ P`, `(true, false) ↦ Q`, and
`PUnit` on the diagonal. -/
def twoBlockOffDiag (P : Type v) (Q : Type v) : Bool → Bool → Type v
  | false, true => P
  | true, false => Q
  | false, false => PUnit.{v + 1}
  | true, true => PUnit.{v + 1}

instance instAddCommGroupTwoBlockOffDiag {P Q : Type v} [AddCommGroup P] [AddCommGroup Q] :
    ∀ i j : Bool, AddCommGroup (twoBlockOffDiag P Q i j)
  | false, true => inferInstanceAs (AddCommGroup P)
  | true, false => inferInstanceAs (AddCommGroup Q)
  | false, false => inferInstanceAs (AddCommGroup PUnit)
  | true, true => inferInstanceAs (AddCommGroup PUnit)

instance instModuleLeftTwoBlockOffDiag {A B : Type u} {P Q : Type v} [Ring A] [Ring B]
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module B Q] :
    ∀ i j : Bool, Module (twoBlockDiagRing A B i) (twoBlockOffDiag P Q i j)
  | false, true => inferInstanceAs (Module A P)
  | true, false => inferInstanceAs (Module B Q)
  | false, false => inferInstanceAs (Module A PUnit)
  | true, true => inferInstanceAs (Module B PUnit)

instance instModuleRightTwoBlockOffDiag {A B : Type u} {P Q : Type v} [Ring A] [Ring B]
    [AddCommGroup P] [Module Bᵐᵒᵖ P] [AddCommGroup Q] [Module Aᵐᵒᵖ Q] :
    ∀ i j : Bool, Module (twoBlockDiagRing A B j)ᵐᵒᵖ (twoBlockOffDiag P Q i j)
  | false, true => inferInstanceAs (Module Bᵐᵒᵖ P)
  | true, false => inferInstanceAs (Module Aᵐᵒᵖ Q)
  | false, false => inferInstanceAs (Module Aᵐᵒᵖ PUnit)
  | true, true => inferInstanceAs (Module Bᵐᵒᵖ PUnit)

instance instSMulCommTwoBlockOffDiag {A B : Type u} {P Q : Type v} [Ring A] [Ring B]
    [AddCommGroup P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
    [AddCommGroup Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q] :
    ∀ i j : Bool, SMulCommClass (twoBlockDiagRing A B i) (twoBlockDiagRing A B j)ᵐᵒᵖ
      (twoBlockOffDiag P Q i j)
  | false, true => inferInstanceAs (SMulCommClass A Bᵐᵒᵖ P)
  | true, false => inferInstanceAs (SMulCommClass B Aᵐᵒᵖ Q)
  | false, false => inferInstanceAs (SMulCommClass A Aᵐᵒᵖ PUnit)
  | true, true => inferInstanceAs (SMulCommClass B Bᵐᵒᵖ PUnit)

/-- Formal matrix pairing on `Bool` realizing an `Algebra.MoritaPairing ℤ A B P Q` with `A, B`
and `P, Q` in matching universes. -/
def FormalMatrixPairing.ofMoritaPairing {A B : Type u} {P Q : Type v} [Ring A] [Ring B]
    [AddCommGroup P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
    [AddCommGroup Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
    (C : Algebra.MoritaPairing ℤ A B P Q) :
    FormalMatrixPairing (twoBlockDiagRing A B) (twoBlockOffDiag P Q) where
  mulDiag {i j} hij := match i, j with
    | false, true =>
      { toFun := fun p ↦ (C.fstPairing p).toAddMonoidHom
        map_zero' := AddMonoidHom.ext fun q ↦
          congrArg (fun f : Q →ₗ[ℤ] A ↦ f q) (map_zero C.fstPairing)
        map_add' := fun p₁ p₂ ↦ AddMonoidHom.ext fun q ↦
          congrArg (fun f : Q →ₗ[ℤ] A ↦ f q) (map_add C.fstPairing (p₁ : P) (p₂ : P)) }
    | true, false =>
      { toFun := fun q ↦ (C.sndPairing q).toAddMonoidHom
        map_zero' := AddMonoidHom.ext fun p ↦
          congrArg (fun f : P →ₗ[ℤ] B ↦ f p) (map_zero C.sndPairing)
        map_add' := fun q₁ q₂ ↦ AddMonoidHom.ext fun p ↦
          congrArg (fun f : P →ₗ[ℤ] B ↦ f p) (map_add C.sndPairing (q₁ : Q) (q₂ : Q)) }
    | false, false => False.elim (hij rfl)
    | true, true => False.elim (hij rfl)
  mulOff := fun {i j k} hij hjk hik ↦
    False.elim (by cases i <;> cases j <;> cases k <;> simp at hij hjk hik)
  mulDiag_smul_left {i j} hij := match i, j with
    | false, true => fun r x y ↦ C.fstPairing_smul_left r x y
    | true, false => fun r x y ↦ C.sndPairing_smul_left r x y
    | false, false => False.elim (hij rfl)
    | true, true => False.elim (hij rfl)
  mulDiag_smul_right {i j} hij := match i, j with
    | false, true => fun r x y ↦ C.fstPairing_smul_right r x y
    | true, false => fun r x y ↦ C.sndPairing_smul_right r x y
    | false, false => False.elim (hij rfl)
    | true, true => False.elim (hij rfl)
  mulDiag_balance {i j} hij := match i, j with
    | false, true => fun s x y ↦ C.fstPairing_balance s x y
    | true, false => fun s x y ↦ C.sndPairing_balance s x y
    | false, false => False.elim (hij rfl)
    | true, true => False.elim (hij rfl)
  mulOff_smul_left := fun {i j k} hij hjk hik ↦
    False.elim (by cases i <;> cases j <;> cases k <;> simp at hij hjk hik)
  mulOff_smul_right := fun {i j k} hij hjk hik ↦
    False.elim (by cases i <;> cases j <;> cases k <;> simp at hij hjk hik)
  mulOff_balance := fun {i j k} hij hjk hik ↦
    False.elim (by cases i <;> cases j <;> cases k <;> simp at hij hjk hik)
  assoc_diag_self {i j} hij := match i, j with
    | false, true => fun x y z ↦ C.fstPairing_smul_eq_sndPairing x z y
    | true, false => fun x y z ↦ C.sndPairing_smul_eq_fstPairing x z y
    | false, false => False.elim (hij rfl)
    | true, true => False.elim (hij rfl)
  assoc_diag_off := fun {i j l} hij hjl hil ↦
    False.elim (by cases i <;> cases j <;> cases l <;> simp at hij hjl hil)
  assoc_off_diag := fun {i j k} hij hjk hik ↦
    False.elim (by cases i <;> cases j <;> cases k <;> simp at hij hjk hik)
  assoc_off_self := fun {i j k} hij hjk hik ↦
    False.elim (by cases i <;> cases j <;> cases k <;> simp at hij hjk hik)
  assoc_off_off := fun {i j k l} hij hjk hik _ _ _ ↦
    False.elim (by cases i <;> cases j <;> cases k <;> simp at hij hjk hik)

@[simp, grind =]
theorem FormalMatrixPairing.ofMoritaPairing_mulDiag_false_true {A B : Type u} {P Q : Type v}
    [Ring A] [Ring B] [AddCommGroup P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
    [AddCommGroup Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
    (C : Algebra.MoritaPairing ℤ A B P Q) (p : P) (q : Q) :
    (FormalMatrixPairing.ofMoritaPairing C).mulDiag Bool.false_ne_true p q = C.fstPairing p q :=
  rfl

@[simp, grind =]
theorem FormalMatrixPairing.ofMoritaPairing_mulDiag_true_false {A B : Type u} {P Q : Type v}
    [Ring A] [Ring B] [AddCommGroup P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
    [AddCommGroup Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
    (C : Algebra.MoritaPairing ℤ A B P Q) (q : Q) (p : P) :
    (FormalMatrixPairing.ofMoritaPairing C).mulDiag Bool.false_ne_true.symm q p =
      C.sndPairing q p :=
  rfl

/-- Canonical ring equivalence
`FormalMatrix (FormalMatrixPairing.ofMoritaPairing C) ≃+* C.MatrixRing`. -/
def FormalMatrix.moritaRingEquiv {A B : Type u} {P Q : Type v} [Ring A] [Ring B]
    [AddCommGroup P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
    [AddCommGroup Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
    (C : Algebra.MoritaPairing ℤ A B P Q) :
    FormalMatrix (FormalMatrixPairing.ofMoritaPairing C) ≃+* C.MatrixRing where
  toFun x := ⟨x.diag false, x.offDiag false true Bool.false_ne_true,
    x.offDiag true false Bool.false_ne_true.symm, x.diag true⟩
  invFun y :=
    { diag := fun | false => y.tl | true => y.br
      offDiag := fun i j hij ↦ match i, j with
        | false, true => y.tr
        | true, false => y.bl
        | false, false => False.elim (hij rfl)
        | true, true => False.elim (hij rfl) }
  left_inv x := by
    ext i j hij
    · cases i <;> rfl
    · cases i <;> cases j
      · exact False.elim (hij rfl)
      · rfl
      · rfl
      · exact False.elim (hij rfl)
  right_inv _ := rfl
  map_mul' x y := by
    ext
    · simp only [Algebra.MoritaPairing.MatrixRing.mul_tl, FormalMatrix.mul_diag, Fintype.sum_bool,
        Bool.false_eq_true, ne_eq, not_true_eq_false, ↓reduceDIte, not_false_eq_true, add_zero]
      rfl
    · simp only [Algebra.MoritaPairing.MatrixRing.mul_tr, FormalMatrix.mul_offDiag,
        Fintype.sum_bool, Bool.false_eq_true, ne_eq, not_true_eq_false, false_and, ↓reduceDIte,
        and_false, add_zero]
      rfl
    · simp only [Algebra.MoritaPairing.MatrixRing.mul_bl, FormalMatrix.mul_offDiag,
        Fintype.sum_bool, Bool.true_eq_false, ne_eq, not_true_eq_false, false_and, ↓reduceDIte,
        and_false, add_zero]
      exact add_comm _ _
    · simp only [Algebra.MoritaPairing.MatrixRing.mul_br, FormalMatrix.mul_diag, Fintype.sum_bool,
        Bool.true_eq_false, ne_eq, not_true_eq_false, ↓reduceDIte, not_false_eq_true, zero_add]
      rw [add_comm]
      rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem FormalMatrix.moritaRingEquiv_apply {A B : Type u} {P Q : Type v} [Ring A] [Ring B]
    [AddCommGroup P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
    [AddCommGroup Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]
    (C : Algebra.MoritaPairing ℤ A B P Q)
    (x : FormalMatrix (FormalMatrixPairing.ofMoritaPairing C)) :
    FormalMatrix.moritaRingEquiv C x =
      ⟨x.diag false, x.offDiag false true Bool.false_ne_true,
        x.offDiag true false Bool.false_ne_true.symm, x.diag true⟩ := rfl

/-- Formal matrix pairing on `Bool` realizing `FormalTriangular A B M` (for `A, B : Type u`). -/
def FormalMatrixPairing.ofTriangular (A B : Type u) (M : Type v) [Ring A] [Ring B]
    [AddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    FormalMatrixPairing (twoBlockDiagRing A B) (twoBlockOffDiag M PUnit.{v + 1}) :=
  FormalMatrixPairing.ofMoritaPairing (Algebra.MoritaPairing.ofTriangular ℤ A B M)

/-- Canonical ring equivalence
`FormalMatrix (FormalMatrixPairing.ofTriangular A B M) ≃+* FormalTriangular A B M`. -/
def FormalMatrix.triangularRingEquiv (A B : Type u) (M : Type v) [Ring A] [Ring B]
    [AddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    FormalMatrix (FormalMatrixPairing.ofTriangular A B M) ≃+* FormalTriangular A B M :=
  (FormalMatrix.moritaRingEquiv (Algebra.MoritaPairing.ofTriangular ℤ A B M)).trans
    (Algebra.MoritaPairing.triangularMatrixRingEquiv ℤ A B M)

@[simp, grind =]
theorem FormalMatrix.triangularRingEquiv_apply (A B : Type u) (M : Type v) [Ring A] [Ring B]
    [AddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    (x : FormalMatrix (FormalMatrixPairing.ofTriangular A B M)) :
    FormalMatrix.triangularRingEquiv A B M x =
      ⟨x.diag false, x.offDiag false true Bool.false_ne_true, x.diag true⟩ := rfl

end MoritaFormalBridge

end Ring
