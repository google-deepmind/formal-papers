module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.TubalTensor.Algebra

/-!
# Tubal Singular Value Decomposition, Rank-`k` Truncation, and `⋆_M`-Eckart–Young Optimality

Transform-domain third-order singular value decompositions (`TubalFullSVD`, `IsWeakTSVDM`,
`IsTSVDM`, `canonicalTSVDM`), rank-one tubal outer-product expansions, rank-`k` truncations and
thin subtensor factorizations, `t`-rank (`tRank`), `⋆_M`-Eckart–Young optimality under nonzero
scalar multiples of orthogonal transforms, singular-core and spectral-gap truncation uniqueness,
and `Fin 2` sharpness witnesses separating transform-dependent `t`-ranks and weak vs slicewise
ordering.

## Main declarations

* `TubalArray.IsRectFDiagonal`, `TubalArray.rectFDiagonal`, `TubalArray.subtensor`,
  `TubalArray.colSlice`, `TubalArray.tubeScalarTensor`: rectangular `f`-diagonality, spatial
  subtensors, single-column lateral slices, and `1 × 1 × n₃` tube scalars.
* `TubalArray.TubalFullSVD`, `TubalArray.TubalFullSVD.eval`,
  `TubalArray.TubalFullSVD.diagTube`, `TubalArray.TubalFullSVD.sliceSVD`,
  `TubalArray.TubalFullSVD.IsWeakTSVDM`, `TubalArray.TubalFullSVD.IsTSVDM`,
  `TubalArray.canonicalTSVDM`, `TubalArray.isTSVDM_canonicalTSVDM`,
  `TubalArray.exists_isTSVDM`: full `t`-SVDM factorizations, weak vs transform-slice ordering,
  rank-one outer-product sum, and canonical existence.
* `TubalArray.TubalFullSVD.truncateS`, `TubalArray.TubalFullSVD.truncate`,
  `TubalArray.tRank`, `TubalArray.TubalFullSVD.IsTSVDM.card_diagTube_ne_zero_eq_tRank`,
  `TubalArray.TubalFullSVD.IsTSVDM.norm_sq_sub_truncate`,
  `TubalArray.TubalFullSVD.IsTSVDM.norm_sub_truncate_le`,
  `TubalArray.TubalFullSVD.IsTSVDM.S_unique`,
  `TubalArray.TubalFullSVD.IsTSVDM.truncate_unique_of_gap`: truncations, `t`-rank,
  `⋆_M`-Eckart–Young optimality, and uniqueness theorems.

## References

* Elizabeth Newman, Katherine Keegan, *Optimal Matrix-Mimetic Tensor Algebras via Variable
  Projection*, arXiv:2406.06942 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped Matrix InnerProductSpace

namespace TubalTensor.TubalArray

/-! ### 1. Rectangular `f`-Diagonality, Subtensors, Column Slices, and Tube Scalars -/

section RectDiagAndSubtensors
section RectFDiagonal
variable {n₁ n₂ n : ℕ} {n₃ p α R : Type*}

/-- `S : TubalArray (Fin n₁) (Fin n₂) n₃ α` is *rectangularly `f`-diagonal* if `S i j k = 0`
whenever `i.1 ≠ j.1`. -/
def IsRectFDiagonal [Zero α] (S : TubalArray (Fin n₁) (Fin n₂) n₃ α) : Prop :=
  ∀ (i : Fin n₁) (j : Fin n₂) (k : n₃), i.val ≠ j.val → S i j k = 0

theorem isRectFDiagonal_def [Zero α] (S : TubalArray (Fin n₁) (Fin n₂) n₃ α) :
    S.IsRectFDiagonal = ∀ (i : Fin n₁) (j : Fin n₂) (k : n₃), i.val ≠ j.val → S i j k = 0 := rfl

@[simp, grind =] theorem isRectFDiagonal_iff [Zero α] {S : TubalArray (Fin n₁) (Fin n₂) n₃ α} :
    S.IsRectFDiagonal ↔ ∀ (i : Fin n₁) (j : Fin n₂) (k : n₃), i.val ≠ j.val → S i j k = 0 := Iff.rfl

theorem IsRectFDiagonal.apply_eq_zero [Zero α] {S : TubalArray (Fin n₁) (Fin n₂) n₃ α}
    (hS : S.IsRectFDiagonal) {i : Fin n₁} {j : Fin n₂} (hij : i.val ≠ j.val) (k : n₃) :
    S i j k = 0 := hS i j k hij

theorem IsRectFDiagonal.tube_eq_zero [Zero α] {S : TubalArray (Fin n₁) (Fin n₂) n₃ α}
    (hS : S.IsRectFDiagonal) {i : Fin n₁} {j : Fin n₂} (hij : i.val ≠ j.val) :
    S.tube i j = 0 := funext fun k ↦ hS i j k hij

/-- The zero rectangular tensor satisfies `IsRectFDiagonal`. -/
theorem isRectFDiagonal_zero [Zero α] :
    (0 : TubalArray (Fin n₁) (Fin n₂) n₃ α).IsRectFDiagonal := fun _ _ _ _ ↦ rfl

/-- `IsRectFDiagonal` is closed under slicewise transposition. -/
theorem IsRectFDiagonal.transpose [Zero α] {S : TubalArray (Fin n₁) (Fin n₂) n₃ α}
    (hS : S.IsRectFDiagonal) : S.transpose.IsRectFDiagonal := fun i j k hij ↦ hS j i k hij.symm

/-- `IsRectFDiagonal` is closed under subtraction. -/
theorem IsRectFDiagonal.sub [SubtractionMonoid α] {S₁ S₂ : TubalArray (Fin n₁) (Fin n₂) n₃ α}
    (h₁ : S₁.IsRectFDiagonal) (h₂ : S₂.IsRectFDiagonal) : (S₁ - S₂).IsRectFDiagonal :=
  fun i j k hij ↦ by rw [sub_apply, h₁ i j k hij, h₂ i j k hij, sub_zero]

/-- Mode-3 matrix–tensor contraction preserves `IsRectFDiagonal`. -/
theorem IsRectFDiagonal.mode3Prod [Fintype n₃] [Semiring R]
    {S : TubalArray (Fin n₁) (Fin n₂) n₃ R} (hS : S.IsRectFDiagonal) (M : Matrix p n₃ R) :
    (S.mode3Prod M).IsRectFDiagonal := fun i j l hij ↦ by
  have h := congr_fun (tube_mode3Prod S M i j) l
  rw [hS.tube_eq_zero hij, Matrix.mulVec_zero] at h; exact h

/-- On square spatial dimensions `Fin n × Fin n`, `IsRectFDiagonal` coincides with `IsFDiagonal`. -/
theorem isRectFDiagonal_iff_isFDiagonal [Zero α] {S : TubalArray (Fin n) (Fin n) n₃ α} :
    S.IsRectFDiagonal ↔ S.IsFDiagonal := by
  rw [isRectFDiagonal_iff, isFDiagonal_iff_apply_eq_zero]
  exact ⟨fun h i j k hij ↦ h i j k (Fin.val_ne_of_ne hij),
    fun h i j k hij ↦ h i j k (fun heq ↦ hij (congrArg Fin.val heq))⟩

/-- Assemble a rectangular `f`-diagonal tensor from `min n₁ n₂` diagonal tubes. -/
def rectFDiagonal [Zero α] (d : Fin (min n₁ n₂) → n₃ → α) : TubalArray (Fin n₁) (Fin n₂) n₃ α :=
  of fun i j k ↦ if h : i.val = j.val then d ⟨i.val, Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩⟩ k else 0

theorem rectFDiagonal_def [Zero α] (d : Fin (min n₁ n₂) → n₃ → α) :
    rectFDiagonal d =
      of fun i j k ↦ if h : i.val =
          j.val then d ⟨i.val, Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩⟩ k else 0 := rfl

@[simp, grind =] theorem rectFDiagonal_apply [Zero α] (d : Fin (min n₁ n₂) → n₃ → α)
    (i : Fin n₁) (j : Fin n₂) (k : n₃) :
    rectFDiagonal d i j k =
      if h : i.val = j.val then d ⟨i.val, Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩⟩ k else 0 := rfl

/-- Every `rectFDiagonal d` tensor satisfies `IsRectFDiagonal`. -/
theorem isRectFDiagonal_rectFDiagonal [Zero α] (d : Fin (min n₁ n₂) → n₃ → α) :
    (rectFDiagonal d).IsRectFDiagonal := fun i j k hij ↦ by simp [hij]
end RectFDiagonal

section SubtensorAndSlices
variable {m₁ m₂ n₁ n₂ n₃ p α R E : Type*}

/-- Spatial subtensor `A.subtensor f g` reindexing modes `1` and `2` along `f` and `g`. -/
def subtensor (A : TubalArray n₁ n₂ n₃ α) (f : m₁ → n₁) (g : m₂ → n₂) :
    TubalArray m₁ m₂ n₃ α := of fun i j k ↦ A (f i) (g j) k

theorem subtensor_def (A : TubalArray n₁ n₂ n₃ α) (f : m₁ → n₁) (g : m₂ → n₂) :
    A.subtensor f g = of fun i j k ↦ A (f i) (g j) k := rfl

@[simp, grind =] theorem subtensor_apply (A : TubalArray n₁ n₂ n₃ α) (f : m₁ → n₁) (g : m₂ → n₂)
    (i : m₁) (j : m₂) (k : n₃) : A.subtensor f g i j k = A (f i) (g j) k := rfl

@[simp, grind =] theorem tube_subtensor (A : TubalArray n₁ n₂ n₃ α) (f : m₁ → n₁) (g : m₂ → n₂)
    (i : m₁) (j : m₂) : (A.subtensor f g).tube i j = A.tube (f i) (g j) := rfl

@[simp, grind =] theorem frontalSlice_subtensor (A : TubalArray n₁ n₂ n₃ α)
    (f : m₁ → n₁) (g : m₂ → n₂) (k : n₃) :
    (A.subtensor f g).frontalSlice k = (A.frontalSlice k).submatrix f g := rfl

@[simp, grind =] theorem subtensor_mode3Prod [Fintype n₃] [Semiring R]
    (A : TubalArray n₁ n₂ n₃ R) (f : m₁ → n₁) (g : m₂ → n₂) (M : Matrix p n₃ R) :
    (A.subtensor f g).mode3Prod M = (A.mode3Prod M).subtensor f g := rfl

/-- The `j`-th lateral column slice `A_{:, j, :} : TubalArray n₁ (Fin 1) n₃ α`. -/
def colSlice (A : TubalArray n₁ n₂ n₃ α) (j : n₂) : TubalArray n₁ (Fin 1) n₃ α :=
  of fun i _ k ↦ A i j k

theorem colSlice_def (A : TubalArray n₁ n₂ n₃ α) (j : n₂) :
    A.colSlice j = of fun i _ k ↦ A i j k := rfl

@[simp, grind =] theorem colSlice_apply (A : TubalArray n₁ n₂ n₃ α) (j : n₂) (i : n₁)
    (c : Fin 1) (k : n₃) : A.colSlice j i c k = A i j k := rfl

@[simp, grind =] theorem tube_colSlice (A : TubalArray n₁ n₂ n₃ α) (j : n₂) (i : n₁)
    (c : Fin 1) : (A.colSlice j).tube i c = A.tube i j := rfl

/-- Embed a mode-3 tube `s : n₃ → α` as a `1 × 1 × n₃` tubal scalar tensor. -/
def tubeScalarTensor (s : n₃ → α) : TubalArray (Fin 1) (Fin 1) n₃ α := of fun _ _ k ↦ s k

theorem tubeScalarTensor_def (s : n₃ → α) : tubeScalarTensor s = of fun _ _ k ↦ s k := rfl

@[simp, grind =] theorem tubeScalarTensor_apply (s : n₃ → α) (i j : Fin 1) (k : n₃) :
    tubeScalarTensor s i j k = s k := rfl

@[simp, grind =] theorem tube_tubeScalarTensor (s : n₃ → α) (i j : Fin 1) :
    (tubeScalarTensor s).tube i j = s := rfl

@[simp, grind =] theorem norm_tubeScalarTensor [Fintype n₃] [SeminormedAddCommGroup E]
    (s : n₃ → E) : ‖tubeScalarTensor s‖ = ‖WithLp.toLp 2 s‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [norm_sq_eq_sum_norm_sq, PiLp.norm_sq_eq_of_L2]; simp
end SubtensorAndSlices
end RectDiagAndSubtensors

/-! ### 2. Full `t`-SVDM, Weak vs Slicewise Ordering, Rank-One Expansion, and Existence -/

noncomputable section FullTSVDM

/-- Full third-order tubal singular value decomposition candidate (`t`-SVDM) of an `n₁ × n₂ × n₃`
real tensor, storing candidate orthogonal factors `U`, `V` and singular-tube core `S`. -/
@[ext]
structure TubalFullSVD (n₁ n₂ : ℕ) (n₃ : Type*) where
  /-- Left `n₁ × n₁ × n₃` factor tensor candidate. -/
  U : TubalArray (Fin n₁) (Fin n₁) n₃ ℝ
  /-- Middle `n₁ × n₂ × n₃` singular-tube core tensor candidate. -/
  S : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ
  /-- Right `n₂ × n₂ × n₃` factor tensor candidate. -/
  V : TubalArray (Fin n₂) (Fin n₂) n₃ ℝ

section CoreDefs
variable {n₁ n₂ : ℕ} {n₃ : Type*}

/-- The `r`-th diagonal singular tube `D.S_{r, r, :} : n₃ → ℝ` of `D : TubalFullSVD n₁ n₂ n₃`. -/
def TubalFullSVD.diagTube (D : TubalFullSVD n₁ n₂ n₃) (r : Fin (min n₁ n₂)) : n₃ → ℝ :=
  D.S.tube ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left _ _)⟩
    ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩

theorem TubalFullSVD.diagTube_def (D : TubalFullSVD n₁ n₂ n₃) (r : Fin (min n₁ n₂)) :
    D.diagTube r = D.S.tube ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left _ _)⟩
      ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩ := rfl

@[simp, grind =] theorem TubalFullSVD.diagTube_apply (D : TubalFullSVD n₁ n₂ n₃)
    (r : Fin (min n₁ n₂)) (k : n₃) :
    D.diagTube r k = D.S ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left _ _)⟩
      ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩ k := rfl

/-- Core singular-tube tensor truncated to the leading `k` diagonal tubes. -/
def TubalFullSVD.truncateS (D : TubalFullSVD n₁ n₂ n₃) (k : ℕ) :
    TubalArray (Fin n₁) (Fin n₂) n₃ ℝ :=
  of fun i j l ↦ if i.val = j.val ∧ i.val < k then D.S i j l else 0

theorem TubalFullSVD.truncateS_def (D : TubalFullSVD n₁ n₂ n₃) (k : ℕ) :
    D.truncateS k = of fun i j l ↦ if i.val = j.val ∧ i.val < k then D.S i j l else 0 := rfl

@[simp, grind =] theorem TubalFullSVD.truncateS_apply (D : TubalFullSVD n₁ n₂ n₃) (k : ℕ)
    (i : Fin n₁) (j : Fin n₂) (l : n₃) :
    D.truncateS k i j l = if i.val = j.val ∧ i.val < k then D.S i j l else 0 := rfl

/-- `D.truncateS k` is always rectangularly `f`-diagonal. -/
theorem TubalFullSVD.isRectFDiagonal_truncateS (D : TubalFullSVD n₁ n₂ n₃) (k : ℕ) :
    (D.truncateS k).IsRectFDiagonal := fun i j l hij ↦ by simp [hij]

private lemma diagTube_truncateS_eq (D : TubalFullSVD n₁ n₂ n₃) (k : ℕ) (r : Fin (min n₁ n₂)) :
    (TubalFullSVD.mk D.U (D.truncateS k) D.V).diagTube r =
      if r.val < k then D.diagTube r else 0 := by
  ext l; simp only [TubalFullSVD.diagTube_apply, TubalFullSVD.truncateS_apply, true_and]
  split_ifs <;> rfl
end CoreDefs

section SliceSVD
variable {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃]

/-- Transform-domain frontal-slice `Matrix.FullSVD` extracted from `D` at slice `l : n₃`. -/
def TubalFullSVD.sliceSVD (D : TubalFullSVD n₁ n₂ n₃) (M : Matrix n₃ n₃ ℝ) (l : n₃) :
    Matrix.FullSVD n₁ n₂ :=
  ⟨(D.U.mode3Prod M).frontalSlice l, fun r ↦ (M *ᵥ D.diagTube r) l,
    (D.V.mode3Prod M).frontalSlice l⟩

theorem TubalFullSVD.sliceSVD_def (D : TubalFullSVD n₁ n₂ n₃) (M : Matrix n₃ n₃ ℝ) (l : n₃) :
    D.sliceSVD M l = ⟨(D.U.mode3Prod M).frontalSlice l, fun r ↦ (M *ᵥ D.diagTube r) l,
      (D.V.mode3Prod M).frontalSlice l⟩ := rfl

@[simp, grind =] theorem TubalFullSVD.sliceSVD_U (D : TubalFullSVD n₁ n₂ n₃) (M : Matrix n₃ n₃ ℝ)
    (l : n₃) : (D.sliceSVD M l).U = (D.U.mode3Prod M).frontalSlice l := rfl

@[simp, grind =] theorem TubalFullSVD.sliceSVD_s (D : TubalFullSVD n₁ n₂ n₃) (M : Matrix n₃ n₃ ℝ)
    (l : n₃) (r : Fin (min n₁ n₂)) : (D.sliceSVD M l).s r = (M *ᵥ D.diagTube r) l := rfl

@[simp, grind =] theorem TubalFullSVD.sliceSVD_V (D : TubalFullSVD n₁ n₂ n₃) (M : Matrix n₃ n₃ ℝ)
    (l : n₃) : (D.sliceSVD M l).V = (D.V.mode3Prod M).frontalSlice l := rfl

/-- When `D.S.IsRectFDiagonal`, `(D.sliceSVD M l).sigmaMatrix` equals
`(D.S.mode3Prod M).frontalSlice l`. -/
theorem TubalFullSVD.sliceSVD_sigmaMatrix_eq {D : TubalFullSVD n₁ n₂ n₃}
    (hS : D.S.IsRectFDiagonal) (M : Matrix n₃ n₃ ℝ) (l : n₃) :
    (D.sliceSVD M l).sigmaMatrix = (D.S.mode3Prod M).frontalSlice l := by
  ext i j
  rw [Matrix.FullSVD.sigmaMatrix_apply, frontalSlice_apply]
  split_ifs with hij
  · rw [TubalFullSVD.sliceSVD_s, ← tube_apply (D.S.mode3Prod M) i j l, tube_mode3Prod]
    have htube : D.diagTube ⟨i.val, Nat.lt_min.2 ⟨i.isLt, hij ▸ j.isLt⟩⟩ = D.S.tube i j := by
      ext k; rw [TubalFullSVD.diagTube_apply, tube_apply]
      exact congrArg (fun j' ↦ D.S i j' k) (Fin.ext hij)
    rw [htube]
  · exact ((hS.mode3Prod M).apply_eq_zero hij l).symm
end SliceSVD

section StarMSVD
variable {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]

/-- Reconstructed `n₁ × n₂ × n₃` tensor `(D.U ⋆_M D.S) ⋆_M D.Vᵀ` of `D : TubalFullSVD n₁ n₂ n₃`. -/
def TubalFullSVD.eval (D : TubalFullSVD n₁ n₂ n₃) (M : Matrix n₃ n₃ ℝ) :
    TubalArray (Fin n₁) (Fin n₂) n₃ ℝ :=
  (D.U.starM D.S M).starM D.V.transpose M

theorem TubalFullSVD.eval_def (D : TubalFullSVD n₁ n₂ n₃) (M : Matrix n₃ n₃ ℝ) :
    D.eval M = (D.U.starM D.S M).starM D.V.transpose M := rfl

/-- Rank-`k` truncated `t`-SVDM reconstruction `(D.U ⋆_M D.truncateS k) ⋆_M D.Vᵀ`. -/
def TubalFullSVD.truncate (D : TubalFullSVD n₁ n₂ n₃) (k : ℕ) (M : Matrix n₃ n₃ ℝ) :
    TubalArray (Fin n₁) (Fin n₂) n₃ ℝ :=
  (D.U.starM (D.truncateS k) M).starM D.V.transpose M

theorem TubalFullSVD.truncate_def (D : TubalFullSVD n₁ n₂ n₃) (k : ℕ) (M : Matrix n₃ n₃ ℝ) :
    D.truncate k M = (D.U.starM (D.truncateS k) M).starM D.V.transpose M := rfl

private lemma sum_tube_starM_eq_of_isRectFDiagonal (U : TubalArray (Fin n₁) (Fin n₁) n₃ ℝ)
    {S : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} (hS : S.IsRectFDiagonal)
    (V : TubalArray (Fin n₂) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) (i : Fin n₁) (j : Fin n₂) :
    (((U.starM S M).starM V.transpose M).tube i j) =
      ∑ r : Fin (min n₁ n₂),
        tubalMul M (tubalMul M (U.tube i (Fin.castLE (min_le_left n₁ n₂) r))
          (S.tube (Fin.castLE (min_le_left n₁ n₂) r) (Fin.castLE (min_le_right n₁ n₂) r)))
          (V.tube j (Fin.castLE (min_le_right n₁ n₂) r)) := by
  rw [tube_starM]
  have hinner : ∀ b : Fin n₂, (U.starM S M).tube i b =
      if hb : b.val < n₁ then tubalMul M (U.tube i ⟨b.val, hb⟩) (S.tube ⟨b.val, hb⟩ b) else 0 := by
    intro b; rw [tube_starM]; split_ifs with hb
    · refine Finset.sum_eq_single (⟨b.val, hb⟩ : Fin n₁) (fun a _ ha ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      rw [hS.tube_eq_zero (fun h ↦ ha (Fin.ext h)), tubalMul_zero]
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [hS.tube_eq_zero (fun h ↦ hb (h ▸ a.isLt)), tubalMul_zero]
  have hterm : ∑ b : Fin n₂, tubalMul M ((U.starM S M).tube i b) (V.transpose.tube b j) =
      ∑ b : Fin n₂, if hb : b.val < n₁ then
        tubalMul M (tubalMul M (U.tube i ⟨b.val, hb⟩) (S.tube ⟨b.val, hb⟩ b))
            (V.tube j b) else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hinner b, tube_transpose]; split_ifs <;> simp
  rw [hterm]; symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun b : Fin n₂ ↦ b.val < n₁)
    (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun (r : Fin (min n₁ n₂)) _ ↦ Fin.castLE (min_le_right n₁ n₂) r)
      (fun r _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_lt_of_le r.isLt (min_le_left n₁ n₂)⟩)
      (fun r₁ _ r₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n₂ → ℕ) h))
      (fun b hb ↦ ⟨⟨b.val, Nat.lt_min.2 ⟨(Finset.mem_filter.mp hb).2, b.isLt⟩⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      (fun r _ ↦ ?_)
    have hr₁ : r.val < n₁ := lt_of_lt_of_le r.isLt (min_le_left n₁ n₂)
    simp [Fin.castLE, dite_eq_left hr₁]
  · intro b _ hb
    have hb₁ : ¬ b.val < n₁ := by simpa using hb
    simp [hb₁]

/-- Rank-one tubal outer-product expansion: whenever `D.S.IsRectFDiagonal`, `D.eval M`
decomposes into the sum of `min n₁ n₂` rank-one tubal products of column slices and diagonal
tubes. -/
theorem TubalFullSVD.eval_eq_sum_colSlice {D : TubalFullSVD n₁ n₂ n₃} (hS : D.S.IsRectFDiagonal)
    (M : Matrix n₃ n₃ ℝ) :
    D.eval M = ∑ r : Fin (min n₁ n₂),
      (((D.U.colSlice (Fin.castLE (min_le_left n₁ n₂) r)).starM
        (tubeScalarTensor (D.diagTube r)) M).starM
        (D.V.colSlice (Fin.castLE (min_le_right n₁ n₂) r)).transpose M) := by
  refine ext_tube fun i j ↦ ?_
  rw [TubalFullSVD.eval_def, sum_tube_starM_eq_of_isRectFDiagonal D.U hS D.V M i j]
  have hsum_tube : ∀ (s : Finset (Fin (min n₁ n₂)))
      (f : Fin (min n₁ n₂) → TubalArray (Fin n₁) (Fin n₂) n₃ ℝ),
      (∑ r ∈ s, f r).tube i j = ∑ r ∈ s, (f r).tube i j := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tube_add, ih]
  rw [hsum_tube Finset.univ]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [tube_starM, Fin.sum_univ_one, tube_starM, Fin.sum_univ_one, tube_colSlice,
    tube_tubeScalarTensor, tube_transpose, tube_colSlice, TubalFullSVD.diagTube_def]; rfl

/-- Thin column-subtensor representation of `D.truncate k M`: when `D.S.IsRectFDiagonal`,
truncating `D.S` to its leading `k` tubes coincides with multiplying the leading
`min k (min n₁ n₂)` spatial column subtensors
`U_{:, 1:k, :} ⋆_M S_{1:k, 1:k, :} ⋆_M V_{:, 1:k, :}ᵀ`. -/
theorem TubalFullSVD.truncate_eq_subtensor_starM {D : TubalFullSVD n₁ n₂ n₃}
    (hS : D.S.IsRectFDiagonal) (k : ℕ) (M : Matrix n₃ n₃ ℝ) :
    let hr₁ : min k (min n₁ n₂) ≤ n₁ := (min_le_right k (min n₁ n₂)).trans (min_le_left n₁ n₂)
    let hr₂ : min k (min n₁ n₂) ≤ n₂ := (min_le_right k (min n₁ n₂)).trans (min_le_right n₁ n₂)
    D.truncate k M =
      ((D.U.subtensor id (Fin.castLE hr₁)).starM
        (D.S.subtensor (Fin.castLE hr₁) (Fin.castLE hr₂)) M).starM
        (D.V.subtensor id (Fin.castLE hr₂)).transpose M := by
  intro hr₁ hr₂; refine ext_tube fun i j ↦ ?_
  rw [TubalFullSVD.truncate_def,
    sum_tube_starM_eq_of_isRectFDiagonal D.U (D.isRectFDiagonal_truncateS k) D.V M i j, tube_starM]
  have hsub : ∀ b : Fin (min k (min n₁ n₂)),
      ((D.U.subtensor id (Fin.castLE hr₁)).starM
        (D.S.subtensor (Fin.castLE hr₁) (Fin.castLE hr₂)) M).tube i b =
        tubalMul M (D.U.tube i (Fin.castLE hr₁ b))
          (D.S.tube (Fin.castLE hr₁ b) (Fin.castLE hr₂ b)) := by
    intro b; rw [tube_starM]
    refine Finset.sum_eq_single b (fun a _ ha ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [tube_subtensor (f := id), tube_subtensor (f := Fin.castLE hr₁),
      hS.tube_eq_zero (fun h ↦ ha (Fin.ext h)), tubalMul_zero]
  simp_rw [hsub, tube_transpose, tube_subtensor]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun r : Fin (min n₁ n₂) ↦ r.val < k)
    (Finset.subset_univ _)]
  · symm
    refine Finset.sum_bij (fun (b : Fin (min k (min n₁ n₂))) _ ↦
        Fin.castLE (min_le_right k (min n₁ n₂)) b)
      (fun b _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_lt_of_le b.isLt (min_le_left k _)⟩)
      (fun b₁ _ b₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min n₁ n₂) → ℕ) h))
      (fun r hr ↦ ⟨⟨r.val, Nat.lt_min.2 ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      (fun b _ ↦ ?_)
    have hbk : b.val < k := lt_of_lt_of_le b.isLt (min_le_left k _)
    have htube : (D.truncateS k).tube (Fin.castLE hr₁ b) (Fin.castLE hr₂ b) =
        D.S.tube (Fin.castLE hr₁ b) (Fin.castLE hr₂ b) := by ext l; simp [hbk]
    change _ = tubalMul M (tubalMul M (D.U.tube i (Fin.castLE hr₁ b))
      ((D.truncateS k).tube (Fin.castLE hr₁ b) (Fin.castLE hr₂ b))) (D.V.tube j (Fin.castLE hr₂ b))
    rw [htube]; rfl
  · intro r _ hr
    have hrk : ¬ r.val < k := by simpa using hr
    have htube : (D.truncateS k).tube (Fin.castLE (min_le_left n₁ n₂) r)
        (Fin.castLE (min_le_right n₁ n₂) r) = 0 := by ext l; simp [hrk]
    rw [htube, tubalMul_zero, zero_tubalMul]

/-- Weak `t`-SVDM predicate with Frobenius tube-norm ordering: the factors `U` and `V` are
`⋆_M`-orthogonal, `S` is rectangularly `f`-diagonal with nonincreasing diagonal-tube Euclidean
$L^2$ norms `‖WithLp.toLp 2 (D.diagTube r)‖`, and `A = D.eval M`. -/
def TubalFullSVD.IsWeakTSVDM (D : TubalFullSVD n₁ n₂ n₃)
    (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) : Prop :=
  D.U.IsStarMOrthogonal M ∧ D.V.IsStarMOrthogonal M ∧ D.S.IsRectFDiagonal ∧
    Antitone (fun r : Fin (min n₁ n₂) ↦ ‖WithLp.toLp 2 (D.diagTube r)‖) ∧ A = D.eval M

theorem TubalFullSVD.isWeakTSVDM_def (D : TubalFullSVD n₁ n₂ n₃)
    (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    D.IsWeakTSVDM A M =
      (D.U.IsStarMOrthogonal M ∧ D.V.IsStarMOrthogonal M ∧ D.S.IsRectFDiagonal ∧
        Antitone (fun r : Fin (min n₁ n₂) ↦ ‖WithLp.toLp 2 (D.diagTube r)‖) ∧ A = D.eval M) := rfl

@[simp, grind =] theorem TubalFullSVD.isWeakTSVDM_iff {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} :
    D.IsWeakTSVDM A M ↔
      D.U.IsStarMOrthogonal M ∧ D.V.IsStarMOrthogonal M ∧ D.S.IsRectFDiagonal ∧
        Antitone (fun r : Fin (min n₁ n₂) ↦ ‖WithLp.toLp 2 (D.diagTube r)‖) ∧ A = D.eval M :=
  Iff.rfl

/-- Reformulation of `TubalFullSVD.IsWeakTSVDM` via `‖tubeScalarTensor (D.diagTube r)‖`. -/
theorem TubalFullSVD.isWeakTSVDM_iff_tubeScalarTensor {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} :
    D.IsWeakTSVDM A M ↔
      D.U.IsStarMOrthogonal M ∧ D.V.IsStarMOrthogonal M ∧ D.S.IsRectFDiagonal ∧
        Antitone (fun r : Fin (min n₁ n₂) ↦ ‖tubeScalarTensor (D.diagTube r)‖) ∧ A = D.eval M := by
  simp only [TubalFullSVD.isWeakTSVDM_iff, norm_tubeScalarTensor]

/-- Full transform-domain `t`-SVDM predicate: `U` and `V` are `⋆_M`-orthogonal, `S` is
rectangularly `f`-diagonal, every transform-domain frontal slice has nonnegative nonincreasing
singular values `(M *ᵥ D.diagTube r) l`, and `A = D.eval M`. -/
def TubalFullSVD.IsTSVDM (D : TubalFullSVD n₁ n₂ n₃)
    (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) : Prop :=
  D.U.IsStarMOrthogonal M ∧ D.V.IsStarMOrthogonal M ∧ D.S.IsRectFDiagonal ∧
    (∀ l : n₃, (∀ r : Fin (min n₁ n₂), 0 ≤ (M *ᵥ D.diagTube r) l) ∧
      Antitone (fun r : Fin (min n₁ n₂) ↦ (M *ᵥ D.diagTube r) l)) ∧ A = D.eval M

theorem TubalFullSVD.isTSVDM_def (D : TubalFullSVD n₁ n₂ n₃)
    (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    D.IsTSVDM A M =
      (D.U.IsStarMOrthogonal M ∧ D.V.IsStarMOrthogonal M ∧ D.S.IsRectFDiagonal ∧
        (∀ l : n₃, (∀ r : Fin (min n₁ n₂), 0 ≤ (M *ᵥ D.diagTube r) l) ∧
          Antitone (fun r : Fin (min n₁ n₂) ↦ (M *ᵥ D.diagTube r) l)) ∧ A = D.eval M) := rfl

@[simp, grind =] theorem TubalFullSVD.isTSVDM_iff {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} :
    D.IsTSVDM A M ↔
      D.U.IsStarMOrthogonal M ∧ D.V.IsStarMOrthogonal M ∧ D.S.IsRectFDiagonal ∧
        (∀ l : n₃, (∀ r : Fin (min n₁ n₂), 0 ≤ (M *ᵥ D.diagTube r) l) ∧
          Antitone (fun r : Fin (min n₁ n₂) ↦ (M *ᵥ D.diagTube r) l)) ∧ A = D.eval M := Iff.rfl

private lemma frontalSlice_mode3Prod_eval_eq_sliceSVD_eval {D : TubalFullSVD n₁ n₂ n₃}
    (hS : D.S.IsRectFDiagonal) {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) (l : n₃) :
    ((D.eval M).mode3Prod M).frontalSlice l = (D.sliceSVD M l).eval := by
  rw [TubalFullSVD.eval_def, frontalSlice_mode3Prod_starM _ _ hM,
    frontalSlice_mode3Prod_starM _ _ hM, ← transpose_mode3Prod, frontalSlice_transpose,
    Matrix.FullSVD.eval_def, TubalFullSVD.sliceSVD_U, TubalFullSVD.sliceSVD_V,
    D.sliceSVD_sigmaMatrix_eq hS M l]

/-- Under `IsUnit M.det`, `D.IsTSVDM A M` holds if and only if `D.S.IsRectFDiagonal` and every
transform-domain slice `D.sliceSVD M l` is a `Matrix.FullSVD.IsFullSVD` of
`(A.mode3Prod M).frontalSlice l`. -/
theorem TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) :
    D.IsTSVDM A M ↔
      D.S.IsRectFDiagonal ∧
        ∀ l : n₃, (D.sliceSVD M l).IsFullSVD ((A.mode3Prod M).frontalSlice l) := by
  rw [TubalFullSVD.isTSVDM_iff, isStarMOrthogonal_iff_frontalSlice_mem_orthogonalGroup hM,
    isStarMOrthogonal_iff_frontalSlice_mem_orthogonalGroup hM]
  refine ⟨fun ⟨hU, hV, hS, hord, hA⟩ ↦ ⟨hS, fun l ↦ ?_⟩, fun ⟨hS, hfull⟩ ↦ ?_⟩
  · rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨hU l, hV l, (hord l).1, (hord l).2, ?_⟩
    rw [hA, frontalSlice_mode3Prod_eval_eq_sliceSVD_eval hS hM l]
  · refine ⟨fun l ↦ (hfull l).1, fun l ↦ (hfull l).2.1, hS,
      fun l ↦ ⟨(hfull l).2.2.1, (hfull l).2.2.2.1⟩, ?_⟩
    rw [← mode3Prod_inj hM]; refine ext_frontalSlice fun l ↦ ?_
    rw [frontalSlice_mode3Prod_eval_eq_sliceSVD_eval hS hM l]; exact (hfull l).2.2.2.2

/-- Whenever `c ≠ 0` and `Mᵀ * M = c ^ 2 • 1`, every `IsTSVDM` is also an `IsWeakTSVDM`. -/
theorem TubalFullSVD.IsTSVDM.isWeakTSVDM_of_transpose_mul_self_eq_sq_smul_one
    {D : TubalFullSVD n₁ n₂ n₃} {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ}
    {M : Matrix n₃ n₃ ℝ} {c : ℝ} (hc : c ≠ 0) (hM : Mᵀ * M = c ^ 2 • (1 : Matrix n₃ n₃ ℝ))
    (hD : D.IsTSVDM A M) : D.IsWeakTSVDM A M := by
  rw [TubalFullSVD.isWeakTSVDM_iff_tubeScalarTensor]
  refine ⟨hD.1, hD.2.1, hD.2.2.1, fun r₁ r₂ hr ↦ ?_, hD.2.2.2.2⟩
  have hmul : ∀ r : Fin (min n₁ n₂),
      (|c| * ‖tubeScalarTensor (D.diagTube r)‖) ^ 2 =
        ∑ l : n₃, ((M *ᵥ D.diagTube r) l) ^ 2 := fun r ↦ by
    rw [← norm_mode3Prod_of_transpose_mul_self_eq_sq_smul_one hM, norm_sq_eq_sum_sq]
    simp only [Fin.sum_univ_one]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl := congr_fun (tube_mode3Prod (tubeScalarTensor (D.diagTube r)) M 0 0) l
    rw [tube_apply, tube_tubeScalarTensor] at hl; rw [hl]
  have hsq : (|c| * ‖tubeScalarTensor (D.diagTube r₂)‖) ^ 2 ≤
      (|c| * ‖tubeScalarTensor (D.diagTube r₁)‖) ^ 2 := by
    rw [hmul, hmul]
    exact Finset.sum_le_sum fun l _ ↦
      pow_le_pow_left₀ ((hD.2.2.2.1 l).1 r₂) ((hD.2.2.2.1 l).2 hr) 2
  exact le_of_mul_le_mul_left ((sq_le_sq₀ (by positivity) (by positivity)).mp hsq) (abs_pos.mpr hc)

/-- For `M ∈ Matrix.orthogonalGroup n₃ ℝ`, every `IsTSVDM` is also an `IsWeakTSVDM`. -/
theorem TubalFullSVD.IsTSVDM.isWeakTSVDM {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hD : D.IsTSVDM A M) : D.IsWeakTSVDM A M :=
  hD.isWeakTSVDM_of_transpose_mul_self_eq_sq_smul_one one_ne_zero
    (by simpa using (Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)

/-- Canonical full `t`-SVDM of `A` under `M`, constructed slicewise from
`Matrix.canonicalFullSVD`. -/
def canonicalTSVDM (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    TubalFullSVD n₁ n₂ n₃ where
  U := (ofFrontalSlices fun l ↦
    (Matrix.canonicalFullSVD ((A.mode3Prod M).frontalSlice l)).U).mode3Prod M⁻¹
  S := (ofFrontalSlices fun l ↦
    (Matrix.canonicalFullSVD ((A.mode3Prod M).frontalSlice l)).sigmaMatrix).mode3Prod M⁻¹
  V := (ofFrontalSlices fun l ↦
    (Matrix.canonicalFullSVD ((A.mode3Prod M).frontalSlice l)).V).mode3Prod M⁻¹

theorem canonicalTSVDM_def (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    canonicalTSVDM A M =
      ⟨(ofFrontalSlices fun l ↦
          (Matrix.canonicalFullSVD ((A.mode3Prod M).frontalSlice l)).U).mode3Prod M⁻¹,
        (ofFrontalSlices fun l ↦
          (Matrix.canonicalFullSVD ((A.mode3Prod M).frontalSlice l)).sigmaMatrix).mode3Prod M⁻¹,
        (ofFrontalSlices fun l ↦
          (Matrix.canonicalFullSVD ((A.mode3Prod M).frontalSlice l)).V).mode3Prod M⁻¹⟩ := rfl

/-- Under `IsUnit M.det`, the `l`-th transform slice of `canonicalTSVDM A M` equals
`Matrix.canonicalFullSVD ((A.mode3Prod M).frontalSlice l)`. -/
theorem sliceSVD_canonicalTSVDM (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) {M : Matrix n₃ n₃ ℝ}
    (hM : IsUnit M.det) (l : n₃) :
    (canonicalTSVDM A M).sliceSVD M l =
      Matrix.canonicalFullSVD ((A.mode3Prod M).frontalSlice l) := by
  ext i j
  · simp [canonicalTSVDM, mode3Prod_mode3Prod, Matrix.mul_nonsing_inv M hM]
  · simp only [TubalFullSVD.sliceSVD_s, TubalFullSVD.diagTube_def, ← tube_mode3Prod,
      canonicalTSVDM, mode3Prod_mode3Prod, Matrix.mul_nonsing_inv M hM, mode3Prod_one, tube_apply,
      ofFrontalSlices_apply, Matrix.FullSVD.sigmaMatrix_apply, dite_true]
  · simp [canonicalTSVDM, mode3Prod_mode3Prod, Matrix.mul_nonsing_inv M hM]

/-- Under `IsUnit M.det`, `canonicalTSVDM A M` is a valid transform-domain `t`-SVDM of `A`. -/
theorem isTSVDM_canonicalTSVDM (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) {M : Matrix n₃ n₃ ℝ}
    (hM : IsUnit M.det) : (canonicalTSVDM A M).IsTSVDM A M := by
  rw [TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hM]
  refine ⟨IsRectFDiagonal.mode3Prod (fun i j l hij ↦ by
      simp [Matrix.FullSVD.sigmaMatrix_apply, hij]) M⁻¹, fun l ↦ ?_⟩
  rw [sliceSVD_canonicalTSVDM A hM l]; exact Matrix.isFullSVD_canonicalFullSVD _

/-- Every real `n₁ × n₂ × n₃` tubal tensor admits a full `t`-SVDM under any invertible `M`. -/
theorem exists_isTSVDM (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) {M : Matrix n₃ n₃ ℝ}
    (hM : IsUnit M.det) : ∃ D : TubalFullSVD n₁ n₂ n₃, D.IsTSVDM A M :=
  ⟨canonicalTSVDM A M, isTSVDM_canonicalTSVDM A hM⟩
end StarMSVD
end FullTSVDM

/-! ### 3. `tRank`, Eckart–Young Optimality, and Uniqueness -/

noncomputable section TruncationAndEckartYoung

section TRankBasic
variable {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃]

/-- Tubal rank (`t`-rank) of `A` under `M`: maximum matrix rank across transform frontal slices. -/
def tRank (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) : ℕ :=
  Finset.univ.sup fun l : n₃ ↦ ((A.mode3Prod M).frontalSlice l).rank

theorem tRank_def (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    A.tRank M = Finset.univ.sup fun l : n₃ ↦ ((A.mode3Prod M).frontalSlice l).rank := rfl

theorem rank_frontalSlice_mode3Prod_le_tRank (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) (l : n₃) :
    ((A.mode3Prod M).frontalSlice l).rank ≤ A.tRank M :=
  Finset.le_sup (f := fun l' : n₃ ↦ ((A.mode3Prod M).frontalSlice l').rank) (Finset.mem_univ l)

/-- `A.tRank M ≤ k` holds iff every transform-domain frontal slice has matrix rank at most `k`. -/
@[simp, grind =] theorem tRank_le_iff {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ}
    {M : Matrix n₃ n₃ ℝ} {k : ℕ} :
    A.tRank M ≤ k ↔ ∀ l : n₃, ((A.mode3Prod M).frontalSlice l).rank ≤ k := by simp [tRank_def]

/-- `A.tRank M` is bounded above by `min n₁ n₂`. -/
theorem tRank_le_min (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    A.tRank M ≤ min n₁ n₂ :=
  tRank_le_iff.mpr fun l ↦
    le_min (by simpa using ((A.mode3Prod M).frontalSlice l).rank_le_card_height)
      (by simpa using ((A.mode3Prod M).frontalSlice l).rank_le_card_width)
end TRankBasic

private lemma sub_mode3Prod {p₁ p₂ n₃ : Type*} [Fintype n₃] (A₁ A₂ : TubalArray p₁ p₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : (A₁ - A₂).mode3Prod M = A₁.mode3Prod M - A₂.mode3Prod M := by
  rw [sub_eq_add_neg, add_mode3Prod, ← neg_one_smul ℝ A₂, smul_mode3Prod, neg_one_smul,
    ← sub_eq_add_neg]

section TRankAndEckartYoung
open scoped Matrix.Norms.Frobenius
variable {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]

private lemma isTSVDM_truncate {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ}
    (hD : D.IsTSVDM A M) (k : ℕ) :
    (TubalFullSVD.mk D.U (D.truncateS k) D.V).IsTSVDM (D.truncate k M) M := by
  refine ⟨hD.1, hD.2.1, D.isRectFDiagonal_truncateS k, fun l ↦ ⟨fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩,
    rfl⟩
  · rw [diagTube_truncateS_eq D k r]; split_ifs
    · exact (hD.2.2.2.1 l).1 r
    · simp
  · dsimp only; rw [diagTube_truncateS_eq D k r₁, diagTube_truncateS_eq D k r₂]
    by_cases hr₂ : r₂.val < k
    · have hr₁ : r₁.val < k := lt_of_le_of_lt hr hr₂
      simp only [hr₁, hr₂, ↓reduceIte]; exact (hD.2.2.2.1 l).2 hr
    · simp only [hr₂, ↓reduceIte, Matrix.mulVec_zero, Pi.zero_apply]
      split_ifs with hr₁
      · exact (hD.2.2.2.1 l).1 r₁
      · simp

/-- Under `IsUnit M.det`, for any `t`-SVDM `D` of `A`, `D.diagTube r ≠ 0` iff `r.1 < A.tRank M`. -/
theorem TubalFullSVD.IsTSVDM.diagTube_ne_zero_iff_lt_tRank {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (hD : D.IsTSVDM A M) (r : Fin (min n₁ n₂)) :
    D.diagTube r ≠ 0 ↔ r.val < A.tRank M := by
  have hslice := ((TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hM).mp hD).2
  have hinj : D.diagTube r ≠ 0 ↔ ∃ l : n₃, (M *ᵥ D.diagTube r) l ≠ 0 := by
    refine ⟨fun hne ↦ ?_, fun ⟨l, hl⟩ h0 ↦ hl (by simp [h0])⟩
    by_contra! hall
    have hm : M *ᵥ D.diagTube r = (0 : n₃ → ℝ) := funext hall
    have hcan : M⁻¹ *ᵥ (M *ᵥ D.diagTube r) = 0 := by rw [hm, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec] at hcan
    exact hne hcan
  rw [hinj, tRank_def]
  have hlt_sup : r.val < (Finset.univ.sup fun l : n₃ ↦ ((A.mode3Prod M).frontalSlice l).rank) ↔
      ∃ l : n₃, r.val < ((A.mode3Prod M).frontalSlice l).rank := by
    by_cases hne_n₃ : (Finset.univ : Finset n₃).Nonempty
    · rw [← Finset.sup'_eq_sup hne_n₃, Finset.lt_sup'_iff]; simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_n₃, Finset.sup_empty]
      have : IsEmpty n₃ := ⟨fun l ↦ hne_n₃ ⟨l, Finset.mem_univ l⟩⟩; simp
  rw [hlt_sup]; refine exists_congr fun l ↦ ?_
  have hpos := (hslice l).toOrderedThinSVD.singularValues_pos_iff_lt_rank r
  rw [Matrix.FullSVD.toThin_s, TubalFullSVD.sliceSVD_s] at hpos
  exact ⟨fun h ↦ hpos.mp (lt_of_le_of_ne ((hD.2.2.2.1 l).1 r) h.symm),
    fun h ↦ ne_of_gt (hpos.mpr h)⟩

/-- Under `IsUnit M.det`, the number of nonzero singular tubes in any `t`-SVDM of `A` equals
`A.tRank M`. -/
theorem TubalFullSVD.IsTSVDM.card_diagTube_ne_zero_eq_tRank {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (hD : D.IsTSVDM A M) :
    (Finset.univ.filter fun r : Fin (min n₁ n₂) ↦ D.diagTube r ≠ 0).card = A.tRank M := by
  have hfilt : (Finset.univ.filter fun r : Fin (min n₁ n₂) ↦ D.diagTube r ≠ 0) =
      Finset.univ.filter fun r : Fin (min n₁ n₂) ↦ r.val < A.tRank M := by
    ext r; simp [hD.diagTube_ne_zero_iff_lt_tRank hM r]
  rw [hfilt, Fin.card_filter_val_lt, min_eq_right (tRank_le_min A M)]

/-- Under `IsUnit M.det`, `(D.truncate k M).tRank M = min k (A.tRank M)`. -/
theorem TubalFullSVD.IsTSVDM.tRank_truncate_eq {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (hD : D.IsTSVDM A M) (k : ℕ) :
    (D.truncate k M).tRank M = min k (A.tRank M) := by
  rw [← (isTSVDM_truncate hD k).card_diagTube_ne_zero_eq_tRank hM]
  have hfilt : (Finset.univ.filter fun r : Fin (min n₁ n₂) ↦
      (TubalFullSVD.mk D.U (D.truncateS k) D.V).diagTube r ≠ 0) =
      Finset.univ.filter fun r : Fin (min n₁ n₂) ↦ r.val < min k (A.tRank M) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, diagTube_truncateS_eq D k r, ne_eq,
      ite_eq_right_iff, Classical.not_imp, hD.diagTube_ne_zero_iff_lt_tRank hM r, Nat.lt_min]
  rw [hfilt, Fin.card_filter_val_lt,
    min_eq_right ((min_le_right k (A.tRank M)).trans (tRank_le_min A M))]

/-- Under `IsUnit M.det`, `(D.truncate k M).tRank M ≤ k`. -/
theorem TubalFullSVD.IsTSVDM.tRank_truncate_le {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (hD : D.IsTSVDM A M) (k : ℕ) :
    (D.truncate k M).tRank M ≤ k :=
  (hD.tRank_truncate_eq hM k).trans_le (min_le_left k (A.tRank M))

private lemma isUnit_det_of_transpose_mul_self_eq_sq_smul_one {M : Matrix n₃ n₃ ℝ} {c : ℝ}
    (hc : c ≠ 0) (hM : Mᵀ * M = c ^ 2 • (1 : Matrix n₃ n₃ ℝ)) : IsUnit M.det := by
  refine Matrix.isUnit_det_of_left_inverse (B := c⁻¹ ^ 2 • Mᵀ) ?_
  rw [Matrix.smul_mul, hM, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_smul]

private lemma frontalSlice_mode3Prod_sub_truncate_compactSVD {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (hD : D.IsTSVDM A M) (k : ℕ) (l : n₃) :
    (Matrix.CompactSVD.mk ((D.sliceSVD M l).toThin.U)
      (fun r : Fin (min n₁ n₂) ↦ if k ≤ r.val then (M *ᵥ D.diagTube r) l else 0)
      ((D.sliceSVD M l).toThin.V)).IsCompactSVD
      (((A - D.truncate k M).mode3Prod M).frontalSlice l) := by
  have hthin := (((TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hM).mp hD).2 l).toOrderedThinSVD
  have htrunc := (((TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hM).mp (isTSVDM_truncate hD k)).2 l)
  refine ⟨hthin.1.1, hthin.1.2.1, fun r ↦ ?_, ?_⟩
  · dsimp only; split_ifs
    · exact (hD.2.2.2.1 l).1 r
    · exact le_rfl
  · rw [sub_mode3Prod, frontalSlice_sub, hthin.1.2.2.2, htrunc.toOrderedThinSVD.1.2.2.2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.CompactSVD.eval_apply, Matrix.FullSVD.toThin_U,
      Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_s, TubalFullSVD.sliceSVD_U,
      TubalFullSVD.sliceSVD_V, TubalFullSVD.sliceSVD_s, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [diagTube_truncateS_eq D k r]
    by_cases hrk : r.val < k
    · simp [hrk, not_le.mpr hrk]
    · simp [hrk, le_of_not_gt hrk]

/-- Exact squared Frobenius error formula for `t`-SVDM rank-`k` truncation whenever `c ≠ 0` and
`Mᵀ * M = c ^ 2 • 1`. -/
theorem TubalFullSVD.IsTSVDM.norm_sq_sub_truncate {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} {c : ℝ}
    (hc : c ≠ 0) (hM : Mᵀ * M = c ^ 2 • (1 : Matrix n₃ n₃ ℝ)) (hD : D.IsTSVDM A M) (k : ℕ) :
    ‖A - D.truncate k M‖ ^ 2 =
      c⁻¹ ^ 2 * ∑ l : n₃, ∑ r : Fin (min n₁ n₂) with k ≤ r.val, ((M *ᵥ D.diagTube r) l) ^ 2 := by
  have hMdet := isUnit_det_of_transpose_mul_self_eq_sq_smul_one hc hM
  have hsq := congrArg (· ^ 2)
    (norm_mode3Prod_of_transpose_mul_self_eq_sq_smul_one hM (A - D.truncate k M))
  simp only [mul_pow, sq_abs] at hsq
  have hnorm_sq : ‖A - D.truncate k M‖ ^ 2 = c⁻¹ ^ 2 * ‖(A - D.truncate k M).mode3Prod M‖ ^ 2 := by
    rw [hsq, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_mul]
  rw [hnorm_sq, norm_sq_eq_sum_frontalSlice]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcomp := frontalSlice_mode3Prod_sub_truncate_compactSVD hMdet hD k l
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [← sq]; rw [← hcomp.sum_sq_eq_sum_sq_entries, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp only; split_ifs <;> simp

/-- Exact squared Frobenius truncation error formula for `M ∈ Matrix.orthogonalGroup n₃ ℝ`. -/
theorem TubalFullSVD.IsTSVDM.norm_sq_sub_truncate_of_mem_orthogonalGroup
    {D : TubalFullSVD n₁ n₂ n₃} {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ}
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hD : D.IsTSVDM A M) (k : ℕ) :
    ‖A - D.truncate k M‖ ^ 2 =
      ∑ l : n₃, ∑ r : Fin (min n₁ n₂) with k ≤ r.val, ((M *ᵥ D.diagTube r) l) ^ 2 := by
  simpa using hD.norm_sq_sub_truncate one_ne_zero
    (by simpa using (Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM) k

/-- **`⋆_M`-Eckart–Young theorem (scaled-orthogonal Gram form)**: if `c ≠ 0` and
`Mᵀ * M = c ^ 2 • 1`, then `D.truncate k M` minimizes `‖A - X‖` over `X` with `X.tRank M ≤ k`. -/
theorem TubalFullSVD.IsTSVDM.norm_sub_truncate_le_of_transpose_mul_self_eq_sq_smul_one
    {D : TubalFullSVD n₁ n₂ n₃} {A X : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ}
    {M : Matrix n₃ n₃ ℝ} {c : ℝ} {k : ℕ} (hc : c ≠ 0)
    (hM : Mᵀ * M = c ^ 2 • (1 : Matrix n₃ n₃ ℝ)) (hD : D.IsTSVDM A M) (hX : X.tRank M ≤ k) :
    ‖A - D.truncate k M‖ ≤ ‖A - X‖ := by
  have hMdet := isUnit_det_of_transpose_mul_self_eq_sq_smul_one hc hM
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hD.norm_sq_sub_truncate hc hM k]
  have hsq := congrArg (· ^ 2) (norm_mode3Prod_of_transpose_mul_self_eq_sq_smul_one hM (A - X))
  simp only [mul_pow, sq_abs] at hsq
  have hX_sq : ‖A - X‖ ^ 2 = c⁻¹ ^ 2 * ∑ l : n₃, ‖((A - X).mode3Prod M).frontalSlice l‖ ^ 2 := by
    rw [← norm_sq_eq_sum_frontalSlice, hsq, ← mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hc), one_mul]
  rw [hX_sq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (sq_nonneg _)
  let TA := (D.sliceSVD M l).toThin
  have hTA : TA.IsOrderedThinSVD ((A.mode3Prod M).frontalSlice l) :=
    (((TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hMdet).mp hD).2 l).toOrderedThinSVD
  let TX := Matrix.canonicalThinSVD ((X.mode3Prod M).frontalSlice l)
  have hTX : TX.IsOrderedThinSVD ((X.mode3Prod M).frontalSlice l) :=
    Matrix.isOrderedThinSVD_canonicalThinSVD _
  have hrankX : ((X.mode3Prod M).frontalSlice l).rank ≤ k := tRank_le_iff.mp hX l
  have hTX_zero : ∀ r : Fin (min n₁ n₂), k ≤ r.val → TX.s r = 0 := fun r hrk ↦ by
    have hnot_pos : ¬ 0 < TX.s r := by rw [hTX.singularValues_pos_iff_lt_rank r]; omega
    exact le_antisymm (not_lt.mp hnot_pos) (hTX.1.2.2.1 r)
  calc ∑ r : Fin (min n₁ n₂) with k ≤ r.val, ((M *ᵥ D.diagTube r) l) ^ 2
      = ∑ r : Fin (min n₁ n₂) with k ≤ r.val, (TA.s r - TX.s r) ^ 2 :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [hTX_zero r (Finset.mem_filter.mp hr).2, sub_zero]; rfl
    _ ≤ ∑ r : Fin (min n₁ n₂), (TA.s r - TX.s r) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ i : Fin n₁, ∑ j : Fin n₂,
          (((A.mode3Prod M).frontalSlice l) i j - ((X.mode3Prod M).frontalSlice l) i j) ^ 2 :=
        hTA.sum_sq_sub_le_sum_sq_entries hTX
    _ = ‖((A - X).mode3Prod M).frontalSlice l‖ ^ 2 := by
        rw [sub_mode3Prod, frontalSlice_sub, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [sq]

/-- **`⋆_M`-Eckart–Young theorem**: when `M = c • Q` is a nonzero scalar multiple
of an orthogonal matrix `Q ∈ Matrix.orthogonalGroup n₃ ℝ`, then `(D.truncate k M).tRank M ≤ k` and
`D.truncate k M` minimizes `‖A - X‖` over all tensors `X` with `X.tRank M ≤ k`. -/
theorem TubalFullSVD.IsTSVDM.norm_sub_truncate_le {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M Q : Matrix n₃ n₃ ℝ} {c : ℝ}
    (hc : c ≠ 0) (hQ : Q ∈ Matrix.orthogonalGroup n₃ ℝ) (hM : M = c • Q)
    (hD : D.IsTSVDM A M) (k : ℕ) :
    (D.truncate k M).tRank M ≤ k ∧
      ∀ X : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ,
        X.tRank M ≤ k → ‖A - D.truncate k M‖ ≤ ‖A - X‖ := by
  have hMgram : Mᵀ * M = c ^ 2 • (1 : Matrix n₃ n₃ ℝ) := by
    rw [hM, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      (Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hQ, sq]
  exact ⟨hD.tRank_truncate_le (isUnit_det_of_transpose_mul_self_eq_sq_smul_one hc hMgram) k,
    fun _ hX ↦ hD.norm_sub_truncate_le_of_transpose_mul_self_eq_sq_smul_one hc hMgram hX⟩

/-- **`⋆_M`-Eckart–Young theorem for orthogonal `M ∈ Matrix.orthogonalGroup n₃ ℝ`**. -/
theorem TubalFullSVD.IsTSVDM.norm_sub_truncate_le_of_mem_orthogonalGroup
    {D : TubalFullSVD n₁ n₂ n₃} {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ}
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hD : D.IsTSVDM A M) (k : ℕ) :
    (D.truncate k M).tRank M ≤ k ∧
      ∀ X : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ, X.tRank M ≤ k → ‖A - D.truncate k M‖ ≤ ‖A - X‖ :=
  hD.norm_sub_truncate_le one_ne_zero hM (one_smul ℝ M).symm k

/-- Uniqueness of the ordered diagonal singular tubes across all `t`-SVDMs of `A` under
`IsUnit M.det`. -/
theorem TubalFullSVD.IsTSVDM.diagTube_unique {D₁ D₂ : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (h₁ : D₁.IsTSVDM A M) (h₂ : D₂.IsTSVDM A M) : D₁.diagTube = D₂.diagTube := by
  funext r
  have hmul : M *ᵥ D₁.diagTube r = M *ᵥ D₂.diagTube r := funext fun l ↦
    congrFun ((((TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hM).mp h₁).2 l).toOrderedThinSVD
      |>.singularValues_unique
      (((TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hM).mp h₂).2 l).toOrderedThinSVD) r
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec] using
    congrArg (M⁻¹ *ᵥ ·) hmul

/-- Uniqueness of the singular-tube core `S` across all `t`-SVDMs of `A` under `IsUnit M.det`. -/
theorem TubalFullSVD.IsTSVDM.S_unique {D₁ D₂ : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (h₁ : D₁.IsTSVDM A M) (h₂ : D₂.IsTSVDM A M) : D₁.S = D₂.S := by
  ext i j l
  by_cases hij : i.val = j.val
  · let r : Fin (min n₁ n₂) := ⟨i.val, Nat.lt_min.2 ⟨i.isLt, hij ▸ j.isLt⟩⟩
    have hi : i = ⟨r.val, lt_of_lt_of_le r.isLt (min_le_left _ _)⟩ := Fin.ext rfl
    have hj : j = ⟨r.val, lt_of_lt_of_le r.isLt (min_le_right _ _)⟩ := Fin.ext hij.symm
    rw [hi, hj, ← TubalFullSVD.diagTube_apply, ← TubalFullSVD.diagTube_apply,
      h₁.diagTube_unique hM h₂]
  · rw [h₁.2.2.1.apply_eq_zero hij, h₂.2.2.1.apply_eq_zero hij]

/-- Slicewise simple-spectrum sign-ambiguity uniqueness: at transform slice `l : n₃`,
if `(M *ᵥ D₁.diagTube r) l > 0` is simple, the `r`-th left and right singular vectors agree up to a
common sign `ε ∈ {1, -1}`. -/
theorem TubalFullSVD.IsTSVDM.exists_sign_slice_col_eq_of_simple_pos {D₁ D₂ : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (h₁ : D₁.IsTSVDM A M) (h₂ : D₂.IsTSVDM A M) (l : n₃) (r : Fin (min n₁ n₂))
    (hpos : 0 < (M *ᵥ D₁.diagTube r) l)
    (hsimple : ∀ r' ≠ r, (M *ᵥ D₁.diagTube r') l ≠ (M *ᵥ D₁.diagTube r) l) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (fun i ↦ (D₂.U.mode3Prod M).frontalSlice l i (Fin.castLE (min_le_left n₁ n₂) r)) =
        ε • (fun i ↦ (D₁.U.mode3Prod M).frontalSlice l i (Fin.castLE (min_le_left n₁ n₂) r)) ∧
      (fun j ↦ (D₂.V.mode3Prod M).frontalSlice l j (Fin.castLE (min_le_right n₁ n₂) r)) =
        ε • (fun j ↦ (D₁.V.mode3Prod M).frontalSlice l j (Fin.castLE (min_le_right n₁ n₂) r)) := by
  have ht₁ := (((TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hM).mp h₁).2 l).toOrderedThinSVD
  have ht₂ := (((TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hM).mp h₂).2 l).toOrderedThinSVD
  exact ht₁.1.exists_sign_col_eq_of_simple_pos ht₂.1 r hpos (ht₁.singularValues_unique ht₂) hsimple

private lemma vecMulVec_mul_vecMulVec {m p q : ℕ} (a : Fin m → ℝ) (b c : Fin p → ℝ)
    (d : Fin q → ℝ) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (dotProduct b c) • Matrix.vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  calc ∑ x : Fin p, a i * b x * (c x * d j)
      = ∑ x : Fin p, (b x * c x) * (a i * d j) := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ x : Fin p, b x * c x) * (a i * d j) := (Finset.sum_mul _ _ _).symm

private lemma dotProduct_symm_mulVec {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : Sᵀ = S)
    (x y : Fin p → ℝ) : dotProduct x (S *ᵥ y) = dotProduct (S *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]

/-- Spectral-gap uniqueness of the rank-`k` truncated `t`-SVDM: whenever
`IsUnit M.det`, if every transform slice `l : n₃` has a strict singular-value gap between `< k` and
`≥ k`, then `D₁.truncate k M = D₂.truncate k M`. -/
theorem TubalFullSVD.IsTSVDM.truncate_unique_of_gap {D₁ D₂ : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (h₁ : D₁.IsTSVDM A M) (h₂ : D₂.IsTSVDM A M) {k : ℕ}
    (hgap : ∀ (l : n₃) (r₁ r₂ : Fin (min n₁ n₂)),
      r₁.val < k → k ≤ r₂.val → (M *ᵥ D₁.diagTube r₂) l < (M *ᵥ D₁.diagTube r₁) l) :
    D₁.truncate k M = D₂.truncate k M := by
  rw [← mode3Prod_inj hM]; refine ext_frontalSlice fun l ↦ ?_
  let B := (A.mode3Prod M).frontalSlice l
  let T₁ := (D₁.sliceSVD M l).toThin
  let T₂ := (D₂.sliceSVD M l).toThin
  have hT₁ : T₁.IsOrderedThinSVD B :=
    (((TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hM).mp h₁).2 l).toOrderedThinSVD
  have hT₂ : T₂.IsOrderedThinSVD B :=
    (((TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hM).mp h₂).2 l).toOrderedThinSVD
  have hs : T₁.s = T₂.s := hT₁.singularValues_unique hT₂
  have htrunc_eq : ∀ {D : TubalFullSVD n₁ n₂ n₃}, D.IsTSVDM A M →
      ((D.truncate k M).mode3Prod M).frontalSlice l =
        ∑ r : Fin (min n₁ n₂) with r.val < k,
          (D.sliceSVD M l).toThin.s r •
            Matrix.vecMulVec (fun i ↦ (D.sliceSVD M l).toThin.U i r)
              (fun j ↦ (D.sliceSVD M l).toThin.V j r) := fun {D} hD ↦ by
    have ht := (((TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD hM).mp
      (isTSVDM_truncate hD k)).2 l).toOrderedThinSVD
    rw [ht.1.eq_sum_smul_vecMulVec, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change ((M *ᵥ (TubalFullSVD.mk D.U (D.truncateS k) D.V).diagTube r) l) • _ = _
    rw [diagTube_truncateS_eq D k r]; split_ifs <;>
      simp [Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_V]
  rw [htrunc_eq h₁, htrunc_eq h₂]
  let Q₁ : Matrix (Fin n₁) (Fin n₁) ℝ :=
    ∑ r : Fin (min n₁ n₂) with r.val < k, Matrix.vecMulVec (fun i ↦ T₁.U i r) (fun i ↦ T₁.U i r)
  let P₂ : Matrix (Fin n₂) (Fin n₂) ℝ :=
    ∑ r : Fin (min n₁ n₂) with r.val < k, Matrix.vecMulVec (fun j ↦ T₂.V j r) (fun j ↦ T₂.V j r)
  let S₁ := ∑ r : Fin (min n₁ n₂) with r.val < k,
    T₁.s r • Matrix.vecMulVec (fun i ↦ T₁.U i r) (fun j ↦ T₁.V j r)
  let S₂ := ∑ r : Fin (min n₁ n₂) with r.val < k,
    T₂.s r • Matrix.vecMulVec (fun i ↦ T₂.U i r) (fun j ↦ T₂.V j r)
  change S₁ = S₂
  have hv_orth : ∀ (r₁ r₂ : Fin (min n₁ n₂)), r₁.val < k → k ≤ r₂.val →
      dotProduct (fun j ↦ T₁.V j r₂) (fun j ↦ T₂.V j r₁) = 0 := fun r₁ r₂ hr₁ hr₂ ↦ by
    have hsymm : (Bᵀ * B)ᵀ = Bᵀ * B := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hdot := dotProduct_symm_mulVec hsymm (fun j ↦ T₁.V j r₂) (fun j ↦ T₂.V j r₁)
    rw [hT₂.1.transpose_mul_self_mulVec_col_V r₁, hT₁.1.transpose_mul_self_mulVec_col_V r₂,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hs] at hdot
    have hsq_lt : T₁.s r₂ ^ 2 < T₁.s r₁ ^ 2 :=
      pow_lt_pow_left₀ (hgap l r₁ r₂ hr₁ hr₂) (hT₁.1.2.2.1 r₂) (by decide)
    exact (mul_eq_zero.mp (by linarith : (T₁.s r₁ ^ 2 - T₁.s r₂ ^ 2) *
      dotProduct (fun j ↦ T₁.V j r₂) (fun j ↦ T₂.V j r₁) = 0)).resolve_left
      (sub_ne_zero.mpr hsq_lt.ne')
  have hu_orth : ∀ (r₁ r₂ : Fin (min n₁ n₂)), r₁.val < k → k ≤ r₂.val →
      dotProduct (fun i ↦ T₁.U i r₁) (fun i ↦ T₂.U i r₂) = 0 := fun r₁ r₂ hr₁ hr₂ ↦ by
    have hsymm : (B * Bᵀ)ᵀ = B * Bᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hdot := dotProduct_symm_mulVec hsymm (fun i ↦ T₁.U i r₁) (fun i ↦ T₂.U i r₂)
    rw [hT₂.1.mul_transpose_mulVec_col_U r₂, hT₁.1.mul_transpose_mulVec_col_U r₁,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hs] at hdot
    have hsq_lt : T₁.s r₂ ^ 2 < T₁.s r₁ ^ 2 :=
      pow_lt_pow_left₀ (hgap l r₁ r₂ hr₁ hr₂) (hT₁.1.2.2.1 r₂) (by decide)
    exact (mul_eq_zero.mp (by linarith : (T₁.s r₁ ^ 2 - T₁.s r₂ ^ 2) *
      dotProduct (fun i ↦ T₁.U i r₁) (fun i ↦ T₂.U i r₂) = 0)).resolve_left
      (sub_ne_zero.mpr hsq_lt.ne')
  have hQ₁B_eq_S₁ : Q₁ * B = S₁ := by
    nth_rw 1 [hT₁.1.eq_sum_smul_vecMulVec]
    dsimp only [Q₁, S₁]
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Matrix.mul_sum]
    simp only [Matrix.mul_smul, vecMulVec_mul_vecMulVec, hT₁.1.dotProduct_col_U]
    rw [Finset.sum_eq_single r₁ (fun r' _ hr' ↦ by simp [hr'.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hBP₂_eq_S₂ : B * P₂ = S₂ := by
    nth_rw 1 [hT₂.1.eq_sum_smul_vecMulVec]
    dsimp only [P₂, S₂]
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Matrix.sum_mul]
    simp only [Matrix.smul_mul, vecMulVec_mul_vecMulVec, hT₂.1.dotProduct_col_V]
    rw [Finset.sum_eq_single r₁ (fun r' _ hr' ↦ by simp [hr'])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hBP₂_eq_S₁P₂ : B * P₂ = S₁ * P₂ := by
    nth_rw 1 [hT₁.1.eq_sum_smul_vecMulVec]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (min n₁ n₂) ↦ r.val < k),
      Matrix.add_mul]
    have htail : (∑ r : Fin (min n₁ n₂) with ¬ r.val < k,
        T₁.s r • Matrix.vecMulVec (fun i ↦ T₁.U i r) (fun j ↦ T₁.V j r)) * P₂ = 0 := by
      dsimp only [P₂]
      rw [Matrix.sum_mul]
      refine Finset.sum_eq_zero fun r₂ hr₂ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_sum, Finset.sum_eq_zero (fun r₁ hr₁ ↦ ?_), smul_zero]
      rw [vecMulVec_mul_vecMulVec,
        hv_orth r₁ r₂ (Finset.mem_filter.mp hr₁).2 (not_lt.mp (Finset.mem_filter.mp hr₂).2),
        zero_smul]
    rw [htail, add_zero]
  have hQ₁B_eq_Q₁S₂ : Q₁ * B = Q₁ * S₂ := by
    nth_rw 1 [hT₂.1.eq_sum_smul_vecMulVec]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (min n₁ n₂) ↦ r.val < k),
      Matrix.mul_add]
    have htail : Q₁ * (∑ r : Fin (min n₁ n₂) with ¬ r.val < k,
        T₂.s r • Matrix.vecMulVec (fun i ↦ T₂.U i r) (fun j ↦ T₂.V j r)) = 0 := by
      dsimp only [Q₁]
      rw [Matrix.mul_sum]
      refine Finset.sum_eq_zero fun r₂ hr₂ ↦ ?_
      rw [Matrix.mul_smul, Matrix.sum_mul, Finset.sum_eq_zero (fun r₁ hr₁ ↦ ?_), smul_zero]
      rw [vecMulVec_mul_vecMulVec,
        hu_orth r₁ r₂ (Finset.mem_filter.mp hr₁).2 (not_lt.mp (Finset.mem_filter.mp hr₂).2),
        zero_smul]
    rw [htail, add_zero]
  calc S₁ = Q₁ * B := hQ₁B_eq_S₁.symm
    _ = Q₁ * S₂ := hQ₁B_eq_Q₁S₂
    _ = Q₁ * (B * P₂) := by rw [hBP₂_eq_S₂]
    _ = (Q₁ * B) * P₂ := (Matrix.mul_assoc Q₁ B P₂).symm
    _ = S₁ * P₂ := by rw [hQ₁B_eq_S₁]
    _ = B * P₂ := hBP₂_eq_S₁P₂.symm
    _ = S₂ := hBP₂_eq_S₂
end TRankAndEckartYoung
end TruncationAndEckartYoung

/-! ### 4. Concrete `Fin 2` and `Fin 2 × Fin 3` Non-Vacuity and Sharpness Witnesses -/

noncomputable section Witnesses

private lemma isUnit_det_one_fin_two : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp

private lemma rank_diagonal_one_zero : (Matrix.diagonal ![(1 : ℝ), 0]).rank = 1 := by
  rw [Matrix.rank_diagonal]
  have hcard : Fintype.card {i : Fin 2 // (![(1 : ℝ), 0] i) ≠ 0} =
      (Finset.univ.filter fun i : Fin 2 ↦ (![(1 : ℝ), 0] i) ≠ 0).card := Fintype.card_subtype _
  rw [hcard]
  have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (![(1 : ℝ), 0] i) ≠ 0) = {0} := by
    ext i; fin_cases i <;> simp
  rw [hfilt, Finset.card_singleton]

private lemma rank_diagonal_zero_one : (Matrix.diagonal ![(0 : ℝ), 1]).rank = 1 := by
  rw [Matrix.rank_diagonal]
  have hcard : Fintype.card {i : Fin 2 // (![(0 : ℝ), 1] i) ≠ 0} =
      (Finset.univ.filter fun i : Fin 2 ↦ (![(0 : ℝ), 1] i) ≠ 0).card := Fintype.card_subtype _
  rw [hcard]
  have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ (![(0 : ℝ), 1] i) ≠ 0) = {1} := by
    ext i; fin_cases i <;> simp
  rw [hfilt, Finset.card_singleton]

/-- Positive witness: a nonzero `2 × 3 × 2` real tensor satisfying `IsRectFDiagonal`. -/
theorem exists_isRectFDiagonal_ne_zero_fin_two_three :
    ∃ S : TubalArray (Fin 2) (Fin 3) (Fin 2) ℝ, S.IsRectFDiagonal ∧ S ≠ 0 := by
  let S : TubalArray (Fin 2) (Fin 3) (Fin 2) ℝ := rectFDiagonal fun _ _ ↦ 1
  refine ⟨S, isRectFDiagonal_rectFDiagonal _, fun h ↦ ?_⟩
  have h00 := congr_fun (congr_fun (congr_fun h 0) 0) 0; simp [S] at h00

/-- Negative witness: a `2 × 3 × 2` real tensor failing `IsRectFDiagonal`. -/
theorem exists_not_isRectFDiagonal_fin_two_three :
    ∃ S : TubalArray (Fin 2) (Fin 3) (Fin 2) ℝ, ¬ S.IsRectFDiagonal := by
  let S : TubalArray (Fin 2) (Fin 3) (Fin 2) ℝ := of fun i j _ ↦ if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨S, fun h ↦ ?_⟩
  have h01 := h 0 1 0 (by decide); simp [S] at h01

/-- Transformation-dependence witness for `tRank`: a `2 × 2 × 2` real tensor whose `tRank` is `2`
under `1` and `1` under `Matrix.givensFinTwo`. -/
theorem exists_tRank_one_eq_two_and_tRank_givensFinTwo_eq_one :
    ∃ B : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ,
      B.tRank 1 = 2 ∧ B.tRank Matrix.givensFinTwo = 1 := by
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  let B : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ :=
    (ofFrontalSlices fun l ↦ if l = 0 then P₀ else P₁).mode3Prod Matrix.givensFinTwoᵀ
  have hG : Matrix.givensFinTwo * Matrix.givensFinTwoᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp Matrix.givensFinTwo_mem_orthogonalGroup
  have hmodeG : B.mode3Prod Matrix.givensFinTwo =
      ofFrontalSlices fun l ↦ if l = 0 then P₀ else P₁ := by
    rw [mode3Prod_mode3Prod, hG, mode3Prod_one]
  have htG : B.tRank Matrix.givensFinTwo = 1 := by
    refine le_antisymm ?_ ?_
    · rw [tRank_le_iff, hmodeG]
      intro l; fin_cases l <;> simp [P₀, P₁, rank_diagonal_one_zero, rank_diagonal_zero_one]
    · have h0 := rank_frontalSlice_mode3Prod_le_tRank B Matrix.givensFinTwo 0
      simpa only [hmodeG, frontalSlice_ofFrontalSlices, ↓reduceIte, P₀, rank_diagonal_one_zero]
        using h0
  have hB0 : (B.mode3Prod (1 : Matrix (Fin 2) (Fin 2) ℝ)).frontalSlice 0 =
      Matrix.diagonal ![(3 / 5 : ℝ), 4 / 5] := by
    rw [mode3Prod_one]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, P₀, P₁, mode3Prod_apply, Fin.sum_univ_two, Matrix.givensFinTwo_def]
  have ht1 : B.tRank 1 = 2 := by
    refine le_antisymm (tRank_le_min B 1) ?_
    have h0 := rank_frontalSlice_mode3Prod_le_tRank B 1 0
    have hdet : IsUnit (Matrix.diagonal ![(3 / 5 : ℝ), 4 / 5]).det := by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    have hrank2 : (Matrix.diagonal ![(3 / 5 : ℝ), 4 / 5]).rank = 2 := by
      simpa using Matrix.rank_of_isUnit _ (Matrix.isUnit_iff_isUnit_det _ |>.mpr hdet)
    rwa [hB0, hrank2] at h0
  exact ⟨B, ht1, htG⟩

/-- Positive witness: a nonzero `2 × 2 × 2` real tensor and its explicit `IsTSVDM` under `1`. -/
theorem exists_isTSVDM_ne_zero_fin_two :
    ∃ (A : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ) (D : TubalFullSVD 2 2 (Fin 2)),
      A ≠ 0 ∧ D.IsTSVDM A 1 := by
  let A : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ := fDiagonal fun _ _ ↦ 2
  refine ⟨A, canonicalTSVDM A 1, fun h0 ↦ ?_, isTSVDM_canonicalTSVDM A isUnit_det_one_fin_two⟩
  have h00 := congr_fun (congr_fun (congr_fun h0 0) 0) 0; simp [A] at h00

/-- Negative witness: the all-zero `TubalFullSVD 2 2 (Fin 2)` fails `IsWeakTSVDM` and `IsTSVDM`. -/
theorem exists_not_isWeakTSVDM_zero_fin_two :
    ∃ D : TubalFullSVD 2 2 (Fin 2), ¬ D.IsWeakTSVDM 0 1 ∧ ¬ D.IsTSVDM 0 1 := by
  have hnot : ¬ (0 : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ).IsStarMOrthogonal 1 := fun h ↦ by
    have hU := (isStarMOrthogonal_iff_frontalSlice_mem_orthogonalGroup isUnit_det_one_fin_two).mp
      h 0
    simp only [zero_mode3Prod, frontalSlice_zero, Matrix.mem_orthogonalGroup_iff'] at hU
    have h00 := congrFun (congrFun hU 0) 0; simp at h00
  exact ⟨⟨0, 0, 0⟩, fun hw ↦ hnot hw.1, fun hs ↦ hnot hs.1⟩

/-- **Sharpness of slicewise ordering vs weak tube-norm ordering**: there exist a `2 × 2 × 2` real
tensor `A` and `D : TubalFullSVD 2 2 (Fin 2)` satisfying `D.IsWeakTSVDM A 1` (`¬ D.IsTSVDM A 1`)
for which a tensor `X` with `X.tRank 1 ≤ 1` achieves strictly smaller error
`‖A - X‖ < ‖A - D.truncate 1 1‖`. -/
theorem exists_isWeakTSVDM_not_isTSVDM_and_lt_norm_sub_truncate :
    ∃ (A : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ) (D : TubalFullSVD 2 2 (Fin 2)),
      D.IsWeakTSVDM A 1 ∧ ¬ D.IsTSVDM A 1 ∧
        ∃ X : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ,
          X.tRank 1 ≤ 1 ∧ ‖A - X‖ < ‖A - D.truncate 1 1‖ := by
  let A : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ :=
    fDiagonal fun i l ↦ if i = 0 then (if l = 0 then 3 else 1) else (if l = 0 then 0 else 2)
  let D : TubalFullSVD 2 2 (Fin 2) := ⟨idTensor 1, A, idTensor 1⟩
  have hI_orth : (idTensor 1 : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ).IsStarMOrthogonal 1 :=
    isStarMOrthogonal_idTensor isUnit_det_one_fin_two
  have hS_rect : A.IsRectFDiagonal := isRectFDiagonal_iff_isFDiagonal.mpr (isFDiagonal_fDiagonal _)
  have heval : A = D.eval 1 := by
    rw [TubalFullSVD.eval_def, idTensor_starM isUnit_det_one_fin_two, transpose_idTensor,
      starM_idTensor isUnit_det_one_fin_two]
  have hanti_weak : Antitone (fun r : Fin (min 2 2) ↦ ‖WithLp.toLp 2 (D.diagTube r)‖) := by
    intro r₁ r₂ hr; fin_cases r₁ <;> fin_cases r₂
    · exact le_rfl
    · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp [D, A, TubalFullSVD.diagTube_apply, Fin.sum_univ_two, Real.norm_eq_abs]; norm_num
    · exact absurd hr (by decide)
    · exact le_rfl
  have hweak : D.IsWeakTSVDM A 1 := ⟨hI_orth, hI_orth, hS_rect, hanti_weak, heval⟩
  have hnot_tsvd : ¬ D.IsTSVDM A 1 := fun hs ↦ by
    have h1 := (hs.2.2.2.1 1).2 (show (⟨0, by decide⟩ : Fin (min 2 2)) ≤ ⟨1, by decide⟩ by decide)
    simp [D, A, Matrix.one_mulVec, TubalFullSVD.diagTube_apply] at h1
  let X : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ :=
    fDiagonal fun i l ↦ if i = 0 then (if l = 0 then 3 else 0) else (if l = 0 then 0 else 2)
  have hX_rank : X.tRank 1 ≤ 1 := by
    rw [tRank_le_iff]; intro l
    rw [mode3Prod_one, frontalSlice_fDiagonal, Matrix.rank_diagonal, Fintype.card_subtype,
      Finset.card_le_one]
    intro a ha b hb
    fin_cases l <;> fin_cases a <;> fin_cases b <;> simp at ha hb ⊢
  have htrunc_eq : D.truncate 1 1 = D.truncateS 1 := by
    rw [TubalFullSVD.truncate_def, idTensor_starM isUnit_det_one_fin_two, transpose_idTensor,
      starM_idTensor isUnit_det_one_fin_two]
  have hlt : ‖A - X‖ < ‖A - D.truncate 1 1‖ := by
    rw [htrunc_eq]
    have hsq_AX : ‖A - X‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_sq, Fin.sum_univ_two]
      simp [A, X, Fin.sum_univ_two, fDiagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        fDiagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
    have hsq_AD : ‖A - D.truncateS 1‖ ^ 2 = 4 := by
      rw [norm_sq_eq_sum_sq, Fin.sum_univ_two]
      simp [A, D, TubalFullSVD.truncateS_apply, Fin.sum_univ_two,
        fDiagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        fDiagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
      norm_num
    nlinarith [norm_nonneg (A - X), norm_nonneg (A - D.truncateS 1)]
  exact ⟨A, D, hweak, hnot_tsvd, X, hX_rank, hlt⟩
end Witnesses
end TubalTensor.TubalArray
