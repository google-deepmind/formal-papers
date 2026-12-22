module

public import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew

/-!
# Dual Semistandard Young Tableaux, Conjugation, and Strip-Chain Decompositions

This module develops dual (row-strict, column-weak) semistandard Young tableaux for straight and
skew Young diagrams, bounded-alphabet specializations over `Fin n`, conjugation equivalences with
ordinary semistandard tableaux, conjugate Schur and skew Schur polynomial generating-function
identities, and horizontal-strip / vertical-strip chain decompositions under standard Lean axioms.

## Main declarations

* `YoungDiagram.DualSSYT`, `YoungDiagram.BoundedDualSSYT`, `YoungDiagram.SkewDualSSYT`,
  `YoungDiagram.BoundedSkewDualSSYT`, `YoungDiagram.HorizontalStripChain`,
  `YoungDiagram.VerticalStripChain`, `YoungDiagram.horizontalChainEquivBoundedSkewSSYT`,
  `YoungDiagram.verticalChainEquivBoundedSkewDualSSYT`, `YoungDiagram.boundedSkewSSYTStepEquiv`,
  `YoungDiagram.boundedSkewDualSSYTStepEquiv`,
  `YoungDiagram.diagramSchurPoly_transpose_eq_sum_boundedDualSSYT`,
  `YoungDiagram.skewSchurPoly_transpose_eq_sum_boundedSkewDualSSYT`,
  `YoungDiagram.exists_boundedSSYT_and_boundedDualSSYT_same_weight_5421`.

## References

* Florian Schreier-Aigner, *Growth diagram proofs for the Littlewood identities*,
  arXiv:2404.04014 (2024) (source licensed under CC BY 4.0).
-/
public section
namespace YoungDiagram
/-! ### 1. Straight Dual Semistandard Young Tableaux -/
/-- A **dual semistandard Young tableau** of shape `μ`: a filling of `μ` by natural numbers that is
strictly increasing along each row, weakly increasing down each column, and zero outside `μ`. -/
structure DualSSYT (μ : YoungDiagram) where
  /-- `entry i j` is the entry in row `i` and column `j`. -/
  entry : ℕ → ℕ → ℕ
  /-- Entries increase strictly along each row of `μ`. -/
  row_strict' : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₂) ∈ μ → entry i j₁ < entry i j₂
  /-- Entries increase weakly down each column of `μ`. -/
  col_weak' : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₂, j) ∈ μ → entry i₁ j ≤ entry i₂ j
  /-- Entries vanish outside `μ`. -/
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ μ → entry i j = 0
namespace DualSSYT
variable {μ : YoungDiagram}
instance instFunLike : FunLike (DualSSYT μ) ℕ (ℕ → ℕ) where
  coe := entry
  coe_injective T T' h := by cases T; cases T'; congr

@[simp] theorem entry_eq_coe (T : DualSSYT μ) : T.entry = ⇑T := by rfl

@[ext] theorem ext {T T' : DualSSYT μ} (h : ∀ i j, T i j = T' i j) : T = T' :=
  DFunLike.ext T T' fun i ↦ funext (h i)

theorem row_strict (T : DualSSYT μ) {i j₁ j₂ : ℕ} (hj : j₁ < j₂) (hc : (i, j₂) ∈ μ) :
    T i j₁ < T i j₂ := T.row_strict' hj hc

theorem row_strict_of_lt (T : DualSSYT μ) {i j₁ j₂ : ℕ} (hj : j₁ < j₂) (hj₂ : j₂ < μ.rowLen i) :
    T i j₁ < T i j₂ := T.row_strict hj (mem_iff_lt_rowLen.mpr hj₂)

theorem row_weak_of_le (T : DualSSYT μ) {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (hc : (i, j₂) ∈ μ) :
    T i j₁ ≤ T i j₂ := hj.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (T.row_strict h hc).le

theorem col_weak (T : DualSSYT μ) {i₁ i₂ j : ℕ} (hi : i₁ < i₂) (hc : (i₂, j) ∈ μ) :
    T i₁ j ≤ T i₂ j := T.col_weak' hi hc

theorem col_weak_of_le (T : DualSSYT μ) {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂) (hc : (i₂, j) ∈ μ) :
    T i₁ j ≤ T i₂ j := hi.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ T.col_weak h hc

theorem entry_le_of_le (T : DualSSYT μ) {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂)
    (hc : (i₂, j₂) ∈ μ) : T i₁ j₁ ≤ T i₂ j₂ :=
  (T.col_weak_of_le hi (μ.up_left_mem le_rfl hj hc)).trans (T.row_weak_of_le hj hc)

theorem le_entry (T : DualSSYT μ) {i j : ℕ} (hc : (i, j) ∈ μ) : j ≤ T i j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt
      (ih (μ.up_left_mem le_rfl (Nat.le_succ j) hc)) (T.row_strict (Nat.lt_succ_self j) hc))

theorem zeros (T : DualSSYT μ) {i j : ℕ} (not_cell : (i, j) ∉ μ) : T i j = 0 := T.zeros' not_cell

/-- Conjugation bijection between `DualSSYT μ` and `SemistandardYoungTableau μ.transpose`. -/
def equivTranspose (μ : YoungDiagram) : DualSSYT μ ≃ SemistandardYoungTableau μ.transpose where
  toFun T := { entry := fun i j ↦ T j i
               row_weak' := fun hj hc ↦ T.col_weak hj (mem_transpose.mp hc)
               col_strict' := fun hi hc ↦ T.row_strict hi (mem_transpose.mp hc)
               zeros' := fun hc ↦ T.zeros fun h ↦ hc (mem_transpose.mpr h) }
  invFun S := { entry := fun i j ↦ S j i
                row_strict' := fun hj hc ↦ S.col_strict hj (mem_transpose.mpr hc)
                col_weak' := fun hi hc ↦ S.row_weak hi (mem_transpose.mpr hc)
                zeros' := fun hc ↦ S.zeros fun h ↦ hc (mem_transpose.mp h) }
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := SemistandardYoungTableau.ext fun _ _ ↦ rfl

@[simp, grind =] theorem equivTranspose_apply (μ : YoungDiagram) (T : DualSSYT μ) (i j : ℕ) :
    equivTranspose μ T i j = T j i := by rfl

@[simp, grind =] theorem equivTranspose_symm_apply (μ : YoungDiagram)
    (S : SemistandardYoungTableau μ.transpose) (i j : ℕ) :
    (equivTranspose μ).symm S i j = S j i := by rfl

instance instInhabited (μ : YoungDiagram) : Inhabited (DualSSYT μ) :=
  ⟨(equivTranspose μ).symm (SemistandardYoungTableau.highestWeight μ.transpose)⟩

/-- Content (letter-multiplicity finitely supported function) of a dual semistandard tableau. -/
noncomputable def content (T : DualSSYT μ) : ℕ →₀ ℕ := (equivTranspose μ T).content

theorem content_def (T : DualSSYT μ) : T.content = (equivTranspose μ T).content := by rfl

@[simp, grind =] theorem content_equivTranspose (T : DualSSYT μ) :
    SemistandardYoungTableau.content (equivTranspose μ T) = T.content := by rfl

@[simp, grind =] theorem content_equivTranspose_symm (S : SemistandardYoungTableau μ.transpose) :
    ((equivTranspose μ).symm S).content = SemistandardYoungTableau.content S := by
  rw [content_def, Equiv.apply_symm_apply]

@[simp, grind =] theorem content_apply (T : DualSSYT μ) (k : ℕ) :
    T.content k = (μ.cells.filter fun c ↦ T c.1 c.2 = k).card := by
  rw [content_def, SemistandardYoungTableau.content_apply]
  refine Finset.card_bij (fun c _ ↦ c.swap)
    (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h) fun c hc ↦ ⟨c.swap, ?_, c.swap_swap⟩
  · simp only [Finset.mem_filter, mem_cells, mem_transpose, equivTranspose_apply] at hc ⊢; exact hc
  · simp only [Finset.mem_filter, mem_cells, mem_transpose, equivTranspose_apply, Prod.swap_swap]
      at hc ⊢; exact hc
end DualSSYT

/-! ### 2. Bounded Dual SSYT, Conjugate Schur Polynomials, and Vertical-Strip Branching -/

/-- Dual semistandard Young tableaux of shape `μ` with entries in `Fin n`. -/
abbrev BoundedDualSSYT (n : ℕ) (μ : YoungDiagram) : Type :=
  {T : DualSSYT μ // ∀ i j, (i, j) ∈ μ → T i j < n}
namespace BoundedDualSSYT
variable {n : ℕ} {μ ν : YoungDiagram}
theorem entry_lt (T : BoundedDualSSYT n μ) {i j : ℕ} (h : (i, j) ∈ μ) : T.val i j < n :=
    T.property i j h

@[ext] theorem ext {T U : BoundedDualSSYT n μ} (h : ∀ i j, T.val i j = U.val i j) : T = U :=
  Subtype.ext (DualSSYT.ext h)

/-- Conjugation equivalence with `TauCeti.BoundedSSYT n μ.transpose`. -/
def equivBoundedSSYTTranspose (n : ℕ) (μ : YoungDiagram) :
    BoundedDualSSYT n μ ≃ TauCeti.BoundedSSYT n μ.transpose where
  toFun T := ⟨DualSSYT.equivTranspose μ T.val, fun i j hc ↦ T.property j i (mem_transpose.mp hc)⟩
  invFun S := ⟨(DualSSYT.equivTranspose μ).symm S.val,
    fun i j hc ↦ S.property j i (mem_transpose.mpr hc)⟩
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := Subtype.ext (SemistandardYoungTableau.ext fun _ _ ↦ rfl)

@[simp, grind =] theorem equivBoundedSSYTTranspose_apply (n : ℕ) (μ : YoungDiagram)
    (T : BoundedDualSSYT n μ) (i j : ℕ) :
    (equivBoundedSSYTTranspose n μ T).val i j = T.val j i := by rfl

@[simp, grind =] theorem equivBoundedSSYTTranspose_symm_apply (n : ℕ) (μ : YoungDiagram)
    (S : TauCeti.BoundedSSYT n μ.transpose) (i j : ℕ) :
    ((equivBoundedSSYTTranspose n μ).symm S).val i j = S.val j i := by rfl

instance instFinite (n : ℕ) (μ : YoungDiagram) : Finite (BoundedDualSSYT n μ) :=
  Finite.of_equiv _ (equivBoundedSSYTTranspose n μ).symm

noncomputable instance instFintype (n : ℕ) (μ : YoungDiagram) : Fintype (BoundedDualSSYT n μ) :=
  Fintype.ofEquiv _ (equivBoundedSSYTTranspose n μ).symm

instance instUniqueBot (n : ℕ) : Unique (BoundedDualSSYT n (⊥ : YoungDiagram)) where
  default := ⟨{ entry := fun _ _ ↦ 0, row_strict' := fun _ hc ↦ False.elim (notMem_bot _ hc)
                col_weak' := fun _ hc ↦ False.elim (notMem_bot _ hc), zeros' := fun _ ↦ rfl },
              fun _ _ hc ↦ False.elim (notMem_bot _ hc)⟩
  uniq T := ext fun i j ↦ T.val.zeros (notMem_bot (i, j))

theorem isEmpty_of_lt_rowLen (h : n < μ.rowLen 0) : IsEmpty (BoundedDualSSYT n μ) :=
  @Equiv.isEmpty _ _ (equivBoundedSSYTTranspose n μ)
    (TauCeti.BoundedSSYT.isEmpty_of_lt_colLen (by rwa [colLen_transpose]))

theorem isEmpty_zero_of_ne_bot (hμ : μ ≠ ⊥) : IsEmpty (BoundedDualSSYT 0 μ) := by
  apply isEmpty_of_lt_rowLen; by_contra hle
  refine hμ (le_bot_iff.mp (le_of_forall_rowLen_le fun i ↦ ?_))
  have hi := μ.rowLen_anti 0 i (Nat.zero_le i); rw [rowLen_bot]; omega

/-- Finite-alphabet weight of a bounded dual tableau, indexed by `Fin n`. -/
noncomputable def weight (T : BoundedDualSSYT n μ) : Fin n →₀ ℕ :=
  (equivBoundedSSYTTranspose n μ T).weight

theorem weight_def (T : BoundedDualSSYT n μ) :
    T.weight = (equivBoundedSSYTTranspose n μ T).weight := by rfl

@[simp, grind =] theorem weight_apply (T : BoundedDualSSYT n μ) (i : Fin n) :
    T.weight i = T.val.content i.val := by rw [weight_def, TauCeti.BoundedSSYT.weight_apply]; rfl

@[simp, grind =] theorem weight_equivBoundedSSYTTranspose (T : BoundedDualSSYT n μ) :
    TauCeti.BoundedSSYT.weight (equivBoundedSSYTTranspose n μ T) = T.weight := by rfl

@[simp, grind =] theorem weight_equivBoundedSSYTTranspose_symm
    (S : TauCeti.BoundedSSYT n μ.transpose) :
    ((equivBoundedSSYTTranspose n μ).symm S).weight = TauCeti.BoundedSSYT.weight S := by
  rw [weight_def, Equiv.apply_symm_apply]

theorem sum_weight (T : BoundedDualSSYT n μ) : ∑ i, T.weight i = μ.card := by
  rw [weight_def, TauCeti.BoundedSSYT.sum_weight, μ.card_transpose]

/-- Sub-diagram of `μ` where `T : BoundedDualSSYT (n + 1) μ` has entries `< n`. -/
def restrictShape (T : BoundedDualSSYT (n + 1) μ) : YoungDiagram where
  cells := μ.cells.filter fun c ↦ T.val c.1 c.2 < n
  isLowerSet := by
    rintro c d hdc hc; simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_cells] at hc ⊢
    exact ⟨μ.isLowerSet hdc hc.1, lt_of_le_of_lt (T.val.entry_le_of_le hdc.1 hdc.2 hc.1) hc.2⟩

@[simp, grind =] theorem mem_restrictShape {T : BoundedDualSSYT (n + 1) μ} {i j : ℕ} :
    (i, j) ∈ T.restrictShape ↔ (i, j) ∈ μ ∧ T.val i j < n := Finset.mem_filter

theorem restrictShape_le (T : BoundedDualSSYT (n + 1) μ) : T.restrictShape ≤ μ :=
  fun ⟨_, _⟩ hc ↦ (mem_restrictShape.mp hc).1

@[simp, grind =] theorem transpose_restrictShape (T : BoundedDualSSYT (n + 1) μ) :
    T.restrictShape.transpose =
      TauCeti.BoundedSSYT.restrictShape (equivBoundedSSYTTranspose (n + 1) μ T) := by
  ext ⟨i, j⟩; simp only [mem_cells, mem_transpose, Prod.swap_prod_mk, mem_restrictShape,
    TauCeti.BoundedSSYT.mem_restrictShape, equivBoundedSSYTTranspose_apply]

theorem isVerticalStrip_restrictShape (T : BoundedDualSSYT (n + 1) μ) :
    μ.IsVerticalStrip T.restrictShape := by
  rw [isVerticalStrip_iff_interlacedBy_transpose, transpose_restrictShape]
  exact TauCeti.BoundedSSYT.interlacedBy_restrictShape _

private def restrictFiberTransposeEquiv (μ ν : YoungDiagram) :
    {T : BoundedDualSSYT (n + 1) μ // T.restrictShape = ν} ≃
      {S : TauCeti.BoundedSSYT (n + 1) μ.transpose //
        TauCeti.BoundedSSYT.restrictShape S = ν.transpose} where
  toFun T := ⟨equivBoundedSSYTTranspose (n +
    1) μ T.val, by rw [← transpose_restrictShape, T.property]⟩
  invFun S := ⟨(equivBoundedSSYTTranspose (n + 1) μ).symm S.val,
    transpose_eq_iff.mp (by rw [transpose_restrictShape, Equiv.apply_symm_apply, S.property])⟩
  left_inv _ := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (Equiv.apply_symm_apply _ _)

/-- Fiberwise vertical-strip branching bijection on `BoundedDualSSYT`. -/
def fiberEquiv (h : μ.IsVerticalStrip ν) :
    {T : BoundedDualSSYT (n + 1) μ // T.restrictShape = ν} ≃ BoundedDualSSYT n ν :=
  (restrictFiberTransposeEquiv μ ν).trans <|
    (TauCeti.BoundedSSYT.fiberEquiv (isVerticalStrip_iff_interlacedBy_transpose.mp h)).trans
      (equivBoundedSSYTTranspose n ν).symm

@[simp, grind =] theorem fiberEquiv_apply (h : μ.IsVerticalStrip ν)
    (T : {T : BoundedDualSSYT (n + 1) μ // T.restrictShape = ν}) (i j : ℕ) :
    (fiberEquiv h T).val i j = if (i, j) ∈ ν then T.val.val i j else 0 := by
  dsimp only [fiberEquiv, Equiv.trans_apply, restrictFiberTransposeEquiv, Equiv.coe_fn_mk]
  rw [equivBoundedSSYTTranspose_symm_apply, TauCeti.BoundedSSYT.fiberEquiv_apply,
    TauCeti.BoundedSSYT.restrict_apply, equivBoundedSSYTTranspose_apply]
  have : ((j, i) ∈ ν.transpose) ↔ (i, j) ∈ ν := mem_transpose; split_ifs <;> tauto

@[simp, grind =] theorem fiberEquiv_symm_apply (h : μ.IsVerticalStrip ν)
    (U : BoundedDualSSYT n ν) (i j : ℕ) : ((fiberEquiv h).symm U).val.val i j =
      if (i, j) ∈ ν then U.val i j else if (i, j) ∈ μ then n else 0 := by
  dsimp only [fiberEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, restrictFiberTransposeEquiv,
    Equiv.coe_fn_symm_mk]
  rw [equivBoundedSSYTTranspose_symm_apply, TauCeti.BoundedSSYT.fiberEquiv_symm_apply,
    TauCeti.BoundedSSYT.extend_apply, equivBoundedSSYTTranspose_apply]
  have hν : ((j, i) ∈ ν.transpose) ↔ (i, j) ∈ ν := mem_transpose
  have hμ : ((j, i) ∈ μ.transpose) ↔ (i, j) ∈ μ := mem_transpose; split_ifs <;> tauto

theorem weight_castSucc_eq_weight_fiberEquiv (h : μ.IsVerticalStrip ν)
    (T : {T : BoundedDualSSYT (n + 1) μ // T.restrictShape = ν}) (i : Fin n) :
    T.val.weight (Fin.castSucc i) = (fiberEquiv h T).weight i := by
  dsimp only [fiberEquiv, Equiv.trans_apply]
  rw [weight_def, weight_def, Equiv.apply_symm_apply, TauCeti.BoundedSSYT.weight_apply,
    TauCeti.BoundedSSYT.weight_apply, Fin.val_castSucc, TauCeti.BoundedSSYT.fiberEquiv_apply]
  exact (TauCeti.BoundedSSYT.content_restrict _
    (restrictFiberTransposeEquiv μ ν T).property i.isLt).symm

theorem weight_last_eq_card_sub (h : μ.IsVerticalStrip ν)
    (T : {T : BoundedDualSSYT (n + 1) μ // T.restrictShape = ν}) :
    T.val.weight (Fin.last n) = μ.card - ν.card := by
  have hsumT := T.val.sum_weight; rw [Fin.sum_univ_castSucc] at hsumT
  have hcast : ∑ i : Fin n, T.val.weight (Fin.castSucc i) = ν.card := by
    simp_rw [weight_castSucc_eq_weight_fiberEquiv h T]; exact (fiberEquiv h T).sum_weight
  have : ν.card ≤ μ.card := Finset.card_le_card (cells_subset_iff.mpr h.le); omega
end BoundedDualSSYT

theorem diagramSchurPoly_transpose_eq_sum_boundedDualSSYT (n : ℕ) (R : Type*) [CommSemiring R]
    (μ : YoungDiagram) : TauCeti.diagramSchurPoly n R μ.transpose =
      ∑ T : BoundedDualSSYT n μ, MvPolynomial.monomial T.weight 1 := by
  rw [TauCeti.diagramSchurPoly_eq_sum, ← (BoundedDualSSYT.equivBoundedSSYTTranspose n μ).sum_comp]
  simp only [BoundedDualSSYT.weight_equivBoundedSSYTTranspose]

theorem eval_diagramSchurPoly_transpose_eq_sum_boundedDualSSYT (n : ℕ) {R : Type*}
    [CommSemiring R] (μ : YoungDiagram) (x : Fin n → R) :
    MvPolynomial.eval x (TauCeti.diagramSchurPoly n R μ.transpose) =
      ∑ T : BoundedDualSSYT n μ, ∏ i, x i ^ T.weight i := by
  rw [TauCeti.eval_diagramSchurPoly, ← (BoundedDualSSYT.equivBoundedSSYTTranspose n μ).sum_comp]
  simp only [BoundedDualSSYT.weight_equivBoundedSSYTTranspose]

/-! ### 3. Skew Dual SSYT, Bounded Skew Dual SSYT, and Conjugate Skew Schur Polynomials -/

/-- A **skew dual semistandard Young tableau** of shape `outer / inner`: a row-strict, column-weak
filling of `outer \ inner` (`inner ≤ outer`) vanishing on `inner` and outside `outer`. -/
structure SkewDualSSYT (inner outer : YoungDiagram) where
  /-- `entry i j` is the entry in row `i` and column `j`. -/
  entry : ℕ → ℕ → ℕ
  /-- Containment of `inner` in `outer`. -/
  le : inner ≤ outer
  /-- Entries increase strictly along each row of `outer / inner`. -/
  row_strict' : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₁) ∉ inner → (i, j₂) ∈ outer →
    entry i j₁ < entry i j₂
  /-- Entries increase weakly down each column of `outer / inner`. -/
  col_weak' : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₁, j) ∉ inner → (i₂, j) ∈ outer →
    entry i₁ j ≤ entry i₂ j
  /-- Entries vanish on `inner`. -/
  zeros_of_mem_inner' : ∀ {i j : ℕ}, (i, j) ∈ inner → entry i j = 0
  /-- Entries vanish outside `outer`. -/
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ outer → entry i j = 0

namespace SkewDualSSYT
variable {inner outer : YoungDiagram}
instance instFunLike : FunLike (SkewDualSSYT inner outer) ℕ (ℕ → ℕ) where
  coe := entry
  coe_injective T T' h := by cases T; cases T'; congr

@[simp] theorem entry_eq_coe (T : SkewDualSSYT inner outer) : T.entry = ⇑T := by rfl

@[ext] theorem ext {T T' : SkewDualSSYT inner outer} (h : ∀ i j, T i j = T' i j) : T = T' :=
  DFunLike.ext T T' fun i ↦ funext (h i)

theorem row_strict (T : SkewDualSSYT inner outer) {i j₁ j₂ : ℕ} (hj : j₁ < j₂)
    (h₁ : (i, j₁) ∉ inner) (h₂ : (i, j₂) ∈ outer) : T i j₁ < T i j₂ := T.row_strict' hj h₁ h₂

theorem col_weak (T : SkewDualSSYT inner outer) {i₁ i₂ j : ℕ} (hi : i₁ < i₂)
    (h₂ : (i₂, j) ∈ outer) : T i₁ j ≤ T i₂ j := by
  by_cases h₁ : (i₁, j) ∈ inner; · exact (T.zeros_of_mem_inner' h₁).le.trans (Nat.zero_le _)
  exact T.col_weak' hi h₁ h₂

theorem col_weak_of_le (T : SkewDualSSYT inner outer) {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂)
    (h₂ : (i₂, j) ∈ outer) : T i₁ j ≤ T i₂ j :=
  hi.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ T.col_weak h h₂

theorem zeros_of_mem_inner (T : SkewDualSSYT inner outer) {i j : ℕ} (h : (i, j) ∈ inner) :
    T i j = 0 := T.zeros_of_mem_inner' h

theorem zeros (T : SkewDualSSYT inner outer) {i j : ℕ} (h : (i, j) ∉ outer) : T i j = 0 :=
  T.zeros' h

theorem zeros_of_notMem_sdiff (T : SkewDualSSYT inner outer) {i j : ℕ}
    (h : (i, j) ∉ outer.cells \ inner.cells) : T i j = 0 := by
  rw [Finset.mem_sdiff, mem_cells, mem_cells, not_and_not_right] at h
  by_cases ho : (i, j) ∈ outer; · exact T.zeros_of_mem_inner (h ho)
  exact T.zeros ho

/-- Conjugation equivalence with `SkewSemistandardYoungTableau inner.transpose outer.transpose`. -/
def equivTranspose (inner outer : YoungDiagram) : SkewDualSSYT inner outer ≃
    TauCeti.SkewSemistandardYoungTableau inner.transpose outer.transpose where
  toFun T := { entry := fun i j ↦ T j i, le := transpose_le_iff.mpr T.le
               row_weak' := fun hj h₁ h₂ ↦
                 T.col_weak' hj (fun h ↦ h₁ (mem_transpose.mpr h)) (mem_transpose.mp h₂)
               col_strict' := fun hi h₁ h₂ ↦
                 T.row_strict' hi (fun h ↦ h₁ (mem_transpose.mpr h)) (mem_transpose.mp h₂)
               zeros_inner' := fun h ↦ T.zeros_of_mem_inner (mem_transpose.mp h)
               zeros' := fun h ↦ T.zeros fun ho ↦ h (mem_transpose.mpr ho) }
  invFun S := { entry := fun i j ↦ S j i, le := transpose_le_iff.mp S.le
                row_strict' := fun hj h₁ h₂ ↦
                  S.col_strict hj (fun h ↦ h₁ (mem_transpose.mp h)) (mem_transpose.mpr h₂)
                col_weak' := fun hi h₁ h₂ ↦
                  S.row_weak' hi (fun h ↦ h₁ (mem_transpose.mp h)) (mem_transpose.mpr h₂)
                zeros_of_mem_inner' := fun h ↦ S.zeros_of_mem_inner (mem_transpose.mpr h)
                zeros' := fun h ↦ S.zeros fun ho ↦ h (mem_transpose.mp ho) }
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := TauCeti.SkewSemistandardYoungTableau.ext fun _ _ ↦ rfl

@[simp, grind =] theorem equivTranspose_apply (inner outer : YoungDiagram)
    (T : SkewDualSSYT inner outer) (i j : ℕ) : equivTranspose inner outer T i j = T j i := by rfl

@[simp, grind =] theorem equivTranspose_symm_apply (inner outer : YoungDiagram)
    (S : TauCeti.SkewSemistandardYoungTableau inner.transpose outer.transpose) (i j : ℕ) :
    (equivTranspose inner outer).symm S i j = S j i := by rfl

/-- Content of a skew dual semistandard tableau on `outer.cells \ inner.cells`. -/
noncomputable def content (T : SkewDualSSYT inner outer) : ℕ →₀ ℕ :=
  (equivTranspose inner outer T).content

theorem content_def (T : SkewDualSSYT inner outer) :
    T.content = (equivTranspose inner outer T).content := by rfl

@[simp, grind =] theorem content_equivTranspose (T : SkewDualSSYT inner outer) :
    (equivTranspose inner outer T).content = T.content := by rfl

@[simp, grind =] theorem content_equivTranspose_symm
    (S : TauCeti.SkewSemistandardYoungTableau inner.transpose outer.transpose) :
    ((equivTranspose inner outer).symm S).content = S.content := by
  rw [content_def, Equiv.apply_symm_apply]

@[simp, grind =] theorem content_apply (T : SkewDualSSYT inner outer) (k : ℕ) :
    T.content k = ((outer.cells \ inner.cells).filter fun c ↦ T c.1 c.2 = k).card := by
  rw [content_def, TauCeti.SkewSemistandardYoungTableau.content_apply]
  refine Finset.card_bij (fun c _ ↦ c.swap)
    (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h) fun c hc ↦ ⟨c.swap, ?_, c.swap_swap⟩
  · simp only [Finset.mem_filter, Finset.mem_sdiff, mem_cells, mem_transpose,
      equivTranspose_apply] at hc ⊢; exact hc
  · simp only [Finset.mem_filter, Finset.mem_sdiff, mem_cells, mem_transpose,
      equivTranspose_apply, Prod.swap_swap] at hc ⊢; exact hc

/-- Skew dual tableaux of shape `outer / ⊥` identify canonically with `DualSSYT outer`. -/
def botEquiv (outer : YoungDiagram) : SkewDualSSYT ⊥ outer ≃ DualSSYT outer where
  toFun T := { entry := T.entry, row_strict' := fun hj h₂ ↦ T.row_strict hj (notMem_bot _) h₂
               col_weak' := fun hi h₂ ↦ T.col_weak hi h₂, zeros' := fun h ↦ T.zeros h }
  invFun T := { entry := T.entry, le := bot_le, row_strict' := fun hj _ h₂ ↦ T.row_strict hj h₂
                col_weak' := fun hi _ h₂ ↦ T.col_weak hi h₂, zeros' := fun h ↦ T.zeros h
                zeros_of_mem_inner' := fun h ↦ False.elim (notMem_bot _ h) }
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := DualSSYT.ext fun _ _ ↦ rfl

@[simp, grind =] theorem botEquiv_apply (outer : YoungDiagram) (T : SkewDualSSYT ⊥ outer)
    (i j : ℕ) : botEquiv outer T i j = T i j := by rfl

@[simp, grind =] theorem botEquiv_symm_apply (outer : YoungDiagram) (T : DualSSYT outer)
    (i j : ℕ) : (botEquiv outer).symm T i j = T i j := by rfl

@[simp, grind =] theorem content_botEquiv (outer : YoungDiagram) (T : SkewDualSSYT ⊥ outer) :
    (botEquiv outer T).content = T.content := by ext k; simp [DualSSYT.content_apply, content_apply]
end SkewDualSSYT
/-- Skew dual semistandard tableaux of shape `outer / inner` with skew entries in `Fin n`. -/
abbrev BoundedSkewDualSSYT (n : ℕ) (inner outer : YoungDiagram) : Type :=
  {T : SkewDualSSYT inner outer // ∀ i j, (i, j) ∈ outer.cells \ inner.cells → T i j < n}
namespace BoundedSkewDualSSYT
variable {n : ℕ} {inner outer : YoungDiagram}
theorem isEmpty_of_not_le (h : ¬ inner ≤ outer) : IsEmpty (BoundedSkewDualSSYT n inner outer) :=
  ⟨fun T ↦ h T.val.le⟩

theorem entry_lt (T : BoundedSkewDualSSYT n inner outer) {i j : ℕ}
    (h : (i, j) ∈ outer.cells \ inner.cells) : T.val i j < n := T.property i j h

@[ext] theorem ext {T U : BoundedSkewDualSSYT n inner outer}
    (h : ∀ i j, (i, j) ∈ outer.cells \ inner.cells → T.val i j = U.val i j) : T = U := by
  refine Subtype.ext (SkewDualSSYT.ext fun i j ↦ ?_)
  by_cases hc : (i, j) ∈ outer.cells \ inner.cells; · exact h i j hc
  rw [T.val.zeros_of_notMem_sdiff hc, U.val.zeros_of_notMem_sdiff hc]

/-- Conjugation equivalence with `TauCeti.BoundedSkewSSYT n inner.transpose outer.transpose`. -/
def equivTranspose (n : ℕ) (inner outer : YoungDiagram) : BoundedSkewDualSSYT n inner outer ≃
    TauCeti.BoundedSkewSSYT n inner.transpose outer.transpose where
  toFun T := ⟨SkewDualSSYT.equivTranspose inner outer T.val, fun i j hc ↦ by
    rw [Finset.mem_sdiff, mem_cells, mem_cells, mem_transpose, mem_transpose,
      Prod.swap_prod_mk] at hc
    exact T.entry_lt (Finset.mem_sdiff.mpr ⟨(mem_cells _).mpr hc.1, mt (mem_cells _).mp hc.2⟩)⟩
  invFun S := ⟨(SkewDualSSYT.equivTranspose inner outer).symm S.val, fun i j hc ↦ by
    rw [Finset.mem_sdiff, mem_cells, mem_cells] at hc
    exact S.entry_lt (by
      simp only [Finset.mem_sdiff, mem_cells, mem_transpose, Prod.swap_prod_mk]; exact hc)⟩
  left_inv _ := Subtype.ext (SkewDualSSYT.ext fun _ _ ↦ rfl)
  right_inv _ := Subtype.ext (TauCeti.SkewSemistandardYoungTableau.ext fun _ _ ↦ rfl)

@[simp, grind =] theorem equivTranspose_apply (n : ℕ) (inner outer : YoungDiagram)
    (T : BoundedSkewDualSSYT n inner outer) (i j : ℕ) :
    (equivTranspose n inner outer T).val i j = T.val j i := by rfl

@[simp, grind =] theorem equivTranspose_symm_apply (n : ℕ) (inner outer : YoungDiagram)
    (S : TauCeti.BoundedSkewSSYT n inner.transpose outer.transpose) (i j : ℕ) :
    ((equivTranspose n inner outer).symm S).val i j = S.val j i := by rfl

instance instFinite (n : ℕ) (inner outer : YoungDiagram) :
    Finite (BoundedSkewDualSSYT n inner outer) :=
  Finite.of_equiv _ (equivTranspose n inner outer).symm

noncomputable instance instFintype (n : ℕ) (inner outer : YoungDiagram) :
    Fintype (BoundedSkewDualSSYT n inner outer) :=
  Fintype.ofEquiv _ (equivTranspose n inner outer).symm

instance instUniqueSelf (n : ℕ) (μ : YoungDiagram) : Unique (BoundedSkewDualSSYT n μ μ) where
  default := ⟨{ entry := fun _ _ ↦ 0, le := le_rfl, col_weak' := fun _ _ _ ↦ le_rfl
                row_strict' := fun hj hn hm ↦ False.elim (hn (μ.up_left_mem le_rfl hj.le hm))
                zeros_of_mem_inner' := fun _ ↦ rfl, zeros' := fun _ ↦ rfl }, by simp⟩
  uniq _ := ext fun _ _ hc ↦ by simp at hc

/-- Straight bounded skew dual tableaux identify with `BoundedDualSSYT n outer`. -/
def botEquiv (n : ℕ) (outer : YoungDiagram) :
    BoundedSkewDualSSYT n ⊥ outer ≃ BoundedDualSSYT n outer where
  toFun T := ⟨SkewDualSSYT.botEquiv outer T.val, fun i j hc ↦ T.entry_lt (by simp [hc])⟩
  invFun T := ⟨(SkewDualSSYT.botEquiv outer).symm T.val,
    fun i j hc ↦ T.entry_lt ((mem_cells _).mp (Finset.mem_sdiff.mp hc).1)⟩
  left_inv _ := Subtype.ext (SkewDualSSYT.ext fun _ _ ↦ rfl)
  right_inv _ := BoundedDualSSYT.ext fun _ _ ↦ rfl

@[simp, grind =] theorem botEquiv_apply (n : ℕ) (outer : YoungDiagram)
    (T : BoundedSkewDualSSYT n ⊥ outer) (i j : ℕ) : (botEquiv n outer T).val i j = T.val i j := by
      rfl

@[simp, grind =] theorem botEquiv_symm_apply (n : ℕ) (outer : YoungDiagram)
    (T : BoundedDualSSYT n outer) (i j : ℕ) : ((botEquiv n outer).symm T).val i j = T.val i j := by
      rfl

/-- Finite-alphabet weight of a bounded skew dual tableau. -/
noncomputable def weight (T : BoundedSkewDualSSYT n inner outer) : Fin n →₀ ℕ :=
  (equivTranspose n inner outer T).weight

theorem weight_def (T : BoundedSkewDualSSYT n inner outer) :
    T.weight = (equivTranspose n inner outer T).weight := by rfl

@[simp, grind =] theorem weight_apply (T : BoundedSkewDualSSYT n inner outer) (i : Fin n) :
    T.weight i = T.val.content i.val := by
      rw [weight_def, TauCeti.BoundedSkewSSYT.weight_apply]; rfl

@[simp, grind =] theorem weight_equivTranspose (T : BoundedSkewDualSSYT n inner outer) :
    (equivTranspose n inner outer T).weight = T.weight := by rfl

@[simp, grind =] theorem weight_equivTranspose_symm
    (S : TauCeti.BoundedSkewSSYT n inner.transpose outer.transpose) :
    ((equivTranspose n inner outer).symm S).weight = S.weight := by
  rw [weight_def, Equiv.apply_symm_apply]

@[simp, grind =] theorem weight_botEquiv (T : BoundedSkewDualSSYT n ⊥ outer) :
    (botEquiv n outer T).weight = T.weight := by ext i; simp [BoundedDualSSYT.weight_apply]

theorem sum_weight (T : BoundedSkewDualSSYT n inner outer) :
    ∑ i, T.weight i = outer.card - inner.card := by
  rw [weight_def, TauCeti.BoundedSkewSSYT.sum_weight, outer.card_transpose, inner.card_transpose]
end BoundedSkewDualSSYT
theorem skewSchurPoly_transpose_eq_sum_boundedSkewDualSSYT (n : ℕ) (R : Type*) [CommSemiring R]
    (inner outer : YoungDiagram) : TauCeti.skewSchurPoly n R inner.transpose outer.transpose =
      ∑ T : BoundedSkewDualSSYT n inner outer, MvPolynomial.monomial T.weight 1 := by
  rw [TauCeti.skewSchurPoly_eq_sum, ← (BoundedSkewDualSSYT.equivTranspose n inner outer).sum_comp]
  simp only [BoundedSkewDualSSYT.weight_equivTranspose]

theorem eval_skewSchurPoly_transpose_eq_sum_boundedSkewDualSSYT (n : ℕ) {R : Type*}
    [CommSemiring R] (inner outer : YoungDiagram) (x : Fin n → R) :
    MvPolynomial.eval x (TauCeti.skewSchurPoly n R inner.transpose outer.transpose) =
      ∑ T : BoundedSkewDualSSYT n inner outer, ∏ i, x i ^ T.weight i := by
  rw [TauCeti.eval_skewSchurPoly, ← (BoundedSkewDualSSYT.equivTranspose n inner outer).sum_comp]
  simp only [BoundedSkewDualSSYT.weight_equivTranspose]

/-! ### 4. Chain and Step Decompositions for Skew Tableaux and Skew Dual Tableaux -/

private def skewCutoffDiagram {inner outer : YoungDiagram}
    (T : TauCeti.SkewSemistandardYoungTableau inner outer) (m : ℕ) : YoungDiagram where
  cells := outer.cells.filter fun c ↦ c ∈ inner ∨ T c.1 c.2 < m
  isLowerSet := by
    rintro c d hdc hc; simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_cells] at hc ⊢
    refine ⟨outer.isLowerSet hdc hc.1, ?_⟩
    by_cases hd_in : d ∈ inner; · exact Or.inl hd_in
    have hlt : T c.1 c.2 < m := hc.2.resolve_left fun hc_in ↦ hd_in (inner.isLowerSet hdc hc_in)
    have hcol : T d.1 d.2 ≤ T c.1 d.2 := hdc.1.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦
      (T.col_strict h hd_in (outer.up_left_mem le_rfl hdc.2 hc.1)).le
    exact Or.inr (lt_of_le_of_lt (hcol.trans (T.row_weak_of_le hdc.2 hc.1)) hlt)

private theorem mem_skewCutoffDiagram {inner outer : YoungDiagram}
    (T : TauCeti.SkewSemistandardYoungTableau inner outer) (m : ℕ) (c : ℕ × ℕ) :
    c ∈ skewCutoffDiagram T m ↔ c ∈ outer ∧ (c ∈ inner ∨ T c.1 c.2 < m) := Finset.mem_filter

private theorem skewCutoffDiagram_eq_outer {n : ℕ} {inner outer : YoungDiagram}
    (T : TauCeti.BoundedSkewSSYT n inner outer) : skewCutoffDiagram T.val n = outer := by
  ext ⟨i, j⟩; simp only [mem_cells, mem_skewCutoffDiagram, and_iff_left_iff_imp]
  exact fun ho ↦ Decidable.or_iff_not_imp_left.mpr fun hi ↦
    T.entry_lt (by simp [Finset.mem_sdiff, ho, hi])

private theorem interlacedBy_skewCutoffDiagram_succ {inner outer : YoungDiagram}
    (T : TauCeti.SkewSemistandardYoungTableau inner outer) (m : ℕ) :
    (skewCutoffDiagram T (m + 1)).InterlacedBy (skewCutoffDiagram T m) :=
  interlacedBy_iff.mpr fun i ↦ ⟨le_rowLen_iff_forall_mem.mpr fun j hj ↦ by
      have hc := (mem_skewCutoffDiagram T (m + 1) (i + 1, j)).mp (mem_iff_lt_rowLen.mpr hj)
      have ho : (i, j) ∈ outer := outer.up_left_mem (Nat.le_succ i) le_rfl hc.1
      rw [mem_skewCutoffDiagram]; by_cases hin : (i, j) ∈ inner; · exact ⟨ho, Or.inl hin⟩
      have hlt2 := hc.2.resolve_left fun h ↦ hin (inner.up_left_mem (Nat.le_succ i) le_rfl h)
      exact ⟨ho, Or.inr (Nat.lt_of_lt_of_le (T.col_strict (Nat.lt_succ_self i) hin hc.1)
        (Nat.le_of_lt_succ hlt2))⟩,
    rowLen_le_of_le (fun _ hx ↦ by
      rw [mem_skewCutoffDiagram] at hx ⊢; exact ⟨hx.1, hx.2.imp id Nat.lt_succ_of_lt⟩) i⟩

/-- Chains of `n + 1` Young diagrams from `inner` to `outer` with horizontal-strip steps. -/
abbrev HorizontalStripChain (n : ℕ) (inner outer : YoungDiagram) : Type :=
  {c : Fin (n + 1) → YoungDiagram //
    c 0 = inner ∧ c (Fin.last n) = outer ∧ ∀ i : Fin n, (c i.succ).InterlacedBy (c i.castSucc)}

/-- Chains of `n + 1` Young diagrams from `inner` to `outer` with vertical-strip steps. -/
abbrev VerticalStripChain (n : ℕ) (inner outer : YoungDiagram) : Type :=
  {c : Fin (n + 1) → YoungDiagram //
    c 0 = inner ∧ c (Fin.last n) = outer ∧ ∀ i : Fin n, (c i.succ).IsVerticalStrip (c i.castSucc)}

private lemma horizontalStripChain_monotone {n : ℕ} {inner outer : YoungDiagram}
    (c : HorizontalStripChain n inner outer) : Monotone c.val :=
  Fin.monotone_iff_le_succ.mpr fun i ↦ (c.property.2.2 i).le

private def horizontalChainEntry {n : ℕ} {inner outer : YoungDiagram}
    (c : HorizontalStripChain n inner outer) (i j : ℕ) : ℕ :=
  if (i, j) ∈ outer.cells \ inner.cells then
    (Finset.univ.filter fun k : Fin n ↦ (i, j) ∉ c.val k.succ).card else 0

private lemma horizontalChainEntry_lt_iff {n : ℕ} {inner outer : YoungDiagram}
    (c : HorizontalStripChain n inner outer) {i j : ℕ}
    (hc : (i, j) ∈ outer.cells \ inner.cells) (k : Fin (n + 1)) :
    horizontalChainEntry c i j < k.val ↔ (i, j) ∈ c.val k := by
  have hmono := horizontalStripChain_monotone c
  rw [horizontalChainEntry, ite_eq_left_iff.mpr fun h ↦ absurd hc h]
  set S := Finset.univ.filter fun m : Fin n ↦ (i, j) ∉ c.val m.succ
  have hc' : (i, j) ∈ outer ∧ (i, j) ∉ inner := by simpa [Finset.mem_sdiff] using hc
  refine ⟨fun hlt ↦ by_contra fun hnot ↦ ?_, fun hmem ↦ ?_⟩
  · have hk : k.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) fun heq ↦ by
      have hk' : k = Fin.last n := Fin.ext heq; rw [hk', c.property.2.1] at hnot; exact hnot hc'.1
    have hle : (Finset.Iio (⟨k.val, hk⟩ : Fin n)).card ≤ S.card :=
      Finset.card_le_card fun m hm ↦ by
        have hm' : m.val < k.val := Fin.lt_def.mp (Finset.mem_Iio.mp hm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
          hnot (hmono (Fin.le_iff_val_le_val.mpr (by rw [Fin.val_succ]; omega)) h)⟩
    rw [Fin.card_Iio] at hle; dsimp only at hle; omega
  · have hk : 1 ≤ k.val := Nat.pos_of_ne_zero fun heq ↦ by
      have hk' : k = 0 := Fin.ext heq; rw [hk', c.property.1] at hmem; exact hc'.2 hmem
    have hle : S.card ≤ (Finset.Iio (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin n)).card :=
      Finset.card_le_card fun m hm ↦ Finset.mem_Iio.mpr <| Fin.lt_def.mpr <| by
        change m.val < k.val - 1; by_contra hge
        exact (Finset.mem_filter.mp hm).2
          (hmono (Fin.le_iff_val_le_val.mpr (by rw [Fin.val_succ]; omega)) hmem)
    rw [Fin.card_Iio] at hle; dsimp only at hle; omega

private lemma mem_sdiff_pair_of_le {inner outer : YoungDiagram} {p q : ℕ × ℕ} (hpq : p ≤ q)
    (hp : p ∉ inner) (hq : q ∈ outer) :
    p ∈ outer.cells \ inner.cells ∧ q ∈ outer.cells \ inner.cells := by
  have hp_out : p ∈ outer := outer.up_left_mem hpq.1 hpq.2 hq
  have hq_ni : q ∉ inner := fun h ↦ hp (inner.up_left_mem hpq.1 hpq.2 h)
  exact ⟨by simp [Finset.mem_sdiff, hp_out, hp], by simp [Finset.mem_sdiff, hq, hq_ni]⟩

private def boundedSkewSSYTOfHorizontalChain {n : ℕ} {inner outer : YoungDiagram}
    (c : HorizontalStripChain n inner outer) : TauCeti.BoundedSkewSSYT n inner outer :=
  ⟨{ entry := horizontalChainEntry c
     le := by
       have h := horizontalStripChain_monotone c (Fin.zero_le (Fin.last n))
       rwa [c.property.1, c.property.2.1] at h
     row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
       obtain ⟨hc₁, hc₂⟩ := mem_sdiff_pair_of_le (⟨le_rfl, hj.le⟩ : (i, j₁) ≤ (i, j₂)) h₁ h₂
       rw [horizontalChainEntry, horizontalChainEntry,
         ite_eq_left_iff.mpr fun h ↦ absurd hc₁ h, ite_eq_left_iff.mpr fun h ↦ absurd hc₂ h]
       refine Finset.card_le_card fun m hm ↦ ?_
       simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
       exact fun hmem₂ ↦ hm ((c.val m.succ).up_left_mem le_rfl hj.le hmem₂)
     col_strict' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
       obtain ⟨hc₁, hc₂⟩ := mem_sdiff_pair_of_le (⟨hi.le, le_rfl⟩ : (i₁, j) ≤ (i₂, j)) h₁ h₂
       have hm_lt := (horizontalChainEntry_lt_iff c hc₁ (Fin.last n)).mpr
         (by rw [c.property.2.1]; exact outer.up_left_mem hi.le le_rfl h₂)
       by_contra hnot; let m : Fin n := ⟨horizontalChainEntry c i₁ j, hm_lt⟩
       have hmem₂ := (horizontalChainEntry_lt_iff c hc₂ m.succ).mp (by simp [m]; omega)
       have hlt_self := (horizontalChainEntry_lt_iff c hc₁ m.castSucc).mpr
         ((c.property.2.2 m).mem_of_lt hi hmem₂)
       simp only [Fin.val_castSucc, m, lt_irrefl] at hlt_self
     zeros_inner' := fun h ↦ by
       rw [horizontalChainEntry, ite_eq_right_iff.mpr]; simp [Finset.mem_sdiff, h]
     zeros' := fun h ↦ by
       rw [horizontalChainEntry, ite_eq_right_iff.mpr]; simp [Finset.mem_sdiff, h] },
   fun i j hc ↦ (horizontalChainEntry_lt_iff c hc (Fin.last n)).mpr
     (by rw [c.property.2.1]; exact (mem_cells _).mp (Finset.mem_sdiff.mp hc).1)⟩

private def horizontalChainOfBoundedSkewSSYT {n : ℕ} {inner outer : YoungDiagram}
    (T : TauCeti.BoundedSkewSSYT n inner outer) : HorizontalStripChain n inner outer :=
  ⟨fun k ↦ skewCutoffDiagram T.val k.val,
   by ext ⟨i, j⟩; simp only [mem_cells, mem_skewCutoffDiagram, Fin.val_zero, not_lt_zero, or_false,
        and_iff_right_iff_imp]; exact fun h ↦ T.val.le h,
   skewCutoffDiagram_eq_outer T, fun k ↦ interlacedBy_skewCutoffDiagram_succ T.val k.val⟩

/-- Canonical bijection between `HorizontalStripChain n inner outer` and
`TauCeti.BoundedSkewSSYT n inner outer`. -/
def horizontalChainEquivBoundedSkewSSYT (n : ℕ) (inner outer : YoungDiagram) :
    HorizontalStripChain n inner outer ≃ TauCeti.BoundedSkewSSYT n inner outer where
  toFun := boundedSkewSSYTOfHorizontalChain
  invFun := horizontalChainOfBoundedSkewSSYT
  left_inv c := by
    have hmono := horizontalStripChain_monotone c
    apply Subtype.ext; funext k; ext ⟨i, j⟩; simp only [mem_cells]
    change (i, j) ∈ skewCutoffDiagram (boundedSkewSSYTOfHorizontalChain c).val k.val ↔
      (i, j) ∈ c.val k
    rw [mem_skewCutoffDiagram]
    change ((i, j) ∈ outer ∧ ((i, j) ∈ inner ∨ horizontalChainEntry c i j < k.val)) ↔
      (i, j) ∈ c.val k
    have hc0 : ∀ hi : (i, j) ∈ inner, (i, j) ∈ c.val k :=
      fun hi ↦ hmono (Fin.zero_le k) (by rwa [c.property.1])
    refine ⟨fun ⟨ho, h⟩ ↦ h.elim hc0 fun hlt ↦ ?_, fun hmem ↦ ?_⟩
    · by_cases hi : (i, j) ∈ inner; · exact hc0 hi
      exact (horizontalChainEntry_lt_iff c (by simp [Finset.mem_sdiff, ho, hi]) k).mp hlt
    · have ho : (i, j) ∈ outer := by rw [← c.property.2.1]; exact hmono (Fin.le_last k) hmem
      by_cases hi : (i, j) ∈ inner; · exact ⟨ho, Or.inl hi⟩
      exact ⟨ho, Or.inr
        ((horizontalChainEntry_lt_iff c (by simp [Finset.mem_sdiff, ho, hi]) k).mpr hmem)⟩
  right_inv T := TauCeti.BoundedSkewSSYT.ext fun i j hc ↦ by
    let m : Fin n := ⟨T.val i j, T.entry_lt hc⟩
    have hmem_succ : (i, j) ∈ (horizontalChainOfBoundedSkewSSYT T).val m.succ :=
      (mem_skewCutoffDiagram T.val m.succ.val (i, j)).mpr
        ⟨(mem_cells _).mp (Finset.mem_sdiff.mp hc).1, Or.inr (Nat.lt_succ_self _)⟩
    have hnot_cast : (i, j) ∉ (horizontalChainOfBoundedSkewSSYT T).val m.castSucc := fun hmem ↦
      ((mem_skewCutoffDiagram T.val m.castSucc.val (i, j)).mp hmem).2.elim
        (fun hi ↦ (Finset.mem_sdiff.mp hc).2 ((mem_cells _).mpr hi)) (lt_irrefl _)
    have hlt1 := (horizontalChainEntry_lt_iff _ hc m.succ).mpr hmem_succ
    have hge1 := mt (horizontalChainEntry_lt_iff _ hc m.castSucc).mp hnot_cast
    simp only [Fin.val_succ, Fin.val_castSucc, m] at hlt1 hge1
    change horizontalChainEntry (horizontalChainOfBoundedSkewSSYT T) i j = T.val i j; omega

@[simp, grind =] theorem horizontalChainEquivBoundedSkewSSYT_apply (n : ℕ)
    (inner outer : YoungDiagram) (c : HorizontalStripChain n inner outer) (i j : ℕ) :
    (horizontalChainEquivBoundedSkewSSYT n inner outer c).val i j =
      if (i, j) ∈ outer.cells \ inner.cells then
        (Finset.univ.filter fun k : Fin n ↦ (i, j) ∉ c.val k.succ).card else 0 := by rfl

@[simp, grind =] theorem mem_horizontalChainEquivBoundedSkewSSYT_symm_apply (n : ℕ)
    (inner outer : YoungDiagram) (T : TauCeti.BoundedSkewSSYT n inner outer) (k : Fin (n + 1))
    (c : ℕ × ℕ) : c ∈ ((horizontalChainEquivBoundedSkewSSYT n inner outer).symm T).val k ↔
      c ∈ outer ∧ (c ∈ inner ∨ T.val c.1 c.2 < k.val) := Finset.mem_filter

theorem horizontalChainEquivBoundedSkewSSYT_apply_lt_iff {n : ℕ} {inner outer : YoungDiagram}
    (c : HorizontalStripChain n inner outer) {i j : ℕ} (hc : (i, j) ∈ outer.cells \ inner.cells)
    (k : Fin (n + 1)) :
    (horizontalChainEquivBoundedSkewSSYT n inner outer c).val i j < k.val ↔ (i, j) ∈ c.val k :=
  horizontalChainEntry_lt_iff c hc k

theorem weight_eq_card_sub_horizontalChain {n : ℕ} {inner outer : YoungDiagram}
    (T : TauCeti.BoundedSkewSSYT n inner outer) (i : Fin n) : T.weight i =
      (((horizontalChainEquivBoundedSkewSSYT n inner outer).symm T).val i.succ).card -
        (((horizontalChainEquivBoundedSkewSSYT n inner outer).symm T).val i.castSucc).card := by
  set c := (horizontalChainEquivBoundedSkewSSYT n inner outer).symm T
  rw [← Finset.card_sdiff_of_subset (cells_subset_iff.mpr (c.property.2.2 i).le),
    TauCeti.BoundedSkewSSYT.weight_apply, TauCeti.SkewSemistandardYoungTableau.content_apply]
  congr 1; ext ⟨r, col⟩
  simp only [Finset.mem_filter, Finset.mem_sdiff, mem_cells, c,
    mem_horizontalChainEquivBoundedSkewSSYT_symm_apply, Fin.val_succ, Fin.val_castSucc]
  refine ⟨fun ⟨⟨ho, hi⟩, heq⟩ ↦ ⟨⟨ho, Or.inr (heq ▸ Nat.lt_succ_self _)⟩,
    fun ⟨_, h⟩ ↦ h.elim hi fun hlt ↦ lt_irrefl _ (heq ▸ hlt)⟩, ?_⟩
  rintro ⟨⟨ho, hi | hlt1⟩, hnot⟩; · exact False.elim (hnot ⟨ho, Or.inl hi⟩)
  have hge : ¬ T.val r col < i.val := fun hlt ↦ hnot ⟨ho, Or.inr hlt⟩
  have hlt1' : T.val r col < i.val + 1 := hlt1
  exact ⟨⟨ho, fun hi ↦ hnot ⟨ho, Or.inl hi⟩⟩, by omega⟩

theorem weight_horizontalChainEquivBoundedSkewSSYT {n : ℕ} {inner outer : YoungDiagram}
    (c : HorizontalStripChain n inner outer) (i : Fin n) :
    (horizontalChainEquivBoundedSkewSSYT n inner outer c).weight i =
      (c.val i.succ).card - (c.val i.castSucc).card := by
  rw [weight_eq_card_sub_horizontalChain, Equiv.symm_apply_apply]

/-- Intermediate diagram of `T : TauCeti.BoundedSkewSSYT (n + 1) inner outer` retaining `inner` and
skew cells with entry `< n`. -/
def skewRestrictShape {n : ℕ} {inner outer : YoungDiagram}
    (T : TauCeti.BoundedSkewSSYT (n + 1) inner outer) : YoungDiagram := skewCutoffDiagram T.val n

@[simp, grind =] theorem mem_skewRestrictShape {n : ℕ} {inner outer : YoungDiagram}
    (T : TauCeti.BoundedSkewSSYT (n + 1) inner outer) (c : ℕ × ℕ) :
    c ∈ skewRestrictShape T ↔ c ∈ outer ∧ (c ∈ inner ∨ T.val c.1 c.2 < n) := Finset.mem_filter

theorem inner_le_skewRestrictShape {n : ℕ} {inner outer : YoungDiagram}
    (T : TauCeti.BoundedSkewSSYT (n + 1) inner outer) : inner ≤ skewRestrictShape T :=
  fun _ hc ↦ (mem_skewRestrictShape T _).mpr ⟨T.val.le hc, Or.inl hc⟩

theorem interlacedBy_skewRestrictShape {n : ℕ} {inner outer : YoungDiagram}
    (T : TauCeti.BoundedSkewSSYT (n + 1) inner outer) : outer.InterlacedBy (skewRestrictShape T) :=
  (congrArg (·.InterlacedBy (skewRestrictShape T)) (skewCutoffDiagram_eq_outer T)).mp
    (interlacedBy_skewCutoffDiagram_succ T.val n)

private def snocChain {n : ℕ} {inner mid outer : YoungDiagram} (hout : outer.InterlacedBy mid)
    (c : HorizontalStripChain n inner mid) : HorizontalStripChain (n + 1) inner outer :=
  ⟨Fin.lastCases outer c.val,
   (congrArg (Fin.lastCases outer c.val) Fin.castSucc_zero.symm).trans
     ((Fin.lastCases_castSucc 0).trans c.property.1), Fin.lastCases_last,
   Fin.lastCases (by simp only [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc]
                     exact (congrArg (outer.InterlacedBy ·) c.property.2.1.symm).mp hout)
     fun i ↦ by dsimp only; rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
                exact c.property.2.2 i⟩

private def chainStepFiberEquiv {n : ℕ} {inner mid outer : YoungDiagram}
    (hout : outer.InterlacedBy mid) :
    {c : HorizontalStripChain (n + 1) inner outer // c.val (Fin.castSucc (Fin.last n)) = mid} ≃
      HorizontalStripChain n inner mid where
  toFun c := ⟨fun k ↦ c.val.val k.castSucc, c.val.property.1, c.property,
    fun i ↦ c.val.property.2.2 i.castSucc⟩
  invFun c := ⟨snocChain hout c, by
    change Fin.lastCases outer c.val (Fin.last n).castSucc = mid
    rw [Fin.lastCases_castSucc, c.property.2.1]⟩
  left_inv c := Subtype.ext (Subtype.ext (funext fun x ↦ by
    change Fin.lastCases outer (fun k ↦ c.val.val k.castSucc) x = c.val.val x
    refine Fin.lastCases (Fin.lastCases_last.trans c.val.property.2.1.symm)
      (fun k ↦ Fin.lastCases_castSucc k) x))
  right_inv c := Subtype.ext (funext fun k ↦ by
    change Fin.lastCases outer c.val k.castSucc = c.val k; exact Fin.lastCases_castSucc k)

/-- Single-step horizontal-strip decomposition of `TauCeti.BoundedSkewSSYT (n + 1) inner outer`. -/
def boundedSkewSSYTStepEquiv (n : ℕ) (inner outer : YoungDiagram) :
    TauCeti.BoundedSkewSSYT (n + 1) inner outer ≃
      Σ mid : {ν : YoungDiagram // inner ≤ ν ∧ outer.InterlacedBy ν},
        TauCeti.BoundedSkewSSYT n inner mid.val :=
  (horizontalChainEquivBoundedSkewSSYT (n + 1) inner outer).symm.trans <|
    (Equiv.sigmaFiberEquiv fun c : HorizontalStripChain (n + 1) inner outer ↦
      (⟨c.val (Fin.castSucc (Fin.last n)),
        c.property.1.symm.trans_le (horizontalStripChain_monotone c (Fin.zero_le _)),
        (congrArg (·.InterlacedBy (c.val (Fin.last n).castSucc)) c.property.2.1).mp (c.property.2.2
          (Fin.last n))⟩ :
        {ν : YoungDiagram // inner ≤ ν ∧ outer.InterlacedBy ν})).symm.trans <|
      Equiv.sigmaCongrRight fun mid ↦
        ((Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff).trans
          (chainStepFiberEquiv mid.property.2)).trans
            (horizontalChainEquivBoundedSkewSSYT n inner mid.val)

@[simp, grind =] theorem fst_boundedSkewSSYTStepEquiv_val (n : ℕ) (inner outer : YoungDiagram)
    (T : TauCeti.BoundedSkewSSYT (n + 1) inner outer) :
    (boundedSkewSSYTStepEquiv n inner outer T).1.val = skewRestrictShape T := by rfl

theorem weight_castSucc_boundedSkewSSYTStepEquiv (n : ℕ) (inner outer : YoungDiagram)
    (T : TauCeti.BoundedSkewSSYT (n + 1) inner outer) (i : Fin n) :
    T.weight (Fin.castSucc i) = (boundedSkewSSYTStepEquiv n inner outer T).2.weight i := by
  let c := (horizontalChainEquivBoundedSkewSSYT (n + 1) inner outer).symm T
  change T.weight (Fin.castSucc i) = (horizontalChainEquivBoundedSkewSSYT n inner _
    ⟨fun k ↦ c.val k.castSucc, c.property.1, rfl, fun j ↦ c.property.2.2 j.castSucc⟩).weight i
  rw [weight_eq_card_sub_horizontalChain, weight_horizontalChainEquivBoundedSkewSSYT]
  exact congrArg (·.card - _) (congrArg c.val (Fin.castSucc_succ i).symm)

theorem weight_last_boundedSkewSSYTStepEquiv (n : ℕ) (inner outer : YoungDiagram)
    (T : TauCeti.BoundedSkewSSYT (n + 1) inner outer) :
    T.weight (Fin.last n) = outer.card - (skewRestrictShape T).card := by
  rw [weight_eq_card_sub_horizontalChain, Fin.succ_last,
    ((horizontalChainEquivBoundedSkewSSYT (n + 1) inner outer).symm T).property.2.1]; rfl

/-- Single-step vertical-strip decomposition of `BoundedSkewDualSSYT (n + 1) inner outer`. -/
def boundedSkewDualSSYTStepEquiv (n : ℕ) (inner outer : YoungDiagram) :
    BoundedSkewDualSSYT (n + 1) inner outer ≃
      Σ mid : {ν : YoungDiagram // inner ≤ ν ∧ outer.IsVerticalStrip ν},
        BoundedSkewDualSSYT n inner mid.val :=
  (BoundedSkewDualSSYT.equivTranspose (n + 1) inner outer).trans <|
    (boundedSkewSSYTStepEquiv n inner.transpose outer.transpose).trans <| Equiv.sigmaCongr
      { toFun := fun m ↦ ⟨m.val.transpose, by simpa using transpose_le_iff.mpr m.property.1,
          by rw [isVerticalStrip_iff_interlacedBy_transpose,
            transpose_transpose]; exact m.property.2⟩
        invFun := fun m ↦ ⟨m.val.transpose, transpose_le_iff.mpr m.property.1,
          isVerticalStrip_iff_interlacedBy_transpose.mp m.property.2⟩
        left_inv := fun m ↦ Subtype.ext m.val.transpose_transpose
        right_inv := fun m ↦ Subtype.ext m.val.transpose_transpose }
      fun m ↦ (Equiv.cast (congrArg (TauCeti.BoundedSkewSSYT n inner.transpose)
        m.val.transpose_transpose.symm)).trans
        (BoundedSkewDualSSYT.equivTranspose n inner m.val.transpose).symm

private def verticalStripChainEquivTranspose (n : ℕ) (inner outer : YoungDiagram) :
    VerticalStripChain n inner outer ≃ HorizontalStripChain n inner.transpose outer.transpose where
  toFun c := ⟨fun k ↦ (c.val k).transpose, congrArg transpose c.property.1,
    congrArg transpose c.property.2.1,
    fun i ↦ isVerticalStrip_iff_interlacedBy_transpose.mp (c.property.2.2 i)⟩
  invFun c := ⟨fun k ↦ (c.val k).transpose,
    (congrArg transpose c.property.1).trans inner.transpose_transpose,
    (congrArg transpose c.property.2.1).trans outer.transpose_transpose, fun i ↦ by
      rw [isVerticalStrip_iff_interlacedBy_transpose, transpose_transpose, transpose_transpose]
      exact c.property.2.2 i⟩
  left_inv c := Subtype.ext (funext fun k ↦ (c.val k).transpose_transpose)
  right_inv c := Subtype.ext (funext fun k ↦ (c.val k).transpose_transpose)

/-- Canonical bijection between `VerticalStripChain n inner outer` and
`BoundedSkewDualSSYT n inner outer`. -/
def verticalChainEquivBoundedSkewDualSSYT (n : ℕ) (inner outer : YoungDiagram) :
    VerticalStripChain n inner outer ≃ BoundedSkewDualSSYT n inner outer :=
  (verticalStripChainEquivTranspose n inner outer).trans <|
    (horizontalChainEquivBoundedSkewSSYT n inner.transpose outer.transpose).trans
      (BoundedSkewDualSSYT.equivTranspose n inner outer).symm

@[simp, grind =] theorem verticalChainEquivBoundedSkewDualSSYT_apply (n : ℕ)
    (inner outer : YoungDiagram) (c : VerticalStripChain n inner outer) (i j : ℕ) :
    (verticalChainEquivBoundedSkewDualSSYT n inner outer c).val i j =
      if (i, j) ∈ outer.cells \ inner.cells then
        (Finset.univ.filter fun k : Fin n ↦ (i, j) ∉ c.val k.succ).card else 0 := by
  dsimp only [verticalChainEquivBoundedSkewDualSSYT, Equiv.trans_apply,
    verticalStripChainEquivTranspose, Equiv.coe_fn_mk]
  rw [BoundedSkewDualSSYT.equivTranspose_symm_apply, horizontalChainEquivBoundedSkewSSYT_apply]
  have hsdiff : (j, i) ∈ outer.transpose.cells \ inner.transpose.cells ↔
      (i, j) ∈ outer.cells \ inner.cells := by
    simp only [Finset.mem_sdiff, mem_cells, mem_transpose, Prod.swap_prod_mk]
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ (j, i) ∉ (c.val k.succ).transpose) =
      Finset.univ.filter fun k : Fin n ↦ (i, j) ∉ c.val k.succ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_transpose,
      Prod.swap_prod_mk]
  rw [hfilt]; split_ifs <;> tauto

@[simp, grind =] theorem mem_verticalChainEquivBoundedSkewDualSSYT_symm_apply (n : ℕ)
    (inner outer : YoungDiagram) (T : BoundedSkewDualSSYT n inner outer) (k : Fin (n + 1))
    (x : ℕ × ℕ) : x ∈ ((verticalChainEquivBoundedSkewDualSSYT n inner outer).symm T).val k ↔
      x ∈ outer ∧ (x ∈ inner ∨ T.val x.1 x.2 < k.val) := by
  obtain ⟨i, j⟩ := x
  dsimp only [verticalChainEquivBoundedSkewDualSSYT, Equiv.symm_trans_apply, Equiv.symm_symm,
    verticalStripChainEquivTranspose, Equiv.coe_fn_symm_mk]
  rw [mem_transpose, Prod.swap_prod_mk, mem_horizontalChainEquivBoundedSkewSSYT_symm_apply,
    mem_transpose, Prod.swap_prod_mk, mem_transpose, Prod.swap_prod_mk,
    BoundedSkewDualSSYT.equivTranspose_apply]

theorem verticalChainEquivBoundedSkewDualSSYT_apply_lt_iff {n : ℕ} {inner outer : YoungDiagram}
    (c : VerticalStripChain n inner outer) {i j : ℕ} (hc : (i, j) ∈ outer.cells \ inner.cells)
    (k : Fin (n + 1)) :
    (verticalChainEquivBoundedSkewDualSSYT n inner outer c).val i j < k.val ↔ (i, j) ∈ c.val k := by
  have hc' : (j, i) ∈ outer.transpose.cells \ inner.transpose.cells := by
    rw [Finset.mem_sdiff, mem_cells, mem_cells] at hc
    simp only [Finset.mem_sdiff, mem_cells, mem_transpose, Prod.swap_prod_mk]; exact hc
  have h := horizontalChainEquivBoundedSkewSSYT_apply_lt_iff
    (verticalStripChainEquivTranspose n inner outer c) hc' k
  dsimp only [verticalStripChainEquivTranspose, Equiv.coe_fn_mk] at h
  rw [mem_transpose, Prod.swap_prod_mk] at h
  dsimp only [verticalChainEquivBoundedSkewDualSSYT, Equiv.trans_apply,
    verticalStripChainEquivTranspose, Equiv.coe_fn_mk]
  rwa [BoundedSkewDualSSYT.equivTranspose_symm_apply]

theorem weight_eq_card_sub_verticalChain {n : ℕ} {inner outer : YoungDiagram}
    (T : BoundedSkewDualSSYT n inner outer) (i : Fin n) : T.weight i =
      (((verticalChainEquivBoundedSkewDualSSYT n inner outer).symm T).val i.succ).card -
        (((verticalChainEquivBoundedSkewDualSSYT n inner outer).symm T).val i.castSucc).card := by
  dsimp only [verticalChainEquivBoundedSkewDualSSYT, Equiv.symm_trans_apply, Equiv.symm_symm,
    verticalStripChainEquivTranspose, Equiv.coe_fn_symm_mk]
  rw [BoundedSkewDualSSYT.weight_def, weight_eq_card_sub_horizontalChain, card_transpose,
    card_transpose]

theorem weight_verticalChainEquivBoundedSkewDualSSYT {n : ℕ} {inner outer : YoungDiagram}
    (c : VerticalStripChain n inner outer) (i : Fin n) :
    (verticalChainEquivBoundedSkewDualSSYT n inner outer c).weight i =
      (c.val i.succ).card - (c.val i.castSucc).card := by
  rw [weight_eq_card_sub_verticalChain, Equiv.symm_apply_apply]

/-! ### 5. Concrete Witness on Shape `(5, 4, 2, 1)` -/

private lemma antitone_5421 : Antitone (![5, 4, 2, 1] : Fin 4 → ℕ) := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢

private def shape5421 : YoungDiagram := ofRowLensFin ![5, 4, 2, 1] antitone_5421

private lemma rowLen_shape5421 : shape5421.rowLen 0 = 5 ∧ shape5421.rowLen 1 = 4 ∧
    shape5421.rowLen 2 = 2 ∧ shape5421.rowLen 3 = 1 :=
  ⟨rowLen_ofRowLensFin _ antitone_5421 0, rowLen_ofRowLensFin _ antitone_5421 1,
   rowLen_ofRowLensFin _ antitone_5421 2, rowLen_ofRowLensFin _ antitone_5421 3⟩

private lemma mem_shape5421 {i j : ℕ} : (i, j) ∈ shape5421 ↔
    (i = 0 ∧ j < 5) ∨ (i = 1 ∧ j < 4) ∨ (i = 2 ∧ j < 2) ∨ (i = 3 ∧ j < 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := rowLen_shape5421; rw [mem_iff_lt_rowLen]
  match i with
  | 0 | 1 | 2 | 3 => omega
  | k + 4 =>
    have : shape5421.rowLen (k + 4) = 0 := rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega); omega

private def ssyt5421Entry (i j : ℕ) : ℕ :=
  if i = 0 then (if j = 0 then 0 else if j < 4 then 1 else if j = 4 then 4 else 0)
  else if i = 1 then (if j < 2 then 2 else if j = 2 then 3 else if j = 3 then 4 else 0)
  else if i = 2 then (if j = 0 then 3 else if j = 1 then 4 else 0)
  else if i = 3 ∧ j = 0 then 4 else 0

private lemma ssyt5421Entry_eq (i j : ℕ) : ssyt5421Entry i j =
    if i = 0 then (if j = 0 then 0 else if j < 4 then 1 else if j = 4 then 4 else 0)
    else if i = 1 then (if j < 2 then 2 else if j = 2 then 3 else if j = 3 then 4 else 0)
    else if i = 2 then (if j = 0 then 3 else if j = 1 then 4 else 0)
    else if i = 3 ∧ j = 0 then 4 else 0 := rfl

private def dual5421Entry (i j : ℕ) : ℕ :=
  if i = 0 then (if j < 5 then j else 0) else if i = 1 then (if j < 4 then j + 1 else 0)
  else if i = 2 then (if j = 0 then 1 else if j = 1 then 4 else 0)
  else if i = 3 ∧ j = 0 then 4 else 0

private lemma dual5421Entry_eq (i j : ℕ) : dual5421Entry i j =
    if i = 0 then (if j < 5 then j else 0) else if i = 1 then (if j < 4 then j + 1 else 0)
    else if i = 2 then (if j = 0 then 1 else if j = 1 then 4 else 0)
    else if i = 3 ∧ j = 0 then 4 else 0 := rfl

private def ssyt5421 : TauCeti.BoundedSSYT 5 shape5421 :=
  ⟨{ entry := ssyt5421Entry
     row_weak' := fun _ hc ↦ by
       rw [mem_shape5421] at hc; rw [ssyt5421Entry_eq, ssyt5421Entry_eq]; split_ifs <;> omega
     col_strict' := fun _ hc ↦ by
       rw [mem_shape5421] at hc; rw [ssyt5421Entry_eq, ssyt5421Entry_eq]; split_ifs <;> omega
     zeros' := fun hc ↦ by rw [mem_shape5421] at hc; rw [ssyt5421Entry_eq]; split_ifs <;> omega },
   fun i j hc ↦ by
     change ssyt5421Entry i j < 5
     rw [mem_shape5421] at hc; rw [ssyt5421Entry_eq]; split_ifs <;> omega⟩

private def dual5421 : BoundedDualSSYT 5 shape5421 :=
  ⟨{ entry := dual5421Entry
     row_strict' := fun _ hc ↦ by
       rw [mem_shape5421] at hc; rw [dual5421Entry_eq, dual5421Entry_eq]; split_ifs <;> omega
     col_weak' := fun _ hc ↦ by
       rw [mem_shape5421] at hc; rw [dual5421Entry_eq, dual5421Entry_eq]; split_ifs <;> omega
     zeros' := fun hc ↦ by rw [mem_shape5421] at hc; rw [dual5421Entry_eq]; split_ifs <;> omega },
   fun i j hc ↦ by
     change dual5421Entry i j < 5
     rw [mem_shape5421] at hc; rw [dual5421Entry_eq]; split_ifs <;> omega⟩

private lemma card_filter_shape5421 (f : ℕ → ℕ → ℕ) (k : ℕ) :
    (shape5421.cells.filter fun c ↦ f c.1 c.2 = k).card =
      ((Finset.range 5).filter fun j ↦ f 0 j = k).card +
      ((Finset.range 4).filter fun j ↦ f 1 j = k).card +
      ((Finset.range 2).filter fun j ↦ f 2 j = k).card +
      ((Finset.range 1).filter fun j ↦ f 3 j = k).card := by
  obtain ⟨h0, h1, h2, h3⟩ := rowLen_shape5421
  rw [shape5421.card_filter_cells _ (colLen_zero_ofRowLensFin_le ![5, 4, 2, 1] antitone_5421)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3]

/-- Concrete non-vacuity and sharpness witness on `μ = (5, 4, 2, 1)`: exhibits both an ordinary
`TauCeti.BoundedSSYT 5 μ` and a `BoundedDualSSYT 5 μ` of weight `![1, 3, 2, 2, 4]`, while showing
`BoundedDualSSYT 4 μ` is empty. -/
theorem exists_boundedSSYT_and_boundedDualSSYT_same_weight_5421
    (hf : Antitone (![5, 4, 2, 1] : Fin 4 → ℕ) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢) :
    let μ := ofRowLensFin ![5, 4, 2, 1] hf
    (∃ (P : TauCeti.BoundedSSYT 5 μ) (Q : BoundedDualSSYT 5 μ),
      (∀ k : Fin 5, P.weight k = ![1, 3, 2, 2, 4] k) ∧
      (∀ k : Fin 5, Q.weight k = ![1, 3, 2, 2, 4] k)) ∧ IsEmpty (BoundedDualSSYT 4 μ) := by
  have hμ : ofRowLensFin ![5, 4, 2, 1] hf = shape5421 := rfl
  dsimp only; rw [hμ]; obtain ⟨h0, _, _, _⟩ := rowLen_shape5421
  refine ⟨⟨ssyt5421, dual5421, fun k ↦ ?_, fun k ↦ ?_⟩,
    BoundedDualSSYT.isEmpty_of_lt_rowLen (by omega)⟩
  · rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
    change (shape5421.cells.filter fun c ↦ ssyt5421Entry c.1 c.2 = k.val).card = _
    rw [card_filter_shape5421]; fin_cases k <;> decide
  · rw [BoundedDualSSYT.weight_apply, DualSSYT.content_apply]
    change (shape5421.cells.filter fun c ↦ dual5421Entry c.1 c.2 = k.val).card = _
    rw [card_filter_shape5421]; fin_cases k <;> decide
end YoungDiagram
